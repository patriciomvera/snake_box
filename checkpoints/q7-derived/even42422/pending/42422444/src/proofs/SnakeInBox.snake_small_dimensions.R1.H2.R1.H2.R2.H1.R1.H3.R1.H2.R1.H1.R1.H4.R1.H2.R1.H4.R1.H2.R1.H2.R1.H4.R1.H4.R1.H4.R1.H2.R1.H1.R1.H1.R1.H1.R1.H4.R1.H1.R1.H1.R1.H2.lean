import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s27858 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 8855419025868775440412) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 141296640262156) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 9396125708) (lf 122609439695047) (lf 122609439695047)) (lf 66528440295513)) (node (node (lf 927828394321764490) (lf 9150404808059149271080) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65424633258007) (lf 141297311449110) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 13288128532) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 31337759301641) (lf 8855364995867386429492) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004373065261234) (lf 1125993376136511530) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389369947) (lf 1125997771565187098) (lf 8389369947) (lf 8389369947)) (lf 3457393)) (node (node (lf 30239724216359) (lf 8855392030659290234956) (lf 30239724216359) (lf 30239724216359)) (node (lf 5235081287) (lf 17247862888) (lf 5235081287) (lf 5235081287)) (node (lf 68727060930637) (lf 8781541989675883348018) (lf 68727060930637) (lf 68727060930637)) (lf 6715326495137909162008))) (node (node (node (lf 110511187435657) (lf 7822194193255813709854) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 909815644944941070) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 765690004797341710) (lf 5436448785) (lf 5436448785)) (lf 69277487677498)) (node (node (lf 97316511015053) (lf 8855364989270316662824) (lf 97316511015053) (lf 97316511015053)) (node (lf 135801968418967) (lf 115459526115354) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 82470351618070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391773)) (node (node (lf 49480036745243) (lf 9371900852629469298742) (lf 49480036745243) (lf 49480036745243)) (node (lf 12685058221) (lf 1157562555134066738) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1126008766681628698) (lf 16980353181) (lf 16980353181)) (lf 3359103)) (node (node (lf 11879653543) (lf 9150666037728258162766) (lf 11879653543) (lf 11879653543)) (node (lf 118761216090310) (lf 141303753916532) (lf 118761216090310) (lf 118761216090310)) (node (lf 69276682272814) (lf 115462277578826) (lf 69276682272814) (lf 69276682272814)) (lf 9371765728147973521432))) (node (node (node (lf 1946296333) (lf 8043600158137004769310) (lf 1946296333) (lf 1946296333)) (node (lf 16174686353) (lf 17247191060) (lf 16174686353) (lf 16174686353)) (node (lf 5772050515) (lf 97866064740366) (lf 5772050515) (lf 5772050515)) (lf 140754468946140)) (node (node (lf 46731190542357) (lf 9371864818334892130348) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 11141128230) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 7453286328980669349910) (lf 14564384921) (lf 14564384921)) (lf 3359035)) (node (node (lf 52228882915351) (lf 8855355991966666555450) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 15973228654) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 135251071254566) (lf 17114587343) (lf 17114587343)) (lf 7895918111459421437968)) (node (node (lf 102816082649227) (lf 9372081014206750490710) (lf 102816082649227) (lf 102816082649227)) (node (lf 113263389532298) (lf 801715508247674888) (lf 113263389532298) (lf 113263389532298)) (node (lf 140753663541456) (lf 16778215528) (lf 140753663541456) (lf 140753663541456)) (lf 7895918118056491204636))) (node (node (node (lf 918828892453732493) (lf 8855364983772758523934) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64325255864371) (lf 141297310711830) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262711230484) (lf 137448483930126) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9445881521099734106302)) (node (node (lf 100615582834835) (lf 7896134300734210031662) (lf 100615582834835) (lf 100615582834835)) (node (lf 67624059232283) (lf 1107976778603741222) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694811) (lf 1107967979625021462) (lf 67626072694811) (lf 67626072694811)) (lf 3359055)) (node (node (lf 8191210140627843072142) (lf 9372026955618059157562) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 1157560357452955718) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 135251339690026) (lf 2105565) (lf 2105565)) (lf 7600959357463881646096)) (node (node (lf 11879686285) (lf 10805641224) (lf 11879686285) (lf 11879686285)) (node (lf 120960239378572) (lf 82472767504396) (lf 120960239378572) (lf 120960239378572)) (lf 69826975031351) (lf 9371756723147742019612)))) (node (node (node (node (lf 172045) (lf 9372026939125384740892) (lf 172045) (lf 172045)) (node (lf 131403384971431) (lf 88520215658510) (lf 131403384971431) (lf 131403384971431)) (node (lf 131406606491847) (lf 137448349712396) (lf 131406606491847) (lf 131406606491847)) (lf 113643749955257345633878072)) (node (node (lf 1187857) (lf 8043618178033072422952) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1157562553255018518) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 884756) (lf 119311441748119) (lf 119311441748119)) (lf 3383707)) (node (node (lf 101715094462601) (lf 9372026952319524274228) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 11946434610) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 851994) (lf 6241820701) (lf 6241820701)) (lf 3408249)) (node (node (lf 3624255527) (lf 9298276018015710412876) (lf 3624255527) (lf 3624255527)) (node (lf 117661570236615) (lf 137449758998632) (lf 117661570236615) (lf 117661570236615)) (node (lf 68177238007884) (lf 8781560004074392862770) (lf 68177238007884) (lf 68177238007884)) (lf 7822131139562495524888))) (node (node (node (lf 109961364504713) (lf 6715398556030482104350) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288670225) (lf 88520216346638) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 78072305106958) (lf 14027448525) (lf 14027448525)) (lf 139654890217658)) (node (node (lf 114908697043081) (lf 9150548923247225389096) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 130852689133594) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 91269531746326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408159)) (node (node (lf 15944730714125) (lf 9298122883533751631926) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091053) (lf 17248600134) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 765703203903062054) (lf 8523604059) (lf 8523604059)) (lf 3506559)) (node (node (lf 101716168335497) (lf 9372081009808703979598) (lf 101716168335497) (lf 101716168335497)) (node (lf 972891882211819656) (lf 78074452492296) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203773255855) (lf 13556940874) (lf 140203773255855) (lf 140203773255855)) (lf 7896134288639582126104))) (node (node (node (lf 42334217707533) (lf 7600896314765679738910) (lf 42334217707533) (lf 42334217707533)) (node (lf 3624304691) (lf 1318932) (lf 3624304691) (lf 3624304691)) (node (lf 120410953375891) (lf 8781451897892126474254) (lf 120410953375891) (lf 120410953375891)) (lf 2089087)) (node (node (lf 46732801187861) (lf 6863008546213539004462) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 1157536166049300518) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 9076599807470062682134) (lf 16711885001) (lf 16711885001)) (lf 3408193)) (node (node (lf 34636696838159) (lf 9150512904345811009594) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292319) (lf 2105460) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 91267250618406) (lf 778321) (lf 778321)) (lf 6862963493724590800912)) (node (node (lf 102266259726474) (lf 9372063014101892137072) (lf 102266259726474) (lf 102266259726474)) (node (lf 59928820162635) (lf 115457848393736) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867093) (lf 16778215532) (lf 68727597867093) (lf 68727597867093)) (lf 9297870667660967264284))) (node (node (node (lf 43433863553039) (lf 8855419026968287068190) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950966136882) (lf 1157522970835828758) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14497259730) (lf 213012) (lf 14497259730) (lf 14497259730)) (lf 2105473)) (node (node (lf 118209782161559) (lf 9371873826633658515502) (lf 118209782161559) (lf 118209782161559)) (node (lf 32439015923739) (lf 11409825834) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139083) (lf 1107976775717404698) (lf 138003542139083) (lf 138003542139083)) (lf 3424597)) (node (node (lf 270361) (lf 8855365006862502707272) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 141300801011786) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 8781541985277836836906) (lf 1777825) (lf 1777825)) (lf 8043708236831480463376)) (node (node (lf 26941189349415) (lf 141296371826696) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104534087) (lf 6272640659568023879692) (lf 52232104534087) (lf 52232104534087)) (lf 69277219209270) (lf 7379535384781250838556)))) (node (node (node (node (lf 2751602697) (lf 6641584558137745408030) (lf 2751602697) (lf 2751602697)) (node (lf 131404458746023) (lf 747686058359308302) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 9529622542) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056315)) (node (node (lf 26939175854089) (lf 7896107275837910876200) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107859607) (lf 141299189956634) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068499) (lf 16778215444) (lf 135804653068499) (lf 135804653068499)) (lf 3490065)) (node (node (lf 972878685320454294) (lf 8855337975369133785142) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 1157540564901183538) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 16509747226) (lf 14832853197) (lf 14832853197)) (lf 3539321)) (node (node (lf 12215189671) (lf 8855401038958056620110) (lf 12215189671) (lf 12215189671)) (node (lf 14362984647) (lf 141303753916524) (lf 14362984647) (lf 14362984647)) (node (lf 1957999) (lf 111063962566726) (lf 1957999) (lf 1957999)) (lf 9150296712871999160344))) (node (node (node (lf 9597722763) (lf 7822203200455068467230) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 1071945231530573838) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 6567788565847425204238) (lf 14027432137) (lf 14027432137)) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 9372062974519473537064) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9076653869361651826838) (lf 141303753916442) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 9076545764274534137878) (lf 5973401625) (lf 5973401625)) (lf 3457321)) (node (node (lf 121508719730829) (lf 9372026953419035902006) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341807) (lf 14094180434) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 801732000922091558) (lf 8523603999) (lf 8523603999)) (lf 6420169578360718196752)) (node (node (lf 1400875) (lf 8855419057754612645974) (lf 1400875) (lf 1400875)) (node (lf 5235114059) (lf 9127018504) (lf 5235114059) (lf 5235114059)) (node (lf 1144046262788145326) (lf 14093746258) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 6198817663272125448220))) (node (node (node (lf 112709673787531) (lf 9150422816960100646942) (lf 112709673787531) (lf 112709673787531)) (node (lf 100617462112403) (lf 141300800765972) (lf 100617462112403) (lf 100617462112403)) (node (lf 119861130453138) (lf 108861181181966) (lf 119861130453138) (lf 119861130453138)) (lf 115457138711704186634616894)) (node (node (lf 47830836387863) (lf 7896044228741662457902) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622761) (lf 91266713174049) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278219) (lf 115458787917846) (lf 51133398278219) (lf 51133398278219)) (lf 3522881)) (node (node (lf 86441664234464075638292494) (lf 9298122885732774887482) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 17114325151) (lf 1157536168196784198) (lf 17114325151) (lf 17114325151)) (node (lf 106390194915959185433296928) (lf 7305712387385840779306) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7527055287578597376016)) (node (node (lf 59926403964941) (lf 725156514947497992) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 9127755784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68177774944340) (lf 16509747316) (lf 68177774944340) (lf 68177774944340)) (lf 8043555121041219354652))) (node (node (node (lf 42884040622095) (lf 9150666011339979096094) (lf 42884040622095) (lf 42884040622095)) (node (lf 103366442524850) (lf 909815645481811990) (lf 103366442524850) (lf 103366442524850)) (node (lf 48934106587207) (lf 11140382740) (lf 48934106587207) (lf 48934106587207)) (lf 1056881)) (node (node (lf 118209782210711) (lf 9150548926545760272430) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558541550665754) (lf 909820594022334506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 93465468026906) (lf 138003407855819) (lf 138003407855819)) (lf 3375457)) (node (node (lf 1319065) (lf 8855401035659521736776) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 1126010968322555978) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 115460666966066) (lf 66528037642313) (lf 66528037642313)) (lf 6420169582758764707864)) (node (node (lf 61026049810471) (lf 1157507577001721868) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232104534031) (lf 7305676342096147333132) (lf 52232104534031) (lf 52232104534031)) (lf 140204310192311) (lf 8855274910680699322396)))) (node (node (node (node (lf 22541666230281) (lf 7527028273677414498334) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781442908838841073806) (lf 1157522970298957838) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965263) (lf 6567716508253387145230) (lf 7583965263) (lf 7583965263)) (lf 69827243499579)) (node (node (lf 82209907429036952849072140) (lf 8855355982071061905448) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015642841239) (lf 2105370) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116164759) (lf 765694402843852822) (lf 135804116164759) (lf 135804116164759)) (lf 3473689)) (node (node (lf 50029859676187) (lf 7896134305132256542774) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 1071954578654478386) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 108858899480602) (lf 16980353237) (lf 16980353237)) (lf 3441021)) (node (node (lf 57728185999399) (lf 8855419053356566134862) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101460473106039095304) (lf 1157560360137310318) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826438094895) (lf 130855172161606) (lf 69826438094895) (lf 69826438094895)) (lf 6862972505321892069400))) (node (node (node (lf 13624270987) (lf 8043591150937750011934) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 1157560353694859278) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 6567806580245934718990) (lf 14027399313) (lf 14027399313)) (lf 68727329366109)) (node (node (lf 14161436819) (lf 7527109346167288709164) (lf 14161436819) (lf 14161436819)) (node (lf 3825655849) (lf 801732003941990438) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 8781415873493153955862) (lf 8120901657) (lf 8120901657)) (lf 3391797)) (node (node (lf 990895282853224588) (lf 8043681238323460374586) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228309023) (lf 2105448) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 11140923430) (lf 14967070879) (lf 14967070879)) (lf 6346391609265000529936)) (node (node (lf 3892674603) (lf 9150666042126304673878) (lf 3892674603) (lf 3892674603)) (node (lf 113813212455051) (lf 97865662087176) (lf 113813212455051) (lf 113813212455051)) (node (lf 111225898279995991998988336) (lf 137453047332946) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 6862900449926877265948))) (node (node (node (lf 774704907479523466) (lf 7600959365160463040542) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 100067639189650) (lf 17247862804) (lf 100067639189650) (lf 100067639189650)) (node (lf 64327135158293) (lf 9530343438) (lf 64327135158293) (lf 64327135158293)) (lf 140204578824415)) (node (node (lf 47281013456919) (lf 9371783754641110941742) (lf 47281013456919) (lf 47281013456919)) (node (lf 16711622825) (lf 1071947981584711718) (lf 16711622825) (lf 16711622825)) (node (lf 52232909840411) (lf 10067279894) (lf 52232909840411) (lf 52232909840411)) (lf 3539273)) (node (node (lf 855771900802154638) (lf 9298140900131284402234) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 96718788214909369626001440) (lf 141300532609094) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 11409358890) (lf 2105567) (lf 2105567)) (lf 7896026197850478526480)) (node (node (lf 97318390292621) (lf 141296371138568) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960239378634) (lf 78074720927756) (lf 120960239378634) (lf 120960239378634)) (node (lf 2023543) (lf 1071965570348187718) (lf 2023543) (lf 2023543)) (lf 8043564128240474112028))) (node (node (node (lf 96217938911371) (lf 7895990182247599030312) (lf 96217938911371) (lf 96217938911371)) (node (lf 34638307680295) (lf 88520753250326) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 11945787412) (lf 65426781003847) (lf 65426781003847)) (lf 2105585)) (node (node (lf 963870386419859607) (lf 8043618184630142189620) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015911276715) (lf 1071950180607967274) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967399051466) (lf 891810587452260378) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3490145)) (node (node (lf 1482921) (lf 9372026963314640552008) (lf 1482921) (lf 1482921)) (node (lf 9445588753034933305504) (lf 141301337981010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 65978214719560) (lf 11946328114) (lf 65978214719560) (lf 65978214719560)) (lf 6198817661073102192664)) (node (node (lf 61026049777679) (lf 10805673996) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 108861046964236) (lf 114912858300615) (lf 114912858300615)) (lf 136356019486902) (lf 8855355975473992138780))))) (node (node (node (node (node (lf 1196170) (lf 9150566931048665137180) (lf 1196170) (lf 1196170)) (node (lf 131403519221927) (lf 141296640294924) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717255) (lf 130851279847436) (lf 131405532717255) (lf 131405532717255)) (lf 66528440295481)) (node (node (lf 927837190414786698) (lf 9371765736944066543656) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 65425170161703) (lf 1107974029086474262) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 13556596756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490053)) (node (node (lf 84628054252200188107210772) (lf 8043735278220454035508) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261226) (lf 1157562554597195818) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241869853) (lf 13288128538) (lf 6241869853) (lf 6241869853)) (lf 3482023)) (node (node (lf 29689901285415) (lf 9150666036628746534988) (lf 29689901285415) (lf 29689901285415)) (node (lf 5771952199) (lf 141303216980072) (lf 5771952199) (lf 5771952199)) (node (lf 68727060930605) (lf 9224263847445717893170) (lf 68727060930605) (lf 68727060930605)) (lf 6862900447727854010392))) (node (node (node (lf 110512261177481) (lf 8043555122140730982430) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288703017) (lf 1157536164438687758) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 801718802353176590) (lf 7583965257) (lf 7583965257)) (lf 140204713140411)) (node (node (lf 114908697059469) (lf 9150512894450206359592) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642742935) (lf 141301337702426) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1071939182068449302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440925)) (node (node (lf 49481915793435) (lf 8043744286519220420662) (lf 49481915793435) (lf 49481915793435)) (node (lf 12685058205) (lf 13288128545) (lf 12685058205) (lf 12685058205)) (node (lf 9298154428528259072156) (lf 1108016358136594458) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3383707)) (node (node (lf 12416524455) (lf 9298239990318203011150) (lf 12416524455) (lf 12416524455)) (node (lf 972891882211819656) (lf 141304022384756) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735759) (lf 13556842570) (lf 140203907735759) (lf 140203907735759)) (lf 7600896311467144855576))) (node (node (node (lf 5167521805) (lf 9150404802561591132190) (lf 5167521805) (lf 5167521805)) (node (lf 1466419) (lf 91270269943828) (lf 1466419) (lf 1466419)) (node (lf 6040485971) (lf 7305712371992677990414) (lf 6040485971) (lf 6040485971)) (lf 140754468946108)) (node (node (lf 3556974613) (lf 9150666019036560490540) (lf 3556974613) (lf 3556974613)) (node (lf 3825541145) (lf 17248337958) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 801723204023762966) (lf 14564368585) (lf 14564368585)) (lf 3391803)) (node (node (lf 34636696870927) (lf 7896134307331279798330) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 15972966510) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 137450094542886) (lf 14966972575) (lf 14966972575)) (lf 8043492064049366286352)) (node (node (lf 102266259734699) (lf 9298239996915272777818) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860459298954) (lf 9076599799773481287688) (lf 119860459298954) (lf 119860459298954)) (node (lf 140753663541424) (lf 15972810860) (lf 140753663541424) (lf 140753663541424)) (lf 8043492070646436053020))) (node (node (node (lf 1171471) (lf 9371873817837565493278) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 1157516373765963798) (lf 64325524299827) (lf 64325524299827)) (node (lf 120960776315090) (lf 801723200399654932) (lf 120960776315090) (lf 120960776315090)) (lf 9445881521099733975230)) (node (node (lf 118207768879251) (lf 8043708253324154880046) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576050203) (lf 1157560355305472038) (lf 34638576050203) (lf 34638576050203)) (node (lf 67626072629275) (lf 11140382746) (lf 67626072629275) (lf 67626072629275)) (lf 3457359)) (node (node (lf 1318945) (lf 9298276008120105762874) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 1157562556476244038) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 137450362978346) (lf 1810593) (lf 1810593)) (lf 7600977371862391160848)) (node (node (lf 12684992653) (lf 17248092168) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 801717702841548812) (lf 1695823) (lf 1695823)) (lf 69277286588502) (lf 6863008536317934354460)))) (node (node (node (node (lf 142937853886472) (lf 9372080982320913285148) (lf 142937853886472) (lf 142937853886472)) (node (lf 131404458746027) (lf 141296773791758) (lf 131404458746027) (lf 131404458746027)) (node (lf 122609439662223) (lf 891789699013197836) (lf 122609439662223) (lf 122609439662223)) (lf 140754200477912)) (node (node (lf 9346855575561) (lf 8855274917277769089064) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 91270269943834) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 15972810772) (lf 135804250415303) (lf 135804250415303)) (lf 3408145)) (node (node (lf 119307280507017) (lf 9372080995515052818484) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124085) (lf 17248436274) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 884762) (lf 8389369933) (lf 8389369933)) (lf 3424633)) (node (node (lf 100617059377319) (lf 9372062994310682837068) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570236615) (lf 141304022384744) (lf 117661570236615) (lf 117661570236615)) (node (lf 68177238007852) (lf 9076707909254282559538) (lf 68177238007852) (lf 68177238007852)) (lf 7895918115857467949080))) (node (node (node (lf 109962438246537) (lf 6862972508620426952734) (lf 109962438246537) (lf 109962438246537)) (node (lf 7583703081) (lf 141296774479886) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 1071934784021938190) (lf 14027448521) (lf 14027448521)) (lf 1144052860663316666)) (node (node (lf 6493974569610265067656) (lf 9298239969427482083368) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653869361651925158) (lf 141303216979994) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 747680008495218710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473695)) (node (node (lf 85837127663781805736280084) (lf 9371909859828724056118) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 13557309514) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 9076563787469136674854) (lf 6376087583) (lf 6376087583)) (lf 3539327)) (node (node (lf 11879653513) (lf 9298239993616737894484) (lf 11879653513) (lf 11879653513)) (node (lf 118761216090248) (lf 9126969352) (lf 118761216090248) (lf 118761216090248)) (node (lf 139654084813006) (lf 135253487173706) (lf 139654084813006) (lf 139654084813006)) (lf 8043708241229526974488))) (node (node (node (lf 5167751181) (lf 7896044219945569435678) (lf 5167751181) (lf 5167751181)) (node (lf 3892740147) (lf 1056788) (lf 3892740147) (lf 3892740147)) (node (lf 119861130461395) (lf 801718806782558222) (lf 119861130461395) (lf 119861130461395)) (lf 69827243729007)) (node (node (lf 5704687637) (lf 7600878309163263246382) (lf 5704687637) (lf 5704687637)) (node (lf 12416639145) (lf 945847192018108454) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 9224173760060007530518) (lf 14564270233) (lf 14564270233)) (lf 3440961)) (node (node (lf 52228882882575) (lf 9298086856935755857978) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325175) (lf 16510099574) (lf 17114325175) (lf 17114325175)) (node (lf 778273) (lf 9076870032243798425638) (lf 778273) (lf 778273)) (lf 7600833256674315042832)) (node (node (lf 1417261) (lf 9372081028500401651824) (lf 1417261) (lf 1417261)) (node (lf 59929625469003) (lf 9127657480) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867061) (lf 15972860014) (lf 68727597867061) (lf 68727597867061)) (lf 9371657643955939688476))) (node (node (node (lf 43433863667727) (lf 9150566932148176764958) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136852) (lf 10805755926) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14765695186) (lf 108856348983316) (lf 14765695186) (lf 14765695186)) (lf 1056895)) (node (node (lf 100615985488019) (lf 8855392014166615818286) (lf 100615985488019) (lf 100615985488019)) (node (lf 67623924949035) (lf 17248370730) (lf 67623924949035) (lf 67623924949035)) (node (lf 122610245066955) (lf 801734195516096538) (lf 122610245066955) (lf 122610245066955)) (lf 3359063)) (node (node (lf 270353) (lf 9150512912042392404040) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 1157555959674814538) (lf 2105533) (lf 2105533)) (node (lf 2105553) (lf 9224263843047671382058) (lf 2105553) (lf 2105553)) (lf 9372026932528314974224)) (node (node (lf 26941189349391) (lf 1157555955245629448) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197556295) (lf 91268860657676) (lf 61028197556295) (lf 61028197556295)) (lf 140204444672215) (lf 7600896313666168111132)))) (node (node (node (node (lf 4899086345) (lf 6715371534432717832222) (lf 4899086345) (lf 4899086345)) (node (lf 131403384938639) (lf 1157516373229092878) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 675618011176157198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69827377979483)) (node (node (lf 44531361898505) (lf 8855337967672552390696) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669479) (lf 270362) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631447) (lf 108858631045140) (lf 122609976631447) (lf 122609976631447)) (lf 3522833)) (node (node (lf 7969822190145161576584) (lf 9150485880549023481910) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 97863514603553) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 16778215450) (lf 16980353243) (lf 16980353243)) (lf 3375485)) (node (node (lf 12215238823) (lf 9150548944137946316878) (lf 12215238823) (lf 12215238823)) (node (lf 1646665) (lf 137449758998636) (lf 1646665) (lf 1646665)) (node (lf 69826572574799) (lf 115462009143366) (lf 69826572574799) (lf 69826572574799)) (lf 9297870665461944008728))) (node (node (node (lf 11476770955) (lf 8043564129339985739806) (lf 11476770955) (lf 11476770955)) (node (lf 11879702673) (lf 1157555955648282638) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 91268994875406) (lf 16174948557) (lf 16174948557)) (lf 68727732084845)) (node (node (lf 7674638256168252833928) (lf 9372080988917983051816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 141304022384666) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 6567806584643981230102) (lf 8120901717) (lf 8120901717)) (lf 3391789)) (node (node (lf 103364831715468) (lf 9372062982216054931510) (lf 103364831715468) (lf 103364831715468)) (node (lf 4228341791) (lf 14093918290) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 108862791794726) (lf 14967070935) (lf 14967070935)) (lf 6862891436130552741904)) (node (node (lf 32438747504683) (lf 9150566962934502342742) (lf 32438747504683) (lf 32438747504683)) (node (lf 6040420427) (lf 91268592222216) (lf 6040420427) (lf 6040420427)) (node (lf 139654017433774) (lf 130855977467986) (lf 139654017433774) (lf 139654017433774)) (lf 6346391615862070296604))) (node (node (node (lf 112711552835723) (lf 9297996769550045495326) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816485367955) (lf 115459526115348) (lf 102816485367955) (lf 102816485367955)) (node (lf 1744981) (lf 111060204470286) (lf 1744981) (lf 1744981)) (lf 115457138711704186097745982)) (node (node (lf 47832447000599) (lf 8043618181331607306286) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 91270270517286) (lf 12416622745) (lf 12416622745)) (node (lf 51133398212635) (lf 10067181590) (lf 51133398212635) (lf 51133398212635)) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 9371909862027747311674) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516153) (lf 945864784204152902) (lf 516153) (lf 516153)) (node (lf 1827037) (lf 108863060230186) (lf 1827037) (lf 1827037)) (lf 7895990169053459496976)) (node (node (lf 11068316686594672508940) (lf 1157502079175065608) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12249124504285802504204) (lf 135249057988616) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68177774944308) (lf 16778215540) (lf 68177774944308) (lf 68177774944308)) (lf 6862972507520915324956))) (node (node (node (lf 42884040736783) (lf 9298239963929923944478) (lf 42884040736783) (lf 42884040736783)) (node (lf 1499191) (lf 1157540563022135318) (lf 1499191) (lf 1499191)) (node (lf 65426915254355) (lf 91266713174036) (lf 65426915254355) (lf 65426915254355)) (lf 2105599)) (node (node (lf 819742003801809042) (lf 9298239972726016966702) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 103916399648939) (lf 1157540564364312618) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 93466273333274) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408225)) (node (node (lf 1319057) (lf 9150548940839411433544) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1157562556744679498) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 11946229810) (lf 66528037642281) (lf 66528037642281)) (lf 6862891440528599253016)) (node (node (lf 34637770743823) (lf 141296639623180) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197556239) (lf 97865930522636) (lf 61028197556239) (lf 61028197556239)) (lf 139654621749462) (lf 9150422815860589019164)))) (node (node (node (node (lf 40133852274697) (lf 7895963155152276619294) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959783715651726) (lf 10805690382) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465169) (lf 82472901722126) (lf 5436465169) (lf 5436465169)) (lf 69277555056730)) (node (node (lf 82209907429036952849072136) (lf 9298077839840896450600) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322675) (lf 141300532297754) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804653068487) (lf 801723200399687702) (lf 135804653068487) (lf 135804653068487)) (lf 3490073)) (node (node (lf 50031738724379) (lf 8855364996966898057270) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 1157555958064201778) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 1071965570347876378) (lf 14832803997) (lf 14832803997)) (lf 3473789)) (node (node (lf 57727112241161) (lf 9150566958536455831630) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593320968) (lf 1126030759531855982) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 69276749652046) (lf 13288505414) (lf 69276749652046) (lf 69276749652046)) (lf 7600842268271616311320))) (node (node (node (lf 13624500363) (lf 8855247890182446678046) (lf 13624500363) (lf 13624500363)) (node (lf 16174686381) (lf 1157562552718147598) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 93468018163726) (lf 16174948497) (lf 16174948497)) (lf 114852675792889672658288700)) (node (node (lf 115460667523219) (lf 7896044227642150830124) (lf 115460667523219) (lf 115460667523219)) (node (lf 3825655833) (lf 1157522971909570598) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 9076563778673043652630) (lf 14564384981) (lf 14564384981)) (lf 3424565)) (node (node (lf 1302559) (lf 8855337977568157040698) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1319020) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 11140956198) (lf 14967038159) (lf 14967038159)) (lf 6862900443329807499280)) (node (node (lf 3892690987) (lf 9372026971011221946454) (lf 3892690987) (lf 3892690987)) (node (lf 120410282221707) (lf 7305712368694143107080) (lf 120410282221707) (lf 120410282221707)) (node (lf 111225898279995991730552880) (lf 15972810856) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7379409283991684235292))) (node (node (node (lf 918820095555379338) (lf 7600977379558972555294) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102266662445202) (lf 141303216979988) (lf 102266662445202) (lf 102266662445202)) (node (lf 64327672045589) (lf 130851414065166) (lf 64327672045589) (lf 64327672045589)) (lf 140204578824383)) (node (node (lf 47282624069655) (lf 7600959373956556062766) (lf 47282624069655) (lf 47282624069655)) (node (lf 16711622809) (lf 1157555957258895398) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 135249997512726) (lf 67626341195803) (lf 67626341195803)) (lf 3391821)) (node (node (lf 999887088878010510) (lf 9371927876426256826426) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1564861) (lf 1157555959406379078) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 11409391658) (lf 1826977) (lf 1826977)) (lf 9371765723749927010320)) (node (node (lf 12684992683) (lf 725162012505718792) (lf 12684992683) (lf 12684992683)) (node (lf 990906280989769868) (lf 7453124193896525578252) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69827109511255) (lf 9076870049835984470086) (lf 69827109511255) (lf 69827109511255)) (lf 7822230220953321111580))) (node (node (node (lf 113811198697611) (lf 7379517376979811090472) (lf 113811198697611) (lf 113811198697611)) (node (lf 65425170161715) (lf 141297311383574) (lf 65425170161715) (lf 65425170161715)) (node (lf 47834326425623) (lf 891810587452260372) (lf 47834326425623) (lf 47834326425623)) (lf 3391749)) (node (node (lf 963870386419851410) (lf 8855274923874838855732) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001528610995) (lf 1157555957527330858) (lf 138001528610995) (lf 138001528610995)) (node (lf 1126020867820241098) (lf 945853783786012698) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3514795)) (node (node (lf 1482925) (lf 9298276015816687157320) (lf 1482925) (lf 1482925)) (node (lf 1630279) (lf 1108000967859552338) (lf 1630279) (lf 1630279)) (node (lf 65978214719528) (lf 135251876560946) (lf 65978214719528) (lf 65978214719528)) (lf 6346391613663047041048)) (node (node (lf 97318524510375) (lf 17248124940) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967751) (lf 111060070252556) (lf 131405666967751) (lf 131405666967751)) (lf 139654554370230) (lf 9371864809538799108124))))) (node (node (node (node (node (lf 106505) (lf 9298140883638609985564) (lf 106505) (lf 106505)) (node (lf 105015105904807) (lf 1157555955514064908) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 9396191244) (lf 113813078204559) (lf 113813078204559)) (lf 113643749955258445950812216)) (node (node (lf 927837191354318991) (lf 7379535391378320605224) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424633159703) (lf 1157560354231730198) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 14093533204) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 9150666023434607001652) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126003273486450858) (lf 11945787425) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6241820749) (lf 13556596762) (lf 6241820749) (lf 6241820749)) (lf 3506545)) (node (node (lf 3087335463) (lf 9298239989218691383372) (lf 3087335463) (lf 3087335463)) (node (lf 5772001351) (lf 17247928424) (lf 5772001351) (lf 5772001351)) (node (lf 62129722466349) (lf 7748542335944778924082) (lf 62129722466349) (lf 62129722466349)) (lf 7379409281792660979736))) (node (node (node (lf 110512261243017) (lf 8855211861385427648542) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 945844441963970574) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 9529671694) (lf 5436416017) (lf 5436416017)) (lf 140204578660539)) (node (node (lf 97316511015049) (lf 9298086847040151207976) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505322663) (lf 17247830042) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 82471156924438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490077)) (node (node (lf 49481915809819) (lf 8855401025763917086774) (lf 49481915809819) (lf 49481915809819)) (node (lf 16980091061) (lf 13288874054) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 93469628776486) (lf 6376087639) (lf 6376087639)) (lf 3408255)) (node (node (lf 11342766217) (lf 9372026966613175435342) (lf 11342766217) (lf 11342766217)) (node (lf 114362699792520) (lf 1157562559697469558) (lf 114362699792520) (lf 114362699792520)) (node (lf 140203907735727) (lf 13556875338) (lf 140203907735727) (lf 140203907735727)) (lf 8043618169236979400728))) (node (node (node (lf 24740957921293) (lf 9371765731446508404766) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 93469293232148) (lf 32439284441139) (lf 32439284441139)) (node (lf 6040502355) (lf 7453286324582622838798) (lf 6040502355) (lf 6040502355)) (lf 1153060609606779068)) (node (node (lf 5704458261) (lf 9372026947921477763116) (lf 5704458261) (lf 5704458261)) (node (lf 8120639529) (lf 1157533967026012198) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 801723204292198422) (lf 16711885013) (lf 16711885013)) (lf 3506491)) (node (node (lf 52228882915343) (lf 8043708259921224646714) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 17248927854) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 891803992932794406) (lf 17114587295) (lf 17114587295)) (lf 7895963147455695224848)) (node (node (lf 95669055742090) (lf 9372026973210245202010) (lf 95669055742090) (lf 95669055742090)) (node (lf 119860593516682) (lf 108860778528776) (lf 119860593516682) (lf 119860593516682)) (node (lf 1153054011731607728) (lf 950380) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 8855148809891132719132))) (node (node (node (lf 25840603766799) (lf 8043744273325080887326) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412501) (lf 765700457405693974) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960776315090) (lf 10066509844) (lf 120960776315090) (lf 120960776315090)) (lf 9445881521099197104318)) (node (node (lf 100615985504407) (lf 8855364992568851546158) (lf 100615985504407) (lf 100615985504407)) (node (lf 67624193450027) (lf 1157562554328760358) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510733439179) (lf 1071947978161569818) (lf 121510733439179) (lf 121510733439179)) (lf 3490127)) (node (node (lf 270367) (lf 8855355999663247949896) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 1157540566511796298) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 891806191687614506) (lf 1777873) (lf 1777873)) (lf 9371864802941729341456)) (node (node (lf 846773498580123788) (lf 891801246032773128) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535523139655) (lf 9395453964) (lf 44535523139655) (lf 44535523139655)) (lf 69277286588470) (lf 8043600157037493141532)))) (node (node (node (node (lf 1122313) (lf 6346436652957855711262) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 1157507577135939598) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532684431) (lf 8781541968785162420236) (lf 131405532684431) (lf 131405532684431)) (lf 1153058410315055288)) (node (node (lf 26939175854093) (lf 9150422822457658785832) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957911) (lf 141298384551962) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 950292) (lf 135804250415255) (lf 135804250415255)) (lf 3440913)) (node (node (lf 828750302635278472) (lf 8043618185729653817398) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124061) (lf 1157533967831318578) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 15972810778) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 100067236446375) (lf 9372081008709192351820) (lf 100067236446375) (lf 100067236446375)) (node (lf 13826064583) (lf 141303216980076) (lf 13826064583) (lf 13826064583)) (node (lf 61579966644268) (lf 9224281861844227407922) (lf 61579966644268) (lf 61579966644268)) (lf 8043492068447412797464))) (node (node (node (lf 109962438312073) (lf 7379481342685233922078) (lf 109962438312073) (lf 109962438312073)) (node (lf 7583703057) (lf 88520216379406) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 1107963581577773070) (lf 16174948559) (lf 16174948559)) (lf 138555311210682)) (node (node (lf 7674566190327676371080) (lf 9372026945722454507560) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653869361651925142) (lf 10805477402) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8781397859094644441110) (lf 1777753) (lf 1777753)) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 9298140897932261146678) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9298010295745849426076) (lf 17248632906) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8523604055) (lf 97867675353126) (lf 8523604055) (lf 8523604055)) (lf 7895891089861657165840)) (node (node (lf 12416524425) (lf 9372026969911710318676) (lf 12416524425) (lf 12416524425)) (node (lf 1663051) (lf 6567716504954852261896) (lf 1663051) (lf 1663051)) (node (lf 139654084812974) (lf 137452510462026) (lf 139654084812974) (lf 139654084812974)) (lf 9372026936926361485336))) (node (node (node (lf 42334217805837) (lf 8043618172535514284062) (lf 42334217805837) (lf 42334217805837)) (node (lf 3892756531) (lf 2105364) (lf 3892756531) (lf 3892756531)) (node (lf 117661972979858) (lf 9076599803072016171022) (lf 117661972979858) (lf 117661972979858)) (lf 69826975227999)) (node (node (lf 1237015) (lf 9371765740242601426990) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 1157540564095877158) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 108861718052886) (lf 16711884953) (lf 16711884953)) (lf 3473729)) (node (node (lf 52231030431767) (lf 9371873833230728282170) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819226783) (lf 17248993398) (lf 12819226783) (lf 12819226783)) (node (lf 1056861) (lf 1107976775718043686) (lf 1056861) (lf 1056861)) (lf 9297933711458680799248)) (node (node (lf 59926672416811) (lf 9372081032898448162936) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 9127690248) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528305913909) (lf 135255903092846) (lf 66528305913909) (lf 66528305913909)) (lf 8043537106642709839900))) (node (node (node (lf 25290780835855) (lf 9298140884738121613342) (lf 25290780835855) (lf 25290780835855)) (node (lf 12416622771) (lf 17248206870) (lf 12416622771) (lf 12416622771)) (node (lf 14765719765) (lf 765703198936973332) (lf 14765719765) (lf 14765719765)) (lf 1056893)) (node (node (lf 118208171532435) (lf 8043744282121173909550) (lf 118208171532435) (lf 118208171532435)) (node (lf 67623924949019) (lf 891806195512819754) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356819) (lf 11408850970) (lf 138003676356819) (lf 138003676356819)) (lf 3424599)) (node (node (lf 1319071) (lf 9298086864632337252424) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 1107996569813041226) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 108863597101106) (lf 1712289) (lf 1712289)) (lf 9372080975723843518480)) (node (node (lf 61026184060971) (lf 1157503178955145228) (lf 61026184060971) (lf 61026184060971)) (node (lf 43435743043599) (lf 7453232280287582666764) (lf 43435743043599) (lf 43435743043599)) (lf 140204444672183) (lf 7896044218846057807900)))) (node (node (node (node (lf 2751668233) (lf 6862945487022662680606) (lf 2751668233) (lf 2751668233)) (node (lf 7010555477762724118670) (lf 765700456868823054) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125265038) (lf 6124994650483552600078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69827377979451)) (node (node (lf 44531361882121) (lf 9298059825442386935848) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669463) (lf 1318938) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 1126015363751493652) (lf 135804116164807) (lf 135804116164807)) (lf 3408153)) (node (node (lf 972878685320454280) (lf 9371846809433940754486) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 141299190399026) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 909835981346619418) (lf 14832853149) (lf 14832853149)) (lf 3391869)) (node (node (lf 1384489) (lf 9298122896727891165262) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 141304022384748) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574767) (lf 13288407110) (lf 69826572574767) (lf 69826572574767)) (lf 9371657641756916432920))) (node (node (node (lf 13624254603) (lf 8855220868584682405918) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 88520216444942) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 9076545759876487626766) (lf 14027432081) (lf 14027432081)) (lf 68727732084797)) (node (node (lf 12013723795) (lf 7527055302971760164908) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 765703206922960934) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 93468555034646) (lf 8120901705) (lf 8120901705)) (lf 3440941)) (node (node (lf 120958896832669) (lf 9372080996614564446262) (lf 120958896832669) (lf 120958896832669)) (node (lf 8523341883) (lf 17248698450) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 111061815083046) (lf 14967070927) (lf 14967070927)) (lf 7600761199080276983824)) (node (node (lf 31888924573739) (lf 9298140915524447191126) (lf 31888924573739) (lf 31888924573739)) (node (lf 6040436811) (lf 93467615510536) (lf 6040436811) (lf 6040436811)) (node (lf 1974385) (lf 14093811794) (lf 1974385) (lf 1974385)) (lf 6420178592157042720796))) (node (node (node (lf 112711552868493) (lf 9371783745845017919518) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816619585683) (lf 141301337702420) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610195) (lf 115458251046926) (lf 64327403610195) (lf 64327403610195)) (lf 115457138711701987074490430)) (node (node (lf 47832447049751) (lf 8855274920576303972398) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 91268123033638) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 10067214358) (lf 67626206978075) (lf 67626206978075)) (lf 3457353)) (node (node (lf 86441664369572614550765582) (lf 8855419042361449857082) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516145) (lf 1157540566243360838) (lf 516145) (lf 516145)) (node (lf 1827033) (lf 111062083518506) (lf 1827033) (lf 1827033)) (lf 8043564121643404345360)) (node (node (lf 11068532865974057410572) (lf 725157614459142152) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912724082829) (lf 137448081276936) (lf 114912724082829) (lf 114912724082829)) (node (lf 65978550091828) (lf 137455463252086) (lf 65978550091828) (lf 65978550091828)) (lf 7527055294175667142684))) (node (node (node (lf 96216999387275) (lf 9372026940224896368670) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508531) (lf 82470351675414) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106488855) (lf 1107976775717404692) (lf 48934106488855) (lf 48934106488855)) (lf 2105597)) (node (node (lf 963857191877664914) (lf 9372026949020989390894) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 138001394393267) (lf 141298653528106) (lf 138001394393267) (lf 138001394393267)) (node (lf 999920078253867210) (lf 1107978974740693018) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440993)) (node (node (lf 12148121769) (lf 9371909869724328706120) (lf 12148121769) (lf 12148121769)) (node (lf 2105521) (lf 141301337882706) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 11946262578) (lf 62129453998121) (lf 62129453998121)) (lf 7600761203478323494936)) (node (node (lf 61027123585067) (lf 747686058225090572) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197523471) (lf 7305712370893166362636) (lf 61028197523471) (lf 61028197523471)) (lf 139654621749430) (lf 9297996768450533867548)))) (node (node (node (node (lf 40134926082057) (lf 8043537107742221467678) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715618958) (lf 891801246435426318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448841) (lf 9076473702282449567758) (lf 5436448841) (lf 5436448841)) (lf 69277555056698)) (node (node (lf 82209907429036952849055752) (lf 9371864816135868874792) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 100617327796375) (lf 111061479538714) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 10066542614) (lf 122609976533143) (lf 122609976533143)) (lf 3522841)) (node (node (lf 50031738740763) (lf 9150512902146787754038) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 141299190497330) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 108859436351514) (lf 16980353229) (lf 16980353229)) (lf 3506557)) (node (node (lf 57728185999369) (lf 9298140911126400680014) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614601) (lf 1157562559160598638) (lf 114912455614601) (lf 114912455614601)) (node (lf 69276749652014) (lf 135253218738246) (lf 69276749652014) (lf 69276749652014)) (lf 8043564126041450856472))) (node (node (node (lf 909820592747806859) (lf 6863008537417445982238) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11879653521) (lf 88520752545812) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 7305676343195658960910) (lf 1728595) (lf 1728595)) (lf 114852675792889672121417788)) (node (node (lf 1946361877) (lf 8855274919476792344620) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 11140382753) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 9224137731262988501014) (lf 14564384969) (lf 14564384969)) (lf 3359031)) (node (node (lf 17044242358287) (lf 9150485882748046737466) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 2105452) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 130853024677926) (lf 17114587351) (lf 17114587351)) (lf 7379409277394614468624)) (node (node (lf 102816082665643) (lf 9298276023513268551766) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439435) (lf 7453286321284087955464) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279994892218925104) (lf 950376) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7600770212876601507868))) (node (node (node (lf 918828891648401546) (lf 9371864810638310735902) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102266796662930) (lf 17247928340) (lf 102266796662930) (lf 102266796662930)) (node (lf 102762974726248130400632852) (lf 9530408974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204310388959)) (node (node (lf 47282624118807) (lf 8855337970971087274030) (lf 47282624118807) (lf 47282624118807)) (node (lf 1531963) (lf 91270270582822) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 137449020801046) (lf 67626072694859) (lf 67626072694859)) (lf 3457357)) (node (node (lf 999903581619609750) (lf 9150666026733141884986) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564857) (lf 141300532674630) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 130853293113386) (lf 1810649) (lf 1810649)) (lf 7379535378184181071888)) (node (node (lf 11611234445) (lf 747686057956655112) (lf 11611234445) (lf 11611234445)) (node (lf 114362968260748) (lf 9395404812) (lf 114362968260748) (lf 114362968260748)) (node (lf 69827109511223) (lf 9224444002425929318470) (lf 69827109511223) (lf 69827109511223)) (lf 8043591149838238384156))) (node (node (node (lf 113811198828687) (lf 7896026211044618059816) (lf 113811198828687) (lf 113811198828687)) (node (lf 30239992635415) (lf 1157555956185153558) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 909824986230177812) (lf 65426781003799) (lf 65426781003799)) (lf 3416479)) (node (node (lf 1253401) (lf 8855355988668131672116) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 141298653626410) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126021967331868874) (lf 97863783039002) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3539297)) (node (node (lf 12081004712) (lf 9372062992111659581512) (lf 12081004712) (lf 12081004712)) (node (lf 47834058006599) (lf 1157560358258262098) (lf 47834058006599) (lf 47834058006599)) (node (lf 61579698176040) (lf 137450899849266) (lf 61579698176040) (lf 61579698176040)) (lf 6420178589958019465240)) (node (node (lf 97318524510351) (lf 891801246301208588) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 115458116829196) (lf 114912858267791) (lf 114912858267791)) (lf 2039929) (lf 8043708243428550230044))))) (node (node (node (node (node (lf 172041) (lf 9371927859933582409756) (lf 172041) (lf 172041)) (node (lf 96218744414351) (lf 141296640360460) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 135249326424076) (lf 131405532717199) (lf 131405532717199)) (lf 113643749955258445145505848)) (node (node (lf 927837191354310794) (lf 7600896320263237877800) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93694038668630720082395158) (lf 1125988427595989014) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 851988) (lf 135804250415315) (lf 135804250415315)) (lf 3547567)) (node (node (lf 84628054252200188107194376) (lf 9298239976024551850036) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004372998078634) (lf 11946696754) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369941) (lf 14093533210) (lf 8389369941) (lf 8389369941)) (lf 3539313)) (node (node (lf 3624206375) (lf 9372026965513663807564) (lf 3624206375) (lf 3624206375)) (node (lf 118211393167559) (lf 141303753916520) (lf 118211393167559) (lf 118211393167559)) (node (lf 68726792233005) (lf 909824988243640370) (lf 68726792233005) (lf 68726792233005)) (lf 7526983234382605828120))) (node (node (node (lf 92369178460297) (lf 9371720695450234617886) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703085) (lf 1157540562485264398) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 891790796242763790) (lf 7583965201) (lf 7583965201)) (lf 139654890217690)) (node (node (lf 97316510998665) (lf 8855401018067335692328) (lf 97316510998665) (lf 97316510998665)) (node (lf 135801968320663) (lf 17247862810) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1107967979624284182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3359007)) (node (node (lf 1286173) (lf 9150548930943806783542) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 13288611910) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 765703203097755686) (lf 6376087631) (lf 6376087631)) (lf 3441023)) (node (node (lf 97318121824393) (lf 9372062995410194464846) (lf 97318121824393) (lf 97318121824393)) (node (lf 118760746303624) (lf 76974940848136) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507191861423) (lf 130855440597066) (lf 132507191861423) (lf 132507191861423)) (lf 9371864807339775852568))) (node (node (node (lf 42333143965709) (lf 7527109338470707314718) (lf 42333143965709) (lf 42333143965709)) (node (lf 31889461510195) (lf 270356) (lf 31889461510195) (lf 31889461510195)) (node (lf 120410953392339) (lf 801718805977251854) (lf 120410953392339) (lf 120410953392339)) (lf 140754468700348)) (node (node (lf 46732801155093) (lf 9372080991117006307372) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 909818394999078950) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 801723204829069334) (lf 14564368537) (lf 14564368537)) (lf 3375425)) (node (node (lf 52231030431771) (lf 8855364999165921312826) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292335) (lf 1319028) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 8781541983078813581350) (lf 778329) (lf 778329)) (lf 6420241635954756255760)) (node (node (lf 102266125508746) (lf 9298276037806919712880) (lf 102266125508746) (lf 102266125508746)) (node (lf 1679437) (lf 111059801817096) (lf 1679437) (lf 1679437)) (node (lf 140753663295664) (lf 16509747308) (lf 140753663295664) (lf 140753663295664)) (lf 9150296715071022415900))) (node (node (node (lf 43432789811215) (lf 9298122870339612098590) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363464596172608782356) (lf 1157518572789252118) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 120960776315090) (lf 1107967979624251412) (lf 120960776315090) (lf 120960776315090)) (lf 9445881518900173848766)) (node (node (lf 118208171548823) (lf 9150512897748741242926) (lf 118208171548823) (lf 118208171548823)) (node (lf 67624193450011) (lf 1157522972178006058) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003542139091) (lf 91267250044954) (lf 138003542139091) (lf 138003542139091)) (lf 3391829)) (node (node (lf 270365) (lf 9371864833728054919240) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 111061479784522) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 891806191956049962) (lf 2105561) (lf 2105561)) (lf 7896134284241535614992)) (node (node (lf 1433647) (lf 909815644542287880) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 891789696731136012) (lf 44535523139599) (lf 44535523139599)) (lf 65978684325942) (lf 9371765730346996776988)))) (node (node (node (node (lf 1677860873) (lf 6420223629252828135454) (lf 1677860873) (lf 1677860873)) (node (lf 105015105872015) (lf 141296773840910) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 8781559983183671934988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140754200232120)) (node (node (lf 44531361898509) (lf 7600959370658021179432) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669491) (lf 141298653020186) (lf 135802102669491) (lf 135802102669491)) (node (lf 122609976631495) (lf 16509747220) (lf 122609976631495) (lf 122609976631495)) (lf 3457297)) (node (node (lf 972865490711134344) (lf 9297996782744185028662) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107771) (lf 1157536166854606898) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 950298) (lf 14832853205) (lf 14832853205)) (lf 3506553)) (node (node (lf 11678318759) (lf 8043744299713359953998) (lf 11678318759) (lf 11678318759)) (node (lf 14362935495) (lf 135250735710316) (lf 14362935495) (lf 14362935495)) (node (lf 68177036410924) (lf 9224317890641246437426) (lf 68177036410924) (lf 68177036410924)) (lf 8855148807692109463576))) (node (node (node (lf 900812294652559497) (lf 7600842271570151194654) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702701) (lf 141296774512654) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 1125977980355690510) (lf 14027448465) (lf 14027448465)) (lf 139654822838458)) (node (node (lf 7674638256168252850316) (lf 9298275998224501112872) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076626847213796245654) (lf 17247928346) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 747680009300525078) (lf 8120901719) (lf 8120901719)) (lf 3424553)) (node (node (lf 85837127663781805736230924) (lf 9150666024534118629430) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341815) (lf 14093533217) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 801732000116785190) (lf 6376054815) (lf 6376054815)) (lf 5829873768000938803216)) (node (node (lf 828759099802173576) (lf 9372081013107238862932) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 50033081294923) (lf 82472499068936) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436039342) (lf 14093713490) (lf 131957436039342) (lf 131957436039342)) (lf 9372080980121890029592))) (node (node (node (lf 95117487743115) (lf 8855274911780210950174) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619602099) (lf 108862456250388) (lf 102816619602099) (lf 102816619602099)) (node (lf 119860996235410) (lf 9224173755661961019406) (lf 119860996235410) (lf 119860996235410)) (lf 69826975227967)) (node (node (lf 30238650343447) (lf 7600896323561772761134) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 141298385092646) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 111060741341206) (lf 1794139) (lf 1794139)) (lf 3506497)) (node (node (lf 86440483642843358226989070) (lf 8043744288718243676218) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17114325167) (lf 17249026170) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 97867943788586) (lf 1056857) (lf 1056857)) (lf 7379481334988652527632)) (node (node (lf 59927477723179) (lf 88520216551438) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249052440094493458444) (lf 130851011411976) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727329169461) (lf 137454926381166) (lf 68727329169461) (lf 68727329169461)) (lf 6862963500321660567580))) (node (node (node (lf 42882966880271) (lf 9371927861033094037534) (lf 42882966880271) (lf 42882966880271)) (node (lf 12685058227) (lf 1157533965952270358) (lf 12685058227) (lf 12685058227)) (node (lf 1761367) (lf 801731996492808212) (lf 1761367) (lf 1761367)) (lf 1056889)) (node (node (lf 118209782145171) (lf 8855401021365870575662) (lf 118209782145171) (lf 118209782145171)) (node (lf 67623924883483) (lf 1157533967294447658) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356811) (lf 891806189405683738) (lf 138003676356811) (lf 138003676356811)) (lf 3539287)) (node (node (lf 1319069) (lf 9371873840927309676616) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 1157560357721391178) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 111062620389426) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 5829873772398985314328)) (node (node (lf 25841409253391) (lf 141296639574028) (lf 25841409253391) (lf 25841409253391)) (node (lf 61029271330891) (lf 93467883945996) (lf 61029271330891) (lf 61029271330891)) (lf 136905775308983) (lf 8043618171436002656284)))) (node (node (node (node (lf 4899151881) (lf 7379454321087469649950) (lf 4899151881) (lf 4899151881)) (node (lf 8781505959783715651750) (lf 1157518572252381198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 6272568603073497448462) (lf 5436465229) (lf 5436465229)) (lf 68727731871803)) (node (node (lf 44533509398537) (lf 9371846801737359360040) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642841255) (lf 1056794) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 747680004065935382) (lf 118211661586583) (lf 118211661586583)) (lf 3424537)) (node (node (lf 32437673631771) (lf 9371864823832450269238) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 141299190431794) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 108858631045146) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 57727649128487) (lf 9371909873022863589454) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 141303217029230) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856700463) (lf 13288439878) (lf 62129856700463) (lf 62129856700463)) (lf 6862945483724127797272))) (node (node (node (lf 11476787339) (lf 7822230222052832739358) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 141296774578190) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 9224119712466432475150) (lf 16174948553) (lf 16174948553)) (lf 68727732019261)) (node (node (lf 14161207443) (lf 9371765739143089799212) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 1157518573862993958) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 7453250300183650320406) (lf 5973286937) (lf 5973286937)) (lf 3506477)) (node (node (lf 990895282853224588) (lf 7600959380553625829434) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228309039) (lf 1319016) (lf 4228309039) (lf 4228309039)) (node (lf 17114587355) (lf 115459861659686) (lf 17114587355) (lf 17114587355)) (lf 8043483056850111528976)) (node (node (lf 3087368235) (lf 9371927891819419615318) (lf 3087368235) (lf 3087368235)) (node (lf 120410416455883) (lf 9224137723566407106568) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946281) (lf 135254024044626) (lf 62129856946281) (lf 62129856946281)) (lf 6641539521041959993372))) (node (node (node (lf 112711552966797) (lf 7527172388865490616350) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266796671155) (lf 17247830036) (lf 102266796671155) (lf 102266796671155)) (node (lf 64327672045651) (lf 9530310670) (lf 64327672045651) (lf 64327672045651)) (lf 140204578889967)) (node (node (lf 29688827412503) (lf 9297996778346138517550) (lf 29688827412503) (lf 29688827412503)) (node (lf 12416524441) (lf 141298385125414) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905995) (lf 130851950936086) (lf 52232909905995) (lf 52232909905995)) (lf 3490121)) (node (node (lf 105014031999119) (lf 9150566947541339553850) (lf 105014031999119) (lf 105014031999119)) (node (lf 1056831) (lf 141300532576326) (lf 1056831) (lf 1056831)) (node (lf 1827025) (lf 115460130095146) (lf 1827025) (lf 1827025)) (lf 8855220860888101011472)) (node (node (lf 11879686315) (lf 88519813005320) (lf 11879686315) (lf 11879686315)) (node (lf 121509793849485) (lf 9224479997138087886856) (lf 121509793849485) (lf 121509793849485)) (node (lf 68177573347380) (lf 8781560015069509140550) (lf 68177573347380) (lf 68177573347380)) (lf 7600842270470639566876))) (node (node (node (lf 113811198713999) (lf 9372080983420424912926) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424767508519) (lf 141297311350806) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907539) (lf 11408850964) (lf 65427317907539) (lf 65427317907539)) (lf 2105593)) (node (node (lf 963870386017198226) (lf 9371765743541136310324) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001394393259) (lf 141298653560874) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967399051474) (lf 11945787418) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3473761)) (node (node (lf 1417385) (lf 9298239987019668127816) (lf 1417385) (lf 1417385)) (node (lf 2105505) (lf 1157555960211685458) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 130853829984306) (lf 66527500509225) (lf 66527500509225)) (lf 8043483061248158040088)) (node (node (lf 61026049810447) (lf 765700456734605324) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 7453286323483111211020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144050661371592886) (lf 9371783744745506291740)))) (node (node (node (node (lf 92919001391241) (lf 6862963501421172195358) (lf 92919001391241) (lf 92919001391241)) (node (lf 8781505959233624260750) (lf 1157533965415399438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 747675606019424270) (lf 7583965261) (lf 7583965261)) (lf 68177976049722)) (node (node (lf 79724190736521) (lf 7896134297435675148328) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418983) (lf 141300800765978) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 891795194289274902) (lf 135804116066455) (lf 135804116066455)) (lf 3375389)) (node (node (lf 31887850700827) (lf 9371873831031705026614) (lf 31887850700827) (lf 31887850700827)) (node (lf 16980091067) (lf 1157560356110778418) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 1107994367903711258) (lf 14832738461) (lf 14832738461)) (lf 3539325)) (node (node (lf 10920940896786848227336) (lf 9371927887421373104206) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 119310502125705) (lf 135250735710324) (lf 119310502125705) (lf 119310502125705)) (node (lf 61580100878382) (lf 137452242026566) (lf 61580100878382) (lf 61580100878382)) (lf 7822230218754297856024))) (node (node (node (lf 1155085) (lf 7896026205547059920926) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 141297310679060) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 9224137726864941989902) (lf 50033618231379) (lf 50033618231379)) (lf 139105067049149)) (node (node (lf 29139004497941) (lf 9371783753541599313964) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 11141390374) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 97866601611286) (lf 16711885015) (lf 16711885015)) (lf 3522871)) (node (node (lf 34636696870935) (lf 9371846811632964010042) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325111) (lf 15972810785) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 11141021734) (lf 14967038111) (lf 14967038111)) (lf 7526983229984559317008)) (node (node (lf 96218878664843) (lf 9372062999808240975958) (lf 96218878664843) (lf 96218878664843)) (node (lf 119860593524939) (lf 801715507442368520) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507191877809) (lf 16509747304) (lf 132507191877809) (lf 132507191877809)) (lf 7822131141761518780444))) (node (node (node (lf 918828892453707914) (lf 8043708244528061857822) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 141303753916436) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 135249460641806) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204310388927)) (node (node (lf 87421443301523) (lf 9371846805035894243374) (lf 87421443301523) (lf 87421443301523)) (node (lf 33539064422427) (lf 141298385190950) (lf 33539064422427) (lf 33539064422427)) (node (lf 50033349713947) (lf 9076870023447705403414) (lf 50033349713947) (lf 50033349713947)) (lf 3490125)) (node (node (lf 999903581619609742) (lf 9298239979323086733370) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564849) (lf 1107994370789785670) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 11409457194) (lf 1810641) (lf 1810641)) (lf 8043618164838932889616)) (node (node (lf 103915460059277) (lf 765700456466169864) (lf 103915460059277) (lf 103915460059277)) (node (lf 120960038027404) (lf 6567716507153875517452) (lf 120960038027404) (lf 120960038027404)) (lf 66528440148023) (lf 8855247889082935050268))) (node (node (node (lf 783713206245908618) (lf 8855256902879259574312) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633258023) (lf 88520753315862) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907479) (lf 1107983372787269652) (lf 65427317907479) (lf 65427317907479)) (lf 3449251)) (node (node (lf 13745439023113) (lf 9371864822732938641460) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295844221098) (lf 1157560355573907498) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810525) (lf 1071954575231434778) (lf 1810525) (lf 1810525)) (lf 3408241)) (node (node (lf 1368103) (lf 9372081006510169096264) (lf 1368103) (lf 1368103)) (node (lf 47284235075655) (lf 1157562557281550418) (lf 47284235075655) (lf 47284235075655)) (node (lf 65977744687144) (lf 7453376416366379712562) (lf 65977744687144) (lf 65977744687144)) (lf 6641539518842936737816)) (node (node (lf 131403519221931) (lf 1157536164304470028) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967695) (lf 9396092940) (lf 131405666967695) (lf 131405666967695)) (lf 66528440393833) (lf 8043744272225569259548))))))
set_option maxRecDepth 524288 in
private def p27858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c15bc7230e410ad600386690ce619d433b87950f261e4418985cb058209ac35c867d0d920d6419a811e82b300340078053102e0334031816d02b2056c1a6835b0aa6150c09a831084cf0c2c15b824506b20ad4133454d8e2e1ae2188c77100d21dd215ac6b90e2e1b220e9c66f08c21b9c33e86f30e12154423f860480a704f4066800f002202440b58063000e001402986110f320ad41ae83650f461eac3bc82d105961dfc3c083110f2e395c1808303048606c413386bb0a9a19fc19b86b50efa074c0de877a8f570d941ae82b505a60b5c16687ab102a204c408830106060c4412181b104ce1aec2a6867f066e1ad440781d3037a20323ccc007000a2f74006800f019a1e6409e8817001e004c3c281270112003472c800f0022215a72dc2ed1a9d39660308059086200d41ec855d0755386617d829704ad014e002800700a62f72637c2fb052e097240bc0cd02191e5e18887968f3b05c4728856706f11a8e097826b0d461c3435d4053824e022471d8052821f0b5c087479980c605b40ac879902361e723d5c30d056a0b4c16b82cd1022204c3cbc245065e1534133405380a6386409e80cd0026003c0088063000e00343cb87ab06ba0d943d182ff1cae31bc0d1817d05a61de23d5c1270112016401a8061027a0334031810d0f56396408d879d102d39661af80cd021a04f43cc87790f060cfc1a08193035d1eae08687a30f56046c40bc7850f1a10c428883d8821b05c408647ab8f46396c1b3836906d604343bd87830f0a0c7c21887930b8e32242c1878e8f3b0d84031815b069a155429c85431ca21e7403487aa8f4705b40ac479986c2018c0ad8343069a15542a18e510f4601a43cc479780a6386409e80cd0026003c0088063000e00340f1879706ba0dbc17f81591cae31bc0d18779021f205c265810e9caf205416b87828f2f07840f18053027a0334007801100c6001c00681771cae39640868c7918ee1de417483430f2d39761f6838098df31bc1748c6c9cb70bfc72d8159021a1e0a72dc16d02e21e0a28ec51d0c8d396672b815906f21de42b38e509caf05b40b887789cab196c2d64ab7956a2adc1bc4e359a5a0ba4692485782ee1de2029c127011238ec70c81270112014c71a800100b2215c02d4e5384e638f60f3819290af0f1c00783b3027a001c09282dd1922215c0f081e304ae09b40ba8c83149a31c452483d706f2191c0c6834f0c5138d6029813d001e215c12e8c9585ba0492089c2731c69014e70c81270112001c0298113000201640f38c7114a705dc0c74113827a003c42b8063027a049c267805300d2044c26f80cd001e00440448007001a294c71e806094a7097412c8e4f14a5044e0038113006a320a089c1270112016409e80cd0026003c0088063000e003442b8112836b0a5c1bc411384ba0964727817504da205c3bc8a490225014e08d81270112014c00080590396001c0da8c7680a704f4007805310af09cc06b4053992a137c00184cf024e04f4066808900c6097412c8e4f00a601840038c85089e114425d88198a2e11b2029c013001e0044006805310320ebc039481990321e1c42b82d102e2044e265811294a709b45298175089e11443bc84bb1ca305c40894c95800600d452ac0071905294e18d81e104da32545298a5505f60de2727c16d0686056270cce19000e39360028bdc9c33386409380071c9a00cc63b4e4d811201640ee8e4b800e31da724c49508a11b0639186c09c8f0bf40e44e458cae17ea32ac66b0ca9390e38b86a09c8319c42dd83590e021c0c3664e3f8cda19c42c54e3d878e0ec237fc7170dfd38ee01981dd00b11bae39186ea8dc31c8c3704e39800a2fca71bc1ef036d38d616e825c9c670b745284e19802222360f781848a9b1ae435d867d0cfe1b2435183590a9a04ba445c6790cea19cc4d485951345221633c8677111a22142b8888a961705fc33c86750ce615842ac837506c62c2c70c86270c520bf42d585ad042a01ec20384f51c6302e40014a5183de06ea4ffca51001227fa717c3e3076938ae09d81249c4f19e433b8e269c332c2c0bf86790cee19d433985610ab2386431386291c2216ac2f985f505ba13d41f1846f04e6100c126838516193866585817f0cf219d433985610ab20ddc1b8836b06c60aac2d585ad0c4e18a426782dd05fe08340af8b4d1c162a4450c8e1909ea38ac5348e2d827a0492715c56b0ab213c405b8411092e03ea714c3ed076924be33c86770aea15dc4974e1987c613c42018e191621389e2ba85771371389605b80029c332c34700c47907092c2e33a86731c3218a458582fd1c0123ae2db88ea9c4704a4091491b8b32165448d4e2188de111270fc5cb049538762e784429c370ba41264e198cee19d4339862905ba0934139827f0bea2d3270bc1f9031138561f183909c2700dc0014e118cee19cc1b883630be617d424c82a89c1f0f341d94e0d84fa2a12705c27f04993826132824a9c0f00c40414e058bc2380e2ef89a69c030b745a28de715d537fe13981889bfb19dc33984950be537ee018809f010537e605c825c9bef0a140c34df5816a000a6f9c031000537c64cf8595133137be2f982a1094537b624b84509bd70fac1c24de98cf219cc10485ac9bcf07c40dd4de5853e17d26f1c423045615d42dd4de18ad6159c6efc3870741) (q (ReplayFast.packedGroup 6 0x22b44bc8577003a27a22decb1f1c1a2b8a2a6c5810b0e231218ac0cf0bbe2a12189c36b06c6062c113c301039105263438692804719cc33b898b0cea263433c8987004622742b981491182160c5c0414982f605220eac00304a209c20a4c6770ce6262c33c8987004622742b98675131a23fc2e58b848047153401f86730cee262c33a898d0cf2261c334802312ce108c2b8814902ee23020a4c2270b060c540ea85bd0dfe1aca011c54d007e19cc33a898d0cf2261c189800d00461d940b5822d084e0274345867d0d66052447f81751182160c18a81d4829319cc18980250f4e008c3b28677131619d44c685cb02910c4e2a686730cee262c33a898d0ac20ddc1b583130b9623fc0ba81350ad60ddc1ba806100be00c405843138a9a00fc33b8673131619d44c6856b0ace0ddc1ba837106261d9405880310daa1fec02f850d062e05d447f82c10d4602fc36d46a382ce1a8a36ac3770ac20dac09a43138a9a15841bb836b01120c4c0ba813500c10c4e339856706ee0dc447f86db029319cc2b0837706d6052405f8794829319dc339898b09720b0433a898d062619e44c38427045a05ac2a6803f0cd215641bb836304d61ae433e868b0d2a1b2404c810306b2018c066814902c221722a6c6770ce6262c33a898d0cf2261c2b3856106ee0dd41b8836b0f4215c42b98967113a20443b286d502d6203c0f2817511fe0c4c09c87fb0a9a06bc08a87a71bd202fc52d85b714b11536160800d004a1e9c25c80bf020e09ac2a68694901f19cc33b898b0cf2261c3d0857112ce15cc44e88110eca19d44c6856106ee0dac46085831406011440746d58ce619dc4c58679130e1e842b889670ae6227440887650cea26342b0837706d6172c47f817511821b5440748118ad60ddc1ba80230165203e09c87fa901b09fc5858ba48fcf2b5c15587e184fe01523d0ca010012295a3cccdfd16991e5609a87fa8eb71a8438b86948e031a0438046db822a1e9a36ac1270396160c022806114050f4638186d4818f031c06087e080ab1eac02a414d8ace0ddc1b88df50221015633989210ac215ac3398675126a19e4498814d122a1b6c48b83e1007e19dc49985711702160c45b805500ae1d6c3f383d1058a0b04441817511ed1b6e2c08b3c829b0534006847f8ad6159c1d543d18cea19cc49a83170a1a19e44988427045a05ac33b89330cd20ddc2e484b30c121c24385867d0cfe1a8434686f5025a02642a8814500c61de4422414d8ad6159c1d586730cf224c433b89330f2a15cc4418675126a19a4406880f004a008c3d0875b02d212e4213814d122e142c2c08799007e0274345868d0d1e1a4433e867f0d021a1436d86970dee1c141e881050aa216e41f7891f1bc224ac2fb847f17211e663398679126219d449a85811406011c3cc414d8ce619e4498867712661e542b9888300461d6c01287a1101e20342b58561029a0f823ccc78f0fcd053633986791262109c33b8933097205a42b0837706d600fc04e868d0d1e19fc34086970d9a1bdc082814d026a1f9a0a6c0cd0cea19cc49a86690ab20ddc1b1850d062e15441ac814d02ba21123cac7950f561e623cac6730cee24cc2b3837706e20b1c40787948f3327a43398677126624842598675126a172433486090e1619fc346867912622cf42c089170b0622dc2b58561101a0f8401f80550eb605ac3cc480f858a0b1c44180250f412036115822d1106008c3ad47ab8ace15842364799884e02723cbc4e316c91e5608a87a08f271a1c34e479194be17fc52b478f8ac20ddc1b581388f130dac1b18b0b06011e1e5b183eb17391e1613e81888f03125c1c8477f8ce615042b7477b8686057a0acc5590ce605623bcc3630ab2057a3bac001038d1dc62a88655056e1bc238dc0350005146e0b7851b02691be618e86df82de04d235dc44d09e91ade11781e48d6b09f45f5445f8cf2117a2e7c9f913f60de22e3c6790b8d14861db841089ff1b241ac43118b6e167a008c0110617001c634430983c60de2133c26700d2019c416426790b2019446d41d386220d620acc5ad0829043e2f982ac81270bac12640538d0e1bf2009c67f0e1500460668013001e0044048816b00c6001c09e805301260d743d1810f0ef20b4416582d90efe1e043c8866f023e0cbc133410f86de0334006810e8127014c09e8013001e00440488093000a003440b81590ede1de43c2816f03a60d6c1af8363061604d428d851f0a421e243c3879302ea1dec18a83090f1e117e21b85c6879f05bc28f8057026d0c2e0e9835b027a003c0068005000e024c029881702b21dbc0b7877f026a13fc28a851b0a3e14843c687890f0e1e4c185866d0b9e047c30b863b0e321c6c33f86810dd21b7422f84df079d141e38b86e68a0b1a1437c8550861704f4029830b023d074e09e800f001a001404980910022014c40b81590ede05bc3bc81d3064604d428f852102ea1e1c3c9877b095b0c5435b43098a0a161435a42b58aaa10420e9c00d000a001c0b58093012200440078013027a014c40b81590f0a1de43b7877f056a12b4184832706561dec3c986b703a61e1c28f846d0f12173c64644ad82de04d41bc851f0a4208dc3c387930ef60c4c35b41d3895a12f426484c30f161e443c482c10b9a141c0e946b78a16161c35ac1d507a61adc37d86de8623) (ReplayFast.packedGroup 6 0x10942a8809b0a5e018c3bc8874825b19cc33c86c90cea272c18b81670cee272433480e701d221d402a82bd06720d643398679011a24243548167018e19dc4e4856b0ace0ddc1ba8371022a02443b580af062a018c52b8a010252053a048c6790ce608a411288ad02ea2312046c6c90d521a5433a86730cf2272c18b8167018e19dc4e486690ad60ddc1ba82c1025a1eb40a88547095e12d44dd89791106039c074887500aa0ce41ac815500c602bc3b580910cf219cc2b3837106aa08a404688ad02aa009443a80e71ca1024633986790cee27240a884b512f212bc4dd85470d2a04b43d682c10d921aa433a89cb062e059c063866913e2039c074887500aa0ce41ac815504520244456802513a5054633986790cee272433a89cb0b96031c0a88a06877310841dc8022862b007c01086da82a30ddc1b886730cf219dc4e48695025a1eb42b3831502220b0433a89cb0b9619a438486050d921aa418b8167018e15ac1ba8129011e26ec07380e910ea015419c814f06b2018c0468684811f1bcc35486750ce619e44e5850d02ce031c33b89c90cd215ac1bb83750bbe015407288750a5e15440a88063011e1a16057876a862b19cc33b8679139219d435289ca825b0b040b384b9017e040a063c6750ce619e44e58677139200fc09687ad02d212e416383151212031c36a86bc818f19d43398679139619dc4e483151212172c0638875025a1eb416384b9007e19a41b88363019a033c02a8685055a176430287090cfa1a8434f86d510111a7e0b4850d017e2042342c6790ce604b43d680c710ea03444dd80cd062a242434285670ac215641bb836b0d96129405c800300621a9c05f8a41027a282a18ac6bf0ce619e40638875025a1eb418a8791000602d4128869f15011e463398679018e21d42b0837706d600cc0188035146e04d4557813d1012227454043158d0a1afc36586730cf2031c43a812d0f5a19d44e586771392159c2b0837706d617244d684670172000c6f98035026a202444b871d022e04644b089c5049e111c02a831513751c7655285ff15611c4e3c88a5c8d9719dc3398de48d631c0c35846bf86e20dac13846978e1a1a5a343c2ad01d6000a063c687018e000a35ec8090a1a02fc408875b02051a2636583588d0f0ddc0188778818f15641bb836302ba19cc33c80c68d0b19cc33c86870d0a000c063c12d018e1eb2342c6790ce60ddc1ba8363006600c434482150ef223d443a80650ed6014402780230a9a2bdc3428ad6818f19d43398679139619dc4e485670ac20ddc1b8836b016a02dc1388467026a24244d680c70d4b172c52e46878ce619e409687ad0ab20ddc1b8836b06c629b4343868900061af435282708d7b19e433989090cea19cc33c89cb0cee27242e5856106ee0dac52e80bf0d4f04d440446a584a201540ae80cf10e91a7e06780548d1319d43398679139615842ac836b06c600cc018803514262c2c18184f91476258430b89c48d0f29b43398679025a1eb42ac837706e20d8c031816110ea033c09e805505521a1c0018033151e1a1454646878cf219cc2b0837706d609444848135148202fc40446858cf219cc1ba836300c607bc10a88f4851319e4339856b02b216c2143c6970e1a1a32096c883025a037e06686790ce619d44e58677139219a406f86d501c6038405a8875101226ec02a85f7095e177c15e833915622c7c08b8e1f12c218143c4871105121a1c35f412d9106033401f86790ce615842ac837706ea0dc41b58363000600cc01880350daa1de44048875112e0a1c02a80e9137614bc0968119022e27144b084f905fe2c2c14e821514262adc47a85ad03ee2b6a096c6750ce619e44e583170a1a059c334836b06c604b434f86a50d121a14353871d02a618ec199861106062582143c6750ce619e44e583170a1a059c33485610ab20ce4143812d0d3e1a9434486850d4e1c740a9863b0a56184427c89c4850f0ce433986770cf2272415e867513960c5c28686690ac215641b583630232045c4e2896109f20bfc3088b0b048618ec14387130e461af244ec6750ce619e44e583170a1a0ddc3bc8875019a19dc4e486690ac215641b58363155e28dc08c8117028627144b084f905fe184458582430c762b7c389829d0d12015435e82bd050d225e339867906ee1de443a8675139619dc4e485670ac215641b8836b0b92172c4d6890908ce09c444b80fb08a20a7412784f912c22c2c08b8a8c912f19cc33c83770ef221d42b58559088e125c4e28411023226945078a9f07da2a6a441c37706e2159c08843b98cf219cc2b5856106ee0dd41b583db077600e41dc89c5015e04dc3bc89a50ed6202443a80670232283a42ec6fb0d3521665a6885788f22cd2422caeb168a07c4561482d8072000a40bcb5716d20fac5c14813854e17d2408c317025d1bfe4f18b29072e2ce236dc6790ce61b6c2b886fe8db719e433986db12f1203e3fd86f08d1f1a5c38686f48d031a0434747fb8e461a9a3f3c6790cea19cc43b858110e91e9e176824c8d4719dc33986a28f4329ec58b837106c60ab45c8828100a91a8e24f85f28a9b19e433a86730a9a1a8c4e54795962e2e441b883630fcd1d96059876a8dff15dc45646db8ae6225a359c4a30be51a8e2c288c68d270ac412c454d8cf219cc2a6401d8cf219dc33989c90f5a))) (q (q (ReplayFast.packedGroup 6 0x1544347810281831304088408d814a06ac015401b8ce619d4060801b011a00dc064408d811a030600d80310cea19cc1bb856106d6030409a408d8ac215ac04683db003600e433a867301931e3c40580c18cea19cc2b3856106e20dac23689af149a0324060890b01ca1eba046c6750ce60dd41b5898d03ca231c046804d0f1e202a135c207039109a60198002833f28dc51585ff1471052e162819e8037006c5a486750ce619dc4e685670ac211b44d78a4d08b22cd459c85ff0f31007e01a805a803719d433986d5101615ac1ba8377003e02c43b686730cea0ddc1b88567022a1ebc2b58561074611b44bf89af003603044ec401f8cea19cc33b89cd003a15ac2b3801f0ae20e844bf401f803e03462b585670741007e00686750ce619dc4e6801d0cd225fc21184b501a21ebc5158b5707361b5c37d8705029616ec6f1822d1166007c3b6414b8cea19cc2b585590b220fd420a89a881a3034400e86750ce625fc211800d0cee273425a80cd02d20b1c082869d0da61b641cd40d18cea19cc4bf800d06ee15641b1816110ee220c3d78b85145629dc0a581650cea19cc33b89cd096a00742b884230cd2159c2b08559058e03444e084a90bb2181c385870f0e1a1bec37a869b0aa2041c22d846d135d089637d869082a308b42138098829f19dc33985f2826b04d4405414d892e03d2046c08d0045025604a88070fee04743e54095812a215408c895a825b2aac095c5b71549037e33a86730c51031e20283c4817f02dc6f640b3816602fc17682ef15cd02fe58182e9164102ce5478ab305d62a4204ac11b022e21ba047c2ef037101e633c86730b5500865678b8704fe2c5200ec6790ce615841bb836b018e007409c8808803b031c33986790ad60ddc1ba837106d60d8c00e80cd00f202cc3ce876b0f5a0084011804713a603fc4f7408d8a9a280a010c56b018e00842b083da80f319cc33c800d011a26b40a687ad0cea272c2868317011e19dc4e484b9058e02f40b38078811f007406686790ce6159c2ac837706e20d8c0ae88750232037c4e2408d8042007406686750ce619e44e583170a1a19dc4e486690ace15842ac837706e20d8c2e484b3011a057443a8119138a13e427a8611087a18ec38c867f0dd21174060808e811b19cc33b8679139219d44e5801d019a0c5c286856706ee0dc404784b302ce0b1c0608079820e1d6c0954021803a033406386790cea19cc2ac837706c6057443a8021138a046429589f3029a1eb4067805500f202fc484808d0c4e2aca046c6750ce619e44e5836b06c6184430b8961049e0c0203cc6730cee19e44e482c7097219d44e583170a1a059c06386690ad60ddc1ba812b0d4219f434a86f3020e154400680950ec9008600e80cd0ce619e42b3837706e2023c3398679004202344d680c114810086339867906c6156400e80cd06ee057443a836b022e2584010812d135a05343d680c100f218440488302829b00740668882825b19cc33c801d019a0ddc2b3837101bf0234047c1110f590236339867906c6156400e80cd06ee057443a85670ac203444dd844708c50086339867906c6156400e80cd06ee057443a811712c20dac010830109e202ea03cc6750ce619e44e583170a1a19dc4e486690b9212cc31d87190cfe1ba42304021819a19e4339856706ee0dc412a80550222033c3d6401d818e15ac2b083e1011a007403c867d0ace1584011802101be023c23280b7147e04a453040df818e0dd41b8836b06c6173a048c03b0005023e06386790ce615ac1bb837506d6011c026876b118a02bc70981e48043008c33a86730cf2272c33b89c9135a172425980210dce14342304021818e19e4339837506e20dac1b180c10f5a00843b580470b9d023633a86730cf2272c33b89c9011a26b42e48b48811b01e433e87150d7219d4339867913960c5c2868677139219a4046808f02f224242e582c1017e18ec13487ad0122000c12186110cea19cc33c89cb0ac215641b583630602258430b82ed05d62714547803b09f102461bb83710ace037c088408f818e19e4339867713921b6c50081291549023603c867d0d7219d4339867913960c5c33b89c9011a242433b86730ace15841b8836b147e09c4233871309320a842fb408d8b960b04135401d80f219f42b586a10ace023c1d586730cf20ddc1b88567022a1eb405f89090ad60dd406380b30ed625e400e808d02ea0114462408f8ce619e42b5837506ee031c059876b0cea272c28681670ac2204402383e10045023633986790ad60dd41bb80c701661dac2b3837113a6006c08a87ac80f319cc33c8167018e19dc4e4856b0ace0ddc1ba869500f21eb425c82c7020a0034059876b00360eac4bc40798ace0ddc1b881110e12031c33986770cf22724334856b06ee0dd409689bb095e01e43b580b3062a007c45682c51402295c3038129011d01e633986770cf2272409689bb011a24240488079058a053c45640798ce619e40468909025a26ec36481670cea19cc33c89cb062e19a404883590de60dc41b5807901cb053413840798ce619dc33c89c9095e19d44e5850d02ce031c334807910ea14bc1dc855080f319e4339855906ee039402a832f066e258447a80790ef5053e1bb83710ace045400686730cee19e44e484af0de61a2c33a89cb0a1a059c334802512f2) (ReplayFast.packedGroup 6 0x19dc33a869d1c22219c56688970be6189c2378876912f384455d8acd151a2b3c33b85610ab20dac1b1830115ca13dc17684e110f2255c2b880d11271219e33986790b5a1a740f386770ce637fc2fa469d9bd22b0c37486730cf216b40f3886716c21a745864867969a15ac33986790b5615642d6820d082237a40f386e9004200ec3c481c706c60dc4155856710ce11bc0bb83a10e11219e3398679101316ac1f183848dd319cc33c85ab0b5a079c1f18de90cee1ba42fa85f304e611bc0c4838515891ba633986790b5a08342b585ab0ab2104401d8df50ce619e42ac85ad041a202405c883f1bd2159c1b8836309520ac4228825904ba133c16e83770ef21ba4068817910ce2ac47168a8490cf15642b384a9117219d45ab8b8b154a29dc5c28b81027a120431988668dd30dc41b182b114261ba451548098cee19cc2b385591012220e6f785f4901337a433986790b560f8c2d681e706ee08343bc883f110620242b585590822224601d8df48e131c2436a48098ace1564250856109ee1d844048b7d174a2a14558813d1159220e50f8a271c0228e241fc6750ce62272404c76106e20d8c15885670ab2128c41f8883101120fe54d8a6f112204f441f4883912e0622373c37106c60ac42b0855909ee1a7c5d28b8b11061b9a3acc83f00ce1d62476c6770ce623b4701805491db176c2f0891c91cb112400148db87ea2d12463cb5b0b6e2d62462c6770ce638141c248c18bfe179a36bc6790dae23042bb857312d1230633c8677134215d44b548b98daa159c2ac837106c612a415887098e121a9245bc56b0ac207741f048b38cea19cc458c4f10c4d1c262f08708915b1384432478f8f1e16dc3b648758ec61b542c98874910f19e433b86750ce6250c4c889971326265444f85730c2a2e2a3bdc77b132d1b6e36d8b98910b1adc4538b9c8daf19e433b86d690ff21fc57f46e78cf219dc37347ad8cee1eb444248758ec619dc33a88750c2a221c2b98948915706540c2488f96c6223c5d248a5914a2b8a406c80d164122a65ab8b8708f22dd2450c36b06c62c2c1814881914222045ad48a78ac2156427b8810914b2b1423c8acc90ff2bcc23c8aee8d4b19dc352887e914718cc00d48a187e60fd45a8489d85fa18a244bc2851c0229ca448cac5050a29ba447c47916fd220e572828515111b6e5ad847916ed1a9633b86db1c4e1a92440c3ed16d521fe36d89730ae6224243ec64b00aa1b54567828514ed1e5e43e8797154521f627084dd153d202e5bb8b9915b6159c2ac837106c60ac4252880b14f921ee2b0855909f11d5e3ab8a3a8d1f1a3c345867500aa1a3c30a892c90f319e433a801d138618544aa4877899e111243ac8a50aea25b2431cb5d16b22186319861e8ea319e43398751154a2dd427088ed136e16544d844258cf219cc21248118cea19cc4ca89970c26263a34fc6750ce61a7c34589530c262542407c4df131d202e142847d12451f3e33c867317322dbc5be83eb09ba1f3a403c8070f0e2dca404ce011599201e5d28e0116fd1fde32586208fc3138c1da47cf9be2238a34fc6750ce61a7c4a747cb888a2dda3d7c4e108891eb62b9893c8ed70d8c1b882ab0cea2e7456d8b9916362ddc13f847900aa24a430984448ecb38942de475586c60dc41558b5b16c62d84562875516191d863b0876b16c11d863b287608f3b16544d046b78cf219cc35b88e08f23079c0c4478f8cee19cc00e89bf0ae225d23bdc9190bba264a3b6c6790cee26e42ee89248ed72d5423e8a6e8ea31b543a885950db51d9623c848114e51b6e33c86da8e170a7407d45b187c6079c2d845bd8e16298c2de828115751d8e36a86790cee1a4430a888512ba15dc49d46918cf219dc33a86908ec32df423d8a848db7229c71389708dab19dc339801d0db61b542ba897c8ea319e433b87508eb712041c2475786c60dc41558a33142628e450c87558c961f823a8c8f110f215cc477474983e2062239fc5bb0cf219cc4a3859512991c66139824c8e2b11e422247098cf219dc384892f122215cc4894713974a1a74590470b8b7a09fc1428a6880432b3c01081888e1319e433b887f110215c443d46e9943e28e433c86770ace156450684a9050a120449389250ae6061a373c92510fa15cc49346d98c260ed236bc8a1114615c444746d58cee19cc36d88b08d9309f412646bf8c96168235ec6790cee239c472857111b51ae62ac8567095219e43398b9d174a2d8c3c38a8909021ade4cb859513211a9e1b883630556008402a46a58ae222a2350c27f16211a7e4da8615136d1a7613f81888d3711bc1c24691938e22ac2bb89768d1f19d402a890d0c26243a345c6190c2e006a342c67d133e18544ce467f85de06ea33ec6750ce625144a68613129519a631985ff12c518f62c9875700ce20d2303c8b90f9e011c3a445f7940a07445c645bb8b32165c00e454d9556138c5ce452f95560bbc5ce45218ea21d8c035873e896712bc3a1806b0ea912be03380691065117633c867310c621842ca882e88b7138c1d9442591b625bc2ca89688847099c3b04239847202ba1d3c5370ccd0e961d28565074d1086214852087b710c4288856e877319c42dd439b887202ba09cc16f02710c560de86b6858b02e422842bd862e18f209ac0e9059a0302072c551101e0552064c2c70972)) (q (ReplayFast.packedGroup 6 0xed4267869b06e20d8c2a68451016e0ab23c3c3b516dd1dee26f83b48d73015435c47798ace156425086790cee2e945c5888f0a9a264c35b89910ae6062c44f46b98d3a156433a86730ac213d4313856b0ab2103c5b987870ef51a1601080550eca15ac34e8559081e159c41f8ba516e61de43c380b90d0a097414e84a915121ae424088e10316221a3bcc055107e1dac01087650ad61a742ac840f0ef21a843bdc5590ac213d42b384a116e62dfc447880f15651de62b38559094215ac34e840f006e081c7238b73111e1e1c442476b804201543b2856b0d3a156420786750ce62e745b5883f0c4e133c3438e2914651d9634e86750ce62b6c5648ae507d61a7e313867d899e0ed22a6c8ed0cee19cc3bd405586d60d8c30880550eae153401d867d0d3e0c040e3800306e20d8c05b82ad0ea305dc0c8469f8a9a00ec71880548d2719dc339801d134e15c44b7467d80422b3c571864b003a16dc56b454d8ac218442ac86930ad61a74207875700421a7c2a686870d4213e433e468786e20d8c01b820705561a1c38946938d26153601080550eae15ac34e8559081e1a7c30885670ac202e4342825d053a12a42a646e79472120450646a191020fac511469f8cee19cc2b58567159e2b8c564864b07d600744d38571074225ba342c0b90ace15842ac84f908a212a414e81930382000a02ac69f00aa184434e856b0ac21564342803b0d421b9c0e48207082a13dc1e246e780aa1a4e30886928db70fd41c24313840e0aac189818e8d430084571864b0d411a1634f80550c220dac1b183010d091a7e02a85670ab21284308869d0db61a4c34f84cf0f951a4e1b58363060104de43b83c480ab1d5c02a813700761f3c3ab8055026e159c2ac84a10076184434e856b0ac2156427b83c5082a0344103875102ee0712155c207032504de2b3855909421a741bb856b081e04dc3b0829d016a064c07d82070ef104de2b085590c2213cc339881107d62dbc3cb864b136d01562b38559094200845678ae3114a01542ff8ade80ab184433b86750ce615842ac89bd137e184c27b89b28043008402a8b0b16c5015602a8021161619dc33985f504e617cc237869d0eaa2e7202ac02102fe1a741b88363026e0aac5858ba5173a203402a869308de1d52349c03b00422c2c5c580d10f121c24347c177038d015602a8b9d0cf215ac2ac840f1236062209bc17f026e02e4010883f174a1a3c01d8693171603446fa88b88d270dc41b181791bea1a4a347c021107e1a745b987870d3620fc2ac80b90ac2153627c8450826f008441f8ba502fe159c2ac837106c61284447813700761534433825d04ae02d40bc86e68a9b00ec010883f17161a745ce80d1000609543c78b94826f1a74403402182fe19dc3398021026e17d42f9827308de15345868e1116aa16f6126868b0889153633b8673004204dc2fa85f30a9a00ec2b38559054238c425140218cee19cc3b285bd0a9a00ec3b581c903ce1a3c010476b8f1216f633b86730b7a1d962fa85f308de09cc3ab87558eaa0e123abc69d168916f62de88910a9916f62de80b902fe1a741b883630562096406881790eae2e0c43e8b868eaf22e45a645bd8ab2153401d86110ac213dc1e283e30f9e0e122a6c17f0cee19cc2a68b51026e17cc23785bd1c222d5436ac4dd088916f633b86730a9a04dc2fa85f30ace156415084a301721b542a68b5105ba2a6c2718862826f1a7430881368a9b18440bf869d0cee19cc2de85f308de1d5c70887890d0a2ddc5b5854d08891d5e2b386770ce616f42f985590bea0a8425180b908de09cc34e838511021d943aac5bb031116f63aa85bd0eaa18440bf869d0ace1564250876b0f121a1236ac25b02f215ac34e8559081e18442b084f90cfa220440b80d10daa1d923aac69d0ab218440bf856109f21d5c05a875508a211bc3ca83848eab1a740bf8757016a1584308855909f21e5c3aa879591021e541f58e1314451e5634e87659c2628ca3aac5670ab212842b5869d081e184445386db0eaa22a23abc5610c22156427c856709520b142ac85670952158430884f90ad6103c33c86730f2e1d844058811136e164c4d847558cf219dc339899f133626642b9859503091a162b085590c2213cc2b5869d081e19f41f58b0f0ac2156430884f30ce61e5c54f887905da164c4ad467d8cfa1a2c34246d58daa164c3b146a78c662e12342c6750ce61a12350c01d0d4e16dc3ca468f82fe1d940c445bd82fe1a74585875506c60dc4155856b0ab2103c2de8b73174a1e1c47683848b7b1584585855909f21a740bf878906c60dc415583750d1e16f405b86a11c260872350c69d02fe0d8c1b882ab0f121584585855909f21a3c456856b081e1d540e480370eae1a8444088c4915b2c6c13f8b988e2700dc04346a18ac22c2c2ac84f90ad6103c5588a3916de22040fc84e311c504de5ad8b6116ae2d8c463864b003900860bf85670ab2128434e8b0b0eaa04dc0f380210e2615642b08b0b09ee05fc1b18371055619e433b869f0d1e1a845588b7d163e0bb4270895712aa15cc0c247cf9bea1d8209bc5590ac213dc2b384a10d3a19cc1bb856b06d6072401b803b006610543bc8807026e1f3c34f86db08f2192c04a8aa2913b2b1445283848d4311e435048679bea0ac2374c2ed1c111a7637486731bd2) (ReplayFast.packedGroup 6 0x1a86350824c91db01cc0c483b5067209fc14284d705e2054c35686c491c307bc0c448db912e0ed2371c3f70dc61bc2463c4df19c522a60e883cd1152133c1d948c58c62162245ccd99088a0ebc1c248b188f23662456c397070522a60dc858f05ba1a1a44ec89d114b1bf4686489d88de0e441f183b509be343221fc80f087e218c0f381b7113a16d42ff8863042622922dac5e70b6a229e1398195032122966cd86fb18b9227643181e7036e1bf442285ff1a1d10fe23c843f1121225e26f8d029123366c68184df08861164640488f834a05f23b5c5ff0ba910fe237838f07220e4c1f183b50762137c21f876b1a1d222e1f683b0901f203c6dd488785ea096a407c87d1b2a11e437e88630426203a442c2cb055921f643e83e3072211bc43f488384ca0922440c435016121fe37e8d0890fb20341da4879840621de0d0818e90eb0694433c25f02f915362a685e28b6b178c2bd86490b6a16143b2c7650b55218e0c9818f04e617a432485b30b5a205e216881690af19242d948458bce09cc0c881950afe15ec1c985850eca0e322a5c5e90bce19ac19a860305e21b0436186b90e4a152c3294817847e171a409c5e50a9b15ec324854c902309cc0c9480f870a0fb4614480d89be3422405c6fd100f0ed43e7c46f1c291f2e109818e8f3b0ca432346c788b2110231ec1e7036d13461c983e30719107e05a829d04b909ee0ca81e7031d08ae69c827b045611046a4845918e508ae5688ad508de11e423984771a8a0e441c78d4907c60e4c2ff857f0af20ed41d8841f0456134431e427b9a7209ec37e8ce284f711e43ce8d3284eb18442f385e304f609d4363479d88de0e3c1c8839307c60ed41d884df087e1dac673479785ba1b4a3cac28119511e3e14088c08f1318c431547878bc615e432485b50b551de61e68bea8edb11642ea476b8bfe17442c085788ecb0f8c1d84717879a0ec2386c0b504b91c0e2678e2e8e03029c01346fd89be111237dc3ed070918f62dc87010de105a62cc863c819305a406446f78042211237ac02115d51bce010887e8c131db400e42bd8cda0af20b3c66f0c1104be0b3812e8ca319ac32846538cd6194a302c66f0c0902760b5809c813305ac04c410782d2041a081c169020504160b481048c7719b431d45b98ce216e20b2c6fb02c91b9637d86e48d5b1bec35646e38e061b8a36ec7030db91bb638686ec80171c5c00546c38e2e1b0a2a8c6fd0aa11bc637b85508d9f1bd42a846cd8de61542341c6f10aa10d6636783588cf71b341ac400b8cf6002a0b2c6830015054e0b28152813705ac04d415582ca0552210c53508410e9e33983a6847305cc11c439b82e60e6a060c17101810c5618d831482a305ac0a8451d8cea14723abc5bb111502b60b980ac815705cc05540b182e602c2057c173015d04ce0b7813282c305b40b0415d82da05722e2c6790b89170e33c85c28b8319e42e0411582e20452088c1710221191e33a86468c1f19dc30746678ce6199a306c6770c19182e33b860a82b705b40ad415f82da057a332c6730cc9198e33986628cc319cc33046458cea1912321c6750c85190633a8640826b05c409a43cf864e0f3a391c03b07891c860108aee8d5f1c3435746d1849a0ba4672405386b2154402986d08e2b15f42da85ae8da717a42228649099e18ba363c649099e135c317865305ba1c840dc8723039e1ae636383588d6f0d6436986d08d4306cc0c4469d8062027c02e46878c6218b22a6c5b50b59087e2068390843308641af821e86ef079c0e4414f9c42053a02ac54d0be90086594868700aa19dc33985f3093211bc34e867506ee15ac2ac8363004220fc3138e1109e20574207845d0d4228cc440838488bb00dc10380868043015434386770ce617cc23780211c221d5c22e86b70db628aa35bc5590ad61a7434380550042384422e84150eae19dc33985f308de17d41b583630d7200ec18080d10392062c43a86b70dad1ae634e86a088bb0dac1b1830104d700dc13540218d0e015433b86730be61264010869d06ee15ac2ac837506c61b2c05c8adb14c6384c20a821d142605841fa845d027a2a32343c055004219dc33a86730ace156434386270bea17cc267846f09460a9c35c468780aa19dc33985670ab21a1c38a87648d431a841c24765829e015238ac81309451ace01d81c88d2711ec1c2468780aa0c4c01088968b7b19dc33985f504e616f22a6c2a70d650c4e33b86730ace156444140558cea19cc2a68313116201545a743138d3a1a1c3b58313170e2dd451583f51c010c4e34e854d00760c4c1e284cf0d0e1dac34983f5144e1c5451c46938d3a0c4c34387650ed615642b384a1169a0344349476b97322ddc51988db1c011ade1fa8a3a8d0f0c4c35b86870ecb153401d8313078a133c01088a50d73111456643138d3a153435b85590ad610541f186b900760c4c33a86730c4e133c5a688570d7b111459a46b98042227235bc54d007638c40108055107e2b9434e8b9d0a9a15ac2ac86b7082a28ec1fa87788d6f00ec10382ab03921a1612a80028a9b0154010869d0cea19cc2b58559081e1d943b586850d721a1c35087890c4e18a426782dd0f0e15342248003099e00cc1da89fe8a9b153413980d10d26093458a46938a9a19e433b86d70d26062c35b86bd0bb61e723c4cba516e6)))) (q (q (ReplayFast.packedGroup 6 0xf8c48883b483e7192432c865b0bc61794141815f08de09cc07d8c1a83d702840f781e703d631742ff82b305ba06e4490846f0a9a06042f34165915206c40b281f30bfe0ae432485e504fe243c5f980b71be50ae62d985ad07c60ffc1da85c7099e0d7c1b382ff0c5d07ce687891f1af107ae20685b30b5e1e041c686590cb6057422f824101090596620891f1849028605080b900060c2445481e702ca07ac43c818f1026068c63785ff0b9e00c462e41eb97d600c46194165814202e40f381eb03e6244c0b287151262366a0b2c8a907e22b0469f8abd19c617fc15982dd0372073c490846f092e15342f38ca9057204f41ac811f01b2005405e816485670bc41598df8814322a40f386c301411b960d2818e81431b943928d2d17d630cc0188003049a02dc05046c383ce1b0c37287150e4b064c40982730bfe09346bc47159a66244c37d8481016e32a2372c1b11212204c2ff86c59a1e0ba46bc46c387e219ba360c36706da09c2337c1b11a5a34fc2ff8ce31c6a06e41268921092e02822e9c08d0ba607bc4548bff18ae00c46848003123e02e46b945d3811a079c69c818f0326218c0bc846f0ba606cc33780b9124611442678625076a0f8c2d9466f84e609346b945d383720b74491854b9ae60ba468443f1831e218c0d283f108de24941c743f18b5e252c1c642f18b6616b4317862907f6139c2e383670c8d0a0e240896082af0c841178378811b02340ab8db2811b055c141808d03760b740c48273050a09fc668870d1ae10a0e0ab808d050606dc69b81a505e236bc6c9871512da0fb41098c5485e336bc13a8db48507055c04681b70376072c16e817d1a6e06441398daf04ee19242f285ff1b6909de31786290a2624a213ac8ed0bfe11bc490422b95462a841bc416b842239520abc08d02ae05ac13b889d1b3105ae115880f113a06dc0dd81cd05ba22c43cb8273032205e412b8b3f1686372c6bb88b90bfe09d41d9415782d6055c046827788f218440c281b70376256c1c286fd031207340e783f105ba0fa41398283050a09dc17886c10d861c9432985e30cde15dc35c8a750e1a2c4a0b5c157011a05ac0db81cb115636546cd85ff02fa320412f876c89af072c2c385851b2a366c2ff857b0ba610660ca886682d702340ab8611036e06ec0e681cf02d622ac0e7854b07620ecc1f184cf09ae137c1c8846f05ba1844317862d0c9218c42f48589050609fc20c82f107ee1b94362454b839e07340e585870b0a25341c8838d08de0e4c2a5886712e1152e37e82dd0c22090c43f854b0af209cc14285ff0e1a33624b8c97111e309fc124416b837623c40c483e3050a0e44237816a92e335e46b9896f8bfe174a219c4330b8d1e562b1856d02de05cc1ec805a8dc707440db443f879a2fca184c26f110d055e21f822a81cf08ec2e240a3800e322a050c7951a59023607381e70dc636cc4548d931b5e25bc0f78b0b011a31541f18bfd1c0e028c05085c70b5d02361d8875b12da0e045988bfd18aa33441e3809f072600c403f802b00ba02340ab81ad061125be6d78d370e2b218c0c78195034a1c544b6cbc912d70e5c1c0471587c60df438a46e38dc6366423c88a48dc710fc11581ef03ce22a44b586e30dfa340c1c1838507c634241cb8be51bf62ec2371c47908e611dc68184df07660ed41e583c916462c9c371496b887e08ac0f78c5108f21bf4612496788fa180a4b0c2850bd1256e23c838292a710b41c6494d87c610341da84df1849039e4a680e71b65074e0e9865281cf079c2ec895302fe039c47b49539a6e36bc4988db4929b253444e49519aee02d466b494d887e08ac0f781e7113a17644a680e7881a0e341c885af0b6612f422f84370cb20eac11f8241094a009c0738084929b3094405c4df1015252e11f845e929311f43634947872611bc1c74943876216142cf44b586f616dc2be857b072612d41c6819d07c619342cd459987c616641c8893d88de17a247ac60111ea15e249ac3930af924ce1f583b5099e11442378dea926317fc409492d889e1134242890a925718b4314834b074d0c7e3178627063e191a494c3250c8d249e1748c68924b0f8c1fd8387076a0eac26784c30895248e05c825a92430e441c783e307260ec42c285789027063c0c9819504e6204a159c64904e61792157c2b306ba0aba48fc27f1c3524761748e08923718c4324862692330a0412649178502386a42bc1e710ad1e1e2ff8786922b0a1413f8c1892270fb47148911870a133c2378450921f0a1413f8cbe9217139c276856e921338d467148ff8c5a191c1ad866691ef34dc0f78c5491eb0e4c1c6484586f61ab41cc88450c020672476c5ff10891ab60db81b903ce0b740c982730bd219242cc85950d5a0ed23c4c1950af91ab6267862b0c62162a2bec5b70af9193e687845918d1180e14280dc818b0314220450b8b6e16741d981bb0b12192426782dd0f110f460fb81b68733135c1f783b4833b16dc0f68399039a073c1e5819c873307d4327859c83db16dc0dc81b70b16163419881ed0a160c3c0cec3c900a61bc430183d10af215ec0ce83988b2f0ec42cb858c82d707bc0b58a508d430a140c443f184fe1a820b5c6fd11da06241f8827f050609dc17886c50d861ab439281530ca601b42f1816b0cde13fa478c3b509be23b2477c6ad06b1) (q (ReplayFast.packedGroup 6 0x2c0c5478a67027a1bd241ec6790ce602cc365876d0b5a14bc57d47818eaa1b5c5a286770ce617d4139802100f2101c144876d0d96093450c47558dae165c2ac8079076e159c2b084a908da112a39fc84b107a034c3c146ff973a19d433983a315f614bc37ac84d10a6184c42a46d78d8a2d12326c36b06c622dc181407991660dac1b1807906060c04212c03b1c610e8e01d81c680f301e445983a3084a11fc36b802088ff19dc339837506e20dac1b18afb016637e4139847f1bfa17cc365872108de1d5455b447f90fe2bda212c3a30b2e0d8c03c88b306ea0dc40d880b30172248c6fc84251bfa0ac41c6847f105a086c3724425916606c405980b90b2e15ac2b383a1084a1c6c2b5856106ea0f841e08039015e05e4015442586c601e42b585670ac20dd41b88e510e360f841e08039043610921d1c5970ab20d8c0ae80790cf219cc2b585670ac20dd439f864d0dea06c410d803901020f141e083e1013e000c224839107461bfc43146f58f021bd2431c86312751e061c888930f022bda449c079072237f4459878110ff2c0c32d88a315f91e0601d88e50e451cfe03c8b448daf00ec391800308920e42334cb8d0cee19d45cb86691705165e459837506d60d8c05b86d700f21e0401083030b2e02cc416821b168a193639f864c90c724dc2c9893e8b2f1b5c3c08021016e20b42cb4845877a000a36bc0b70ace15842368003077a113a2cbc8b306ea0dac1b180790f02086c18189231bf21b5c074842580f215ac2b38179074200b437f84250b2d1b5e05b85670ac211b422640d181a20fac59440d18b220eb42b58559081e16dc33c86770cea268c4d085cb120203440bc86d690272e646fe8b76902316dc1f58968901f11e4220437f8bb60dfa406c2810bcd16ee0d2802c8b6306dc1da85b10b762d12356c6ad0b6319e433981b70b620ed234fc6750ce61a7a355c6810d5515d61c986770cea1a442ba8571115d1eb65a48b3508b229323cbc18b0be9196e32d8afa8edb19e4339837506c6085c10a84070b55037e1b5836305fe037a392c1a50dfd1c5609e80728d8b19e433984030b551b0e15681908d7707e40c240eb81d605722f2c5ff0c961792356c68b037119be2ff85e48c9b233c33c86730c9a236232dcb030c962bfa326c59311a918061758e0a8ba70fac1c045b583e206da2cbcb8315f619e40c78adb0b2e2c2c45088930a5e1eb22ccc09d0012041a212c6790ce610942dd88dd0b26237a2cbc9eb1706066c56d458d8b52199a056c0af015a08f4016457b8aba155426384c10d75153628784f88a170d340af44d7804a0b5c08a44b5898612ec1c444738b6e16321ffc6490b350fbe2ff857a87330b746f342b99766001c638428384a205f20cec283011a07b46d78b33165e16dc15c859f0a160f8c1f583ef033a23d46c942b9965e2ccc0f382b91b260fac372896c8573079c0c9818f04e606542cc84b507610a0e04681ed04ea36bc5998b2f1a6e31542db81f10b3a167c28581b70c9a0fac1e383cd033a072c5fe8601006201742bd809f03362f220f6c473011a07b414183b107660fac44b428385060e641f583af1b2a2c8c59383fe85070ae446d41ed89ae07b4046828312860f8c1c8846f0dfa16d46848a93152e2112141c1e7031e064c0ca82730b320ec42c283b50b36137c3358d09152612d20f6c08d073206dc0dc8e3f0b2e0b74141854d07d60ebc6ca8b2303da11122a6c8db076a1d6c26f8cf7083e3272141c08d0d5a11bc1c8838f07c60e4c1da82831019135e046854d09ae02840dd894305d20fac68144d78a9a06e417484d68a9b02342a680a10376250c17483e3072211bc22283af0b6b142c684454d811a06dc0dc86ad03ce0ba4237818f071e065449a8d0889af023435684791a0502860f381b3014111ce0468473011a07c40db894307d6153426b850b1b2915360f881b712860f8c1c8846f10fe11141d7850a88e715341f58ce30732137c37e83b308e62af4560819d1a71153646383b4883306540be43ff888a11cc0ce43f1868e0ab2178c393071d0ae623c8dea856707c40c242838b6e15e42ed859a83db11cc0f6427587e607dc0dac943036d028e0518bce82d71c640c8416583a206e2050c71903250236050808d02d606ec0dc81e703a206d45a08b451aee300c05c8165000634f401881ef18b506d60dd81e71a1a247c12688111a7905ae0b580a1011a0b740da8d770172248c12e8dcb04be09cc2ff85e70baa11bc229844c836b02841748d0c82d702846dd4165831e064c0d181a101720c240da40a1814202340b281b7037605ac0db81bb05ba09d416e86c51bfe37e213ac1cb0bfe07cc26783b30b0a161c2bd841912dd07ce2ff81f282d70b740b580b9061237e449182c904ee19cc32d82b30bfe34fc5a3887906f105ae16e81b10d8a17fc0b581f3099e0ed41d989090b0a135c2da837d0af107ce317862d0c9218c42f181eb8ba211bc229844a82d709d4337416582ca028404681bb05ba0624139827f1bf235ca0b2c08d014234e443c81bb1a120594108865b02d616cc21685c682cb2ce459b82dd05d235cc05c8309124609b41bc40a1811a174c05081ef1152079c0b280b9000607ac0f9803117f230142ff8283056702e432485e30bca11bc13984510c4a37e20f9cc5118ba17fc0f982838b66) (ReplayFast.packedGroup 6 0x19e433981590362008c3b6805510b2007433c8673003620245c6401b804606c43b68055169a006c31e85830cf215642b3802303621db402a84a10ce618240c58809003a0dc41b585f7006a07540be401b80362ce202ac6770ce6159c2ac8054803719e43398123025e16ac2d683e303621db42b585670742006c39285748037006c33b86750ce625ec1bf8573169a1e5c44a412f803a2d12091c6790cea19cc09785ad11e6048c37b412f83621db4091c6790cea15ac2b383a112ee1c94348401d803a037e0118b34803b2cf400e81230b6e008c33a86790ace158423187ad1355007606f8b3d024616dc00e864b169a16dc00e8613029d048e06f8b3d004619dc3398b850c66048c3258b870be617d423782730b7a2c543658313159e385c0c48a2b080a1d5a096c1e7010d04ae00e85810035048e00e801b0b6e1a9a06fc6730cea037c3138b4e81bf04ac06f84cf167a008c33a86730ac2156427b8629161620fc0918af3159a0b7401181bb03ce07dc51380390d0a064a091cb4d05ba164409c8123154a04b4557871d07de15e40ca83930cea19dc33c89c7088a38742378905049e1c22091c4450376110c0dc8125024611f423b81f703ea14240e781d102aa1aa4721812f08b22d2209cc6790cee19d457e8af50b6e17fc00e89c71c3a24141f78579088a093c2f0892e8257037c2678b3d004619d433985610ab20dac1b184f70c522c2c16e82ff004204ac126824b04e604e45be8acd16ea2de40c885b7032a0fba09cc6790cee19d42228443027216dc00e85e1174238742e689c682732e145c38e1d0bc2006a095cb1f16222c5458e84450b6e17fc23782f10af1037e26780230cee19cc2f9846f00f211145bf40798cee19cc2fa85f308de133c01186750ace15641b1862916160b7403c84a302ba037c41f86cb0eda2a345318e2d14261014087c039010d037e2ac836302ba0dd41b8836b01be0aa4087812b088a289c716822a8257101422e410f888a29ca03cc6a300f2008406f40b3816a1c2a03cc6770ce60a842fa405788fa1112011cb3d021e02cc2db82890272008c2ca81bb15e9008e4598289016604e45a7836306d60c0c095813b00f219cc1ba801b0b02160c3198023117e0edc0f28057012a2aba1e7c1f7037504e6459836305120dac181810f0b2211fc5a782ef153102ce095810f051201e4459836b06c60c0c05983b7027201e405983bd11660a243034139803a19e433b86750ad6159c4af895d1282161c45e817702f623ec2e58ba3170a192c3b18ba11bfa0e82059c8b306c60a241b58303003a19e433a8561027202e405986df12be25543f8861302322aca09cc7ab089d04ae2cb855906c604e41e7812b02ba0a2445986790cea21cc1b5836306062acc30a884e825704e4095810e879f04e40878591025a007209cc2890b2e22cc339855906d60d8c0ae83030272007400d88550b0602cc413819f82f6248a09cc8b306c60a241b583030b2e15640ae810f0b2201e41f186790cea04e40cf8873109e02cc30a847f12462d8c54483cf036605ec41243cf8cf220d41c2876d09021b2c5d2419f8b2a16dc5a7867f15e904e645983630512165c2ac815d021e164403c83e30cf20dd46fe84050cb6086c09c81f7033e20d2144c10f00f20f8c2cb88b30cf219dc2ac8363004237f4202816102720a245448ba5156604f41e7819f10e217742ed80dc879f22cc08780211bfa01e420281390b2e0a245448ab3027a2e542ac836302c219cc00e801b0fce160c0118827076e0f3c3268094851300840878dfd0b2e00ec1448b910c9638c43d0428980f2008420288b3021e37f409c85970ab20d8c0b086730512192c00e801b0b02160c319802315022abc1db813d10de209c345864d10a90a2603c8021080a22cc0878dfd0272165c2ac836302c20f8c33c8675150a2ac409e8ba10c66006c439819f8b2a01ca09cca2f147628e4325801d0b6e28aa087c079021e1b9c09c41598b5a2d1209cc6ff00f204e42038b44827322cc1b1836b0606043c33b8675145e28ec2978a37033e18cc4b1410f827201e414483bd0dea165c459843d06d60d8c36186d7060605643b6866902f605dc49186770ce60dc41b180030322112408746698ac20dac36f805e82b30d8c1b5830300c619e4339856b0b5a05645ce866910251b5e36b80208d8704e416e852f03ba0e8a297c07905120ef44598606827301e414483bd099e1bd42cb88b306d60d8c29786c3060604e4303ce31016504e61ba836b03ca15ac03180af0ac204e43aa8e2d154e27cc3038a8e8eab0dd41b581e514f6299c4f8860783a2181a361c52f00c60a24267859700421b1453e8aab027a32540108dfd0d8a165c1ba837106c60e8c359821d02f605dc49186c28a5f01e429786e780421b142028a328a5f01e42cb88b30ace15641ba836b06c60c0c0f286ff0a5e101c2018a0f142e287c5178a3b13da12a417786e703a222ea297c36b06c60c0c5ce8afb173214bc33446ff8cee19cc14485f30892211403c42898dea01e42cb88b30ace15641ba836b06c60f0c0008039006a00ec22881e506061bfc20182890952079c41e81bb15d51bfe2ac836302ba29f45558a33027a1bfa37ac079076e165c45986790cea19cc2b5855906d60d8c0ae86d700420c0c3aa883d0f02018c0ac81e70376))) (q (q (ReplayFast.packedGroup 6 0x158c1b486110c8a08ac309894502e61d7c2b683730b8a2554116816d109a05bc3f78959062e14c419e81710f4a19ac2ad8163104610540318207104a209c319818915b9209e0c48ad2904b033c15d88ef02a9208e0b6837306c205c4202821d104a18cc5c78a2d027a208c53c482582da05c45cf8a35027a29fc411c49f054e03e2115c16d02de186430a822a8c2705b40b7861303eb07d4429481f853e195c2fa819105b20a7c25fc6570bea12fc722481b85920ac240bc4790d8d204e00084f109e6112c28b875506c5202628a86de8eeb0bcc3ba825a8de71ea437947e7898e04523e7c1f70b3d1eb629f815c85ab0b5430747ab841a07223d4c38f08560e423d0c13d01ad10a61e18429078915162a286628ac310a41bf84510ac2113a3ccc2fb053637e23cbc21700fd1e2e32b85aa8f0311ec363476d82e605b42028080829b05b40b880b702991a2634b868885a30b4416481908473009c016843904711d9e563828514e11d961b6836505921d8e0f2817c8ec300b401384bd08720d8a255c22d084e0ee2143c2c709720414143809a894f12ac2aa84a68eb30b2c118818b035d05862a2816081e302e4078825d1c9e0d0c0af84930eb103c605c834901e2057c3acc53908a11d5e27084428eab130c25d838e8ea7154c2af84128e8b07840f183068e8300e420283c08cf319e44a985c48e5b117c4a985c68e4b0e341c884bd07551c8615181928e3b11ec220470b8b761c2616681908dff00cc37bc1dd038d16ee013839b0b751bd632186470aa6144c333862e8de70eac1c746c58d8a1bcc1f983f51afd1bce6c483ed1b011b9e1a8854502bd1b6644782c902b11b5e0e381c903b6075c365c205060d1b166248c4307d63112361c5370c4a198a35ec347067e1aca2c6c34f0b191ab61a586628d5316ac11ac5b3046a171a353c3df0e461a961c683910b8314cc2e046a38a7e142a34fc1e703891a462b885888d1712ec25446858a7e057a33cc4370b8919de264860e8ceb084c0c94673893e03da1efc03b07810f761ef855f07b919a671d805f02fa10d40d280b08cb717d42fd84bf897e183a326c5410cc9182618e80588b1b15042c644d789ba0ed2135c4cb09ad08de11b826a8c0f13c422845f783920c6c0e245db83f608fc0c745cf841207122e4c62508b9170625e836a8b7b0bdc0e345b180761acc11bc18f038a0cfc165823681e30d24078853f02c1165e1f983b48b1f079c03945878a8615142d94237846e0c6c183458593b615de0b981710aed008e0b68171004515de0d2802680f305cc0b6820700fd00560b9876702da1d0403587530aea033c3ac80cd06de0d84158818b002a01e22bac17302da05c43d4872d00ce1e2a2b7c42d0b4e08d42e2456b886e17022b3c53f02b5158625d85598a760d8a297c6570be514262d685b3102e063a279c4f107851336018809f0d3a128602d83270dbd11fe05b8499089911de16c860e85830b042e5860488bb14f422e44638a7e03c41a4815c88bb0d2c2f8866287df127c1c843db899a183a1dbc033038a0d040e3437f8a22145c227437980e61f3c06e41578526064200dc01b02ad0dd600d892c86e3006c485436b80360f6a1b1c01b0add0c1e00d8378860b0c141ad8306862711cc0e581c505e3079c18842a9899e0f8c1e2428984fa385a115c01d10d907d608c87f483ab235c46c861311a506f6175824a82b306940c8414f88b2110a09cc46f0d8d04be3d988230236207a095c09f0051048e23e844081bf06542bf40d18afe229c2f340b38372161c30f40799036227c0338744804309f4124401d92b2045c402401b804202cc03c8033003615ac2b083d903ba071c0598079006619e4339801d0b5a06f433440798ce619e400e85ab07c61a7c03c8b4f01a20ed42718aa681a319cc33c801d0b560f8c575869f169e034433a812b0db2037c4e185850d59037e2718a9881a3006c43d40b380f20dd41b8836b06c62cf41e685ce80f319cc33c87650039008e14e80f2803b006c5968b39168a2cf45a4801d02f215ac00d856107b219e433b86750ace16dc06880790046241c4e385cd08da26aa03cc6790cee19d44c289830b9623f202ac4df0885007659e801b003a2cb2010c01b165900765a28b39003619e433b86750ac215642db801d1692034401189c70bfe2d346fe8021166a2d3c27984dd1385008e1b8837506c60dac1e685cf169219e433b86750ce6161c3198b4f0c4e133c0108b4d0bfe16c446181dd15d5008633986750c4e133c33b85f31bfa11bc35e401d8b6e15ac00d856107b219e433b8567003a260c44c857712ca0e845a486790cee260c2b385610bfe00843cc8462804319e433b89830b92260200ec6790cee19d44c2889b0ae6262200dc01b0246008200dc01b003a008c33a867306d60d8c0bb8055169e18a403c82ff168a19e4339856b0ace15641b186c50b5616b420383a109421db40af8b390d4a02cc3b040558ac2008c59e85590c2213dc00e8055168a1b145944055803a19e433981590ace15ac00d836b06ea0dec1d080df03ca00d41e183c702ee008c2ac876d00aa1284097863317422e1423c86a4825f006c0e5858e8037008c33c8673003604bc36285ab0b5a008439083e30eda0154379838480f319d433980790c4d006e00d81238d8a04ba00dcb29003a) (ReplayFast.packedGroup 6 0xdec00683a90fd100760b9816f0032046439982e702da0d5419e8143027e0cec19c80950fa61f8c26d82bd0fe216e4213800f050d006600c856d06e6164c0b880190f4a04144ab80d302de1fbc0b9875f02da21340b183690ac6007411684b9058e0c5c0298147028a05041ac822510ba040a029c3170a1a109c11684b9058e014c2a88143027e05240a881290191034e00c856d06e619c42c9401d8c8e007200cc09702e605b40b1816f03aa059c08b830d0e8600642a3854f096212e4432886b01a6052c04a822904560ccc35b422b8ad205b41618477103908a62b4836f0e5619442ec860c829715a41b785eb0c19034e0b6816f065e0cd442082bd012900660b68167022e05cc3a1830d03aa025c0b1816f01a6207400c8229058608ac04a82bb10d219c421382e1065e210415e886b0ae60d4c04e868d0d5e052a1a9c2c30452006409481070d321ac40a542e1858608a400c835905c2089424142bb82e605b43a181630ada0dcc2e285a309b6217c0428833083612bc19889cf104d08ae0ea82c302e605b408b87430452006418681630ada0dcc335833505c21adc1ac81290e56089404e8549084e194c43485910b89034e0b68167022e05cc3a181d5012e058c0b783690ac60d5c069835305760b1c420886b02aa21a421382bd012a14c42ec85ef10ca14b432887290a0a191c11545318ad20dbc30642bd8ad20dbc2f6860c81a7059c08b816d012e05bc15e8331066a0b8c419809509b621a42d2886d0a6216a42c0855b06c2034a2c0c65717262c042c0872307662dc2298c55b06c214c22d2c3690ac6191a298c62d0cc9136e2b683730b4a171215ec167022e05cc0b68743057a0cce1168332857b059c08b816d0ad20af423b886a857b059c08b816d02c60d5c186815510d21adc38f83690ac6191c0b3830d022e025c0b6816f045621b415e863b0b96160c41c8175025d13560838483825202721abc16d0ce20cce0aa886882cf05bc1b4856302ce191c40242e1803208a4344810685ab18bc322416782da05bc3e1833303aa0c3c0828803058e12e4343866d02de05cc39b816d0f86025c2ad81630ada0dcc1b08b9305aa198c04a853102ce171c400822d0b6e074a0b3c16d02de1f0c298866d02e61cdc0b182e1100208b421386b700a61c4431c816685c305b40b787c30a6219b40b9873702c615b41b985c50b22194c39387290e56004c35b8167044218e43ec85050b4e106c3fe42d58bb2025c5c9866d02de05cc39b81630ada0dcc2e38b89100208b42b985830d6e1f343e88711058205d43ee41058ad20dbc307410182e605c401440d38c5a198a04bc55b02da05bc1b4856306c205c430886450202198c16a85ed0bd603e404b835703aa034c08b801d0ffe0b843f240d382da05c407c856306d21844322886d10822194069810486af05b40b880f90ac60da43088645109a25644a7890d05c30354082ca790c6629fa04bc6110ab60d8433185d90cca158c1b4864502da058c0b884d509c2136c17082e703ea19b404b811906ae1cfc42584b10d9e1bb424140978cda05b40b880f902e6058c0b787b90e661f8c3f680cf05760ce4258848314f21bbc37586370f261ae4341809702090b860b6816f0c090b56080856306d21844322816d02de0b541708605823a046c30b87c885c318442ad83610cc61764332817302de16e4170860506ae0464399842708361fc42d187ea8c0b0b9c25c82c70ac60da4308864503ea19b426d84d502e6058c0b7856d06e6141438785c70c0a18d4029859502321ccc11687f08b2b05cc0b6873b045a213a170c56306d2184432281f505ce156c1b086650b22198c2ec859505c116e60b6816f10a204643f941f582da05bc0fa459582e605bc1ab811906761ccc3e984270b4a1fc21abc17302da1cec213841b109e168c42442e782da05bc0b8877302321e0a170c35506a60d5c26d84d502da058c0b7856d06e612e4282870f0e0a171c30286330b72213c08c87f085ab18442ad8361020219942c886630bb2158c1b4864502e605b40b1856d06e605c42e3861305c221343af89590f4a255c4aa866d062e0b1c25c822d084e0b540a487930d6e050c09f810382a204a408142e182e605b40b182e105ce075408b886b10da1d0c2ca88688c2705cc0b1816f02e21fbc40288030e6e1ddc40082e105ce165633682c7097208b421386b705ab1c4438386050c6616e2115c1170a1a21b20eac16d02de05c43c681170eed04062b183690c2219140b9816d02de15b41b980950456184c3af810103aa08b42c941d582de1fbc2b183690c2219144ac850d062e05b44268531067a19ac0b1856d06e6075435b872b0caa176416a85938b8e255216ac16302e21e940b9875f0ad20dbc2138053097218344ab41d582e21e942b482c7057e255c16a88f882ab15b41b985c68203158c1b486110c8a05b40b780950456184c3f789590a1a0c5c4268531067a05c43d281730ebe19ac2ad81630ada0dcc2c885c512aa165411684270b2607544a288251046103c2098063107a1bc434180530d021fec04d810102a920f625884b7129e0e1c49c482582e21e940b9875f02da21340b1837306c2085c10d8063104a24340c5888900320b0c413c09b0d0219ea411c56306d21844322822b0c2615b41b985910b8a25542c985950c96)) (q (ReplayFast.packedGroup 6 0x23122d3cc650b4b11ec198434d813e37ec040815d869a05722d1c47b0df9147e37a892a8997116402a43f988f60e0a086c10d0222132c01541df83be1dd202cc05900ba147c36f40b18162018215bc035056e0d8c1fc83c08b330be412e8347039116561798321038d164e20082b68b070164440805e8ae705bc0b98058886b0c8c19084350ae51606227857108a115ce1b38323064202c402c4571897611b22b0c32106320e8a2acc51500bd153e1a3801a8a9300d41e1862d07ae24a221ac05f086a01622a3c00108d208240ec819303920cfe19f8306856f0f5415b450d832622140c7433b806a0f541e0842f0675112601a8449090e0f0c1eb850c8a8b0e740144531867e0d040c9452b890a1d54226452985020922293c2e90495143601a8505878a10a42ac45038422064c1a585b28a03154c27ec55508d913ee2af856508d9136e32b862689ab06a40c844b98a72056a258cc19182e0ba460944af859a0442250c44d09421142255c23301611286287846c8907001c5044477806a0dda235c5130c8111a610485f6884f15ec088441b882214d429d82c4877302e41dc44158cae17d21fbc4df07650f6e104818e87730a7c12c437788060d661e286a50781046614e811886af195c1144355846608721a9c0b904b10d4601a822b09e20f14214854108290cf61778de68677128402e43398a1e145c1e14333898a182a198c385026f0f8c09b432f85fa248a18bc4f109e615841e2430f8a1e0d8a186c46b0aba11a2173c4dd08850b8612682db83120b741bb42d58baa0b1e2378273058717f42fc42c18cae08aa15ec4cf088508a601a822907850aee0ef85bc856f0f5c1b1428785da092a116c5c1078908ae01a84f109e608a61eb831e83b307640ff81c4844b06942dd41fb83ba19a20fac1a50e150756165876482cf16c40c9416383f621da03cc03700f1008e05a802281930d140644161806e1eaa0aac0390ed905461a8854482970d440b0414785b60f6a0a2c0b90899050e1a286c2828306440c981a303421b2a09fc2d7022104be21780ae823302d412c410589fa154c27d410389020e0a072c2a70325034e117821481a308c41a3818b0429032631285370cc9026e24f838e813300d41e140978bfe034204ac17302da217c3b4806511c5014e20383c4803b192c2f440198ad215b40b8876d074204aa009c4dd0765003e54a856906de05cc0b6816302de0da42b18171012e006400e811d02361dbc39781550f8a19c421380530136164400780950c5e0cd432286530f920adc28086830972183c3e3400f81361644029816f0032007408e817302da046c39781550f8a109c338816306d2158c064800f09561c1404c8504801f006400e811d0236032404d805302de05cc0b6872f02aa1f142138671012e15a41b7816306d2158c00785d90cae19145c987c90a02160c367812f0026183c3e3857305821ec40ba87b6801f05bc0b681710ede15a41b783690ac618343e382c7001e034c04cc5010131034e064816f02e605b43978427045a19c40b8876f02c61b3c37886970d021662007c16f02e605b43978171001e1dba04dc16f0032007408e816d023605543e2809706d2158c3238103013503260b7816d02e21dbc25884b90f82052c3e34053803205bc0b6855b06d2158c1b08529012a034c0b78019003a046c08e816d06d2158c029830f0133191c3e44053803a006408e811b02da05bc29480950a4e1ef42d487b5066216440b8876f0a4a1f040a587c7058e151c0b9872f02aa1f14213822d0ce215a40b1856d1c820d642b8822510ba1eec1c383a9001a166200ec17302da15b41b9801d0e7603240aa801905ce04142dc84b902c605b40b7801d0f72140c0298099012a14a40a0409980a6006417381050b7212e40b6816f003a1ee4281816301ca15440a481730e7604fc424814309b620ac1108069023202620a1c16d003a014c00c82e7020a16e425c816f0f72140c0b180e502831544163817302821cea09fc05300320b9c08285b9097205b40b7801d0f72140c0b180e50aa20b1c0b9873b027e05062ca800f0f26052426a40e5803204142dc816d02de007404b83690ac6149c424813f109e03943228b93171207d42c18573025e05dc40a40d381a6199209fc56d06e6168c2e2405382da00742b683730ce2014a08cc16d02e61cec0b787b90ada158c01f804707c2211a064c42700a7171c427401d86d2158c02982d5003a05bc00c811902aa1fc40298097013718ac5c98b9b0b6e2e2200ec17302de006408c873302aa1fc4213816d00a60254335801d0a560b9c04b856906de058c1b485630b22194c394862f0c8a07d428085050972183c2dc405382de006408c856d06e6014c2e387f080a705bc00c811905ce025c2b4836f02da05c40298103013616e415e814b0fc603e40678a870cae183204dc17302de046439987d300ca109c11686710a560b9c0b184b9019215440a4800f0135040e2ad83610205014e00e80190ab60d8402981038cca03961b4856301a7191c316405382e605bc08c8733084e19c429582e702c616442d487eb00ce032402985b9057a052c3f187ed019e12c407240538972014a064c16f06d2158c28086470fe9014e0b9816f0e66109c11686710ad2058c2b685050d06154438286e102920ee41fb809b0ae2) (ReplayFast.packedGroup 6 0x38414a85f30c1e15942648235005200b411e812e8a9311e4460454784e609fc0718c8e89ff02646028bdd17ca116413286550476106211bc09909fe08dc00280091756042463881a500c6058c2a3423788d22ffc5f58bdd046e07cc0038bd918062e9c1fa82f10dc9151e11280e1032107ce00081f289ff026409b848d97c200246324469980211260048c88883330240048c90882b084c28443518bf217ec2fe86490af20df42cd430189c20bb443040e39c8a1054071848d0c1e0db416c82c1804e0e6c016423b888619c4704422b8bf6051c37380f883f708ec2e341f3841204ae52981c48213304411b8c708133026409581090172353c63c8007177202e46ba8d7319ee02dc00081f30376079c3728d2d1bce29446bb8301188107ce6bc82dd05de35f427984f103e60f1c3168d7b0c620b042c485b71aed0426084812b1ae232140038bc90132355c05a822b0376079c3728d3711ee379c0fd84071b6508ae68380b519a236bc6da82dd05de36e41158db70bfe12042f385e304e6192413b8256845736c46d7822b02f2094413b81910c92195c69b8db30b6e07c42ce422b9662095c139829b053e0a3c69b87450832061a095c12b045602dc1a883ff86aa0f5e1748e0905d23194126827d07ab06ec0dc80a118e10d5664e8c69000e09945d8824904e609f40ac8ce286a308ac05b812b1a1e33640eccc8d05d2001c5e881d9049a09f469f422b825604246da8d0705d23824642412b813204241bd80011abe2ba46ab80b719da32d463b800704ca2ed41438d63045613cc27883d707aa0f141f1877f0eb6358422482c108960d4426184c702550c0620381fb800216f41e241d9834a05aa08dc1ef0f09026600081d9016e02e40ee86f70602071404c86f903ce38ec044811b19ee32fc1aa8c4082370764180800103ba07141db80b901321bdc37c81fb023638ec04481e705ba02dc1ff8469183631746198265048d11a605b8e0908d1091e13e824688d3343c1aa8cd887ff0764180800103ba07141db80b901321bdc37c868903f50d5609e806c860300040ee81c501321bdc37c8e3b04660edc05c8237013e01dc1e284f106020d942b08337835e05f2195c27d0551046e05c80b70a8e082408d836106de064c16082ac83b304246da81d9000207740e281e70dee0b741db8c851c1235c41aa8253046e05f44558d3683b30424598800103ba071410681d90dee0b7404c83b7190a1be42c1832b1ae20bcc12982bb060d0cae7048db485c302d466841fb9c7608cc0ee8001043a160c0fd86d9057b158413842bb835a05f2154c00105c108a62db87ce844f06ec05081b8839b11bc225411b8002151c104846906c2089a084c5a7016a042408d8c891a1635d46e2891d1ab5046e08485a7016a00fc000811b039a31e46bb8d7919ee35cc2db8459029e1d5c2678d7d078a0ffc2d841cd8302073422c8265029e205c70484410492175c2ea84cf05ba11bc13986310c6617f40e7c62d0bf237520e6cdcb1a1e357c1748de7037606e40508d3e8237169c05a811b18f235e467b84590eae35f40a78441099e11e41ab8d7a8237042421e830d007e06040e6845904ca073c3ab8e0900020ba46b182bd05ba0f141e18549045218b420389030dce1474195811d02361efa0e7c45919da38240a7844105d6133c23c86831a2507366878d5f05d206ec0dc81e7014234fc0f7800718ba2f442038dfa830300046438c8d148e292c6348c7705d2093413981bb0372092c19b81cd039e028413084ff18e2247c0c08331191e002c23785f9072e17f42bf41098b4e02d400086f705ba04246e28c891c1235d2084c00103ba07140f385a7016a042415d8c791aee35e46b983110552053a15dc1090002077437b80990df2017c1e381c503ce0b742b982bb1c120cee00081c503ce372c6de83110d220fd41038c5c857700046438c8d191616dc188858907c6092c1e284cf1c39042600081dd038a169c37b80990df238ec119833b05ba0edc2b980b506f6083434486870b0615646bc84590eae35f415d8307021206b40be802d05920e842aa84bd0ca515662d380010dee07740e280b50d1215cc2a381e705ba1a4204cc00107ae156404c46918c761a367048d3e8d1300040ee81c50ae6151c0f386f705ba31e431d8c708d0f31a46878e0919ed1a0e1ab8d108ce30b74336c4cf0d0e175a1ffc3e307fd08de00082368cd3101c0b0820d078a18942d94655850e032c3ab46538a1603e2328cd631a260ba46be45a78b4e0004328813719ae33546698cd90b6e116422184cf078a0f0c1f183c70b3616243248633045233721aac00103ba15cc12a82f300b205041aa46518b4e000409b8cd519a6336422c8441029e11e42678cdb078a0f0c1ab83e3078e33741c086330d221742322c1e70d4119060ee81c503ce322c64483f5062118ee0c2819510ce092a2a3c547041218e60c982cb031d04de23d8001026e1a4a31bc6630a1118d632485a08b4f00042d3462b853e0562309c1a50f95181632b85ac85570ba40dc423780f2081e1038237055517d615381908bdf0994010434d869a155c2aa83a10bd7027c2f545ed85fa071a2f5c12b027f04fc01545cb821a009a2dec001013e0d3429c80808b7708cc183434d80020d322dcc29f0bf108d632b82350f1516c61e18627078e))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec28246af8a6a0d8a2a8cd5d03f23492230c5510c0d0db601a8460803300d400c41f586da07d2352c09f0062087c20680811bf614fc0ae469983fe0c1a293c657093618bc293862881f303e43e5823f0e59081e103824c868b100c1c84207868a062203cc079040d1a5e1398e1a840f00dc1034693986e118c61f409980720262348c2a5041e064a344c47b1bd51a1e16d8e0a8d07156c2b484a50de519a609e81f91051195613f8e168ca709fc4704379827a0de2326c4f5001d18f626e863c8c8309f43a4463d900e1b5231ac6670c4d182629e86648bd70a9c14f80ba8b9b0a042e645e785de1fda0a4c1490be5142e0f886a0868b079c16e86b282c30d1433340f9881a084c2d740ed81da058203ec0f901ca01f41f785430a15178e19c844a8bb70bb470545cd994e09f467445c3893e125405d407d87de03e403e80e48b7b127c10f44d5893e17e215ec29109a909ae16882bc81f30a9c24f80f9013503b6206820d043e03b438940f9832209ac07c45b183f201ca2d3c1dd08e9168e1f984d88b2709c40be44d1800204aa1d7c6a9046a14f4252412787560e3202ec3c700020172090c4d10af9017602e805f0112049c03783af024115e624a8e448ac3079c0364559892a0e42205c1290ff10ff620583fd06c515461c887a90802204a2a3c53f0101149e28984f4825b04b40dd4507839618f224dc49b09ff10241c844e98002026226cc1f90621134e1f98228856f118427784e9056d13361f1831089170f8c03944758f220712231c2e91bcd11861e285930785117e245839f071d0f961a3821487af17fc23e880c82ab097c124409982aa0262043c001043e084c33a840d08c6021a050c2e9055602840dd43c985da35aa1a1c3e305e10586000840d02c2087c106808706861eb2170c39307c615e42cd822d8bfa19242f941498bf20d2c32640998e8210141c6822d07210086010814901320b3e16780b905c10d4666a80b51ae9026604c80210292037c08484df069a0d4405a8385829e33621a8c14f1af10d3663c80b518c90526010809906a20d541c280b91b4236c45998b2f1a0e00240038bfd17920d340a48c54869b033404c837b06990e16010835106aa033404c837b0012001c5f98bb9070a31041a6c34d079217ac21583a0879315742b283d909990e16010835106aa001c00480991ade33dc6ba8b09160a05221aacc79017232121a8c35508f61e041a84355813236a42d18d0e86a30264634833b8dfa320a167ccbf016e35c2163c5c30ad600ae120823f00550886167860e829304f41f68e290762134c26c83c90df601bc0398475044202740a48550821333dc05a8c9c81bf333c05a8d6e804300846448dc51a16099406f85271ab5037e01080df1b6202dc66a8dc5191209941958249000e34ec13981591799008606f802107fe10a408482c7123a13ca163c0df004204241ff8001058e02dc70482dd0dee1232163c0df004204241ff80011c120b7400486f717f904266da8043816e3362010c0cd02120d541eb8109008603341aa824318ee099470480070042092471a8bb503b309cc0ac41098086357c0ec8d0e80870004163833b06a20cac1c28c690086321c084864117b90e1600082651c12092416e82730dee071c0e58177032234f469c877908e50d4616380990002320c5958265004209247048d3504e60b740a083650dad0cee16381b1019a00042c881f3065631c4704800905ba1bdc1a842c7991a2d1c000832b1a7e11240f981dd0dee0b7419d40df8132037c163423b8f1608d42df845e81bf037c1c2823b09be110c1f2814f0196149c6af43e58dfa11e423784df076a0fac1f2830118ee322c6488c8f05d21c647224385813235541becd0519060ba47048da881bf026406f82c79b4a371464484cb1a15037e230823b09be0b1c0a783b508860ecc1e686fd06fa321c06f8bdc858f118411d84df076a38a41f183eb18ba0e141068dca847731a4687845904ca053c11d88170882175412484dd058e375211dc26508b208ea230c09900021184641447180122fea230cda91c120b7400486f717f50f9626f83b50766110c1f283e907961bf423884610a0e292c52386cc89e732d405b8d568853341c05b8c9c87ff319405b8c84870b00040e4871305ba38aa0a5c4b91c9e052c31742878bb6170a0e6c3ed0ef50386304805881bf00040ee86f705ba092c12f85cd01be05f204cc0e10172026419380e1016e02640e683ff089107360708099000211241c2800904ca2f9414381cc870b026407080b7091a11a40008c6917ba31dc021827d0f4e073620c84f309e20f1421483e307c20e1419c81cc8087321c000810918e204f40f9804319151126602800919190d465f08bef17ba300c13281f30d6a0922070c09901c20c4e5fe80091909010e1fa8313008601ba09bc00918c5038604c813701c202d424643318cae18ba070c09901c20c9e5f9800918f1060631a85fa81c303840c0844903a200240dcc927037108f60f386e4830306c404c8c051802060411bc91d17c9038e099831d064e071a070c0e101c604be0048c7681c702645f740e1846e04dc04c800108d2123427f8005001231a46438bab191a0c0420c80e1191616dc19882a908de11e41398351191d03866468c870132000433485470a92323c071865701de) (q (ReplayFast.packedGroup 6 0xa023c0ff016a0dcc1b08023042a00c4267800307760ef402384451449011e02288e113ed01160b9816d02de011c2908065116a01143ea406580ca01a442d40318ab6158c27a8b2b006205b40b880ff016a05340798273099e05cc3c88e2f010900c60a6801501fe008c0f289f5006215ca0f2c0ff004605a60048a42829b053407f8015004615b41b98361083608540f28168846b11bc07a41e5829a133c0b9816f03ca0ecc1e3804700c227f20f2c4cf1c5105a607f8023142202d40b68171141203cc0038273022f01344ea40ff960e019e2b6856900ce05341d081010c99039e0038a4881a712cc4eb40cf800e290a04ac17302da05c4079802704e61bca033ca4904860da41b782710ac615a42338b3102de05c40338aad04ca11643ed80bd0f3d019e598806704ca2d1a033c24306d20dbc13885630ad2119c0338459168d019e0b6816f0fb620dc08b824a809b05cc0b886f3004d01260b681710e41011e0b9816d012a011c024804d0e7201ac3a3404982e605b40b7873100d61cba023c16d02de012403380470f65025604a804702d102560b9816f0e96013439a4015812a033c00a81770f950056069855b0ada1044067801506d2158c1b980e703ca08d421140cf86e60d842ad856d01a6103c067821b012a15dc2b483a901fe1c4c13340ff812a15dc2b680d30ab6103c067856d06e617142b483a90ab6103c51089d5145228c45168a1d072e2042067c17302da0da41b980cf0101034e1b4836101a60bfc007801501fe12541c883e3099e0ed459540ff8c1a034e04a8015053e1d4200ac0d3012a15dc2e38023002a03fc341419f8cfa277a07fc0ff002a171c0cf80950aee15a42b6856305ba11b4392850507c6133c1da8a211c5a2a7207fc0950b8e008c2c24015812a171c01185850b8e025401187190ad2156c254856d082215dc07f8575002a279c37d89d4802b15d40038015141115d623d848116f503fe4f28a1d16be293c5a980ff08fa15d238cc5c70ad2158c04a80230ab612a423681448e271c6459245c78b8e039a00ac0110029171e04a836f06c2171c38982ad03251c4e30680950b8e156c2b6814d08222c942bb814d0ad215b41d4871904ce286a33ec00513ed171e38983610b8e000404a836f0e4e0ab404a85770c1a053433e472782da05c407985858b0a001c51e471383ce171c0e58713036e2992389c00102da05c407a846f012a15dc38989d507060e5c51447138aee1bec1c189e7072e2d9a2e3c36f06c203341568751012912ce00489d081a71c4c07340958966039c00080950ab60da42b6837306c207942e38df301a610442d74721854203ca38ccb37072e2782379c195030d17265638ab515a6023457044b3812a072c2e484b3036e07bc0fb8ad889670dcc1b082170ab615b4207816f02e22bc457c8aed148a0fb425987d7017a1e6a2e4c17302da156c2b6840f06e60d8410b80850b92284233eca4f000e27922e4ca310b6a2852211c6e1084505a60b6816f0fae01943de4127816e05a204ac17302da0da41b9836103ca025401887190f2d02561b4837303ca1e540bb836101a60da41b981e5012a05c40b9802700022cac2ee85690ada158c0bd812708da1bcc2e3825904b616b42f885c9089e2ba45a58b3b03da2cc204ac36906e607942b68361012a039c01880d30b8e16bc1f18b2b06d20d8417f867c812b02540e58af916320aac55445dd8ab60da42b183610bb91c7e1b4837303c91c660b9816d081a0202093c5690ab605cc2b6817101ce05dc01880270826049a2eec30309f2003a04ac5dd012a1c4e1b98369019f00c40f240958396025406745dd839602541b983610b22085c0b9816d00fe033e50a85b5142102561b983610b22085c2ad856d00c6104c06785590bba025454a8b2b09be2cc2326ca49000e2782306c55b0ac61c4a073c36906e61e540f240cf8ada164430680e7019d18362ad856d0b22018c209837306c2085c0b68171029a05a407982730bba02542598189158e2b2c26f8a8a8bbb156c2b184f482d3156c1b4856306c202d432640cf86c2156c2c88667096615b4031841306e6085c2b4836f02da05c415881690f3620bc47488cb019e2a0c2ee860d11cd12ce1b7836906e60d84259416986de0d84158817302da0fcc0b48b6d0ece2332259c1f703f22ada04ac17302da12cc04a471389ea1c2a326c2ff0c991c462b6856307b1099e0b9816d04cd1c3e20382168847003c1b483610605099e13384230e9e01ac39e442382e605b4211470b86d20d8417f800e8cfb19f4007470783460642382c4c102211be614f86ee8def190c32384e70a321412377c1910462064a100c1a70402063a376c203031e08fc2d746eb85a60d4a260c4c1098e1132373c4bd1bbd12ee25d851906c51b8601a84f88b770d2407b815a8b2b0d1c2dd40af887602ba19fc2c9067d153e16485ed0a9e391a0efc0330b2a077a36fc2110e4100de01b80ed00051a6610586988d9f1b3c36bc6d709be13846d646d79b72138c6d046cf9a26341c26e8d048a0b02e4227433986721412366c26d051e0d4a365c0b909320a8407d46c39bf2206c49140dd88fa037235ccd371a7e116463846b7851a0b4c07944a5894e129425e838c8d6b0004723424183b6071a057c241015d1ac617c82fd0cc5182e264860a8a0b) (ReplayFast.packedGroup 6 0x16ca2c4c58918b516a613f82811959165664581f118ed16260f88c3a8b0b31e422c8d708b070744603457f992e09fc653457798f6001c5dd41618a7a0582290c62d0a6e18a2064c0b90542014c24c80c90bf50ee61dc829f0a4112a629984a90aba13e20f2c02303ca0cba2bac2a50526033a2b9c1f90d4115b627883be8ad300ec24a817302920d8c27285e286c712542008363071d158e1e6847282bb16dc2c44083819e059c0d5817c810302040ae80828ab73364668854f88b2319229cc66b0ee1074e33581d28a6b01841184317862e357a298c0b7053a148412c44a38aae1594251435386a614862178df884f709ec188442f8dde064c1688340807300e40b7406f87c601ba204c0b70912042c07b433988120ce203bc42f00ed145e13e8e1a89ef197c152865a883f394c0dd435b8d2e0642108c2110a120d2c0c9431d899e218218dc1930036196a032c1f103760b740324231846239345d542318012001c5d3421785620684067418b855a0d6c13841439792001c642401b898e0d3c20f801b0406033c1a0831b0286062c0be41438036107c1a784c70406033c18d8341111e0c7417a82130b520b74324835304b200042c181430d9e18846e48c091c1e36b200dc34f098e006c33286090cc2155430785b88037107c1a782170036188c11886f909eb0644232817c883f0d3c263841f003613d413780cf09ee097414f851f0cc1144662c8c5f18a607b462a450f87e60c4227bc2510ddd13d612b825b03160a0a20fc34f098e080c067826f09ea0c2412b818b0506059c20f44f5869e131c10180cf04de16a412b825b03161174141839102ce13d2097c12f17dd13d612d80210991107e2d489230cae0c2420f8659004212941c884c997f20e9e0048c8080370d3c263822f019e0ca40b383150036095c14f83a70c5a198210bc2f505fa033c10b84c785161c1a15ac5650569031e01c80c6897712540424153892a128204ec09d0d56054a0bac03502e906be18c81ae896700d40b744ab84ca23c2241c705098e12bc375414387820f1421985110b56050c32e862509ed11de17e83a384b60e8c12e407780ee12aa233c5ff0afd04a6201812887470b2435983a30d7a006a232c24f1255118614982a502cd10ae68a803517cd108e01d816e883700b401384390741103e16e86fe80cf1264033847e87fb125c042c08508a1039e1c887a901cd0f66278844e842b0b1410a8504877b16cc1c8864912790eee340809c87530bec317834b04b90dde1ad836704350dd629a841286e70d3c33143719b3e0bac6a9436f8a72057a1b6c5170862034a1b5c49108a10d0618c8341019d0da6310885703750d8e264842b01a50d865dc83599ae60cfe1cb8d6c86730fec06943378b76057a18bcd5708b231da187cdb11b8a1164644404f809e009a00cc0f501f6131c00c43078a7214fc16242ff8b6e16720d4c1a70352033a16cc3ed09ad0ade21584370f15099e12e82590a620c64067400f801e165211ac00f0d3108b600784ba842b003c19c41e5801e153a0d7c00f067d067e00783588307003c1fe4175801e0ada0b9c00f08c105c6007836c82df003c18b416d801e11da0b4c00f06ed0506007814082cf003c3a2414d801e1d820a3c00f0b8104a600786a6824f003c0b3401b801e006a08bc00f06e90406007837081ff003c1b540e7801e1dfa069c00f06c5033e0078306812b09dc12d4085801e0e4429a87a9089a14ac187407f8c661744116861a80d313140a3860f052a03da033c2a70322016e2fc82d9098a183a029c2a104b9013601c80528093003c2878465092a1ea43578390803f03d400cc2cd0229005609487de801f005450d800f1529005602489f9002a1c44524800700322782007c04913f2003c09e8a4900c605cc0b6816f06e60d840b8800713c238ec2bb8ae9042a2afc0f787b5017a1df200ac17302de0054024801f13f10056026817302de018402d8033002901966ff825c809b27e4024c0091491011e17483ce801f003c535404585fa0972011c2fd1bf1003e07f80b502da05c403280e701fe02d400780030066034c07f8023009a05a44fa403187e61dea007c067001e008c583400f808e0054093817302da05bc2b6856302e2003c0798101004e03d413986e7032a01a4001804907b201840188063007900c60b9816d06e60d8450d80850bba079c10b859103061722007c047002a049c018800f06de05b41b98171008a03cc127833680d3019c1b78373157202540d74047808a02d40118031001e05b40b880f3049e011c01a806906de0da41b981af0ec501a60188069077e01140b68171016a03d42b4856d1bbe0402034c047006a15b42b183e0808f37d4022c70b006305cc0b6837306c203fc0118031008a00e403f870f0101011607f8031008e13c405a836106d20c0c12e8273008a01a4241811680d3011c07f80b5008a00c4278836106d20c0c12e827300d2000c01a88e1033d01a602280ff008e00c427880b506c20da4181825d04e60132022c0ff008e008c01884f106c20da4181892306e6085450880cf13ba37d40b98171006a0eec1de802713ea05d4022404782e205b407f80b5046a03fc0b8816d016a011c032c27301e5011e07f8031016a1c6c38f80ff016a0dcc1b08023042a00c40238a1113ea211405a80450776))) (q (q (ReplayFast.packedGroup 6 0x158a070c461032102260d982cf0332353c0448d2d00f2039a044c1b30332353c1aa8d731aea00846b6800104ae35bc0448c41006e35dc2db80e103ce07142fb81dd03ae04cc5f9843f07ba1cb420540e1836606646a780211ada022462080371aee35d41678d73019a0d54188800700120f8c5dc8bf3013e0202044c1b3059e06646a78355000204f40048bf303ba1bfc0e2808901c1095e0d981991a9e35c416780211ada00040a3816909d215a46bb8c410ae635ea0d9cd731aea00846b68001036634b44058d6f028e05a41f18d77062213a40fc8c40836700846b682571882039c0d9880b01bd06ce000814702d20f8c4a885cd03ce07dc26881b281cf31040108d6d0002039c6a7812b03e6079c6bb860907c60fcc0a38d6e84af00846b684e9101635ba0ccc2cf0332039c6964199859e03341aa8d751ae62c2458280211ada000412b8c41027a07bc0c28d6f028e05a41f18608830b07bc0c281bb000e00240cb819905be0b8c039806d0cf60f9c1dd4257804235b42748d6f10160d540108d6d000e00245dc8bf3013e1a940408d7707c607c418840e7804235b400080e71ade051c0b484e907c635dc62081f70c11039e0108d6d101603340108d6d06aa35c40038bb9034a1b940c881e7037606dc33f82dd039635f40be86d9031609dc138849508be039c31f84e70c5902260448560828300840a04247800e2ec20d9cd4f016a32d20c0c007175105066b680b91b250076010800119020074647805718f20d3405c8c690282320c0a3816909d20f8c6458c11027a16c463885eb0b1e064a0a0c0211902015c634880b06a9015e00e8c8f0042320402b8c8b028231dc0c083ff190a1254634821f05d2304408d83d483030084640800100ae322c0b48c8303020e441f1877b18d106060108c81003a323c12185c282830084640801d191e015c64581f318e2060424f8140830306040108c810002015c645816919060e441f181b309ae32420d9c057191607cc638801d191e391413982a88303015c64581f318e20cac1ff405780ae31c42c8801d191e00846408181190a156424a87a9036631dc03c856906ea1d4c20984fd089506ce02b824718e106060108c81003a323c02b8c7100fa090c21e80ba80af015c63441418656319202bc05718ee00040a083ff04fa0b6c3644141803a323c12180211902170c0108c8107220f8c00e8c8f1016320c2748c111c2e07e4139818080af118c634401d803a05046388057036631da02bc01d00ae322c0a08c71000209fc23a81cb00ba07746448bdd0ac6081c64141e1901631a20a0cc6903c20ffc0108c8104ae31dc000812b03ce015c645801d0bb2202c641814707c6163435f8c9106760b7417b824d04e6050219dc1c70c5e18a4289879c83c30084640825718ee01e460880010256079c00e828106f1015e0f08c7100ae31dc12bc01d048f028463441e180ae31dc00e81b3924e382a02bc001003a07cc638827f0d0d007600e8c7918d20d541a680211902000440580571906133c27083c3192206cc12b862d064a147200ec355069a11f463c827304aa0784645801d0da632420f0cc6906aa0d3423e8021190200040b4833a83670b7463c8c6906aa0d340108c8100020bf463b81b3191605a44058c828367142c0dd8e3d18e1038600080e0829709f42dc412d800e2ed202ec12d048e356402e854a80c7321c0048bfe80bb00846ca80b91a12321c6d781e1000e00245e58bff00ba315c274869d1b460f1c1fb405d817236bc6438dbd08b20c341238d5900122ffc0f0812d1a120bbc6e080b519a600846ca800100c604f40a58821036601746d1814702d20f8c2c4405d80ba0fda0f0c2471ab204b468482ef1b82321c16e817b04ae078469c8e19051600240b38bfe83c304b416e8c870172091c6ac8d0902f6095c0e582ef1b8236bc05a8cd3004236540bf800700122f2c5ff81e11b7a0c3422c85b51b761a9462b814b07ca07bc09e8830848f04b416e8001038e18ac643412d8c46334c0968daf017235cc643860f0c1a091c69c462b801207745ff460d825a36bc64380b90c1904b60108d95025a21f46d1460d9ae605ac00381a5179504b66438d09004236542748c57028e0f8c0968dbb0c46334c0038bcb0c1a079c0fc86e51a7104b668480211b2a00040b48da30c46334c26f8e2d024a315c09d80ed081a04b46ac4623816a321c6b9824b0c1f09946de448b8916051a306c71518ad16260d8840103760ba430444018bba1624066802101720c342f1860d1b2a315c6de8c87028e04f422c8401000e048c0ad8bcb1b7e20c431582188c1b183438a8c5a8c1b0c4438a8c588c1335dc2fccd73062235d22f1cdaf1b660c446d845898b1217341e085dd9a1a342c1888d088b9b0d442e6831112a117366b980b519a516266ae8d5b062235622a3c2cf1c120ffa1e0c2e90375051e1c6800107220f140a383c0810300041c88547010115462178589186510be2a881ef03ee34f21a4c42f04b903ae1a480ea8b9308bc11980588aff17242bf42178596085a0c5c2c903150cfe19f8bb88b9303342e64569880615a22e3c0b50d6d090617982408b8b10341c645c1816e0ff21b6c4c306d9014e05a805287530ea431a45bb9a6a07cc6aa45b98502350210ec21904660edc10e453d8a7614f42d9442d885a) (ReplayFast.packedGroup 6 0xf8c02b8123002a0aa4000831103ce07dc095818f03261b9465a819504e62ed409e857d002e035a0ccc0570246006c00a82a90002202c6678da502ba079c0fb812b1aa9015e091801b003a202c0cc80571b49066609180b50112028400d8001028e0f8c0cc8dc50622079c0fec12b1abd066600d8123016a022400e807d04ca11640cc876b1b8d073e132876a82bb0c441bc83e304e60e340c883930f11048e0918d3f00ba005415481cf03f2048c0ae8089016a006c2c88dc519b216dc13d813d04320c441f1838d072215ac2b38834839f343c091c15d003a116409181cf1a16022400e8459039e005415481f9003616444058da5028e0f8c1a8827b0801073e00a82a900361104237839107c6136402e4123803a048c0e4c00917d5048e0ae8089016a32a400e845902463504671801b1016053c69a8007099e2ecc22f817082bb00740968dc51a7e006c00a82a903f20a2432a80ed19b2202c02e831107c6051c1f78daa825b220c139845904ca053c22084cf08de092c2eb85d505ba18c430b85fd0bbe073a026c0890142038a018c68f0321006e0108d9b00ba005415480211a06007400080311b2205746cb40158042005400d8d9b009a340c265801c809b008400d804d00f2354c0a080a11a05021e0038bc4803701340438089003a01e400d8247014204b2043c0150486021c084880b059d03e644e8db2810f0134040801d0172006c0438d111a0e252468740878172005440581428103131c05c85eb0635006e02680790036356c68580a1011202e416d8db08037017400e801b1a1e0204044804d00f202846af4081802a343c05c880b1b69006e00a804d0402021c1d686e5034a083c0c880810172131c00d828304aa033c0e58167065218a436780f9029e341a07cc01501f2202c2b18bfc81f3013403c8d5d011e373a040c04d032209cc4418088809b013401080011a6634fc69d805d010234dc05c80b70112338c00e8ca9000e2ecc07c8d3d1c12220c16e82e9029634942ac8343039103e667180f90d4a0aac0e88bea81030134671804d002a00844058d32809b0134010808105ee02dc0fe82f11a1e3364174846304fa1e9c7058d9b1ba6372c6e885c5081a08ea0fec2f703fa020405b8cd90656357a0fec01d010217bc17b801d0102099405b805d009a00541d6802100023334279803705c2335c2db8e0905ba072437f81c703fa0f745f0817b0cf20f3447e42f7810201740268015004200046c98db51b620bc46ab8037065636cc2a382dd0dfe071c5fe81cb0ac50bc604f827d05c7220c00e409f88520ba42a34081809a02240a08355016a02e41718d57009a36c400a800902862ff404f86a5010236cc1f181f103690b8e02680b900020904004814317fa027c0ee805885c336c405b8cd48587002400e404d802a00840268d9710160b0a16dc80b00290b0e685804d80420134681804d01da033402e8d0f002a10f41d68001003a02ec0a784590d9e1104237821f072234341f1831103ce07c47238cec81db042407180ed19b200742a7888304ca12ac22082730baa336c23782c281db343c00e82650956220c22c85d51a2209cc2fe84d481c70084681404d803a005426f814f0042202c6cd4015809a13a40768da7002a022406f80b9003a36846d28da900ba11642db8441024611bc6d5838f05c20e4202bc19908b236a200ac057009a13a468280ed1b4e00046d28da900ba09942db82db1a6a118c6aa8883049609f413f82dd199e36ac37f81c9038e0fbc5fd80e30ade05ec00a42db809a13a46828079057702846aa40ed809a13a40768d551a0a0aec17480871a6a247c6d585bd0d92333a15dc04d09d2171410f84bd081a022405a8081003a10e41d5809f08e1013601080011b22366c6cb8d951a060aec0a0801d02ba366402684cf029d05762db814f099e13841e183c51b3e0f1c1f1815d1236166a15dc0211a06015c6cd82bb123a354a15dcd9b1c120b7400486ff17f103e607c80ed1a490aa60108c5100020aa405c8c25003a315402e8c5d18b20aec16d8c53028e05a41f18c5b0622079c2a8814f1c8e138463042db8552008416d8c5085770aa400e80b918aa317422c8c5900ba30940108c510002066462d81691016314a154c05d184a022415d8c5318ba0aa461d82df85d2382400e42bb85760b7c62d42bb98b20aec61d82e31866118c61242e38142309215dc5b70042314400082bb186604ac0f3859f05fe0f8c324838d072615f40ca819104e6093416e81c70396162c31886150c523182154c08900423144000814702d20f8c62d8c5905c60aa460d8089065630ca171cc5d016e3154612801d0dd2099422c814f1c1219c463042df80423144000816918a60b7c61d81f318660aee0108c510656306c05b82ba85bf0084628800102d2314c62e8c2505d2202c050824d186609f42a342db81720aee612880b18a90aa6178812a84f704f4044848b003a002421e8001101609ea129c00104820074010800700122f145fc81dd0dfe071412982bb046906ce00e80b90002090413d8169180607740d9427b9b522fec22c81dd0bda095e3678442843b022400e80b9000205046da8db302d200245fe81dd0dfe17b416e86cf10c236e20d9c001038a087402c4199888211bc1c7839107260f8c13d857c8113022467b40e783a2)) (q (ReplayFast.packedGroup 6 0x6c6d3814707c61002026c06b011203b4026805701de02d4040812b003a002407c412b802a0aa4044801d003600846cc8d030256094c6a9412b827a07bc6cd814f0376259c26784e105ba36741988d9e8213000468281691a1903e600d8015000203e40b481b31ab903e600d801503663552076c01d00ae00840768d0309be071a076c06b011200741d68057003603b40848d0f1a1a11640a784410d9e11bc23e8d110a4e0954722406b80d603be0268ce3009a00846998001003634f40b48d3501db202c02b406b80d609f400a82a904920cac4708d5f04ca0072035c05701da015c00d802100d6020400e80ef1b32365c6cd83010956367c6ce80f9024709cc44140f982723912077c01d002a006c0778dcb0956373424f80f904e608ac26a40f98036220c6e540ef803a00040b48da90dd212ac6d68dab018b127c04d8e450a5e0a5433b4081803600840008ccd19ae05a4667406b80ae008400e84df1016071a02bc04d1a6e015c6da82f11aae0cac1ff854700120b7437f8bfc80af013469b82cf002a0aa4683813d0042364c1aa8001003636cc0b48da116662cbc6d8821d030a355a026c04d00ae01ac04080c50322050c0bc8177111d0316044801d0516094414b81430012223c0b38bfc8103022400e80b5003602044a881090806333c05dc4df070902060448081003a02ec20180c51a2236ac071c4cb1ba1031623e86c7088a36a426f8d0e81770054154801d003634346e6813d08fa031406c406b80d6033412180ba81bb11f4140824901961102035c057009a006c0358097003a0374071801b025a372a071c17f0806202c09140dd9b6607cc279409799da07cc686406b80ae013403580a11a1610a464e801b00fa343468884031a0a135c0f68d1280af015c07180df0042333405a8089003a24746cd40578042006c6cc8d9301be015c04480971b3a366c00e8265038e1b1c0de84cf08de00246cf81fd06ae2fe204bc057011200841eb8d9a80af008400e8d9b0d8e11f40408d9c809b015c0f3809701be037405a804c81bb008400d8d990b66140c06f819304e618e400a82a9199a03bc044829f1a0604f406e40ef8042006c6cc827304860ab432b80931b3d025e02b81e70326006c1c8846f01de025c0958db2812f16cc29e85f1094901ae1f1805703ce064c00d8021012e022405a806b12a233342d9838d0722057422e406b87c6015c0f38193002a0aa4035809701120a7c05a8273003603741c88147094a14f407c8da681bb00840a080dd1b39025e010801b031e066400e8265012d06666e585af047e1cb46cd4097832609cc12440578036008402b80971b320e44237812b8256007207cc021003603e46cc409780ae066404b424785d238b20ccc0cd004200040cc846f08fa0e446ce81fd048e0f120fec0211b2209ac6cf84dd03f909ae0108e45103e09cc044824d05ba0cc4123c4cf03fb00740e3c14f1b35035e1c68391097a035c25282b7075d0666010801d0d8e366c1c88147004206641c68d91094e1b546cf881f0175066625e819909460e820ccc01d02ba111422084591b5213746e9415d897a035c252881f0b8504ae3638dca812f015c0bf801b012e037c1c8814708de048c09581f3114904ae37e8cec8247006c2dd8da681bf006c0108d9903e6354a04bc021012e048c06f8ccd016a028404440df8246051c1e080de82470664071409780ae025c071838d07220e4c091807d01de34440c8819508ce343a091c057012e327206bc557075d025e01080a1011202d44058ccc80af341c0108d930002006c6d9816903e6355c1c8846f071a0e4c6da805705ba0bbc6dc8527012e36da02bc01b1b6607cc0dd8d568037035c044801b0172015c6da40d780ae006c6da805d002a0aa402b80d71b8a02dc095812302ba1364654415d802a0aa402b80d7051234fa06bc05d00ae005415480011b8a035c0958057002a0aa41f183f3028e36a2095c0570042366a02bc01b002a0aa40108057025605046c98d33016e0a24666412b80ae048c00d8591002a0aa40958089017234dc0fc85e28257015c00d8015055204ac214828919c504ae02b8591002a0aa4000812b03ce07e421781c503ba0b0c5f5412b80ae048c00d812b05c20c4402e412b802a0aa402b87150247006c00a82a907c60fcc1c881471a6a36840fc80b9016e12540448ccf0296062202bc01b0b2200541548001025602240a080b900ae048a095c12b00ba007413280b70486164400a82a9004205746818ccd1b2e04f42db891d1aa6134414381e7040a0c443d183f3107609ac6c8415d82ba01741f1801d04ca1644000824904e6092c0c9819105ba079c0bb83110bba071c0508d5a82bb04ac02e801d04ca02dc00a82a9071a0e442ac839308de092413980970326336c6888dc703ce0572091c1230bc504ae00d805d1b6216dc0008015055200846c980570486164426680bb071a051c1f7856b1b4236dc30583f30bfe2682091c3e307e6051c6d0405783ce07dc0958d568037000400a82a90246015c0fe801b00ba0c4468541fd83ce07dc0958cec8037015c00d801505520f8c1f98199828e341202bc05700b9035e18881e703ee07f202bc01b0332051c1f18057002a0aa4091800101ae335409e82470b1e04aa123c015055216446ad81f70b11035e00d8199028e) (ReplayFast.packedGroup 6 0x113415b80190fce0d741b743ab8066079216dc12b05b50e8e00c844c874312547248153089a15941ba84b4873f195c216860480d3126423f80690a5d0e76295839c8093392424a845f009211321cec085091e0b32198c65706620e6e31485130c8d0e3e1348bfa870b08d40e14379817211da01cc01500710dce00a84b286db340c1b1c16d1a190d5e1cf80fe86ab11bc1c5435183a238da1a6c19b056505be00a816e86930054211410b82160ada1a2c0151c250d0e00a847682e300544164029805208c20b0c015012104a61ec860709e205c472481610a3218b409486268677302c0048c9286730e5c2e94337802a1142195c48111810ca601980ec863b0bac20f809286372184685431988fa1b52183cca71942230465242f985f233d217fc0a90a890be667888c119e50bde090832f08ca008a0dac3eb03690bd629b82208193126406442f188f21b52171c3eb03e206ec1da86190b410b860198df485bf309c6f98be68307060c1c742db85fa027c36142d788de0a1a150c015008903de07986a301ed0a5614e815881930b140a280c905421b2c72282948307060c1c642d581720ff2169c5010a990b3e24b821e859b034c19c839d0719069e32b852f098a088209fc0a7034e009a014c13f0051060e2428182858713742718cfa856f0cdc07a42a9873a034a14ac3070a9908862f982210bf50a3600a8df2850f005404242838172021213dc4c3097a051200fc01f01f509ae05c83a284ab09546a883c919dd0956135825505de360a135ccf905d634820a4c3630291099e21883a084ab0bb41748d6a8333005438d41718aa6155c2aa85330a7605c40cc423f87f6005404f823f1bf2248c36186ed0592094e18480ce847f0fec31285ab086e0e320b0c31f02c223fa094c129047d094614288e0848f12bc3758110847f12540b0422b87ea0e0210ecbe1000a2eba0bbc007191d05b60b68176830306046084215975e001c632420d85ba09740ff4177868a04a40bb846f04161ebc20c420b97ca002463441fd84ba0c6412c415d83a20aaa094c1290416100c0ae838d0aae05dc20184370b5e16ac1c8849506e505760fe815d089d07f60ae84eb09ca0832094c17702da04a46ab8db11b722ff40fe8d06841b034c242844c8417100c1c68345091e111c1b683be83ff19440ff82ef05d633da0ffce5b19d907f61778164824b04f4177812483e72ea40028bd8838f31c46328bab190e323c0cd8df68367001c5e6419981a60f8429983be82ef100c1c68345097a05740bb83d9103215b20bbc403071a08ec1a2846f02da05a41898177180a1b1c5ee4177871a0e4c0048c8d0f0e321a0b4cc070012323a0aec00102d1056e5f78005176904e60d081a3019d04ce2338947118102be05c8038813f0bec6fc8923069609da015c0af010218440ad802b002a384c048817904da000c0e0802d04ba09cc1a382b1026a17041c883e3013e2fb45ed8e17181d02be234861102b60054048817b03860b7409c815c813f135c5fe402b813e06640948105002a384c0bc817b04de09b41ee81c302660c3432182f90a4605dc06780af0b7e00ac013839f0222034c24e84fe8333027c00a8085091e06142d985ad070e00ac3964185802a1ab4358825c82ef16b42d785410cc5027e00a820b03fe08340bb8185013e0a342e3868501ed061613780ce82ef005413682b1068209720adcc0502ee005412d82dd08d22f940ad8bfb00760c7410a4177802a096c16e846917ca2ff4270815d90c230120adc4e310c104e66048be509c62fea086c64b05fd0206040828b01be005407686e5034a04e40ad826f001e04320adc88f062a096a0a3c03b04290506271862082731b940d2802c825b1264250412b802a12ea016c02d004e01d4119839a824302e437b8325110d042619884db05ea1bda07cca5102262382077c3ed1c0103b600a800281bf0a7404040d98692096205ec03303ba173a04fc015059a0b4c12c40978d661c8c16e84cf1c59022614f80818dde005413382d104b101ae44382590516033a02ec2ef079d016e177886080af099422c888305aa1b1a026c56702b6150c1c8404385ae1c22018c0311b1e138c6c2403189be13846c6401d849209cc0c9819103ce06540908310803719b422140158062013405c8089016e0054154801b008600746af88e104fa3362021c0311a1d0076018801b1a7e357c00a82a9009a00c400e80b9011202dc1748cd9027a091c08f84cf017a1e8406c8273050211bc0c88dd100b6112a00dc0430062006c6e581f31a7d010e02680b901120cac0188043009900c602680b70062015c65a80b901120074704840f091900c602b804d0172022400d803119da025c1958ce28063013405c8089003a17bc02680b901120074132824b00ae01ac02680b901120b74176808104e601740184081809a02e4171808880d7008406f8d328063006c0008d3d0062357202ec28104e601740f98d630af2358202ec2731a8615e40a5405780ae013405c8089003a006c010805d1a1a340c132824b11060bac13982811a2615e4688405d809a02e416f808880af013405c8089087a027a026c05d00360054154800100ae01ac04480b5003a03bc07680810256042409e804d03de03e40b48da9029e06ec4b384cf0d9e0b741988daa81f3005415481ef0362)))) (q (q (ReplayFast.packedGroup 6 0x236446485e111a1034e0668029002205b421181ff086e0f3c05140c1892a05ca056c2190aa2176423a846519c6194c676402980560046008802918a501fe63e800917ed013652a8bc68053004402680291b56125400a8e49099e11342298dad1b4a01fc6d4404d802200a402683fd1b55013600880291b5600541d0402981a600442ec80ff018202e416a8125025203f4242848f009a06143548387048e38c401980ad005104a609480f9050a32da094c8e11aa9049600880c101a605fc2ec82d5013e1b0c16e82db14a23552060c0ff00220304069817f0bb217041578011002a0a14682845d027a00542ec8da31b5204942ff846f10860ccc22640ff81fe034c0088da31b4e36b40fc810d1b4903fe069801101fe100c6678da70bb2142c17b8d5481ff034c0088d6f0caa369a069c0d3002204ac6d540d3802203fc69a801105060d4c237827301a503fe00880150b8202142378d6f01fe333a092cd6f01ff368c3c78da881b3005430340d39b4623046d440c182da1704667406d85d60f3a027c37f01a5012613e86410d920bb41038c20808712547248569089a13ac1ef8389096a03fa015c43d002a04a200cc04301810046008801901720eb416a804f0462012420c848d010238c4042846f00b600ac01e405b8012321c6388169050a0f9a027c01905aa00441d68231010238c416d803c809b157c27d84f90a09004600c80b90022125472487030561004600c804d03020eb416a82150022013c02d80fd08de0ae410a81c7000e2f4c5e881011795016e15c82db013e10dc71986c2809f02e406c84c7052e0bcc1298413086e0fec2718124802300641d683e1009a028c0c0801107f6104c27185968023013c026801907560ae42a8801905aa08540c08413027a0ffc0368011179d013e02680190172060414180d9098e11bc139829705e60984051843709a60f92026c01905aa013400c80b9097609a41d6804f01fa11bc02d8ca9183602e407c8cb480b7072402d8c5f1866315c14283f68393338c6878d091a22040614288c080b7016c6a08dd50872358202dc13d0c06350c69f8d251a76138c02d40fd858a0b4c0a2404f81720a0c06c84c7034a1b9414b813502ce05f4013826f001d013600c80b90976000c1848403009a08fc04f83d7009e09b40bc8701019d013e12c8217009e05f2026c019017212ec201804d0a0a0b142b884fb0a02098c1d4404d80320eb40268565090a09ec1ba838a809b091c17f8100803304ac0268019188231e46bd800917e60ca42338d4f1a5a09442e08cbe809b013407e85c1091905ae0048c8a81fb013400c80cd084603f408bc1c918e101360b5801908ce0ca402685910b8200540768287073a123c2af84e7022e08b431682dd08da335465a808d19b511b60a589191a8235844708c5e809b00642338329009a170460d8cb519b6194c65444678b82107a026c0cd08460abc10c8551009a119c23644759af633dc6bb8d2d050a19a2236cc5f184a30ec48f8c3288cf052c2328ced11c2338a232c14b027a20a222ec5670972114200cc16b046208e400c821508260ca421b891702ed006605b8018889735646af878f1ac1111e01985a682d704ac0b544379c962ed20b5c5c102d510be0048bee82d705ac60d816b085e108c6198c4104fa31843d38c2488632f640048c108847107c211442f830205ae0b5842f197d04de09b8bde885f05ac2178431083e32a466d8329086e194c65e44378c02176c64c443182d61232217c21502d705ac2178431083e34b46be84371af510e60f7867e886f0a146b98cf709c635e440388c0886305ac193442f82d608e2216cbc3000e31fa11ccbb9000e31e2106ce39177105ae0b5817f055e10b407e827d002a09a4106824c81fb09f41438187049211bc0ca825f01b605f407e8238885b05ac21682f904fa10bc5eb8e0b11c20b7437f8bb6885f3754329842e885b05ac08d842d08622f4c70582dd0dfe2ed2218c007191e10be13e8e0b030e0b740cd86ff1ab110b60b5827d0f4e10a65d8800517c905ae0b58dd51b820a1c6e9846f0f1d107e0d286e501da06441a382ad0db2010c02742f997aa0014604416b883e0be42148d41034a064413987a702d510a62118d4085f30a043d3842919c605ae00a828704d211bc0b582f88853338c211c1a503ea1b941f88190883f107c0bbc17717a5107e14087a708270c2c5d8440b83fe0932201c0f10172125c05f80f5028a139c200c4c108d9054e25a815287ff0fcc2d843fd892a069a1fdcbd5000e3242179c163019e09bc179892284a721e412943f798be230462e43e7991a230464743e59b8e23046e243e181720e8211fc2d50172141411f8116856302e40a284b50941064e0ea82b08267064c0c78273032a04ca0b5c1a505d605aa0d3c1a7002a11321eec3e30fc104a60b68128829305b40a4439d80020e72034c0b700d10f661b385c884c7154c131406b98de01aa1ebc0b909050f5600a859886bb0d7427b43c985021e9a19ac4e30bcd098e289822d0a0909865e58007190d074e10f85b30a7a195c252419784fe092412688c10cde061c1318261066a14b40cb81d2878b37cc5f742cf9b0a33046bf82cf1b110f0e6f98bdc877f11e437e43bb88f211ec66d43af979a07b45e940a5814a009a1c7c38f1aa9006605f849709da) (q (ReplayFast.packedGroup 6 0x3b437281a50846064415e8273004e06fc02040278dca06940c8834704e603b4028803c804b026c2fa82a7004a19ca00ec01d004e35ba014c05d17f5007600e8029004e00546d28da9060236b401b8da700b60e3c02ec0091905016e00882e9123e06ec5288dab03ce314c062840d03a500de6d184631aaa384c629865509b20a246d583e307de333a00ec0271a6a00dc00e81a507b5007601b80271b46369c6d280ed0dca00740df887480a3059c020c155111d00de01382ba805300446d08027804e00440144027901601040138051002200dc2068d371b62355c1748e0b1b6e16f43528bfd1c1e035c36b4051808200446d980271a6e118c1a28d56804f1b940d280ed00ea064403d8027026a0e42024c45f09360b3400886e5034a01f443c8209032215d401e829308c204c44478341064a149c18685cb020a01442914041901601040088d708083202c02480111a6e004462a805b1b6e00446d7805d1b6601bc36b8db9076a01041f183ef19a101be0088527018a0b743648cd080bb00440fc850f1b61016e0088c550ca609fc6ab84470625012640586e5034a079c0088daf1b623154287835b1b6608246ab4029901635c2008c5c10256004200cc57503520642008c011003202e46f98169012e012402e817f0022006405c8029105a03f46d48ccf1b4611bc0804049812e0eb402e817f0022006405c8df31c2600a407e846f0092337465a8c9d17c2319427182ef1c4501266f9809302fe016c02483c48053006400880b91be60c247098085005212142738121048e18b417d819304b209b406781ab0149017600c805d00dd02b62718e0e80df01bc008409780220064037c0b91be608c202ec011003202e46f980810032004405c8df3022d01265f0850b1805006600c834500210066008843d06f601242c8816d00ba00641678cc9196601bc665843d0b2200441bd816d059e103404b8c9a80df16440468cc480330064024805d00dd025e17784e306d101be6bd806f0022024e20682850c8a0ef2037c011043e11bc2e28393081a34bc3c38d3080bb0174024801900de004410f846f0126025c6538ce1123a319a04bc27f1c160ba41834093802209f410f846f049a0ba40e4406f8022087c23785c5072610340378cb119561e1c657406f8022350410f846f1a720a0412688c105d2339a02ec049196a004410f846f08950126024805d00220a3409b405d809235dc037805d0092142c6bd406f8092353a02ec049003234b2024c0190092017465c8cad19be247c651405d8092006402e8ca71962118c65d405d803232a413f87491969012600c80491aba017469185171a9501766ae85a90da2024c59f8dbb032e372a024c01900ba19040248d4d19d2247463a405d85ae112a024c50b122e338a020c27d0f4d00ae0d2841f0dca06440ea820f055900a6042848f090a00441548182803300540088df3010a006411880038dca069401680028023004401580b901e20124020802906c60042020c011008210940154041808200a402e806f183e304c610850b185901be0208029005602e40378c9701f23262037c02b00ba00a400880b90e36338c2b981688053004401580f1017200a4024c497017e03d40a284e5080100a6008805d009205b462d802b002202e4048801102da00ac014805d0092010405c871b083235741778a511a7901760148011005602e424a8e49028a13940a48152809300ac024801101721c6c21840498056004405c8091005201241fd805d086d01260088041005200ac05c871b0832017405c8419009209cc12c81fd04ba09b4181870506be0b040ca86bb1a49012670b8d271a5617946944041802200ac05c871b00770204118402b8b8200ac008816d007601bc02080491842307c6118c130c8230aa024c011005605b462d806f00220304020803b005601246188c4f067a30e2024c02b002201bc020803b0092305460b84b11bcd0126008804101821a4c0248c3280df01bc015801102da30ac037802b1846304c01d8c1f0022025c0248c2e812f01bc01d802b01fe308460f857f0e9101be015803b002205b40378c49189a30c448a8097189e311c325866f1895025e015801102da312407f8749187101be015806f002205b462d406f805600ec008806f05da025c60e8e0b1829025e1768919009230d2037c02b18c200ac008804386e610c201dc12b0056108c0f98199002100ae00880ad00763894015801106f60db40158011015a0104688804300de32a432a8cbe80df010c015857319c5010e0158011015a010407f803b06f6049c0cf81e707c6034c1b6402b802202b4020803b1c4a00aa020c015008500ae01580ad01fe00440b6811b1b9e34f466b8d771b9a0a14223813d05da062460181e7023e025c020806e823700ac05680ff023604946bd8cbf0ae634b2092c1251a820a2466d412585da0f247058ca88237350c6ea8cdd050a111c20c40ff86920042015c011015a00ec0b6802b0256049c0cf81e707c6034c6e78cd71b9a0f246bb40d381a61afc6df83111b8d034e6e083111b9102b606980ad005200440b6855103fe17040dd8cb481a704ac05680d3016e108c10a40d3825602b4008871b0b82108c10e40ad8256034c0568d611a82046c6bd40ad81a600440b680290aa203341578219060a02b40ff81510ace) (ReplayFast.packedGroup 6 0x3262c880250026008c6db808d1b6100960128d550046009405dcd570107357c63b84cb19d9017e0678083035605f418a8124804b017c01280af802a369c6d2812b03e21b8c6f98bfa804b017c01280ad802a32242ca808f0dc60f0a04fc0bb19390096056805f017200941cc8052804b005405c80090046027c6f98025015d027e5f284df013d02e668684cb1b9502be0bf8551031102b60118da100be005401183131be636cc6d88daf0b463152053c0a3069a321a02fc013002a0c2419882fb0056096414780cf00be06ac0be822f0249017e0098015061200ac12c827300be029c0568bc6814f029c056c007030e066c64340a797562f440a784df082500ae136802a8123038c688405985f60a64386402b8662093c25f40138056004c011801500b202440564059802a077401981df0dfe055402c81c504da029c1a040ad8d9e02bc221830f0c9e1064224814f190602b45ee40b588f205a2057cbfd1b42383c6d8409f8626110c222864f0ab611ec26484491016053c641402b802608c40ee8033048200541ea81c502aa0f640154013813e004c01183170886358c2708cec815302d438d409f8026012e0118d5680270054009871b0095023e07c8c1080bb00d46fa80f9183631743c08c508097004c0b88015013d00be0048c028053008c41680f918a9004e0098d630046355c18b82e71aa9004e00980a900b9004e014808f00ba012c64884dd007e004c26b841718d20bbc017867e8097012c4058d0e811f0174014808f015336a40258c82811f023c6408a4b148e3244646803f0152115422b84dd05c6004c26b841707d21b5437884790dba03c41e940a985ce3242047c04b1b36374c0038bd10026135c16c83c707c6317434e85071bf5012e22c802304ad00a602e802901522f7464880130096023c63440a988921164052c2e7083101760118da11b72341c19e805d1b65017e011814280b718cc065404f82a60daa017c1e9009e023a015c26d019d008e01580110992008c01584488047016c01580b9005e017c184847703ca0bf4011832f04da03ac1a580cf03ae06ac0e1802d046a1c1406482f680bf016c05c8e1300be32446088913190609ac0a382dd099e2184644405f80b602e4709802b014a002402f40a5875a03f423786fb0861017e5fd837900bd018e0528bc680bf2fec604826b028e0b7426788611801016e015812f00b600ac105405b80560044264802f00b6018c004802b0172017c0548c8280bf018c004802b00be322c1f5871708d1018e01580b900c62fec054c0af013f03e42184063805602e402f89331805017e0158591013e11a402f808d02d1017e05c83090d9a01a40d384910212033c38284e70356053202dc02b08320bbc05c806301f206ec21881e9011e20b407e846f07060e5402d80090096116c641405b97f6138c22d804f895a187a017c231005700bc05c81930056055417081dd006609bc0f2805900b603f402480a900be121c248804e805700ac05c8df30022354c0b98d548327064c0198e30832710dc015c02b005f02e438d402b832600bc05c8df3002200ac07c8c50805702e40158c5318b2317c499808c832702e46f98194805f1b3405c80c90e0a064c6f98011032a0c243cc808300b6033c0b38179014e00bc030827b04cd065605c80f9016731846298c59184a0bbc27180b308b5016e404805a810f021c64040498092004425480fc809314142808048832702e46f980b901f206020c1c183025d061620280c70e82133c277835706aa11120c1c469030a060c5ee4185801208dc602418383a206e20b9c913187505560ee803303be05f41db81c504b20b2c041875882a7155429982f4821f354c5288df318a104160878a5105d204120a4c7491aad05162db81f10b6a379c159859d03960b740ca864904ee05f209ecd6f02da35da095cd5501f2314a094c015025604a209bc82d1add04ae38d8d6e8253353c6ba8c4106a22fca093c0d1097d0496302839f03f5047e6ab85a51969046e32b839f0b660ad4208853b044104461cd862e821f359c6b48c3d0b463592082cd1b184e34642d18d1682030bac0b240498022012207fc3ad000503c6319886107660ed430d82e507960fa429c40eb85fa0252065c5ff12de032c2e840d789e2026a062c4811159026e32b809b089d030600a8912817f0fb438b40a5872e368a04dc4db0a320c7a04bcd9704ea3662049c0a117c902165fa800918f5017617784e300b901be037882c80f70fac38b406f842619d4203810f0b0e03aa02ec3dd06d1016e28d850480a3005449940498a0a1a2c162401b84ca116400d40418c660744045874c806f0fd4114402b817203e2013c01500c90096139839904b900761cb822a8007000c00e8cf6800700740018d04803311640e74003800600740088019004a1b3c0ff8d130636343a012c01919da00446838d0f1a160674688805718d100660088d0706522f9400c8d131a160f3400940198c2234241948be5152600546878d0b1c260f341d88c2507c60fcc1c681971a1a08ec6884003803a009c671845f002a00940158df304021a4400c83650222000a015c01d0056309468480ed0dca01240f3850f1a1900ae00e8d0a804f009c015801d19c500ae03c80151be603b437281a50056000c03d819101d20e42013c01d19c6))) (q (q (ReplayFast.packedGroup 6 0x6c146802480370004028800d17d20144000800d0035014600680511a6a01fc02f8bb319c60ba4155824d049624640e5827304be35040be81ad0cb612fc32481411a85014669a80511a7901fe003800d18e101e60508d0480cb34d401c8d4280bf017c032821500b23272032c001196901660d2835a808700440068d328067010c6204001801a0002018c0110086310a011c15f06de14fc19b400181da016403c816302c200cc05b8209040a06fc032802301720894447800102b2097c1398135017600c4124807e8177029c0524031849200c205cc0330461008e02c80b7040a019401981610045019602c8163098e019406740b780b200cc372823080af33045de8d871b1603146bf40318d8a0ed416180311a01009602b8d34802b0054012404f802a013a05ac01501ad02ce00a83a2815f005415b40ad802a03da00fc015003d01ae00a806a8153005438240a7802a1302052c0150941027e00a837e813b00542bd409b802a0c2204ac01518dd024600a844e811f005407a4073802a03ca038c64b0c3901a600a855d0b0101660d88058804f1554013405f801a32a202ec0210a21016600a8d2504d2045a02acd1f00b23472004c01519c6017c69b86b900122fac02a805c80bf045c0088d331be630cc489805d8e3634d2004c00918e10166140888280af03046194053834a0384447400f898e0694025826f0b960564263800f031d012e0d284c70322223c040829702cd010e0068c33008605640c04043808600346198c5d04e60a7414f8c5718360cac62f404380223142009c0b700261142010c01118a2008400a8933008500860108c5a8087010c62940218096010c0088021099e316462985911c1e2f6405e8c3b011a00bc62f402198ae3174010809b08a2317c23788c1115a09cc0ac8ba880970034619404590f21b7c06782910dbe04e40c8402f8236080c01781a3024d00be1ae81570053195c25f816702fa06bc13b4027816e1224085400182c606941ed80ed000200cc0fa82250dca064410281bf0382033c4478325125618b42fa8426804b122407a401b801231b2009c4ed056d00360068161001a0ca400d801300470dec014401b8046003401981dd00361bfc0e282dd03ce009400681dd0c7500960098c788047008c00d800d002a384c2648c8308d22f7405f8c108037006c011c1610019006e00d8da90026006c0068027004635ba00dc01b004e00bc006844700660774012402f802635e200dc02700360034009802f0046053c26f8cf6805f004c6b8802384ca008a013c471004e1122015cd6d01fe2ee2014c23100061322013c0090036004c5f98265062611642218e090ce2029200dc00d0652112400d8265049209fc13e8273046212340b480b7081204b2012c023048a1a7c31d4023881e092a00dc00d06520092006c01b002a003438d8182803700341d68013002a04dc094400d801a35540068c77001a008c00d8d5f1aae12ac02b8d608047003463b801b001a00ac6af8265049209f4008843d1aa613cc0b9401b801a004c6a7400d801a0df40098d6f001b008c01f801300520054013800d000637cc0178045002a043c6c98d9b19020b7400d8370808b01140f78e3711c2294471486fb07da222c72e888d04fa09e4174852500e201cc20e82230139011662b8c551822317400c805718bd00be0098c4103de23845288d6d04e638a437d83ed08de01cc09d811d01aa03ec64d40278052009c01581430302194c52882e9061631a45e8805717a500ae00a8df3004500a60118011002a37cc014802b005e314432988e114a2041413e82e9193e01a468f402f81823174612891d182100ae01180151be60044009802b04aa043a015c0c1016500a600a8df30022004c62080c11ad9009e0098238804b004c19340238026060c1934013802600941a18025005e009c0118317061a00ac014817f0886133c0638437058e08646ae8d5b0aa223ac6ac402f804e017a015c04b004f0164015802700520094009817f030a15440dd80530311009e0178059008a004c012802700ba023c22f8175025d023e013805f8046009409780a91aa600d408f405d886e009e013802f805202b2013c02700560094009802900ba117c0ba802e80bb01640128029001236646e58c030d8e00d423d8df519ad016601180291b6607c40a481bb00a70054089402b8052029c01480130146001c0d98145179500a60128015005231dc38d842e805300ac012816d00520054012882d011e011600a8025105a01740224029802a00a401240458892132405a86c68057004c0128657002a0254184805900560964147805f0e3608c2012c013004a019417e8111008a024402986670dea1482029c013004a0bf40328111008a1bfc02980150542096c147817902f6033c0e182330b9608c2048c06505fa005412d826d02f60e12022c34b069e1ad4022406584de076c3ba405985f60a6c12e4025804a355401180bb004b009402c80ae804b016401280231b4200546d48c83025636ac3638459101e11bc10f8d9080b3009406480650026005418480ad017207c46f380910d420b7404f825d00b2147a053c0a7175501960648023002a01946d940c9804a032400a801301f2032c00a80910012038c6028df318b9038e36384cb102e11bc612821f05bd032e64781ed1911) (ReplayFast.packedGroup 6 0x29c08a4031803e0dcc00e8591000200446cb8d9d1aa602346c8402780860a3400881a5083e064401380390835007e02180010022007c01881a503220cdc034841b01d2107c0324031807a01242498033003e0244021801d0dbe198c244846f008e01141b28001002213ec08a86a9082200c405682730815012600f8336808f007c19b801d042600f42498032807b010c00b80110aee010c00b801f085a005c023803d178203146634047802e00446618bbf06b2040a01ec0170bfe00f45d68cc5199622b431981ea807b005c008833f0205007e02980470086007400080ed003e016c01e82130c26143405981510a11007e021804700a6007c024405b84220072024c41f0091007e146801d008a1b7c0f1836f011e027400a888f003d014e023804308d6007400080110a66014c07686e1060a12a428a804503c600541964053808e004425480ed008e14cc00e80010dbe198c20a803c80a300f407640478086000427584e5008e01440d28199029a0644074806480a3011c237803103320be418e801a806300441d2800100860c1400e806f06c221e40cc80ab070609540188bbb17ea022c3ae404b8086012600b8238808f13ac00e806f008e02ec05740478086000400b819900ca0832019c01d042218da00ac01502f2064200ac043003a00440c582a302f200e402387cb0066106c0af80148067010c0c5801d02f21f2c01c82c904e20c9436081af04e60044019802104ee18b4009864909e211bc0438041818217a46d54033803a010c0c58179031e1f2c02382c904e20c8c192832104e61b0412f86ad0092010435485ab087610cc0308249006501061f1807700821a6c19b40418022108429a40338002353c5dc8d7517e635e401980411af9012600882491ad9011e2aa84930149010e021804b0a620ee4023806b00920664118404790f20072021c353052e0074145826f10f2033a01cc0e90175007600e8011008e35b400880430072014c023801d1b2a0144146803080a300441dc8d9d1b32365c0fb810d00a2367a01cc053008e007400880390062365c6cc8bf903a20f4201cc047003a00446b6801d00223664029801d0022016c6ca8d971b3e2fe401c80e71b21016e0b880430772014c00e80111b3a340c19a8d9080a700740294047803a00440008d53003a00446cb801d0022010c023828d02fe01b402f805b181a04046ee406d80220cea02fc011051a2fe400880e70202367c01c8d90808700740214047803a011c006805b000200446a9802103ee0f0401080111b2e07dc13a86e31a0a0044215816e80b7005c00e8001002235a46ec8d4700ce376c0468dd706e6346c0ae8c0c808f00740088001008e35a46ee831d001a351a023c01d008e014e00080111aa5011e023801100da3142023c0111b3d00de0608180803b014c02d80370042007402a804707ea07dc1dc8067002e17e2023c05300b600dc01083f500aa0074023805f01821b6c2378481070203646678d6f052a018a02fc05300b6008402a801d1af6371c028858307a1011e06086db014211bc06c8d04806f015402d8053003a011c0338017077231046ba80371ae5011e02d8053003a017c0198c5d18be31640238c6080bf07dc1fa80d280b7014c00e805b051a017c0388d751ae62fcc6be81d1007235bc21f847280e3007402a805b00be014c146800100e20ba403d803903fd01ee6858d0917ca039c6824071851a01c401c807b02ca0166685800500b22f3203dcbff17f6093419c827302b22e9a038cdc902ca302202fc05500b6007402f831d1ae9017e02d828d00a6007402f8d7317e6039c0b88d6e80bf007418e805480b70154146803a80ab00340044053803a36ec02a805f1aee014c6e68dc302d6300c0288dcb1b9e016c645405f8142343202ac00d1a79014e1dc8067002e35da00ec001001a014c6ad8d5d1a4a16dc02a8c3b07ea007411e859e80af00041dc8067002e353a02ac0011aba00041468bef1ab601ec0b88d5480a700046ac4051898e0ee404a81210136059c09c84f4808f18cc1758070801700440058056803700040ad40178036002c1218055002e06641468001002209840d280530dca064416886c1009e0a94054821b0052106c01fc55d09f201a200bc055033201540058017008e006c1468001002200bc01f825f00a60604060804c807f00fc0ec8248807f10dc0de83fa802f006c005824300aa0a34000801700a61b94168837704e1005e0238055051a00040c08017003b357400e8bb4802f028c1fa896b179a08a45e7400b8036090c02a841f008e015401f805f02ee120414080510706036c00b82bf018612dc0058695020d015600d824300aa00041188065834a1b940c881d507e1015600d8231034a064414980ed0dca02a401640258492097c01281b680a314a402f40478022011c000805517e201441d6801b01da028421540558332014600080111aa6011c0088bf90022021c02a828d00223144028809680ab00446c84051803606940c882730c26017c12180010022014401782550499014602c805518d5011e00883a6804b072c447401b801a0004692807f004a006c02883ad00ca30cc67180471a7901fe00d805f00fe350c05a814b1c36338a03fc02500a30bac69d816517d500960008d2500360dcc6a182eb0d1a31c200dc043001a)) (q (ReplayFast.packedGroup 5 0x6000800f002a001c0158bb9034a35cc2fa800b1af603bc6204003800e003402a800f002a0eb400b801d003e000c0d280ed0dca056400882930df6004c2e580751881007e3638bd0803b003c00a801d175e11ec008880b176100760068015075a000c008847b002632fa00bc055001e005400b83bb002203fc31e801980362f5200bc055001e00541d680170036000c00c801080370ebc00640198002003400a83ad00ca0a3437d805c802f015400780171afa375406e8cdc802f015436a8014801f003400a808901be003c00b8019179a2f4c5d781ed06322f5200cc00d002e037c0448015000e32246478c6503da0c646484017800a037c0078142802b001400a80170032368200bc0150486066400b4015801a00546b78d751af2006c65f801d027a06645f981d107a20264620401d800a35c400885850e39006e002800d1ae635c40cc8bf30dc6079c0728d7b026600442a4847904e622b40c681a51771005600d801d001a066400a805918010056002800d0332007c371815d03ce341c0728014803f00346028be5123a2f7200ec0790019006e00d8ccf003a000c026401d800a00346d0801107f2004c031401b81da003401a80a1002610a200cc0891b5636a46d18c8308b211043b5847d04be0464667401780760c9a00acc691a12344400c8d0e801b00040028d57001a020c6aa400d9abe00346928c77086e066404081590246353a008c0051b262244043800d00223642009c15904e61b940f38024802334cc0cc808103321b940ac81e704e600440128084802300046a9400b801635ec0058613051a0efc67f8ceb17c6039c67e400b851a0202004cc6500fa323a002c00d0012002c14680050016004c1528461009e007c00a81a1027203b400d801700160664002801d000200440174015803e001400e800b002611840278293054a010c00a817d06ce006c21a8029002d007e002806700260a4c054801d0016013c1528011034a066420d813f005200fa009c1590025005e00586e1002e0cda00dc00b0abe04c404f80b0802f002c37085710121005614984610b25004e00280670095002e0028067002e010c00e800b04261b94106400b803a002c0028001016a0142005c00500ce005c0218001001635d45f981ff02c9002e02b80058086002c009820d0016004c00a80050126006a00ac001176a02845d840138016010c00080ed0dca0694032802d00720642005c0430022009c00980170aee010c00f8373051a004c01380370015004e00f801d051a00841b98001008a1b7c0f1803300260054011846f02fa01cc13980d1006214243248040806700740228365004e) (ReplayFast.packedGroup 3 0x5500020034002800f1ae20284683400180aa003c00a800118f232240018c6503c2004423d8c87115a1a2437d8bab1916184c6084003801a001406680030022002431e819d1921000e002800d0006323c0ce82f11921000e00685f501ca0a9c0d281e71756321c0da88ad063a322c2378e451921000602a8003000e003c00a8001002203fc31e807d003100060068001002a002c2fa80e5054e06940f38bcd003e06d42378bcf063a39145ea400b802a002c009801700362f4c1788bd4802f003400a83ad0c260a3400b82e900f6343200bc2270019004e0068015075a017418e8c60801700540e680ef1a21))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27858 : (runProg 6 (evenMask 217) (s27858,get4 s27858 0) p27858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h53 h57 h67 h74 h77 h82 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u82 Z2552 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2555 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2557 82) 113) 114)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s27858 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5183,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R Z6080 u116 116),Z1180,Z1180⟩,⟨Z2014,(R (R (R Z6996 u34 34) u98 98) u118 118),Z2014,Z2014⟩,Z3060⟩,⟨⟨(R Z348 u67 67),Z5360,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1376,(R Z6284 u122 122),Z1376,Z1376⟩,⟨Z2209,(R (R (R Z7248 u34 34) u74 74) u98 98),Z2209,Z2209⟩,Z3335⟩,⟨⟨Z573,Z5628,Z573,Z573⟩,⟨(R Z1515 u77 77),Z6490,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2351 48),(R Z7443 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3829⟩,⟨⟨Z941,Z5798,Z941,Z941⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z6656 u116 116) u118 118),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2748,Z7701,Z2748,Z2748⟩,Z4925⟩⟩,⟨⟨⟨Z185,Z5215,Z185,Z185⟩,⟨(R u32 Z1209 32),Z6138,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R Z7070 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z382,Z5393,Z382,Z382⟩,⟨Z1402,(R Z6322 u77 77),Z1402,Z1402⟩,⟨Z2236,(R (R Z7301 u77 77) u116 116),Z2236,Z2236⟩,Z3452⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5692,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1556 96),Z6532,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),(R Z7460 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3880⟩,⟨⟨(R u82 Z1016 82),Z5832,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6704 u122 122),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7741 u34 34) u98 98),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5001⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5253,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1247 96),(R (R Z6176 u74 74) u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7118 u34 34) u98 98),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R Z3205 u118 118) u122 122)⟩,⟨⟨Z472,Z5480,Z472,Z472⟩,⟨(R u32 Z1426 32),(R (R Z6411 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z7345,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3589⟩,⟨⟨Z737,Z5721,Z737,Z737⟩,⟨(R u96 Z1600 96),(R (R Z6554 u34 34) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),(R (R Z7595 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4778⟩,⟨⟨Z1082,Z5862,Z1082,Z1082⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6836 u122 122),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2887 u116 116) u118 118),(R (R (R Z7758 u34 34) u98 98) u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩,Z5067⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5288,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1311,(R Z6236 u77 77),Z1311,Z1311⟩,⟨(R Z2162 u34 34),(R (R Z7136 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3259⟩,⟨⟨Z541,Z5560,Z541,Z541⟩,⟨Z1476,Z6442,Z1476,Z1476⟩,⟨Z2314,(R Z7395 u122 122),Z2314,Z2314⟩,Z3680⟩,⟨⟨Z775,Z5749,Z775,Z775⟩,⟨(R u96 Z1646 96),Z6596,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),(R (R Z7650 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4860⟩,⟨⟨(R u82 Z1133 82),(R (R Z5990 u34 34) u98 98),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z6922 u34 34) u98 98),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3018,Z5126⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5189,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1187,(R Z6102 u74 74),Z1187,Z1187⟩,⟨Z2020,(R (R Z7000 u34 34) u98 98),Z2020,Z2020⟩,Z3078⟩,⟨⟨Z353,Z5368,Z353,Z353⟩,⟨Z1385,Z6292,Z1385,Z1385⟩,⟨Z2219,(R (R (R (R Z7252 u34 34) u74 74) u98 98) u118 118),Z2219,Z2219⟩,Z3341⟩,⟨⟨Z599,Z5649,Z599,Z599⟩,⟨Z1519,(R (R Z6495 u34 34) u98 98),Z1519,Z1519⟩,⟨(R u48 Z2361 48),(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3859⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5814,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6670 u116 116),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7708,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4930⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5223,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),(R Z6146 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),(R (R Z7076 u77 77) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z392,Z5405,Z392,Z392⟩,⟨Z1407,(R Z6334 u77 77),Z1407,Z1407⟩,⟨Z2240,(R (R Z7322 u34 34) u98 98),Z2240,Z2240⟩,Z3462⟩,⟨⟨Z676,Z5696,Z676,Z676⟩,⟨(R u96 Z1560 96),(R (R Z6536 u34 34) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),(R Z7575 u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3885⟩,⟨⟨Z1023,Z5837,Z1023,Z1023⟩,⟨(R Z1869 u116 116),(R (R Z6738 u34 34) u98 98),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2833,(R (R (R Z7745 u34 34) u98 98) u122 122),Z2833,Z2833⟩,Z5030⟩⟩,⟨⟨⟨Z263,Z5260,Z263,Z263⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R Z6194 u34 34) u74 74) u98 98),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2122,Z7124,Z2122,Z2122⟩,Z3211⟩,⟨⟨Z478,Z5521,Z478,Z478⟩,⟨(R u96 Z1440 96),Z6420,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z7351,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3615⟩,⟨⟨Z741,Z5729,Z741,Z741⟩,⟨(R u96 Z1604 96),(R (R (R Z6560 u34 34) u98 98) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),(R (R Z7624 u118 118) u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4802⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5870,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1927,(R (R Z6841 u34 34) u98 98),Z1927,Z1927⟩,⟨Z2958,(R (R (R Z7762 u34 34) u98 98) u118 118),Z2958,Z2958⟩,Z5071⟩⟩,⟨⟨⟨Z310,Z5303,Z310,Z310⟩,⟨(R Z1329 u18 18),Z6252,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R (R Z7192 u34 34) u74 74) u77 77) u98 98),(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R Z2186 u74 74) u98 98) u122 122)⟩,Z3264⟩,⟨⟨Z548,Z5565,Z548,Z548⟩,⟨Z1483,(R (R Z6454 u34 34) u98 98),Z1483,Z1483⟩,⟨Z2329,(R Z7421 u77 77),Z2329,Z2329⟩,Z3710⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5764,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),(R Z6608 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),Z7656,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4878⟩,⟨⟨Z1149,(R Z6008 u116 116),Z1149,Z1149⟩,⟨Z1988,Z6959,Z1988,Z1988⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5138⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z5195,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1192,Z6118,Z1192,Z1192⟩,⟨Z2025,(R (R (R Z7043 u34 34) u74 74) u98 98),Z2025,Z2025⟩,Z3105⟩,⟨⟨Z359,Z5376,Z359,Z359⟩,⟨Z1394,(R Z6308 u77 77),Z1394,Z1394⟩,⟨Z2227,(R (R (R Z7256 u34 34) u74 74) u98 98),Z2227,Z2227⟩,Z3397⟩,⟨⟨(R Z614 u74 74),Z5668,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z6508,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7451 u34 34) u77 77) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3864⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5824,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6684 u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2787,(R (R Z7733 u34 34) u98 98),Z2787,Z2787⟩,Z4934⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5228,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z6154,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z7096,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3158⟩,⟨⟨Z404,Z5416,Z404,Z404⟩,⟨Z1411,(R Z6344 u77 77),Z1411,Z1411⟩,⟨(R u48 Z2249 48),Z7330,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3512⟩,⟨⟨Z717,Z5704,Z717,Z717⟩,⟨(R u32 Z1574 32),(R (R Z6542 u34 34) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),(R Z7585 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4754⟩,⟨⟨Z1042,Z5853,Z1042,Z1042⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6783 u34 34) u77 77) u98 98),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2838 u115 115),(R (R (R Z7749 u34 34) u98 98) u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5057⟩⟩,⟨⟨⟨Z277,Z5265,Z277,Z277⟩,⟨Z1283,(R Z6204 u74 74),Z1283,Z1283⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7128 u34 34) u98 98),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3234⟩,⟨⟨Z519,Z5536,Z519,Z519⟩,⟨(R u96 Z1450 96),(R Z6429 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2300,(R (R Z7355 u34 34) u98 98),Z2300,Z2300⟩,Z3619⟩,⟨⟨Z746,Z5741,Z746,Z746⟩,⟨(R u96 Z1608 96),Z6572,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2471 48),Z7634,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4817⟩,⟨⟨Z1105,Z5954,Z1105,Z1105⟩,⟨Z1948,(R (R (R Z6845 u34 34) u98 98) u122 122),Z1948,Z1948⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z7766 u34 34) u98 98) u122 122),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5097⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5307,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1356 u74 74) u122 122),Z6262,(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨Z2191,(R (R (R Z7217 u34 34) u74 74) u98 98),Z2191,Z2191⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z557,Z5574,Z557,Z557⟩,⟨Z1489,Z6462,Z1489,Z1489⟩,⟨Z2338,(R (R Z7428 u77 77) u116 116),Z2338,Z2338⟩,Z3758⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5775,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z6626,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,(R (R Z7690 u34 34) u98 98),Z2645,Z2645⟩,Z4907⟩,⟨⟨Z1161,Z6040,Z1161,Z1161⟩,⟨Z1992,Z6973,Z1992,Z1992⟩,Z3044,Z5144⟩⟩⟩,⟨⟨⟨⟨Z158,Z5199,Z158,Z158⟩,⟨Z1197,Z6128,Z1197,Z1197⟩,⟨(R u48 Z2038 48),Z7057,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3121⟩,⟨⟨Z377,Z5386,Z377,Z377⟩,⟨Z1398,(R (R (R Z6312 u34 34) u77 77) u98 98),Z1398,Z1398⟩,⟨Z2231,(R Z7295 u77 77),Z2231,Z2231⟩,Z3436⟩,⟨⟨Z622,Z5681,Z622,Z622⟩,⟨(R u96 Z1546 96),Z6518,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),(R (R Z7456 u77 77) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3876⟩,⟨⟨Z998,Z5828,Z998,Z998⟩,⟨(R Z1840 u34 34),Z6696,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2807,(R (R Z7737 u34 34) u98 98),Z2807,Z2807⟩,Z4968⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5242,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z6164,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z7107,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3175⟩,⟨⟨(R u65 Z452 65),Z5455,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1418 32),Z6406,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2261 48),Z7339,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3564⟩,⟨⟨(R Z723 u74 74),Z5712,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1578 32),(R (R (R Z6548 u34 34) u98 98) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7591 u34 34) u98 98) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4769⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5857,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1901,(R (R Z6829 u34 34) u98 98),Z1901,Z1901⟩,⟨Z2864,(R (R Z7753 u34 34) u98 98),Z2864,Z2864⟩,Z5062⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5269,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z6216 u74 74) u118 118),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2146,(R (R (R Z7132 u34 34) u98 98) u118 118),Z2146,Z2146⟩,Z3251⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5541,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),Z6434,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2310,(R (R (R Z7359 u34 34) u98 98) u122 122),Z2310,Z2310⟩,Z3660⟩,⟨⟨(R Z771 u77 77),Z5745,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1642 32),(R Z6584 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7646 u34 34) u98 98) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4843⟩,⟨⟨Z1124,(R Z5964 u74 74),Z1124,Z1124⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z6891 u34 34) u98 98),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2999,(R Z7787 u118 118),Z2999,Z2999⟩,Z5110⟩⟩,⟨⟨⟨Z340,Z5334,Z340,Z340⟩,⟨Z1371,(R Z6274 u118 118),Z1371,Z1371⟩,⟨Z2203,(R (R (R Z7238 u34 34) u74 74) u98 98),Z2203,Z2203⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z563 u67 67),Z5603,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1503,Z6478,Z1503,Z1503⟩,⟨(R Z2345 u77 77),(R Z7435 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3762⟩,⟨⟨(R u114 (R u82 Z924 82) 114),Z5785,(R u114 (R u82 Z924 82) 114),(R u114 (R u82 Z924 82) 114)⟩,⟨(R u96 Z1658 96),(R Z6644 u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z7694 u34 34) u98 98) u122 122),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4921⟩,⟨⟨Z1167,(R (R Z6062 u34 34) u98 98),Z1167,Z1167⟩,⟨Z2004,(R (R Z6992 u34 34) u98 98),Z2004,Z2004⟩,(R (R Z3049 u115 115) u121 121),Z5161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5184,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1181,(R Z6084 u118 118),Z1181,Z1181⟩,⟨Z2015,(R (R Z6997 u34 34) u98 98),Z2015,Z2015⟩,Z3061⟩,⟨⟨(R Z349 u67 67),Z5362,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1378,Z6286,Z1378,Z1378⟩,⟨Z2212,(R (R (R Z7249 u34 34) u74 74) u98 98),Z2212,Z2212⟩,Z3336⟩,⟨⟨Z588,Z5633,Z588,Z588⟩,⟨(R Z1516 u77 77),Z6492,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2352 48),(R (R (R Z7444 u34 34) u77 77) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3830⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5811,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6660 u116 116),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2749,Z7704,Z2749,Z2749⟩,Z4926⟩⟩,⟨⟨⟨Z186,Z5217,Z186,Z186⟩,⟨(R u32 Z1212 32),Z6140,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),(R Z7071 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3135⟩,⟨⟨Z383,Z5394,Z383,Z383⟩,⟨Z1403,(R Z6324 u77 77),Z1403,Z1403⟩,⟨Z2237,(R Z7303 u77 77),Z2237,Z2237⟩,Z3454⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5693,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1557 96),(R (R Z6533 u34 34) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2399,(R Z7484 u77 77),Z2399,Z2399⟩,Z3881⟩,⟨⟨(R u82 Z1017 82),Z5833,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z1866 u98 98),(R Z6708 u122 122),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2821,(R (R (R Z7742 u34 34) u98 98) u116 116),Z2821,Z2821⟩,Z5004⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5255,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨Z1254,(R Z6182 u74 74),Z1254,Z1254⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7119,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R Z3206 u118 118) u122 122)⟩,⟨⟨(R u2 Z473 2),Z5503,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1430 32),(R (R Z6412 u34 34) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),(R Z7347 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3591⟩,⟨⟨Z738,Z5726,Z738,Z738⟩,⟨(R u96 Z1601 96),(R (R Z6555 u34 34) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),(R (R Z7596 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4779⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5864,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6837,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2888 u116 116) u118 118),(R (R (R Z7759 u34 34) u98 98) u118 118),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩,Z5068⟩⟩,⟨⟨⟨Z300,Z5291,Z300,Z300⟩,⟨Z1314,Z6244,Z1314,Z1314⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7177 u74 74),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3260⟩,⟨⟨Z542,Z5561,Z542,Z542⟩,⟨Z1480,Z6444,Z1480,Z1480⟩,⟨Z2315,(R (R (R Z7413 u34 34) u77 77) u98 98),Z2315,Z2315⟩,Z3684⟩,⟨⟨Z777,Z5750,Z777,Z777⟩,⟨(R u96 Z1647 96),Z6600,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),(R (R Z7651 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4868⟩,⟨⟨(R u82 Z1138 82),(R (R Z5992 u34 34) u98 98),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1977,(R Z6935 u77 77),Z1977,Z1977⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u2 Z61 2) u18 18) u34 34),Z5192,(R (R (R u2 Z61 2) u18 18) u34 34),(R (R (R u2 Z61 2) u18 18) u34 34)⟩,⟨Z1189,(R Z6104 u74 74),Z1189,Z1189⟩,⟨Z2021,(R Z7003 u116 116),Z2021,Z2021⟩,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z354,Z5369,Z354,Z354⟩,⟨Z1388,(R Z6298 u77 77),Z1388,Z1388⟩,⟨Z2223,(R (R (R Z7253 u34 34) u74 74) u98 98),Z2223,Z2223⟩,Z3393⟩,⟨⟨Z600,Z5652,Z600,Z600⟩,⟨(R u32 Z1520 32),(R (R Z6496 u34 34) u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),(R (R (R (R Z7448 u34 34) u77 77) u98 98) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3860⟩,⟨⟨Z967,Z5815,Z967,Z967⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6672 u116 116),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7710,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4931⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5224,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),(R Z6148 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R Z7078 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3155 u117 117)⟩,⟨⟨Z400,Z5413,Z400,Z400⟩,⟨Z1408,(R Z6336 u77 77),Z1408,Z1408⟩,⟨Z2241,(R Z7326 u116 116),Z2241,Z2241⟩,Z3464⟩,⟨⟨Z694,Z5697,Z694,Z694⟩,⟨(R u96 Z1561 96),(R (R Z6538 u34 34) u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),Z7576,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3886⟩,⟨⟨(R u82 Z1027 82),Z5848,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R (R Z6754 u34 34) u74 74) u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7746 u34 34) u98 98),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z5031⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5262,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R Z6195 u34 34) u74 74) u98 98),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7125 u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3222⟩,⟨⟨(R u2 Z479 2),Z5524,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1444 96),Z6422,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z7352,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3616⟩,⟨⟨Z742,Z5730,Z742,Z742⟩,⟨(R u96 Z1605 96),(R (R Z6562 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2460 48),Z7628,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z4805⟩,⟨⟨Z1095,Z5871,Z1095,Z1095⟩,⟨Z1932,(R (R (R Z6842 u34 34) u98 98) u116 116),Z1932,Z1932⟩,⟨Z2959,(R (R (R Z7763 u34 34) u98 98) u122 122),Z2959,Z2959⟩,Z5072⟩⟩,⟨⟨⟨Z320,Z5304,Z320,Z320⟩,⟨(R Z1333 u18 18),(R (R Z6254 u34 34) u98 98),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R Z7193 u74 74) u77 77),(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R (R Z2187 u74 74) u98 98) u122 122)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z550,Z5568,Z550,Z550⟩,⟨Z1484,(R (R Z6456 u34 34) u98 98),Z1484,Z1484⟩,⟨Z2332,(R Z7423 u77 77),Z2332,Z2332⟩,Z3716⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5765,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z6616,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2484 112),Z7659,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4900⟩,⟨⟨Z1151,Z6016,Z1151,Z1151⟩,⟨Z1989,(R (R Z6961 u34 34) u98 98),Z1989,Z1989⟩,Z3031,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z5196,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1193,Z6120,Z1193,Z1193⟩,⟨Z2027,(R Z7053 u77 77),Z2027,Z2027⟩,Z3108⟩,⟨⟨Z360,Z5378,Z360,Z360⟩,⟨Z1395,(R (R (R Z6309 u34 34) u77 77) u98 98),Z1395,Z1395⟩,⟨Z2228,(R (R Z7259 u74 74) u116 116),Z2228,Z2228⟩,Z3399⟩,⟨⟨Z616,Z5669,Z616,Z616⟩,⟨(R u32 Z1532 32),(R Z6509 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7452 u34 34) u77 77) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3873⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5825,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1818,(R Z6686 u118 118),Z1818,Z1818⟩,⟨Z2795,(R (R Z7734 u34 34) u98 98),Z2795,Z2795⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5230,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1235 96),Z6156,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R (R Z7097 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3163⟩,⟨⟨Z405,Z5417,Z405,Z405⟩,⟨Z1412,(R Z6348 u77 77),Z1412,Z1412⟩,⟨(R u48 Z2254 48),Z7332,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3528⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5706,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1575 32),(R (R Z6543 u34 34) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),(R (R Z7588 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4757⟩,⟨⟨Z1044,Z5854,Z1044,Z1044⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6808 u34 34) u98 98),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7750 u34 34) u98 98),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z5058⟩⟩,⟨⟨⟨Z283,Z5266,Z283,Z283⟩,⟨Z1286,(R Z6206 u74 74),Z1286,Z1286⟩,⟨Z2136,(R (R Z7129 u34 34) u98 98),Z2136,Z2136⟩,Z3235⟩,⟨⟨Z522,Z5537,Z522,Z522⟩,⟨(R u96 Z1451 96),(R Z6430 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2304,(R (R (R Z7356 u34 34) u98 98) u116 116),Z2304,Z2304⟩,Z3620⟩,⟨⟨Z747,Z5742,Z747,Z747⟩,⟨(R u32 Z1628 32),Z6574,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2472 112),(R (R Z7643 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4820⟩,⟨⟨(R Z1116 u18 18),Z5956,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R Z1950 u34 34),(R (R Z6846 u34 34) u98 98),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z7767 u34 34) u98 98) u122 122),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5104⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5308,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1360,Z6268,Z1360,Z1360⟩,⟨Z2192,(R (R Z7222 u74 74) u118 118),Z2192,Z2192⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z559 u67 67),Z5582,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1497,Z6468,Z1497,Z1497⟩,⟨Z2342,(R (R Z7431 u77 77) u122 122),Z2342,Z2342⟩,Z3759⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5776,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z6628,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,(R (R (R Z7691 u34 34) u98 98) u116 116),Z2646,Z2646⟩,Z4910⟩,⟨⟨Z1162,(R Z6044 u77 77),Z1162,Z1162⟩,⟨Z1993,(R (R Z6982 u34 34) u98 98),Z1993,Z1993⟩,(R (R Z3046 u115 115) u121 121),Z5145⟩⟩⟩,⟨⟨⟨⟨Z159,Z5202,Z159,Z159⟩,⟨Z1198,(R (R Z6130 u34 34) u98 98),Z1198,Z1198⟩,⟨(R u48 Z2039 48),(R (R Z7058 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨Z378,Z5388,Z378,Z378⟩,⟨Z1399,(R Z6316 u77 77),Z1399,Z1399⟩,⟨Z2232,(R Z7296 u77 77),Z2232,Z2232⟩,Z3437⟩,⟨⟨Z628,Z5683,Z628,Z628⟩,⟨(R u96 Z1547 96),Z6520,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z7457 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3877⟩,⟨⟨Z999,Z5829,Z999,Z999⟩,⟨(R Z1844 u34 34),Z6698,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z7738 u34 34) u98 98) u122 122),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4971⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5243,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1242 96),Z6168,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R (R Z7108 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3181⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5458,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u32 Z1419 32),Z6408,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z7341,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3566⟩,⟨⟨Z724,Z5713,Z724,Z724⟩,⟨(R u32 Z1580 32),(R (R (R Z6550 u34 34) u98 98) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7592 u34 34) u98 98) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4773⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5859,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1906,Z6830,Z1906,Z1906⟩,⟨Z2865,(R (R (R Z7755 u34 34) u98 98) u116 116),Z2865,Z2865⟩,Z5063⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5277,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6220 u74 74),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2155,(R (R Z7133 u34 34) u98 98),Z2155,Z2155⟩,Z3252⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5543,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1458 96),Z6436,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,(R (R Z7360 u34 34) u98 98),Z2311,Z2311⟩,Z3672⟩,⟨⟨(R Z772 u77 77),Z5746,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1643 96),Z6588,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7647 u34 34) u98 98) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4848⟩,⟨⟨(R u82 Z1126 82),Z5966,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R Z1972 u98 98),Z6893,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3005,Z7792,Z3005,Z3005⟩,Z5120⟩⟩,⟨⟨⟨Z342,Z5353,Z342,Z342⟩,⟨Z1373,(R Z6276 u118 118),Z1373,Z1373⟩,⟨Z2204,(R Z7239 u74 74),Z2204,Z2204⟩,Z3330⟩,⟨⟨(R Z564 u67 67),Z5604,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1505,Z6480,Z1505,Z1505⟩,⟨(R Z2346 u77 77),(R Z7437 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3763⟩,⟨⟨(R u114 (R u82 Z927 82) 114),Z5786,(R u114 (R u82 Z927 82) 114),(R u114 (R u82 Z927 82) 114)⟩,⟨Z1765,Z6646,Z1765,Z1765⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7695 u34 34) u98 98),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4922⟩,⟨⟨Z1175,(R (R Z6064 u34 34) u98 98),Z1175,Z1175⟩,⟨Z2009,(R (R Z6993 u34 34) u98 98),Z2009,Z2009⟩,(R (R Z3051 u115 115) u121 121),Z5164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5185,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1185,Z6088,Z1185,Z1185⟩,⟨Z2016,(R (R (R Z6998 u34 34) u98 98) u122 122),Z2016,Z2016⟩,Z3075⟩,⟨⟨(R Z351 u67 67),Z5363,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1380,Z6288,Z1380,Z1380⟩,⟨Z2217,(R (R (R Z7250 u34 34) u74 74) u98 98),Z2217,Z2217⟩,Z3337⟩,⟨⟨Z590,Z5647,Z590,Z590⟩,⟨(R Z1517 u77 77),(R (R Z6493 u34 34) u98 98),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u48 Z2359 48),(R (R (R Z7445 u34 34) u77 77) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3831⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5812,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z6664 u116 116) u122 122),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2750,Z7705,Z2750,Z2750⟩,Z4927⟩⟩,⟨⟨⟨Z187,Z5218,Z187,Z187⟩,⟨(R u32 Z1215 32),Z6142,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R (R (R Z7072 u34 34) u77 77) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3147⟩,⟨⟨Z385,Z5395,Z385,Z385⟩,⟨Z1404,(R (R Z6328 u77 77) u116 116),Z1404,Z1404⟩,⟨Z2238,(R (R Z7304 u77 77) u122 122),Z2238,Z2238⟩,Z3456⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5694,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1558 96),(R (R Z6534 u34 34) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),(R (R Z7568 u34 34) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3882⟩,⟨⟨(R u82 Z1018 82),Z5834,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6712,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2822,(R (R (R Z7743 u34 34) u98 98) u118 118),Z2822,Z2822⟩,Z5007⟩⟩,⟨⟨⟨Z261,Z5257,Z261,Z261⟩,⟨Z1255,(R Z6186 u74 74),Z1255,Z1255⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7120,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u2 Z474 2),Z5505,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1431 32),Z6416,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R Z7348 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3595⟩,⟨⟨Z739,Z5727,Z739,Z739⟩,⟨(R u96 Z1602 96),(R (R Z6556 u34 34) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),(R Z7600 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4793⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5865,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6839 u34 34) u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2890 u118 118),(R (R (R (R Z7760 u34 34) u98 98) u118 118) u122 122),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5069⟩⟩,⟨⟨⟨Z308,Z5298,Z308,Z308⟩,⟨Z1317,Z6246,Z1317,Z1317⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R (R Z7178 u34 34) u74 74) u98 98),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3261⟩,⟨⟨Z544,Z5562,Z544,Z544⟩,⟨Z1481,Z6448,Z1481,Z1481⟩,⟨Z2326,(R Z7419 u77 77),Z2326,Z2326⟩,Z3686⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5757,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z6604,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),(R Z7654 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4875⟩,⟨⟨(R Z1145 u118 118),Z5994,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1978,(R (R (R Z6936 u34 34) u77 77) u98 98),Z1978,Z1978⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5133⟩⟩⟩,⟨⟨⟨⟨Z141,Z5193,Z141,Z141⟩,⟨Z1190,Z6108,Z1190,Z1190⟩,⟨Z2022,Z7005,Z2022,Z2022⟩,(R Z3101 u122 122)⟩,⟨⟨Z356,Z5370,Z356,Z356⟩,⟨Z1389,(R Z6300 u77 77),Z1389,Z1389⟩,⟨Z2225,(R (R (R (R Z7254 u34 34) u74 74) u98 98) u122 122),Z2225,Z2225⟩,Z3394⟩,⟨⟨(R Z612 u74 74),Z5658,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1522 32),Z6500,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7449 u34 34) u77 77) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3861⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5816,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6676 u118 118),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7711,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4932⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5225,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),(R Z6150 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R Z7080 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z401,Z5414,Z401,Z401⟩,⟨Z1409,(R (R Z6338 u77 77) u122 122),Z1409,Z1409⟩,⟨Z2242,Z7328,Z2242,Z2242⟩,Z3465⟩,⟨⟨Z695,Z5700,Z695,Z695⟩,⟨Z1570,(R (R Z6540 u34 34) u98 98),Z1570,Z1570⟩,⟨(R u48 Z2407 48),(R (R Z7578 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4745⟩,⟨⟨(R u82 Z1029 82),Z5849,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1871,Z6768,Z1871,Z1871⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7747 u34 34) u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z5053⟩⟩,⟨⟨⟨Z267,Z5263,Z267,Z267⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R Z6196 u34 34) u74 74) u98 98),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7126,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3228⟩,⟨⟨Z512,Z5531,Z512,Z512⟩,⟨(R u96 Z1445 96),Z6424,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),(R (R Z7353 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3617⟩,⟨⟨Z743,Z5731,Z743,Z743⟩,⟨(R u96 Z1606 96),(R (R Z6564 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2463 48),(R Z7630 u122 122),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z4811⟩,⟨⟨Z1099,Z5872,Z1099,Z1099⟩,⟨Z1934,(R (R (R Z6843 u34 34) u98 98) u118 118),Z1934,Z1934⟩,⟨Z2962,(R (R Z7764 u34 34) u98 98),Z2962,Z2962⟩,Z5083⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5305,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u82 Z1335 82),(R (R Z6256 u34 34) u98 98),(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R Z7215 u74 74),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z551,Z5572,Z551,Z551⟩,⟨Z1485,Z6458,Z1485,Z1485⟩,⟨Z2333,(R (R (R Z7424 u34 34) u77 77) u98 98),Z2333,Z2333⟩,Z3719⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5766,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z6622,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),(R (R Z7688 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4903⟩,⟨⟨Z1152,Z6032,Z1152,Z1152⟩,⟨Z1990,Z6963,Z1990,Z1990⟩,Z3032,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z5197,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨Z1195,Z6122,Z1195,Z1195⟩,⟨Z2028,Z7055,Z2028,Z2028⟩,Z3109⟩,⟨⟨Z366,Z5380,Z366,Z366⟩,⟨Z1396,(R (R (R Z6310 u34 34) u77 77) u98 98),Z1396,Z1396⟩,⟨Z2229,(R Z7277 u74 74),Z2229,Z2229⟩,Z3433⟩,⟨⟨(R Z617 u74 74),Z5671,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),(R Z6512 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R Z7453 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3874⟩,⟨⟨Z989,Z5826,Z989,Z989⟩,⟨Z1824,(R Z6688 u118 118),Z1824,Z1824⟩,⟨Z2796,(R (R (R Z7735 u34 34) u98 98) u116 116),Z2796,Z2796⟩,Z4936⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5231,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),(R Z6158 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z7105,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3165⟩,⟨⟨(R u65 Z446 65),Z5422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z6402,Z1413,Z1413⟩,⟨(R u48 Z2259 48),(R (R Z7333 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3530⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5707,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1576 32),(R (R Z6544 u34 34) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2429 112),(R (R Z7589 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4760⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5855,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6819 u34 34) u98 98),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2840,(R (R (R Z7751 u34 34) u98 98) u122 122),Z2840,Z2840⟩,Z5059⟩⟩,⟨⟨⟨Z289,Z5267,Z289,Z289⟩,⟨Z1292,(R Z6208 u74 74),Z1292,Z1292⟩,⟨Z2139,(R (R Z7130 u34 34) u98 98),Z2139,Z2139⟩,Z3236⟩,⟨⟨Z531,Z5538,Z531,Z531⟩,⟨(R u96 Z1452 96),(R Z6431 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,(R (R (R Z7357 u34 34) u98 98) u118 118),Z2305,Z2305⟩,Z3656⟩,⟨⟨Z749,Z5743,Z749,Z749⟩,⟨(R u32 Z1629 32),Z6576,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2473 112),(R (R Z7644 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4821⟩,⟨⟨(R Z1121 u18 18),Z5958,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1954,(R (R Z6847 u34 34) u98 98),Z1954,Z1954⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7768 u34 34) u98 98),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5106⟩⟩,⟨⟨⟨Z329,Z5309,Z329,Z329⟩,⟨Z1364,(R Z6269 u116 116),Z1364,Z1364⟩,⟨Z2198,(R Z7225 u74 74),Z2198,Z2198⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z560 u67 67),Z5583,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1499,(R Z6472 u116 116),Z1499,Z1499⟩,⟨(R Z2343 u77 77),(R Z7432 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3760⟩,⟨⟨(R u82 Z920 82),Z5778,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u96 Z1656 96),(R Z6632 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,(R (R (R Z7692 u34 34) u98 98) u118 118),Z2647,Z2647⟩,Z4913⟩,⟨⟨Z1163,Z6050,Z1163,Z1163⟩,⟨Z1996,Z6983,Z1996,Z1996⟩,(R (R Z3047 u115 115) u121 121),Z5146⟩⟩⟩,⟨⟨⟨⟨Z161,Z5203,Z161,Z161⟩,⟨Z1199,Z6134,Z1199,Z1199⟩,⟨(R u48 Z2041 48),Z7066,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z379,Z5389,Z379,Z379⟩,⟨Z1400,(R Z6318 u77 77),Z1400,Z1400⟩,⟨Z2233,(R (R (R Z7297 u34 34) u77 77) u98 98),Z2233,Z2233⟩,Z3439⟩,⟨⟨Z634,Z5684,Z634,Z634⟩,⟨(R u96 Z1548 96),(R Z6524 u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R (R Z7458 u77 77) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3878⟩,⟨⟨Z1009,Z5830,Z1009,Z1009⟩,⟨Z1851,Z6700,Z1851,Z1851⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7739 u34 34) u98 98),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4974⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5247,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u96 Z1244 96),(R Z6170 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z7109,Z2083,Z2083⟩,Z3182⟩,⟨⟨(R u2 Z470 2),Z5460,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1420 32),(R (R Z6409 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),Z7342,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3572⟩,⟨⟨Z735,Z5714,Z735,Z735⟩,⟨(R u32 Z1582 32),(R (R (R Z6552 u34 34) u98 98) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2433 112),(R (R Z7593 u34 34) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4774⟩,⟨⟨Z1070,Z5860,Z1070,Z1070⟩,⟨Z1912,Z6831,Z1912,Z1912⟩,⟨Z2866,(R (R (R (R Z7756 u34 34) u98 98) u116 116) u122 122),Z2866,Z2866⟩,Z5065⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5284,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z6224 u74 74) u122 122),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2159,(R (R (R Z7134 u34 34) u98 98) u122 122),Z2159,Z2159⟩,Z3254⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5547,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1466,(R Z6438 u122 122),Z1466,Z1466⟩,⟨Z2312,(R (R Z7361 u34 34) u98 98),Z2312,Z2312⟩,Z3675⟩,⟨⟨(R Z773 u77 77),Z5747,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1644 96),(R Z6592 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),(R (R Z7648 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4849⟩,⟨⟨(R u82 Z1127 82),Z5978,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R (R Z6907 u34 34) u74 74) u98 98),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z3006,Z7793,Z3006,Z3006⟩,Z5122⟩⟩,⟨⟨⟨Z346,Z5357,Z346,Z346⟩,⟨Z1374,Z6280,Z1374,Z1374⟩,⟨Z2205,(R Z7240 u74 74),Z2205,Z2205⟩,Z3331⟩,⟨⟨Z565,Z5621,Z565,Z565⟩,⟨Z1510,(R Z6484 u122 122),Z1510,Z1510⟩,⟨(R Z2347 u77 77),(R (R Z7439 u77 77) u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3764⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5787,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1770,Z6648,Z1770,Z1770⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7696 u34 34) u98 98),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4923⟩,⟨⟨Z1177,Z6066,Z1177,Z1177⟩,⟨Z2010,(R (R Z6994 u34 34) u98 98),Z2010,Z2010⟩,Z3052,Z5167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5186,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1186,(R Z6092 u122 122),Z1186,Z1186⟩,⟨Z2019,(R (R Z6999 u34 34) u98 98),Z2019,Z2019⟩,Z3077⟩,⟨⟨(R Z352 u67 67),Z5365,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1381,Z6290,Z1381,Z1381⟩,⟨Z2218,(R (R (R (R Z7251 u34 34) u74 74) u98 98) u116 116),Z2218,Z2218⟩,Z3339⟩,⟨⟨Z591,Z5648,Z591,Z591⟩,⟨(R Z1518 u77 77),(R (R Z6494 u34 34) u98 98),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u48 Z2360 48),(R (R (R Z7446 u34 34) u77 77) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3832⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5813,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1796,(R Z6668 u116 116),Z1796,Z1796⟩,⟨Z2754,(R Z7706 u116 116),Z2754,Z2754⟩,Z4928⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5221,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z6144,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),(R Z7073 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z391,Z5404,Z391,Z391⟩,⟨Z1406,(R (R Z6332 u77 77) u118 118),Z1406,Z1406⟩,⟨Z2239,(R Z7305 u77 77),Z2239,Z2239⟩,Z3460⟩,⟨⟨Z671,Z5695,Z671,Z671⟩,⟨(R u96 Z1559 96),(R (R Z6535 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),(R Z7572 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3883⟩,⟨⟨Z1021,Z5836,Z1021,Z1021⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z6721 u34 34) u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2823,(R (R Z7744 u34 34) u98 98),Z2823,Z2823⟩,Z5028⟩⟩,⟨⟨⟨Z262,Z5259,Z262,Z262⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z6193 u34 34) u74 74) u98 98),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2110,(R Z7122 u116 116),Z2110,Z2110⟩,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z475,Z5508,Z475,Z475⟩,⟨(R u32 Z1432 32),Z6418,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R Z7350 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3614⟩,⟨⟨Z740,Z5728,Z740,Z740⟩,⟨(R u96 Z1603 96),(R (R (R Z6558 u34 34) u98 98) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),Z7601,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4799⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5869,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1924,(R (R Z6840 u34 34) u98 98),Z1924,Z1924⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R (R Z7761 u34 34) u98 98) u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z5070⟩⟩,⟨⟨⟨Z309,Z5301,Z309,Z309⟩,⟨(R Z1328 u18 18),Z6248,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z7186 u74 74),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3262⟩,⟨⟨Z545,Z5563,Z545,Z545⟩,⟨Z1482,Z6452,Z1482,Z1482⟩,⟨Z2327,(R (R Z7420 u77 77) u122 122),Z2327,Z2327⟩,Z3708⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5760,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),(R Z6606 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),(R Z7655 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4877⟩,⟨⟨Z1148,Z5998,Z1148,Z1148⟩,⟨Z1981,(R Z6937 u77 77),Z1981,Z1981⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5137⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z5194,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1191,(R Z6112 u77 77),Z1191,Z1191⟩,⟨Z2024,Z7012,Z2024,Z2024⟩,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z357,Z5374,Z357,Z357⟩,⟨Z1390,(R Z6304 u77 77),Z1390,Z1390⟩,⟨Z2226,(R (R (R Z7255 u34 34) u74 74) u98 98),Z2226,Z2226⟩,Z3395⟩,⟨⟨(R Z613 u74 74),Z5661,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1523 32),Z6504,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),(R (R (R (R Z7450 u34 34) u77 77) u98 98) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3863⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5823,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6682 u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7717,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4933⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5227,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1229 96),(R Z6152 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),(R Z7081 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z403,Z5415,Z403,Z403⟩,⟨Z1410,(R (R Z6340 u77 77) u122 122),Z1410,Z1410⟩,⟨(R u48 Z2248 48),(R Z7329 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3510⟩,⟨⟨Z697,Z5702,Z697,Z697⟩,⟨(R u32 Z1573 32),(R (R Z6541 u34 34) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R Z7582 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4751⟩,⟨⟨(R Z1040 u116 116),Z5852,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1873,(R (R Z6769 u34 34) u98 98),Z1873,Z1873⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z7748 u34 34) u98 98) u116 116),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z5056⟩⟩,⟨⟨⟨Z276,Z5264,Z276,Z276⟩,⟨Z1281,(R Z6198 u74 74),Z1281,Z1281⟩,⟨(R (R Z2134 u97 97) u121 121),Z7127,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3229⟩,⟨⟨Z518,Z5534,Z518,Z518⟩,⟨(R u96 Z1446 96),(R Z6428 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R (R Z7354 u34 34) u98 98),Z2295,Z2295⟩,Z3618⟩,⟨⟨Z745,Z5738,Z745,Z745⟩,⟨(R u96 Z1607 96),(R (R Z6568 u34 34) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),(R (R Z7633 u34 34) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4816⟩,⟨⟨Z1104,Z5883,Z1104,Z1104⟩,⟨(R Z1946 u34 34),(R (R Z6844 u34 34) u98 98),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2965,(R (R Z7765 u34 34) u98 98),Z2965,Z2965⟩,Z5091⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5306,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u82 Z1338 82),Z6260,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2189,(R Z7216 u74 74),Z2189,Z2189⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z554,Z5573,Z554,Z554⟩,⟨Z1486,Z6460,Z1486,Z1486⟩,⟨Z2335,(R Z7425 u77 77),Z2335,Z2335⟩,Z3724⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5767,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z6624,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),(R (R Z7689 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4904⟩,⟨⟨Z1160,(R Z6036 u74 74),Z1160,Z1160⟩,⟨Z1991,(R (R Z6972 u34 34) u98 98),Z1991,Z1991⟩,Z3035,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z5198,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨Z1196,Z6124,Z1196,Z1196⟩,⟨(R u48 Z2032 48),Z7056,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3115⟩,⟨⟨Z372,Z5381,Z372,Z372⟩,⟨Z1397,(R (R (R Z6311 u34 34) u77 77) u98 98),Z1397,Z1397⟩,⟨Z2230,(R Z7294 u77 77),Z2230,Z2230⟩,Z3434⟩,⟨⟨Z621,Z5679,Z621,Z621⟩,⟨(R u32 Z1535 32),(R Z6516 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R (R Z7455 u77 77) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3875⟩,⟨⟨Z996,Z5827,Z996,Z996⟩,⟨Z1828,(R Z6692 u122 122),Z1828,Z1828⟩,⟨Z2797,(R (R (R Z7736 u34 34) u98 98) u118 118),Z2797,Z2797⟩,Z4941⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1238 96),(R Z6160 u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z7106,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3167⟩,⟨⟨(R u65 Z447 65),Z5453,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1414 32),Z6404,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),Z7335,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3533⟩,⟨⟨(R Z721 u77 77),Z5709,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1577 32),(R (R (R Z6546 u34 34) u98 98) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2430 112),(R (R Z7590 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4763⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5856,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1899,Z6828,Z1899,Z1899⟩,⟨Z2841,(R (R Z7752 u34 34) u98 98),Z2841,Z2841⟩,Z5060⟩⟩,⟨⟨⟨Z293,Z5268,Z293,Z293⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z6212 u74 74) u116 116),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2142,(R (R (R Z7131 u34 34) u98 98) u116 116),Z2142,Z2142⟩,Z3248⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5540,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1456 96),(R Z6432 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2306,(R (R Z7358 u34 34) u98 98),Z2306,Z2306⟩,Z3658⟩,⟨⟨Z767,Z5744,Z767,Z767⟩,⟨(R u32 Z1631 32),(R Z6580 u116 116),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2474 112),(R (R Z7645 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4822⟩,⟨⟨(R u82 Z1122 82),(R Z5962 u74 74),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1959,Z6883,Z1959,Z1959⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7772,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5107⟩⟩,⟨⟨⟨Z336,Z5312,Z336,Z336⟩,⟨Z1369,(R Z6272 u116 116),Z1369,Z1369⟩,⟨Z2201,(R (R (R Z7228 u34 34) u74 74) u98 98),Z2201,Z2201⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z562 u67 67),Z5597,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1501,(R Z6476 u118 118),Z1501,Z1501⟩,⟨(R Z2344 u77 77),(R (R (R Z7434 u34 34) u77 77) u98 98),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3761⟩,⟨⟨(R u114 (R u82 Z922 82) 114),Z5784,(R u114 (R u82 Z922 82) 114),(R u114 (R u82 Z922 82) 114)⟩,⟨(R u96 Z1657 96),Z6640,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,(R (R Z7693 u34 34) u98 98),Z2648,Z2648⟩,Z4916⟩,⟨⟨Z1164,Z6054,Z1164,Z1164⟩,⟨Z2002,Z6984,Z2002,Z2002⟩,(R Z3048 u121 121),Z5147⟩⟩⟩,⟨⟨⟨⟨Z184,Z5211,Z184,Z184⟩,⟨Z1200,Z6136,Z1200,Z1200⟩,⟨(R u48 Z2044 48),(R Z7069 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z380,Z5391,Z380,Z380⟩,⟨Z1401,(R Z6320 u77 77),Z1401,Z1401⟩,⟨Z2235,(R Z7298 u77 77),Z2235,Z2235⟩,Z3451⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5686,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1549 96),Z6528,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R Z7459 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3879⟩,⟨⟨(R Z1015 u18 18),Z5831,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1853,(R Z6702 u122 122),Z1853,Z1853⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7740 u34 34) u98 98),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4984⟩⟩,⟨⟨⟨Z247,Z5252,Z247,Z247⟩,⟨(R u96 Z1245 96),(R Z6172 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z7117,Z2084,Z2084⟩,Z3194⟩,⟨⟨Z471,Z5463,Z471,Z471⟩,⟨(R u32 Z1425 32),(R (R Z6410 u34 34) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),(R (R Z7343 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3579⟩,⟨⟨Z736,Z5716,Z736,Z736⟩,⟨(R u96 Z1599 96),(R (R Z6553 u34 34) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7594 u34 34) u98 98) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4775⟩,⟨⟨Z1071,Z5861,Z1071,Z1071⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6833 u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2876,(R (R (R Z7757 u34 34) u98 98) u116 116),Z2876,Z2876⟩,Z5066⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5287,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1307,(R Z6228 u74 74),Z1307,Z1307⟩,⟨(R Z2161 u34 34),(R (R Z7135 u34 34) u98 98),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3255⟩,⟨⟨Z539,Z5550,Z539,Z539⟩,⟨Z1474,(R Z6440 u122 122),Z1474,Z1474⟩,⟨Z2313,Z7393,Z2313,Z2313⟩,Z3677⟩,⟨⟨(R Z774 u77 77),Z5748,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1645 96),Z6594,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7649 u34 34) u98 98) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4854⟩,⟨⟨Z1129,Z5982,Z1129,Z1129⟩,⟨(R (R Z1975 u98 98) u118 118),Z6921,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,Z3009,Z5123⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5359,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1375,(R Z6282 u122 122),Z1375,Z1375⟩,⟨Z2208,(R Z7246 u74 74),Z2208,Z2208⟩,Z3333⟩,⟨⟨Z567,Z5624,Z567,Z567⟩,⟨(R Z1513 u77 77),Z6488,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨Z2348,(R Z7440 u77 77),Z2348,Z2348⟩,Z3827⟩,⟨⟨Z936,Z5788,Z936,Z936⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6652,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7697,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4924⟩,⟨⟨Z1178,Z6072,Z1178,Z1178⟩,⟨Z2013,(R (R (R Z6995 u34 34) u98 98) u116 116),Z2013,Z2013⟩,Z3054,Z5178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27858 ok27858)
