import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s22841 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 17247584289) (lf 1204359) (lf 1204359)) (node (lf 7583703085) (lf 7748380185467472363532) (lf 7583703085) (lf 7583703085)) (node (lf 135804116164807) (lf 1098969576328740902) (lf 135804116164807) (lf 135804116164807)) (lf 3539297)) (node (node (lf 113811198828687) (lf 1157509776696098838) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651826838) (lf 801725399422943252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14967070927) (lf 9371927861033094037534)) (node (node (lf 828750302635278472) (lf 1157540566243360838) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2105533) (lf 135247849668628) (lf 2105533) (lf 2105533)) (lf 140753663492272) (lf 9371927869829187059758)) (node (node (lf 96218610196615) (lf 6567716504954852261896) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858267791) (lf 84669643653146) (lf 114912858267791) (lf 114912858267791)) (lf 140754603131102) (lf 9371864833728054919240))) (node (node (node (lf 10134610055) (lf 141296371859464) (lf 10134610055) (lf 10134610055)) (node (lf 102816619602099) (lf 738668406630416398) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120901657) (lf 97863917404210) (lf 8120901657) (lf 8120901657)) (lf 3391869)) (node (node (lf 7674638256168252850316) (lf 141297579491354) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 945846087204503572) (lf 16711622809) (lf 16711622809)) (lf 1827025) (lf 7600959370658021179432)) (node (node (lf 981871590655615122) (lf 141301337931858) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 118211393167559) (lf 738672806824542230) (lf 118211393167559) (lf 118211393167559)) (lf 69827109511223) (lf 9297996782744185028662)) (node (node (lf 97318121824421) (lf 7748380183268449107976) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174948559) (lf 7748434241857140441124) (lf 16174948559) (lf 16174948559)) (lf 3383707) (lf 9298122895628379537484))) (node (node (node (lf 92919001391241) (lf 141296640409612) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702591025331) (lf 7305649321597894688782) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033349713947) (lf 7248363588) (lf 50033349713947) (lf 50033349713947)) (lf 9371765728147973521432)) (node (node (lf 30238650343447) (lf 1157560355171254308) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 91267652698132) (lf 4094009373) (lf 4094009373)) (lf 65978214719560) (lf 9372026945722454507560)) (node (node (lf 52228882882575) (lf 1157560360539963508) (lf 52228882882575) (lf 52228882882575)) (node (lf 99135754527527676485861384) (lf 82468338696214) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528440295481) (lf 9298122883533751631926)) (node (node (lf 1433773) (lf 74774978527240) (lf 1433773) (lf 1433773)) (node (lf 117661972979858) (lf 945846087204814884) (lf 117661972979858) (lf 117661972979858)) (lf 3490079) (lf 8855419053356566134862))) (node (node (node (lf 112711552966797) (lf 90162369667092) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407757334) (lf 693636807732150292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 945864780647383110) (lf 8389369885) (lf 8389369885)) (lf 9372080982320913285148)) (node (node (lf 118208171532435) (lf 1157552659529269298) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819325111) (lf 134148203773972) (lf 12819325111) (lf 12819325111)) (lf 68177036410924) (lf 7896026214343152943150)) (node (node (lf 1319071) (lf 675614712372822024) (lf 1319071) (lf 1319071)) (node (lf 59928551710733) (lf 738675005847797786) (lf 59928551710733) (lf 59928551710733)) (lf 68177976049722) (lf 8855364999165921312826)) (node (node (lf 1433647) (lf 76970377510924) (lf 1433647) (lf 1433647)) (node (lf 120960776315090) (lf 801731998103519270) (lf 120960776315090) (lf 120960776315090)) (lf 3408193) (lf 9298239994716249522262)))) (node (node (node (node (lf 303113) (lf 88519813005320) (lf 303113) (lf 303113)) (node (lf 11879702701) (lf 76970780557324) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 9076743931454231822374) (lf 135804116066455) (lf 135804116066455)) (lf 3457393)) (node (node (lf 927837191354310790) (lf 141297311055894) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639541) (lf 945840589646282772) (lf 8120639541) (lf 8120639541)) (lf 17114587351) (lf 7379481348182792060968)) (node (node (lf 1269787) (lf 1157559257941311558) (lf 1269787) (lf 1269787)) (node (lf 2105505) (lf 115456103563284) (lf 2105505) (lf 2105505)) (lf 68727597867061) (lf 9372062977818008420398)) (node (node (lf 100067236446375) (lf 693629113969360904) (lf 100067236446375) (lf 100067236446375)) (node (lf 999913480378695822) (lf 84670583177242) (lf 999913480378695822) (lf 999913480378695822)) (lf 1056895) (lf 8855401035659521736776))) (node (node (node (lf 13355901063) (lf 1157503178955145228) (lf 13355901063) (lf 13355901063)) (node (lf 102266796671155) (lf 891790796242714638) (lf 102266796671155) (lf 102266796671155)) (node (lf 14564384921) (lf 945853783786209330) (lf 14564384921) (lf 14564384921)) (lf 3506559)) (node (node (lf 12013723795) (lf 141297579819034) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751533025091610) (lf 1107975676205760532) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 2105565) (lf 9371864816135868874792)) (node (node (lf 15944730714125) (lf 141302814310504) (lf 15944730714125) (lf 15944730714125)) (node (lf 117661570236615) (lf 738672809508896790) (lf 117661570236615) (lf 117661570236615)) (lf 69277286588470) (lf 8855355989767643299894)) (node (node (lf 97318121824393) (lf 747672313121783816) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948553) (lf 801730901813116964) (lf 16174948553) (lf 16174948553)) (lf 3457297) (lf 9371927886321861476428))) (node (node (node (lf 756688309946753158) (lf 1157515273717448718) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 134702591025317) (lf 738668412401909774) (lf 134702591025317) (lf 134702591025317)) (node (lf 122060556427474) (lf 1044950569250865220) (lf 122060556427474) (lf 122060556427474)) (lf 9372026936926361485336)) (node (node (lf 47281013456919) (lf 1157540564095877158) (lf 47281013456919) (lf 47281013456919)) (node (lf 12685107373) (lf 945853783786012692) (lf 12685107373) (lf 12685107373)) (lf 136355549880520) (lf 8043699245025388494892)) (node (node (lf 86441664369572614550798350) (lf 630578715964833800) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 972891882211819656) (lf 1098960780235669526) (lf 972891882211819656) (lf 972891882211819656)) (lf 136905775554793) (lf 9298140897932261146678)) (node (node (lf 1417261) (lf 74774978576392) (lf 1417261) (lf 1417261)) (node (lf 48933972369477) (lf 1098968476817113124) (lf 48933972369477) (lf 48933972369477)) (lf 3457321) (lf 9150666037728258162766))) (node (node (node (lf 112161730035853) (lf 141299189956628) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015642841239) (lf 82467935666196) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 127551536955466) (lf 14832853149) (lf 14832853149)) (lf 8043555122140730982430)) (node (node (lf 118209782145159) (lf 1157560356110778418) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 945864778902454292) (lf 12819292319) (lf 12819292319)) (lf 69826438094895) (lf 9150485876150976970798)) (node (node (lf 1351717) (lf 801715503818244104) (lf 1351717) (lf 1351717)) (node (lf 13960323212) (lf 738675008666370074) (lf 13960323212) (lf 13960323212)) (lf 68727732019293) (lf 8043744288718243676218)) (node (node (lf 11879702695) (lf 1044912086343385100) (lf 11879702695) (lf 11879702695)) (node (lf 65426781003847) (lf 945847186716393510) (lf 65426781003847) (lf 65426781003847)) (lf 3547567) (lf 9372081014206750490710)))) (node (node (node (node (lf 565261) (lf 74771354361864) (lf 565261) (lf 565261)) (node (lf 11879686313) (lf 76973196476428) (lf 11879686313) (lf 11879686313)) (node (lf 9076770979996205891734) (lf 91266847965222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375481)) (node (node (lf 44531361898509) (lf 1044923634303172630) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 1098962979258581012) (lf 12416639145) (lf 12416639145)) (lf 17114587295) (lf 7600878305864728363048)) (node (node (lf 49481915793435) (lf 141302814277706) (lf 49481915793435) (lf 49481915793435)) (node (lf 5704851525) (lf 127551536955412) (lf 5704851525) (lf 5704851525)) (lf 65978550091828) (lf 9298086853637220974644)) (node (node (lf 1384489) (lf 6567779555349635563528) (lf 1384489) (lf 1384489)) (node (lf 5436448841) (lf 747687703063347236) (lf 5436448841) (lf 5436448841)) (lf 2105597) (lf 9372026963314640552008))) (node (node (node (lf 22541666230281) (lf 1157509776025010188) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 78072707710990) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 1107983372787466290) (lf 16711885001) (lf 16711885001)) (lf 9371765723749927010320)) (node (node (lf 14161436819) (lf 90170758561828) (lf 14161436819) (lf 14161436819)) (node (lf 12819325107) (lf 891803990382395412) (lf 12819325107) (lf 12819325107)) (lf 2105553) (lf 9150512894450206359592)) (node (node (lf 85837127663781805736230924) (lf 141302814425192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1646665) (lf 738672810448420886) (lf 1646665) (lf 1646665)) (lf 139654621749462) (lf 8855364996966898057270)) (node (node (lf 97318121808009) (lf 7748434226463977652232) (lf 97318121808009) (lf 97318121808009)) (node (lf 5772050515) (lf 1044925280483311652) (lf 5772050515) (lf 5772050515)) (lf 3424537) (lf 9298276018015710412876))) (node (node (node (lf 900812294652559497) (lf 141296774234126) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1098981675520925874) (lf 801718803963985934) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 120960977617050) (lf 115456908869700) (lf 120960977617050) (lf 120960977617050)) (lf 7600977378459460927516)) (node (node (lf 100615582834835) (lf 1157559255793827878) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992669) (lf 1107983372787269652) (lf 12684992669) (lf 12684992669)) (lf 1117024664621220008) (lf 9371873825534146887724)) (node (node (lf 7010483411371519295630) (lf 7305541231908302716936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 49483258363979) (lf 82470620446742) (lf 49483258363979) (lf 49483258363979)) (lf 9445854497302812229816) (lf 9372062982216054931510)) (node (node (lf 11879686309) (lf 1044909888528777224) (lf 11879686309) (lf 11879686309)) (node (lf 64327135158293) (lf 945846088949710884) (lf 64327135158293) (lf 64327135158293)) (lf 3391789) (lf 9372081009808703979598))) (node (node (node (lf 43432789811215) (lf 115459526115348) (lf 43432789811215) (lf 43432789811215)) (node (lf 135801968418967) (lf 1044917583901540372) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832738461) (lf 134148606820426) (lf 14832738461) (lf 14832738461)) (lf 8043618172535514284062)) (node (node (lf 7896026202252887867526) (lf 141301337702468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325151) (lf 1098987168514752532) (lf 17114325151) (lf 17114325151)) (lf 69276682272814) (lf 9371864819434403758126)) (node (node (lf 12080971941) (lf 945830694041583624) (lf 12080971941) (lf 12080971941)) (node (lf 1695823) (lf 747682205505208346) (lf 1695823) (lf 1695823)) (lf 140754468700348) (lf 9371909862027747311674)) (node (node (lf 11745419407) (lf 1107962482066096140) (lf 11745419407) (lf 11745419407)) (node (lf 65427317907479) (lf 1098969576328691750) (lf 65427317907479) (lf 65427317907479)) (lf 3391821) (lf 9298276025712291807322)))) (node (node (node (node (lf 9597689991) (lf 141296371580936) (lf 9597689991) (lf 9597689991)) (node (lf 32439284441139) (lf 76973196525580) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385289) (lf 97861501485106) (lf 5973385289) (lf 5973385289)) (lf 3473785)) (node (node (lf 82209907429036952849072136) (lf 1157559254720086038) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 801730896981164052) (lf 12416622745) (lf 12416622745)) (lf 729169) (lf 9371765736944066543656)) (node (node (lf 102814874558611) (lf 141303753916490) (lf 102814874558611) (lf 102814874558611)) (node (lf 47834058006599) (lf 8188182548) (lf 47834058006599) (lf 47834058006599)) (lf 138554908508340) (lf 9371927873127721943092)) (node (node (lf 57727112224777) (lf 7748371176069194350600) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 747687706284572708) (lf 7583965201) (lf 7583965201)) (lf 3449251) (lf 9298086866831360507980))) (node (node (node (lf 92918464454791) (lf 1157552656979132428) (lf 92918464454791) (lf 92918464454791)) (node (lf 64324987297813) (lf 6567734522651896659982) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 945864778902454340) (lf 51133398278219) (lf 51133398278219)) (lf 9372080975723843518480)) (node (node (lf 46731190542357) (lf 1157552658589745188) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 91266713174036) (lf 4094124085) (lf 4094124085)) (lf 66528037642313) (lf 9371909852132142661672)) (node (node (lf 1302559) (lf 17247977580) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 747680008763654166) (lf 57729259986953) (lf 57729259986953)) (lf 1144050661371592886) (lf 9371900852629469298742)) (node (node (lf 8560118009301034123428) (lf 1044909887320522760) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118211795902611) (lf 90168141316132) (lf 118211795902611) (lf 118211795902611)) (lf 3391773) (lf 8855401038958056620110))) (node (node (node (lf 42334217805837) (lf 1157559254183215118) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 945833992576860174) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369947) (lf 8188166212) (lf 8389369947) (lf 8389369947)) (lf 8855419025868775440412)) (node (node (lf 100615582834823) (lf 1157533967831318578) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228341791) (lf 115454224400404) (lf 4228341791) (lf 4228341791)) (lf 68726792233005) (lf 9298140892434703007788)) (node (node (lf 270367) (lf 630578722809937928) (lf 270367) (lf 270367)) (node (lf 59928820162635) (lf 82471559970838) (lf 59928820162635) (lf 59928820162635)) (lf 69827377979451) (lf 9298077849736501100602)) (node (node (lf 12684992653) (lf 693631310173995020) (lf 12684992653) (lf 12684992653)) (node (lf 64327135043605) (lf 90168141660196) (lf 64327135043605) (lf 64327135043605)) (lf 3424565) (lf 9150566962934502342742))) (node (node (node (lf 87420906365063) (lf 17247879188) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010591510958326464662) (lf 1107967979624251412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376087583) (lf 9371864810638310735902)) (node (node (lf 13745439023113) (lf 141303619682372) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564857) (lf 127550328750100) (lf 1564857) (lf 1564857)) (lf 111225898279995991998988336) (lf 9371873826633658515502)) (node (node (lf 3087335463) (lf 1107960283042840584) (lf 3087335463) (lf 3087335463)) (node (lf 43435743043599) (lf 801725400631099418) (lf 43435743043599) (lf 43435743043599)) (lf 69827243728959) (lf 9150666026733141884986)) (node (node (lf 3288719405) (lf 738667309266403340) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415303) (lf 945847186716442662) (lf 135804250415303) (lf 135804250415303)) (lf 3440993) (lf 9372063014101892137072))))) (node (node (node (node (node (lf 1196166) (lf 17247862817) (lf 1196166) (lf 1196166)) (node (lf 3288670225) (lf 747674511339733004) (lf 3288670225) (lf 3288670225)) (node (lf 118211661586583) (lf 1107976775717699622) (lf 118211661586583) (lf 118211661586583)) (lf 3375473)) (node (node (lf 783713206245908614) (lf 1157515274254319638) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653868811560468630) (lf 84666958954516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114587355) (lf 9298239963929923944478)) (node (node (lf 972878685320454294) (lf 1157552660871446598) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1515697) (lf 8187887636) (lf 1515697) (lf 1515697)) (lf 140753663295664) (lf 9150666020136072118318)) (node (node (lf 100616656707719) (lf 675614715459846152) (lf 100616656707719) (lf 100616656707719)) (node (lf 122609439662223) (lf 84669777870874) (lf 122609439662223) (lf 122609439662223)) (lf 1153061708849987774) (lf 8855365006862502707272))) (node (node (node (lf 11208351879) (lf 141296371875848) (lf 11208351879) (lf 11208351879)) (node (lf 100617462112403) (lf 747675606019375118) (lf 100617462112403) (lf 100617462112403)) (node (lf 14564384981) (lf 1107983372787417138) (lf 14564384981) (lf 14564384981)) (lf 3416479)) (node (node (lf 7674638256168252850312) (lf 141297579540506) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 1044925280483049492) (lf 1531963) (lf 1531963)) (lf 2105567) (lf 7896107275837910876200)) (node (node (lf 981886983818403986) (lf 1157559258746617938) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 113812943986823) (lf 738672807227195414) (lf 113812943986823) (lf 113812943986823)) (lf 66528440148023) (lf 8855337975369133785142)) (node (node (lf 101716168335525) (lf 747672312182259720) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448465) (lf 801730900873592868) (lf 14027448465) (lf 14027448465)) (lf 3375377) (lf 8855419052257054507084))) (node (node (node (lf 110511187435657) (lf 141296773791758) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915996995749) (lf 738668409180684302) (lf 103915996995749) (lf 103915996995749)) (node (lf 67626072694811) (lf 7382581316) (lf 67626072694811) (lf 67626072694811)) (lf 9371864807339775852568)) (node (node (lf 47830836387863) (lf 1157522971909570598) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 97861098684436) (lf 8389107757) (lf 8389107757)) (lf 61579698176040) (lf 9372062974519473537064)) (node (node (lf 52231030431767) (lf 141303619731572) (lf 52231030431767) (lf 52231030431767)) (node (lf 119310502125705) (lf 945838390623371286) (lf 119310502125705) (lf 119310502125705)) (lf 113643749955258445950812216) (lf 9371909859828724056118)) (node (node (lf 1532077) (lf 7748524298456525225992) (lf 1532077) (lf 1532077)) (node (lf 119860996235410) (lf 1044925280483360804) (lf 119860996235410) (lf 119860996235410)) (lf 3522847) (lf 9150566958536455831630))) (node (node (node (lf 94568470151309) (lf 90170758299668) (lf 94568470151309) (lf 94568470151309)) (node (lf 101717107859607) (lf 738672804676943892) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 945864780781600838) (lf 14832853205) (lf 14832853205)) (lf 6715371534432717832222)) (node (node (lf 118209782145171) (lf 141299190431794) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325103) (lf 135247849619476) (lf 12819325103) (lf 12819325103)) (lf 69826572574799) (lf 9150404811357684154414)) (node (node (lf 1319069) (lf 693629111150739464) (lf 1319069) (lf 1319069)) (node (lf 59928551661581) (lf 7305649328194964455450) (lf 59928551661581) (lf 59928551661581)) (lf 69277487677498) (lf 9298086856935755857978)) (node (node (lf 61026049777679) (lf 891789696731086860) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854716114) (lf 7748434242956652068902) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3440961) (lf 9372026971011221946454)))) (node (node (node (node (lf 565257) (lf 141296371138568) (lf 565257) (lf 565257)) (node (lf 11879702697) (lf 945832893065232396) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 945847189400862758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3482023)) (node (node (lf 1187857) (lf 1157533965952270358) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 1044919782924828692) (lf 8120639529) (lf 8120639529)) (lf 14967038111) (lf 8855220874082240544808)) (node (node (lf 32437673631771) (lf 1157560357452955718) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445588753034933305504) (lf 1098993765584617492) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 66528305913909) (lf 9372080992216517935150)) (node (node (lf 95668787273862) (lf 8559982879317617229832) (lf 95668787273862) (lf 95668787273862)) (node (lf 5436465225) (lf 9076843004048964386842) (lf 5436465225) (lf 5436465225)) (lf 1056889) (lf 9150548940839411433544))) (node (node (node (lf 13356032135) (lf 88520081440780) (lf 13356032135) (lf 13356032135)) (node (lf 100067639189650) (lf 78070291791886) (lf 100067639189650) (lf 100067639189650)) (node (lf 14564368585) (lf 1044932977064755250) (lf 14564368585) (lf 14564368585)) (lf 7895963147455695224848)) (node (node (lf 14161207443) (lf 141297579835418) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 90168141053972) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1810593) (lf 7896134297435675148328)) (node (node (lf 51129237020685) (lf 141302814326888) (lf 51129237020685) (lf 51129237020685)) (node (lf 113263121064070) (lf 738672809643114518) (lf 113263121064070) (lf 113263121064070)) (lf 65978684325942) (lf 9371864823832450269238)) (node (node (lf 101716168335497) (lf 801715505026449416) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027399313) (lf 891802890871013412) (lf 14027399313) (lf 14027399313)) (lf 3490065) (lf 9150666036628746534988))) (node (node (node (lf 900803498022609030) (lf 1157516373229092878) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 134702859460773) (lf 747675608032788494) (lf 134702859460773) (lf 134702859460773)) (node (lf 999920078253867162) (lf 115455969345604) (lf 999920078253867162) (lf 999920078253867162)) (lf 9372080980121890029592)) (node (node (lf 47282624069655) (lf 1157552658723962918) (lf 47282624069655) (lf 47282624069655)) (node (lf 12685107357) (lf 1044932977064558612) (lf 12685107357) (lf 12685107357)) (lf 136355549880488) (lf 9371864818334892130348)) (node (node (lf 86441664369572614550765582) (lf 5534653800828964536328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8560262142083443769480) (lf 1107967979624628246) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905775554745) (lf 9150666024534118629430)) (node (node (lf 11068316686594672459788) (lf 8560235080896750436360) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 51132995625029) (lf 1107975676206071844) (lf 51132995625029) (lf 51132995625029)) (lf 3506473) (lf 9298239990318203011150))) (node (node (node (lf 918828892453732493) (lf 10805084180) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322675) (lf 891795194289242132) (lf 135802505322675) (lf 135802505322675)) (node (lf 14832804045) (lf 134148204101706) (lf 14832804045) (lf 14832804045)) (lf 7896026205547059920926)) (node (node (lf 6715326495144419672198) (lf 141299190546482) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325175) (lf 1044943972181000212) (lf 17114325175) (lf 17114325175)) (lf 69276749652046) (lf 7600977388355065577518)) (node (node (lf 3557105701) (lf 74771354255368) (lf 3557105701) (lf 3557105701)) (node (lf 120960239378572) (lf 738675009471676442) (lf 120960239378572) (lf 120960239378572)) (lf 68727732019261) (lf 8855401027962940342330)) (node (node (lf 11879702671) (lf 76973061865484) (lf 11879702671) (lf 11879702671)) (node (lf 47834326425623) (lf 1044926379994939430) (lf 47834326425623) (lf 47834326425623)) (lf 3457353) (lf 9150666044325327929434)))) (node (node (node (node (lf 303125) (lf 74775448289288) (lf 303125) (lf 303125)) (node (lf 16174686381) (lf 1098955282677530636) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061472918) (lf 1107976775717978150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408249)) (node (node (lf 26939175854089) (lf 1157552657650221078) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639129) (lf 1107970178647539732) (lf 12416639129) (lf 12416639129)) (lf 778333) (lf 7896026211044618059816)) (node (node (lf 49481915809819) (lf 17247862858) (lf 49481915809819) (lf 49481915809819)) (node (lf 5704884293) (lf 134148204101652) (lf 5704884293) (lf 5704884293)) (lf 138555110105300) (lf 8855419039062914973748)) (node (node (lf 22542605918217) (lf 738665110243147784) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965261) (lf 7748380198661611896868) (lf 7583965261) (lf 7583965261)) (lf 2105593) (lf 9372062992111659581512))) (node (node (node (lf 40133852274697) (lf 88520081833996) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140480991253) (lf 78073513017358) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564270233) (lf 97864722759730) (lf 14564270233) (lf 14564270233)) (lf 9150485859658302554128)) (node (node (lf 945853788618670227) (lf 141298250580004) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819325083) (lf 91264431472660) (lf 12819325083) (lf 12819325083)) (lf 1712289) (lf 9371873823335123632168)) (node (node (lf 990895282853224602) (lf 17247879276) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 48933166964805) (lf 747680006079299606) (lf 48933166964805) (lf 48933166964805)) (lf 139654621749430) (lf 9150512902146787754038)) (node (node (lf 101716168319113) (lf 891787497708224520) (lf 101716168319113) (lf 101716168319113)) (node (lf 6040485971) (lf 90167201792036) (lf 6040485971) (lf 6040485971)) (lf 3473689) (lf 9372062994310682837068))) (node (node (node (lf 1155085) (lf 1157552657113350158) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925860) (lf 801718806245687310) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122060489244826) (lf 1099005860212703300) (lf 122060489244826) (lf 122060489244826)) (lf 9371864809538799108124)) (node (node (lf 118207768879251) (lf 1157560355305472038) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091053) (lf 97864722563092) (lf 16980091053) (lf 16980091053)) (lf 68727060930637) (lf 8043744281021662281772)) (node (node (lf 8191210140627843104918) (lf 630578719588712456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5235114059) (lf 82470754664470) (lf 5235114059) (lf 5235114059)) (lf 9445854497302006923448) (lf 9372080996614564446262)) (node (node (lf 11879686285) (lf 639588114242846732) (lf 11879686285) (lf 11879686285)) (node (lf 64327672045637) (lf 9002956954059747770404) (lf 64327672045637) (lf 64327672045637)) (lf 3457325) (lf 9372026969911710318676))) (node (node (node (lf 43433863553039) (lf 141301337702420) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642742935) (lf 82470620020756) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353181) (lf 9076843034835289964626) (lf 16980353181) (lf 16980353181)) (lf 9150485867354883948574)) (node (node (lf 7896026205551489900678) (lf 141302814277700) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516145) (lf 1107994367903711252) (lf 516145) (lf 516145)) (lf 1974385) (lf 7896134300734210031662)) (node (node (lf 12081004709) (lf 1044909887320129544) (lf 12081004709) (lf 12081004709)) (node (lf 44535523139655) (lf 7748380193164053757978) (lf 44535523139655) (lf 44535523139655)) (lf 2089087) (lf 8855419042361449857082)) (node (node (lf 12819226767) (lf 76974001389580) (lf 12819226767) (lf 12819226767)) (node (lf 65426780905495) (lf 1107976775717650470) (lf 65426780905495) (lf 65426780905495)) (lf 3391829) (lf 9372063002007264231514)))) (node (node (node (node (lf 10134560903) (lf 945844441561317384) (lf 10134560903) (lf 10134560903)) (node (lf 3624304691) (lf 1107962482066538508) (lf 3624304691) (lf 3624304691)) (node (lf 8120901717) (lf 945853783786160178) (lf 8120901717) (lf 8120901717)) (lf 3506553)) (node (node (lf 82209907429036952849055752) (lf 1157560354231730198) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 90164517175316) (lf 16711622837) (lf 16711622837)) (lf 106390194915959185433296928) (lf 7379535391378320605224)) (node (node (lf 120407060603027) (lf 17247977546) (lf 120407060603027) (lf 120407060603027)) (node (lf 5235081287) (lf 693636810550755350) (lf 5235081287) (lf 5235081287)) (lf 1135043461982617780) (lf 9372026952319524274228)) (node (node (lf 57727649128457) (lf 738665113061720072) (lf 57727649128457) (lf 57727649128457)) (node (lf 4132435506966810918928) (lf 801730898189238308) (lf 4132435506966810918928) (lf 4132435506966810918928)) (lf 3482023) (lf 9371873843126332932172))) (node (node (node (lf 110510650499207) (lf 141296640294924) (lf 110510650499207) (lf 110510650499207)) (node (lf 93091568025198314593337364) (lf 693632412504244238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626206978123) (lf 108859839004740) (lf 67626206978123) (lf 67626206978123)) (lf 8855139800492854706200)) (node (node (lf 46732801155093) (lf 141298250907684) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 91266847391764) (lf 8389107771) (lf 8389107771)) (lf 66528037642281) (lf 8855419032465845207080)) (node (node (lf 17044242358287) (lf 141303619682414) (lf 17044242358287) (lf 17044242358287)) (node (lf 57730333745221) (lf 801723201607843862) (lf 57730333745221) (lf 57730333745221)) (lf 139654554370230) (lf 8043744286519220420662)) (node (node (lf 8560118009301034123400) (lf 74774173220872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410819158163) (lf 891802891139465252) (lf 120410819158163) (lf 120410819158163)) (lf 3440925) (lf 9150548944137946316878))) (node (node (node (lf 95118293082253) (lf 1157560353694859278) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258023) (lf 78073513410574) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820749) (lf 8188182596) (lf 6241820749) (lf 6241820749)) (lf 9371927859933582409756)) (node (node (lf 118207768879239) (lf 141299190153266) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309023) (lf 127550328700948) (lf 4228309023) (lf 4228309023)) (lf 68177238007884) (lf 9150666019036560490540)) (node (node (lf 270365) (lf 639585915219591176) (lf 270365) (lf 270365)) (node (lf 51132458688581) (lf 9002956946363166375958) (lf 51132458688581) (lf 51132458688581)) (lf 68727731871803) (lf 9371864826031473524794)) (node (node (lf 97318390243469) (lf 738667307118788620) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400518164) (lf 9076897052742051069988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3359031) (lf 9298140915524447191126))) (node (node (node (lf 96216999387271) (lf 141303619682324) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651925158) (lf 82471559544852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376054815) (lf 8855364983772758523934)) (node (node (lf 84628054252200188107210772) (lf 141303753916484) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564849) (lf 7248363540) (lf 1564849) (lf 1564849)) (lf 111225898279995991730552880) (lf 8043744282121173909550)) (node (node (lf 3624206375) (lf 74774978134024) (lf 3624206375) (lf 3624206375)) (node (lf 61029271330891) (lf 84667361951770) (lf 61029271330891) (lf 61029271330891)) (lf 69827243663455) (lf 9298239979323086733370)) (node (node (lf 3288719377) (lf 7305649320498383061004) (lf 3288719377) (lf 3288719377)) (node (lf 122609976631495) (lf 1044926379994988582) (lf 122609976631495) (lf 122609976631495)) (lf 3473761) (lf 9372081028500401651824))))) (node (node (node (node (node (lf 106505) (lf 1157502079175065608) (lf 106505) (lf 106505)) (node (lf 7583703081) (lf 801717704049704972) (lf 7583703081) (lf 7583703081)) (node (lf 135804116164759) (lf 91267652993062) (lf 135804116164759) (lf 135804116164759)) (lf 3408241)) (node (node (lf 927828394321764486) (lf 1157516373765963798) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825655833) (lf 891797393312530452) (lf 3825655833) (lf 3825655833)) (lf 14967070879) (lf 9372026940224896368670)) (node (node (lf 7969822190145161576584) (lf 141300532609094) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105529) (lf 1044950569250865172) (lf 2105529) (lf 2105529)) (lf 2007157) (lf 9298239972726016966702)) (node (node (lf 100617059360903) (lf 675614715862499336) (lf 100617059360903) (lf 100617059360903)) (node (lf 122059751022790) (lf 1098962979258925082) (lf 122059751022790) (lf 122059751022790)) (lf 140754602934462) (lf 9150512912042392404040))) (node (node (node (lf 13355835527) (lf 1157559253780561928) (lf 13355835527) (lf 13355835527)) (node (lf 102816485367955) (lf 801718802353127438) (lf 102816485367955) (lf 102816485367955)) (node (lf 14564384969) (lf 97864722710578) (lf 14564384969) (lf 14564384969)) (lf 3473789)) (node (node (lf 7674638256168252833928) (lf 1157540563290570778) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67623924949019) (lf 90167201529876) (lf 67623924949019) (lf 67623924949019)) (lf 1810649) (lf 8043681228427855724584)) (node (node (lf 981886983952621714) (lf 1157560358258262098) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 118210990497927) (lf 7748371183765775745046) (lf 118210990497927) (lf 118210990497927)) (lf 69826975031351) (lf 9150485880549023481910)) (node (node (lf 92919941079177) (lf 747672312316477448) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432137) (lf 801730901007810596) (lf 14027432137) (lf 14027432137)) (lf 3408145) (lf 9150566957436944203852))) (node (node (node (lf 110512261177481) (lf 1157507577135939598) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702859460787) (lf 7748371179367729233934) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626072629275) (lf 135247849668676) (lf 67626072629275) (lf 67626072629275)) (lf 8855419023669752184856)) (node (node (lf 47832447000599) (lf 1157533967026012198) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 891810587452260372) (lf 8389107741) (lf 8389107741)) (lf 65977744687144) (lf 9372080988917983051816)) (node (node (lf 86441664234464075638292494) (lf 141303753949302) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 128106595147913) (lf 1044917583901917206) (lf 128106595147913) (lf 128106595147913)) (lf 113643749955258445145505848) (lf 8855419040162426601526)) (node (node (lf 1532079) (lf 9076689871766028861448) (lf 1532079) (lf 1532079)) (node (lf 119861130453138) (lf 90167201841188) (lf 119861130453138) (lf 119861130453138)) (lf 3408169) (lf 9298140911126400680014))) (node (node (node (lf 112160656195725) (lf 90168610816020) (lf 112160656195725) (lf 112160656195725)) (node (lf 135802102669479) (lf 747680004065902612) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853197) (lf 9076743949046417866822) (lf 14832853197) (lf 14832853197)) (lf 7379454321087469649950)) (node (node (lf 100615985488007) (lf 141299190448178) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819325087) (lf 8187838484) (lf 12819325087) (lf 12819325087)) (lf 69826572574767) (lf 9371783754641110941742)) (node (node (lf 1319065) (lf 738665108095533064) (lf 1319065) (lf 1319065)) (node (lf 100344827939109294114947084) (lf 738675006250450970) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2072701) (lf 9371873833230728282170)) (node (node (lf 61027123585039) (lf 76970780164108) (lf 61027123585039) (lf 61027123585039)) (node (lf 134155184308437) (lf 891803990382641190) (lf 134155184308437) (lf 134155184308437)) (lf 3473729) (lf 9298276023513268551766)))) (node (node (node (node (lf 172045) (lf 1157507576733286408) (lf 172045) (lf 172045)) (node (lf 11879702673) (lf 1044912086343778316) (lf 11879702673) (lf 11879702673)) (node (lf 8191327264458147414166) (lf 1044926380263669798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3506545)) (node (node (lf 9346855575561) (lf 141297311105046) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 84669643309076) (lf 8120639513) (lf 8120639513)) (lf 17114587343) (lf 9150368779262130241576)) (node (node (lf 50029859676187) (lf 141300532723782) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 1108000964973576212) (lf 46734412161093) (lf 46734412161093)) (lf 68177774944340) (lf 9371765743541136310324)) (node (node (lf 100066833784966) (lf 9076491713382424199176) (lf 100066833784966) (lf 100066833784966)) (node (lf 7583965263) (lf 747687702660694052) (lf 7583965263) (lf 7583965263)) (lf 1056881) (lf 8855419050058031251528))) (node (node (node (lf 1122313) (lf 141296639574028) (lf 1122313) (lf 1122313)) (node (lf 102266662445202) (lf 945833992576466958) (lf 102266662445202) (lf 102266662445202)) (node (lf 16711885013) (lf 97863783235634) (lf 16711885013) (lf 16711885013)) (lf 7896026197850478526480)) (node (node (lf 12013756563) (lf 1157560354500165658) (lf 12013756563) (lf 12013756563)) (node (lf 12685107379) (lf 801731996492808212) (lf 12685107379) (lf 12685107379)) (lf 1777873) (lf 8043708250025619996712)) (node (node (lf 85837127663781805736280084) (lf 1157559260223012968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117661167575174) (lf 9002749780780306956310) (lf 117661167575174) (lf 117661167575174)) (lf 69277219209270) (lf 7896134305132256542774)) (node (node (lf 128105521160359) (lf 7305712368694143107080) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 90164920090660) (lf 1728595) (lf 1728595)) (lf 3522833) (lf 9298239989218691383372))) (node (node (node (lf 900812294115631238) (lf 1157522970298957838) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 846777897163571364) (lf 747675608435441678) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 999920078253867162) (lf 115456103563332) (lf 999920078253867162) (lf 999920078253867162)) (lf 9371756723147742019612)) (node (node (lf 47282624118807) (lf 141298385125414) (lf 47282624118807) (lf 47282624118807)) (node (lf 12685058221) (lf 97863783038996) (lf 12685058221) (lf 12685058221)) (lf 131957033337000) (lf 7896134299634698403884)) (node (node (lf 87421577519247) (lf 5682227753418909384712) (lf 87421577519247) (lf 87421577519247)) (node (lf 1044953874766045320) (lf 82471559921686) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 136905775456441) (lf 9298239977124063477814)) (node (node (lf 11068532865974057410572) (lf 9076743914961557405704) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 64327135158341) (lf 90168141365284) (lf 64327135158341) (lf 64327135158341)) (lf 3522857) (lf 9372026966613175435342))) (node (node (node (lf 1171471) (lf 17247535124) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 82468338319380) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353237) (lf 8188166218) (lf 16980353237) (lf 16980353237)) (lf 9150404802561591132190)) (node (node (lf 7895918115861830975622) (lf 141300532297796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 108858899480596) (lf 12819226783) (lf 12819226783)) (lf 69276749652014) (lf 8043699246124900122670)) (node (node (lf 99517413531813) (lf 891787497707831304) (lf 99517413531813) (lf 99517413531813)) (node (lf 14765629580) (lf 747682205102555162) (lf 14765629580) (lf 14765629580)) (lf 114852675792889672658288700) (lf 9150548933142830039098)) (node (node (lf 97318524477583) (lf 76973196083212) (lf 97318524477583) (lf 97318524477583)) (node (lf 65426781003799) (lf 91266713419814) (lf 65426781003799) (lf 65426781003799)) (lf 3490121) (lf 9298239996915272777818)))) (node (node (node (node (lf 565269) (lf 141296371531784) (lf 565269) (lf 565269)) (node (lf 11879653521) (lf 1107962482066489356) (lf 11879653521) (lf 11879653521)) (node (lf 9076798001593970114710) (lf 91267653271590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424633)) (node (node (lf 82208726765350394861289480) (lf 141297311383574) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 84670582833172) (lf 16711622839) (lf 16711622839)) (lf 778329) (lf 8855256902879259574312)) (node (node (lf 87421711769747) (lf 17247879242) (lf 87421711769747) (lf 87421711769747)) (node (lf 46184589230149) (lf 8188166164) (lf 46184589230149) (lf 46184589230149)) (lf 138555110105268) (lf 9150566944242804670516)) (node (node (lf 57727112241189) (lf 7305649318299359805448) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965257) (lf 8560036937906308562980) (lf 7583965257) (lf 7583965257)) (lf 2105585) (lf 9372081006510169096264))) (node (node (node (lf 40134926082057) (lf 141296639967244) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 675618013994729486) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711884953) (lf 945853785531105330) (lf 16711884953) (lf 16711884953)) (lf 9371864802941729341456)) (node (node (lf 1946361877) (lf 1157533966891794468) (lf 1946361877) (lf 1946361877)) (node (lf 12550824091) (lf 945847186716147732) (lf 12550824091) (lf 12550824091)) (lf 9445732885817342951584) (lf 8855401018067335692328)) (node (node (lf 8117414157133615939724) (lf 141303619682412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 747680006481952790) (lf 57729259987013) (lf 57729259987013)) (lf 1144050661371592886) (lf 9298086854736732602422)) (node (node (lf 128104447385737) (lf 74771757301768) (lf 128104447385737) (lf 128104447385737)) (node (lf 6040502355) (lf 90167336009764) (lf 6040502355) (lf 6040502355)) (lf 3490073) (lf 9372081008709192351820))) (node (node (node (lf 24740957921293) (lf 141296774512654) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 801718807185211406) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 1108013059601662020) (lf 6241869909) (lf 6241869909)) (lf 9371873816738053865500)) (node (node (lf 100615985504407) (lf 141298385240102) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 108856349327380) (lf 16980091037) (lf 16980091037)) (lf 68727060930605) (lf 8855419034664868462636)) (node (node (lf 8191210140627843104910) (lf 630578722004631560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6040420427) (lf 1098960780235718678) (lf 6040420427) (lf 6040420427)) (lf 9445854496202495295672) (lf 8855337977568157040698)) (node (node (lf 12684992677) (lf 639588117464072204) (lf 12684992677) (lf 12684992677)) (node (lf 51132995510293) (lf 9076743930354720194596) (lf 51132995510293) (lf 51132995510293)) (lf 3359023) (lf 9372081013107238862932))) (node (node (node (lf 43433863667727) (lf 141302814277652) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322663) (lf 82470754238484) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087631) (lf 1098993765584830546) (lf 6376087631) (lf 6376087631)) (lf 7600977379558972555294)) (node (node (lf 7896026205551422750854) (lf 17247862852) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96718788214909369626001440) (lf 108859839004692) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 62129856946281) (lf 8043708253324154880046)) (node (node (lf 1368103) (lf 74774038609928) (lf 1368103) (lf 1368103)) (node (lf 61028331806795) (lf 747682207786909722) (lf 61028331806795) (lf 61028331806795)) (lf 69827243729007) (lf 9150566947541339553850)) (node (node (lf 105015105872015) (lf 675616914483101708) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748167) (lf 91267652943910) (lf 119311441748167) (lf 119311441748167)) (lf 3375457) (lf 9372081016405773746266)))) (node (node (node (node (lf 11208302727) (lf 1157540562082611208) (lf 11208302727) (lf 11208302727)) (node (lf 3892740147) (lf 675618010907705358) (lf 3892740147) (lf 3892740147)) (node (lf 5973385241) (lf 1044932977064706098) (lf 5973385241) (lf 5973385241)) (lf 3539321)) (node (node (lf 79724190736521) (lf 141297311498262) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 891802890870751252) (lf 12416524441) (lf 12416524441)) (lf 1827037) (lf 8855274917277769089064)) (node (node (lf 120409073885339) (lf 1157552661676752978) (lf 120409073885339) (lf 120409073885339)) (node (lf 5771952199) (lf 6125057705276382412822) (lf 5771952199) (lf 5771952199)) (lf 2023543) (lf 9372080995515052818484)) (node (node (lf 89464347826477860678582280) (lf 747672309497905160) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448525) (lf 7305712384087305895972) (lf 14027448525) (lf 14027448525)) (lf 3514795) (lf 9371900864724097204300))) (node (node (node (lf 92919001325703) (lf 141296640311308) (lf 92919001325703) (lf 92919001325703)) (node (lf 93091568025198314593222676) (lf 6567779558648170446862) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232909905995) (lf 115454224449604) (lf 52232909905995) (lf 52232909905995)) (lf 6198817661073102192664)) (node (node (lf 46732801187861) (lf 141298250924068) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 1098969576328445972) (lf 4094074909) (lf 4094074909)) (lf 62129453998121) (lf 9150566937645734903848)) (node (node (lf 52228882915343) (lf 141303753916526) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259970569) (lf 7748434234160559046678) (lf 57729259970569) (lf 57729259970569)) (lf 2039929) (lf 8855401025763917086774)) (node (node (lf 8560118009301034107016) (lf 1098953083654275080) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119861130461395) (lf 7748524313849688014884) (lf 119861130461395) (lf 119861130461395)) (lf 3359007) (lf 9298122896727891165262))) (node (node (node (lf 112710479126669) (lf 141296774627342) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258007) (lf 78072573935630) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820701) (lf 135248118464580) (lf 6241820701) (lf 6241820701)) (lf 9298239962830412316700)) (node (node (lf 118209782161559) (lf 945853789087875122) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 7248314388) (lf 4228243487) (lf 4228243487)) (lf 68177238007852) (lf 9372026947921477763116)) (node (node (lf 270361) (lf 639585918440816648) (lf 270361) (lf 270361)) (node (lf 59928551710789) (lf 9076743922658138800150) (lf 59928551710789) (lf 59928551710789)) (lf 69827243499579) (lf 7896134307331279798330)) (node (node (lf 103915460010125) (lf 747674506507747340) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704738771155) (lf 801731997700866086) (lf 134704738771155) (lf 134704738771155)) (lf 3359035) (lf 9371927891819419615318))) (node (node (node (lf 113809185431687) (lf 141303753916436) (lf 113809185431687) (lf 113809185431687)) (node (lf 9076653869361651925142) (lf 738675003700232212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8523604047) (lf 8855419026968287068190)) (node (node (lf 84628054252200188107210760) (lf 17247977540) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105535) (lf 7382581268) (lf 2105535) (lf 2105535)) (lf 111225898279994892218925104) (lf 9150548926545760272430)) (node (node (lf 3624255527) (lf 6051207670890045292552) (lf 3624255527) (lf 3624255527)) (node (lf 61028197556239) (lf 945840589646626842) (lf 61028197556239) (lf 61028197556239)) (lf 69827243663423) (lf 9372026955618059157562)) (node (node (lf 7583703087) (lf 7748371178268217606156) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068499) (lf 91266713468966) (lf 135804653068499) (lf 135804653068499)) (lf 3490145) (lf 9372081032898448162936))))) (node (node (node (node (node (lf 172041) (lf 1157503178686709768) (lf 172041) (lf 172041)) (node (lf 7583703057) (lf 891789696731480076) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068487) (lf 945847188595556390) (lf 135804653068487) (lf 135804653068487)) (lf 3441009)) (node (node (lf 927837190414786694) (lf 1157522970835828758) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8120639543) (lf 84667361607700) (lf 8120639543) (lf 8120639543)) (lf 14967038159) (lf 9372080983420424912926)) (node (node (lf 972878685320454280) (lf 141300532625478) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105521) (lf 115455969345556) (lf 2105521) (lf 2105521)) (lf 68727597867093) (lf 9372026949020989390894)) (node (node (lf 819750800968704134) (lf 9076473698983914684424) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 122059751022734) (lf 1107970178647883802) (lf 122059751022734) (lf 122059751022734)) (lf 2105473) (lf 9371873840927309676616))) (node (node (node (lf 11208417415) (lf 1157560353292206088) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 78069889138702) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711885015) (lf 7748524321546269409330) (lf 16711885015) (lf 16711885015)) (lf 3383707)) (node (node (lf 10403111059) (lf 1157552657918656538) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051482) (lf 90167335747604) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1810641) (lf 9371846801737359360040)) (node (node (lf 1286173) (lf 141301338030162) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 8560027923010472411158) (lf 118211393151111) (lf 118211393151111)) (lf 69277286588502) (lf 9371846809433940754486)) (node (node (lf 128104447402149) (lf 9076545756577952743432) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432081) (lf 9076599815166644076580) (lf 14027432081) (lf 14027432081)) (lf 3440913) (lf 9298140910026889052236))) (node (node (node (lf 110512261243017) (lf 1157509776159227918) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702322573477) (lf 9076536752677232869390) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610245066907) (lf 8187887684) (lf 122610245066907) (lf 122610245066907)) (lf 9298239960631389061144)) (node (node (lf 47832447049751) (lf 141298384846886) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 97861501337620) (lf 12685107381) (lf 12685107381)) (lf 136904835670185) (lf 9371765739143089799212)) (node (node (lf 86441664369572614550798358) (lf 5239505895649074839560) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1044953874766045382) (lf 82470754615318) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 113643749955257345633878072) (lf 9150566945342316298294)) (node (node (lf 12483674284) (lf 74774173270024) (lf 12483674284) (lf 12483674284)) (node (lf 1744981) (lf 90167336058916) (lf 1744981) (lf 1744981)) (lf 3424553) (lf 9371927887421373104206))) (node (node (node (lf 112161729937549) (lf 141298250317844) (lf 112161729937549) (lf 112161729937549)) (node (lf 105015642841255) (lf 801723200399654932) (lf 105015642841255) (lf 105015642841255)) (node (lf 16980353243) (lf 1107994367904038982) (lf 16980353243) (lf 16980353243)) (lf 7895963155152276619294)) (node (node (lf 118209782210711) (lf 1157559256599134258) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 108856617779220) (lf 12819292335) (lf 12819292335)) (lf 62129856700463) (lf 8855337970971087274030)) (node (node (lf 1319057) (lf 747672307484491784) (lf 1319057) (lf 1319057)) (node (lf 14765654221) (lf 7748371185964799000602) (lf 14765654221) (lf 14765654221)) (lf 68727732084845) (lf 8855392020763685584954)) (node (node (lf 11142328850567662002190) (lf 945832893064839180) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1761367) (lf 91264431718438) (lf 1761367) (lf 1761367)) (lf 3522881) (lf 9372062999808240975958)))) (node (node (node (node (lf 303117) (lf 1157515273314795528) (lf 303117) (lf 303117)) (node (lf 16174686383) (lf 76973062258700) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571222) (lf 1044926380397887526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3539313)) (node (node (lf 26939175854093) (lf 1157540563022135318) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 84669777526804) (lf 12416639157) (lf 12416639157)) (lf 14966972575) (lf 7379517376979811090472)) (node (node (lf 50031738740763) (lf 141301337702474) (lf 50031738740763) (lf 50031738740763)) (node (lf 5167980613) (lf 1108013059601661972) (lf 5167980613) (lf 5167980613)) (lf 68177774944308) (lf 9371864822732938641460)) (node (node (lf 100067236438150) (lf 6125057697579801018376) (lf 100067236438150) (lf 100067236438150)) (node (lf 5436465169) (lf 7305658340891777351716) (lf 5436465169) (lf 5436465169)) (lf 2105599) (lf 9298239987019668127816))) (node (node (node (lf 4899282953) (lf 1157507577001721868) (lf 4899282953) (lf 4899282953)) (node (lf 102266796662930) (lf 1044913185855012878) (lf 102266796662930) (lf 102266796662930)) (node (lf 14564368537) (lf 97863917453362) (lf 14564368537) (lf 14564368537)) (lf 9150404794865009737744)) (node (node (lf 14161240211) (lf 141297579933722) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 91264028819476) (lf 103916399648923) (lf 103916399648923)) (lf 2105561) (lf 8855364989270316662824)) (node (node (lf 85837127663781805736280076) (lf 1157560359734657128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661570228358) (lf 9076536757075279380502) (lf 117661570228358) (lf 117661570228358)) (lf 136905775308983) (lf 8043708257722201391158)) (node (node (lf 128104447402121) (lf 801715505429102600) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 945846087204765732) (lf 50033618231379) (lf 50033618231379)) (lf 3408153) (lf 9372026965513663807564))) (node (node (node (lf 900812294652502150) (lf 1157533965415399438) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 9002857885867424759972) (lf 801718803561332750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122060556427418) (lf 1108000964973576260) (lf 122060556427418) (lf 122060556427418)) (lf 9371765730346996776988)) (node (node (lf 87421443301523) (lf 141298385141798) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058205) (lf 97863917256724) (lf 12685058205) (lf 12685058205)) (lf 136355079848104) (lf 8855364991469339918380)) (node (node (lf 105014032031887) (lf 630578719186059272) (lf 105014032031887) (lf 105014032031887)) (node (lf 50033081294923) (lf 1044917583901966358) (lf 50033081294923) (lf 50033081294923)) (lf 9445854497302812360888) (lf 9372026953419035902006)) (node (node (lf 90673421238059478307602444) (lf 9076842994153359736840) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 46734814781461) (lf 8560235096289913225252) (lf 46734814781461) (lf 46734814781461)) (lf 3375405) (lf 9372062995410194464846))) (node (node (node (lf 25840603766799) (lf 141300532297748) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418983) (lf 945838390622994452) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832803997) (lf 135247849963594) (lf 14832803997) (lf 14832803997)) (lf 9371765731446508404766)) (node (node (lf 7896026205551489900690) (lf 17247584324) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17114325167) (lf 108859033698324) (lf 17114325167) (lf 17114325167)) (lf 61580100878382) (lf 9298077843139431333934)) (node (node (lf 11544101029) (lf 74771756908552) (lf 11544101029) (lf 11544101029)) (node (lf 120960239378572) (lf 7305658335394219212826) (lf 120960239378572) (lf 120960239378572)) (lf 114852675792886373586534460) (lf 9298122885732774887482)) (node (node (lf 12819226791) (lf 1098955282677137420) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907527) (lf 91266847637542) (lf 65427317907527) (lf 65427317907527)) (lf 3539273) (lf 9372026973210245202010)))) (node (node (node (node (lf 565285) (lf 1157533965012746248) (lf 565285) (lf 565285)) (node (lf 1466419) (lf 76974001782796) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 891810587452407858) (lf 8120901719) (lf 8120901719)) (lf 3449251)) (node (node (lf 82209907429036952849072140) (lf 141297311399958) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 747687700647411732) (lf 12416622761) (lf 12416622761)) (lf 761937) (lf 9150404808059149271080)) (node (node (lf 102815008792731) (lf 141303619682378) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630279) (lf 135247849963540) (lf 1630279) (lf 1630279)) (lf 136355885252788) (lf 9298140896832749518900)) (node (node (lf 57727112241161) (lf 738665110645800968) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416017) (lf 9076545771971115532324) (lf 5436416017) (lf 5436416017)) (lf 3416479) (lf 8043708269816829296716))) (node (node (node (lf 84122371432583) (lf 141296640016396) (lf 84122371432583) (lf 84122371432583)) (node (lf 64324987412501) (lf 675618014397382670) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 945853786470629426) (lf 1794139) (lf 1794139)) (lf 9372026932528314974224)) (node (node (lf 29139004497941) (lf 141298250629156) (lf 29139004497941) (lf 29139004497941)) (node (lf 855787295844221082) (lf 1044926379994693652) (lf 855787295844221082) (lf 855787295844221082)) (lf 1908841) (lf 9150548923247225389096)) (node (node (lf 990895282853224588) (lf 141303753916524) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 40136939708425) (lf 7748380190965030502422) (lf 40136939708425) (lf 40136939708425)) (lf 136356019486902) (lf 9371873831031705026614)) (node (node (lf 6789194545579406164104) (lf 945830694041976840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410953392339) (lf 1107975676206022692) (lf 120410953392339) (lf 120410953392339)) (lf 3522841) (lf 8043744299713359953998))) (node (node (node (lf 42333143965709) (lf 141296774529038) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 78070292185102) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869901) (lf 134148204101700) (lf 6241869901) (lf 6241869901)) (lf 8855401011470265925660)) (node (node (lf 118208171548823) (lf 141299190104114) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341815) (lf 4966613012) (lf 4228341815) (lf 4228341815)) (lf 62129722466349) (lf 9150566939844758159404)) (node (node (lf 8191210140627843072142) (lf 9076428662987640897544) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6040436811) (lf 1107967979624677398) (lf 6040436811) (lf 6040436811)) (lf 69827377979483) (lf 8043699252721969889338)) (node (node (lf 11611185293) (lf 675616911396077580) (lf 11611185293) (lf 11611185293)) (node (lf 64327672045589) (lf 945846089889234980) (lf 64327672045589) (lf 64327672045589)) (lf 3391797) (lf 8855419057754612645974))) (node (node (node (lf 42884040736783) (lf 17247862804) (lf 42884040736783) (lf 42884040736783)) (node (lf 135801968320663) (lf 1098960780235292692) (lf 135801968320663) (lf 135801968320663)) (lf 8523604059) (lf 9298077834343338311710)) (node (node (lf 1253401) (lf 17247879236) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 115454224449556) (lf 1564861) (lf 1564861)) (lf 62129856946257) (lf 9150512897748741242926)) (node (node (lf 29689901285415) (lf 74774172827656) (lf 29689901285415) (lf 29689901285415)) (node (lf 61028197556295) (lf 747682208726433818) (lf 61028197556295) (lf 61028197556295)) (lf 69827243728991) (lf 9371927876426256826426)) (node (node (lf 855780697969049742) (lf 693631312992616460) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 135804250415315) (lf 7748524314949199642662) (lf 135804250415315) (lf 135804250415315)) (lf 3408225) (lf 9298276037806919712880)))) (node (node (node (node (lf 13355786375) (lf 1157552656710696968) (lf 13355786375) (lf 13355786375)) (node (lf 3892756531) (lf 693632409685622798) (lf 3892756531) (lf 3892756531)) (node (lf 8120901705) (lf 97863783186482) (lf 8120901705) (lf 8120901705)) (lf 3375485)) (node (node (lf 114908697043081) (lf 1157516374034399258) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622825) (lf 90164919828500) (lf 16711622825) (lf 16711622825)) (lf 1827033) (lf 9150422822457658785832)) (node (node (lf 837756402579759250) (lf 141301337915474) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5772001351) (lf 6567779563046216957974) (lf 5772001351) (lf 5772001351)) (lf 69827109511255) (lf 8043618185729653817398)) (node (node (lf 89464347826477860678565896) (lf 747672309900558344) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027448521) (lf 801730898591891492) (lf 14027448521) (lf 14027448521)) (lf 3547567) (lf 8855401037858544992332))) (node (node (node (lf 110512261111943) (lf 1157559254048997388) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716973740197) (lf 738668408778031118) (lf 101716973740197) (lf 101716973740197)) (node (lf 67626072694859) (lf 127550328750148) (lf 67626072694859) (lf 67626072694859)) (lf 6715371531134182948888)) (node (node (lf 1237015) (lf 1157559255659610148) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 1107976775717404692) (lf 8389107765) (lf 8389107765)) (lf 66527500509225) (lf 9298239969427482083368)) (node (node (lf 34636696838159) (lf 17247977582) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135754527527676485877768) (lf 891795194289618966) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 66528440393833) (lf 9150548930943806783542)) (node (node (lf 12550791341) (lf 1107960283043233800) (lf 12550791341) (lf 12550791341)) (node (lf 981902380739747986) (lf 891802894360690724) (lf 981902380739747986) (lf 981902380739747986)) (lf 3408159) (lf 9371909873022863589454))) (node (node (node (lf 112711552868493) (lf 141297310679060) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 1107963581578166286) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 8560235114981610897478) (lf 8389369933) (lf 8389369933)) (lf 9372026939125384740892)) (node (node (lf 100615985488019) (lf 1157540564901183538) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 7382532116) (lf 8523341855) (lf 8523341855)) (lf 61579966644268) (lf 9372080991117006307372)) (node (node (lf 270353) (lf 639585918843469832) (lf 270353) (lf 270353)) (node (lf 42336231399437) (lf 1107967979624955926) (lf 42336231399437) (lf 42336231399437)) (lf 69277555056730) (lf 8043708259921224646714)) (node (node (lf 846773498580074636) (lf 801717702841499660) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 134705007206611) (lf 7305712385186817523750) (lf 134705007206611) (lf 134705007206611)) (lf 3506491) (lf 9150666042126304673878))) (node (node (node (lf 113811198713999) (lf 17247977492) (lf 113811198713999) (lf 113811198713999)) (node (lf 9076626847213796245654) (lf 747682203089190932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6375989279) (lf 9298140884738121613342)) (node (node (lf 84628054252200188107194376) (lf 141300532330566) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548465) (lf 134148203823124) (lf 1548465) (lf 1548465)) (lf 140753663492304) (lf 9371909855430677545006)) (node (node (lf 100617059377319) (lf 6124994647185017716744) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197523471) (lf 1044919782925172762) (lf 61028197523471) (lf 61028197523471)) (lf 115457138711701987074490430) (lf 9372080998813587701818)) (node (node (lf 3288702993) (lf 747674508521160716) (lf 3288702993) (lf 3288702993)) (node (lf 122609976631447) (lf 91266847686694) (lf 122609976631447) (lf 122609976631447)) (lf 3514795) (lf 17247535137))))))
set_option maxRecDepth 524288 in
private def p22841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e420f85910ea612c4254892909aa134c363872b06de014c02f80610c62193c09e828b05121a64386816d1a3117960548cb686cb029c65b41cd8b22163c3a985930ea21ce428385950e9e050c39384b9096212a4182830106ca1cac1b780530bca24d426a86c700be0184318864f039a0a2c1448d170d3117962c985910a250d96269830d11e9050e2c785930ea216543a785910ea60d9439584d302861ce42838513126916761e7887688bf075c0334143828600b425784b10692117c2c785950e9e16443a983650e56134c2548309060a21dc08383e10c8203e444a80ab080603c222fc58f0b2a1d3c2c8875306ca1cac2698143005a128c1848307060a0c0417e802500520c940ab85d9112a1d0c33780c30c810fc6053800286cb0d940a1837b801623d21b2c143005a163c2ca874f0b221d4c25884af0952135469986c71a3618c41b7834d00a6018425b864f039a1ce41b28d2d02790d960a1802d0b1e164c3a884af06120c142108d1c827b16442c78753058a11842ca874f0732081c0af85930ea2161c184813c839b16442c78753058a11842ca874f0732081c0af85930ea2161c1848507083604f62a386130c2a165c2cc85b90b4e17e409780970936042409e806d19fe19ba0a1c4b1095e347c25b834d0b1e16543a785930ea2347c25d8699096e16443a985871a5234c402380450c8218c40ae84210732050c395845f09a60734029809b0b4a169c2d485ab0b2e16642cd859d0be216c42fd860d06ca03f424d84f906f61cdc63b87430a6a0fc449b41cd8b1e16543a785910ea6134c41d80570399050e2c785950e9e164c3a88d1f09761a640228631008e19046988d29096212a40a1836e839b343432741438b1e16543a783990b261d44210815d0b221d4c029809b0b4a169c2d485970b32166c2dc85d10b6217942fd80fd0286193c03086c709aa0b0c0e64143817e16442c787530b0e128c18482fd08c20b1424d812f05ea050c08481530cdd347e2c785930ea216543a785910ea612c425784a906120c1469584d509a61b1c3958d331a5e0dbc029805f00c218c4327815f040e11841628d230b4a165c2dc812f0262347c1f0841708421d0c32083b91a4e32dc0814d338b1e164c3a884af06120c141468d311a3934be2c785930ea21ce42c887530a0e34bc28988249a5f163c2c987510e72106c2c887530a0e161c2a386150b32169c2ca874f1a56134c39584d50d8e12c42548d2906de348e029805f0c62057c6914d2b8b1e164c3a885950e9e16443a98587104224a41a28d291a56181c2cc86151a6234bc39c85070836151a697c58f0b261d444108d3112520d142ca874f1a5234ac30385990b8e23d469784210c82011c34c8017033d34c6145828d0d32011c3204d2f904224a41a2858f0b2a1d3c6948d2b0c0e166430a85930ea2161c25784a90a8e34b628283e49a57163c2ca874f0b0e12c425484a309fa0e4c1c683990e561cdc318836f013a0e22694c205040e1a6402286309a4f12bc1848305020d347e084858f0b261d442ca874f0b221d4c2c384b1095e12a4184830107ca04cc282864f0a8e347c094861509aa134c2cc86c70e56169c1b7805f0c6234961038d238732026a690c445121d347e16284610a8e15bc30986230c41347608386409a3712c4184830700be029268cc8b9002621d268bcd170e19342628488e71a1222fa68bc16d04a534562cf85b69a2705b4126487d90fa14fc43a4d1199ae184a687c4af06120c14081801b020d34362548309060204da685c30105fa0ada684c23310f5341e4868377127d3416201832e9a0702bc0014d01874a0d2267fc2fd0946055208cc119000533f60b1813299d7126c67583da99f710ac1f14835906620d41854cf989ea13ba67bc18103ed33d60b681c699e70c8c0014cf18416071a677c5990c2933b624d85b90c4617da675c5f719d3188c2f945fd8b3a17f424d4ce797ae11045e64ce58c46175a671c4310aa5338626385548bb3059466d84af061516ee098823d0b76185c2ec4cdf859a0844185410182ca040266ec02b0005336e0b2810482a30584172815099b3189c2ee458981622a822bfc5890afd335e31185b88c0b188c3024cd583ae018a34fc5950b22163c3e884e50f951a762ca85910b1e1c2c38384d30de11a6e2ca85930d3e1a6c25c869c99a702c40014cd1800600640dd4cc98b2a164c66448c1832206540b788c0999f0de41ab4ccd8b2a164c26483310635332e2ca8593097a12fc3a54cc9897a12fc3ef4cc78156000a662c3e9063d330e00b88fa99830f341d94cbf82f232f60c8816e997713a4272873099730f9c1da4cb78036000a65ac23710f132ce284821c9963078c0be4caf927a0ddc4854cad8b26163c18282fd0a6214cc202827899570eec0014ca9817621ea653c36106a9329625784a907c9328e12c889a9943096c10f4c9f90760d7c47a4c9d8b2616441828301049a145264dc03b014532662928708992f148c3e74c958b261644123851499270ddc1ab4c91916e06544884c8f86ba0d52646c0250005322e2c9858f080214c2382c5950b22135c26c87049913097c0bd4c878042000a642c0190005320e3e384e50f8132062988271081931fe20183c498fb135c26c87ec98f70ddc18f4c79872a081425e84fa98ef12c42578321068d) (q (ReplayFast.packedGroup 6 0x3662e28217039e163c2c887b50602079425b85930f66161c2548309060a02c40018d0f04a6190c387822d08420a3415a80d9026602dc329423b89620c24183830500721b1c0db40d98a120afc11d85470bae188c309403d8b26163c3d984af060a0a34143864300c200f406c8cda8b8b163c2c887b5039e164c3d983050602093c684870e8b77009c001445f8b2a164c0d784ca84330edc092406b839e16542c787af0b221ed4180830703be1b2c10c863500d6343432942ab84b2018210cc30709620c2405280a10032000c2c78d0d0ca616543d785910f6a0c0418381cf03be1b2c26a883b11760c1443b8129115202b415588e283cb117c2c9858f0f6616543d782190d5212ec43a81e5039e22e4001813d0c86171444985bb01f2006440f45c58036009c40f8193119516ee2c785910f6a073c22f85930f6616543d782190d5212ec0f280030b76229c15a875b057604f43218421042e0a2c2c384a306120bf40ab86790e560b642a382a719b218422ddc1cf0b26163c3d985950f5e086435484bb1172128c18482fd021217144658193103e006c00c85ba8b8b164c2c787b30b2a1ebc10c86a90976229c251830905fa009c01185bb9126054c429813b0cf107960f2845f8b26163c3d985950f5e086435484bb11c2073c45c8305060221d4155c24d055507962c9858f0f6616543d782190d5212ec0e781e506020c1c0ef84a909460c2417e80ad015204f443a8133114e224c0a9864300ca03e433c85c5103d08660e781e506020c1c0ef858f0b261ecc2ca87af09460c2418282fd037a06e400e800304321e0425c845f114e16ec47080a9027a224c0a9804b0cf2171604e813b10a516ee0e783050602085c12681cf060e079418281bd0b26163c3d985950f5e06e400e82190f0212e445c870f046621d222fc1cf0b26163c3d985950f5e07941838305037a06e400e82190f0212e445c8301000602b443a824d11c20aae119870e84330c0418381cf03be163c0018053005a1cac2c987b30b221ed42ca87af0b0e12a4184830505fa0114023863500ca190c0af82070732026c210828d0b46169c2d085990bba16c430a80fd0a8602fc28e8133021202b408c811b049a09f43ad87a90e1e018415d82190ab60aaa0f2c1cf0b1e164c3d985910f6a16543d78307060a1b2c26a8929097212ec3c086a9037a011431a806b0ca6019c68641cf839e05bc0eb81e4839f079402981690b1e164c3d985910f6a16543d7858708be1e041ca84b9039e1b2c0b6870f0a12124c264892c8927164c2c88514839f080426a82c3039e13f430285d088bf163c249804508be18d2249c1e50b1e164c3d985910f6a16543d784b1095e12a41848307060a0c0424985050a12141c387879d02da1b2c26a8821020e0f8c12888770c8602c407c80670006225401080a28927079402981690b26163c3d985910f6a12bc184830508be18d4249865300d21184162816d0e1e0a242cd80b70e19166e0ad85ba892712c41838309014601b40f2805302d2163c2c887b50b2a1ebc2c384af09520c14180805b0d96080426a82c3100620840e785cf0ba616842cd85bd0c4a041c43b81330ade190c07c8109092622540a2814d0cf1117e045845f03cb05a42c9858f0f6616443da85950f5e12bc2548309060a0c040f284b909761e0435485c90c6a1a740af85c502da1c3c15f81370ca61d440838643016e21e427a88768ea30a2401680470c86108405b80ff047a33942d74737805606ea2e2c58f0b261ecc2ca87af03ca12e43c084bb0d52172431a85910f6a12a418483010d96135441d80550b891a762c785930f6616543d781e509721e0425d86a90b9218d42c887b509520c2418085090e1e05b4365806b0b8917262588309060e011405241e58b1e12a4184830103ca1e6c2e2c1370ca507962e2858f0b261ecc2c887b5095e12a40f2850707ca1e720f2c7510b2a164c2c787b30d520a2c2688cd102d207922e2c75119a2163c0b485930f66165425483090602141409b86530f361aa4268828b03cb163c2c887b5060212a418481370ca60b14230815b095e0c142e4863503ca00b439b41e58b2a163c3d78399040a16443da8587060e0bf40cf85c50b8e165c2cc86210b4e178c303856f01320bd427d806d03ca07dc34e45c98b2a163c3d782050b261ecc2c384b106120c1c052802d0086067c32185c90842166c30c85468f37163c3cd870f0ea216443da85950f5e12c4184830702da06d436580a500d618d2668c5950b26069c2654c7798ee23323cdc5930b2208c428a879a98ef09ec45fc25b00c11e6e2c9858f0f6616443da8509107e1d442ca84cb036a001441247519072003443a4739882e151a39bc0310e191cae2c9858f0f6616443da83050602141428482530e1d1c9e2dc86230b5d1bc637880730f351c3608386428d8f008c0514127860a0c04129406b824e072426a805500d620ea34cc5950b26132c02384c88cdf16542c9892d117e06d4268464f902e205419a881e8bd7151c1a086190c1617aa326c0bb01721932320c02300050736183830519a1018625784a9039a01841f246318b2a164c0b684d08bf712c4254836e8be304f41284143836a05ba030c5950b26050c2648060827b12bc18483050206343c054800280c314142c785950e9e164c3a881430e4e) (ReplayFast.packedGroup 6 0xb146518649054e141405480bf0b261fe4146842102ba161c183830505fa0aac2cb85af0bc2184c07e85470a8600b425b851d037609ec36080610336193a155c5910b1e16543fd8301012a00fc00180a709520c24099865f058a118465186490156057402984a30b7204bc086844d0fdd0a9e2c8858f0b2a1fec2c987f9095e12a41848305060202a405580a704a20f8c099871b0fa61934284887a812b00fc2c78595194619242518309060a0c0417e80950006169415585cf054e09422e7c5950b2616442c784af09460c1417e8c9504f2144c03080c50fc60ee4395840e855716542c985910b1e1c6c28a85910b1e16543fd85930ff21424254830906020aaa2d2c58f0b2a328c3248095007e000c2c887fb0b261fe4254830906020aec38d85090b4a0aae43d82ab016e02b4099865e8b4b328c04a858f0b2a192401f80030576124a1c7c0c50fc50aee2ca858f09460c24182830105fa0934153c223015a01840a980c10d0907ee0608060827f1f4c2e7871a812b223444a84b1095222241b3835d007901e60588250807f163c2ca8ca30c9200fc04a8025004201f43e680791116225c1bb888c80f3163c2ca803f1946192404a80790d0a01f43e6847f00f61c1c16e80250032008c67684b7004201b42c987f9051a10840ae80530b221fec2c384a906120c1418082fd19ca030428e80610a8a09e430886130b42165c2de85b902920424099865f08c2042c098877d016e088438d40958b1e164c2ca87f9051a10842c384b109460c24183830505fa028c00d801f003a00ec01c81570d4e1344342889310a63394060813f0276147403088a70a8a09e430885a10bba085c2c8858f0b2a1fec15a877d05760a9a01fc58f0b2a0c1c17e8637012a0e3c01680190036007c00e803f0f220e5c2d284b703f607dc38341fb8b1e165425182fd0612055c34285930ff2328c324828d08420574029858703f601bc04d88450b4e33942cc851d0c2a15122d2c5950b1e0e3c00e83070c6e00b404a803f0f220e5c18281b902d2163c2ca8ca30c92057402985910ff6075c36e82c303fe072c04d85d10c4616921c7c0950b1e165431b8ca30c920e3c65487910066336440388170b2a163c25884a30712208c1bf87cc99b300042ca8593004613240e64ca98b1e165465186490c6e02541c784af09620d222e3c30705fa33da1c7c0010b2a163c2c984a306120c1c18282fd00520094015815703761a1466c84c90fc633cc06187cd00e2211204ac58f0b2a18dc0008ca30c92057402986c10062080c68481e50b8e16642d3809b012a0e3c03687cd19e632a22e3c2030062163c2c985950ff20a34210815d0b0e12c425785b10b8e185407e80bf1a2e0d2c25b819d0a8a05d428e8ce49a2f00042ca858f09460c2417e8cf3004a1f34403815700e21a12684c58f0b2a18dc36082031946192401885930ff20a34210815d00a6161c25884af0032006c00f801d00a2345c04d85a70b3216c430a8d0901f9345e2c785950962128c1c783890f99342667283470a3a12dc2a24cef82ba03fc04d85b10c2e169a676c4b1095e0c1c18281bb06960792672c5950b1e12bc251830505fa104c14087e3018a018266cc5950b1e12c41848307064e007c19287cd01461e4431b803300e2201a654c58f0b2a12c41838309014618dc257839706921e42651cd0f18ee000c2ca858f0b261fe40678ca301a6034405480a70d0a197c3f180610a6a148c456810b1a161df2651c4a906120c0463b80a7026531de1848305095e040a473cced025d22ee30d85ff0b691ece481891106ee24aa327c2db05e904c61628130847708ec32788ed067223ca155c8e711a20c1417e82ab11311b2e12f8060855709e415546a78b2a163c35384b90d951a9e2ca858f0d4e1e423d7c6270b791ea607f872702611e762ca85910b1e1a1c26986848f370a9410f47818b26163c29883e707611c362c9858f0e191d6e44a88e3060a0bf413e89370ea309740304679895e128c2078679039d1cae2c9858f0a651c3e2c9858f060a0bf413c827b0e1b102429846798b2a164c2c786788477193c19e823a8c6b241448f83e9126d03662ca85910b1e036431a87fa8de3238c49b830505fa31da365c4bf0d811b1e47d835d12311a9e25d86a68d5316442c785930ffa16543fd84b1095e0d343ca84b90066207a34ec40d0a6119e632184d30ff2194e29187e28c87164c2c8858f0ffa148c3f443338b22163c25182fd0612055c34385930ffa161c25884af068e214c479890311261e540a083330936151c67785f88c6b135c36f46258e16139c3e840d98b2a163c06c45c5860e0c1418082fd003a009c2ec423b866e240a0f2c5950b2613442c787f90c921b043c884bf006a207a0e7c8e91946234a06cc4d309b21b7201ec03d01b21414035805303ca12dc0e785930b1e1ecc2ca87af0b0e12c42518307060a1714687864302ba10842a386150b32169c312823b0c6a081c1cc809b012e00b403681b7005606041c486f08c4b0794302c5950b26132a2e2c591000603642c984af0952171405885d387c2144a2e2c0d9039e327201ec1cf0b1e164c3d9830506020a2c14482870d521c3c030803d0006088c12640d981b217140e7858f0b221ed42c987b3095e12a4182830104a604f41f1870f0c861e742e7c5091951))) (q (ReplayFast.packedGroup 6 0x17442c8858f0b2a1fec1628461007e161c25884a902da06940da86dd019e034428280950add034625784a9060a0c0412883e301620732067c5910b1e16543fd82c5007e12c41848307014218dc02a81ff0395024e0488169011e165c2eb85910b1e16543fd82c50b261fe4049871b019e141406881b50b26163c25784a9060a0c0442f825107c6166420282710a6903462ca85930d4e134443a40cf8b1e16542c887fb011e165c2c987f9058a175c0b480930e36033c318816d0d4e21d2067c5910b1e16543fd82c5011e165c31084610b0e15bc01f84b10952025606c806a81271424144823c812316542c7808f0b2e02543e984b10b7212bc04980cf01220d32067c58f0b2a0c2418284af020e192405b871b09620c1c01f80a50c6e1e440f280cf02da015436e40938b1e16542588307061200fc05286370b221fec230815b0952024a04ac58f0b2a12c41838309007e029431b85b90b221fec230815b09520254049c093026102562ca858f095e0c2418280b90129033e2c7859509620c1c184803f014a18dc2578305100a00cc04ac1070c910246668858f0b2a12c41838309007e029431b84af09520d24048809380ae01ae1b7806a812312bc2548309060a20bc014810707c20f940558403192a1c3c078408f8b1e16540ad803f0b261fe42c384b1095e12a418483070b5e184c047864908420a3407e80fb005a02e405287d30c6e00cc3c8834d07ca141425b8546811f12bc18483050206184c01f858f0b2616543fc858709620c2418380930fc6105c0478637014a035402080430d821344145883910ea15140948090811f163c2c985950ff2024c3f1808f05160254360408f8b1e1654047871b01261f8c3098d0f060a163c2c985950ff2105c2c38301000604f406882510a0a150a04ac309060a12bc0838d0f0b1e164c2ca87f9082e17dc2c887fb08c2056c2c380470f220e5c24d847b0d0a033c001409381a6036c001408f8bc216fc2d785910b1e16543fd82c502b600fc2c987f90b0e12c4184830705120254324813f092a105c20f87e30f2231dc06b80dd0d0a018416d82f5029601b40508637012616542c784af060a0bcc101808f0d82052c023868501ae336a049c58f0b2a164c3fc813f083e1e4420b87e3092a16bc04a8649051217842df85910ff60b140ad803f0b0e20bc06b80dd0d0a018416d82f50296080c04986c1008e201209fc58f0b2a164c3fc85af012a192414485910ff614243098587095e0c2418285431a1e040c068800281ab010402186a6812317dc2df85910b1e16543fd846102b600fc2c987f90b0e12c418483070a46018406a868508f6126c0a2806d0122028431b40d18b1e164c2ca87f901a603443f1852300c10256144815b084202dc07d403f8b22163c2ca87fb0b261fe40298ca30c920574210828d03f21c6c04a8261012a163c2ca819b0d0a00fc651864902ba12a418483010266042408c813f00061df430f811b05b216843f785bd08f2051a09fc5910b1e16543fd85930ff207e438d8509057e00fc2c3811900061df408d87ef08b2156c2b640958b22163c2ca87fb0b261fe40fc871b0a12066c342803f19461924146842100a6161c18282fd017e0304030809504fa14742a186130b2e16e4155865f03f6000c0578515027d0aae0ae8461016e04c20fdc4a906120c0409940958b2a163c651864903361a1406187e3017e025401f84af09460e3c669840e83f3163c2ca803f194619240fc8095071e07ec64a8003015202c411182bb055601820fdc1f90b1e16540cd8685007e328c32485a5000602a411181fb113116960fc858f0b2a00fc2c887fb0b261fe425784a90a0e1f4c66983e28b3321f443d438f8b26163c137853285bb334c1f041f983f20c14180824d05af075c0b742c382ba1ea20fcc095060a0c04126825119a206940b6850503f10aae2c785930b2a1fe425784a31136103c32941f98b22163c2ca87fb0dba0b0c0cd8685012a00fc2c987f919461924146842102ba161c25884af060a0bf41a6879104760cac19682ab02fe1c1c16e81f905ea178c2cc86150a86147413e80e381c6000a155c5910b1e16543fd82c303361a1404a803f0b261fe46518649051a10840ae858700c2063c06082db055618dc0ff803305ea03f42f186170b610aae2588309060e01fc051419b807e066c00182a789460c2417e80a9015a054a0cdc03f060a0bf40cd82a704fa037c00142a7807e000c2c7859505fa128c184819b012a09dc0a981090a3a164c3fc8ca30c920a34210815d00a616443fd8587022a02bc32f813f08c20b14282812f1a22150a0cdc58f0b2614cc0cd413f8b22163c2ca87fb0b261fe425784a9060a0c0412883e3027d066e030803f0336000a130c65f08c202dc098872701f5066e2c785930b2a1fe425784a306120bf40cd85230fc6038420780af02a5066e2c785951946192425784a30336029c057889b081e0e3a0cdc4a306120bf40cd8152822b12a41848301022a04ca0cdc0bf012a05d42c785930b2a1fe46518649051a10842c3830105fa0a9c28285430c2216842ed826105ae0adc3be4095807e16542c785930ff2025400180a9014e066c34280df01c201843f185350a4622b44748d0b128a0a943be419b8b22163c2ca87fb0602025401f8003014e12a418481330cbe) (q (ReplayFast.packedGroup 6 0x181c1cc84fb0962128c18382fd025607e40148027071207dc31241ff89ce1c2a0fcc1f9011a210c07c884483f320b407c882e8257163c2c8809101aa18e409e803f07320c042548309026e19842c987fd0a0a343c325828d00d612dc2c384210a8e186c2ff85b50c2a185c2fc815d09460bf44038805101603f409580bf0936072e0ab81410d0d04f601f82070b0e16442c785930ffa14140488d0f0c960a3403584b70842151c30a86170732169c0ae83090962128c18382fd005a007c00e801b003202640ab838903ee1a1c3e880750e15035618484b1060e029400c80a0812301ac25b85050b22163c2c987fd0b2a161c18484a90602024406a81cb026e19840fc864b051a10842a386150c2e169c09e85c9099504f60ad802d007e16442c78307060218e40248207073206d409e809a83f301ac34c8090839701ac04885910b1e072c34c864a8397014c048802d00d612dc28285910b1e164c3fe803f0b0e057414684210a8e185430b85a70396349431c41cb8b26024403580d50b2a011426541c18b2a164c264413d80aa077c36f409180d612dc28285910b1e164c3fe8587061212bc18281070c9604f405f809101a7163c2c8864b061212bc254830107e204cc33080b901a61f5209ec5910b2612bc254813d0a260f841dc8002827b163c2c88309060a12bc083864b0b2612a409e82dd0a2505162c9858f0a6104f629885910b1e0c1417e813c81ab164c03585950991030620980d480d7030418084a9061201ac09985910b2612bc00180af0ba5030618084a9061201ac09985050b22163c2c987fd007e161c251830505fa0004687864b02ba0a340fc802d003e007400d801902ae1a1c0e58795072a12e40a288751126030c0608493066607043f4875307aa09e43ea82210431072e0fc801f03f501ae0e585910b1e164c3fe806b1a1e192c0008661007e0c2425182fd003e006c00c81570d0e07ec3ca84b910ea224c42980b9018604ec0e087d50fd2229c1db812083f712c425783468397163c2c881cb00d507e62c785910397343c325814b8b22163c18484b1095e0c1c1a686a90f2a18e411d8025014501ae2c785910b261ff401f8309096212bc182806b020e0d343258795097221d40e0881f01f2331c449406b8b1e16440a5871d0cc2164c3fe803f096212bc254802d03960a3421081f9097212ec3ca86c5068e0114035863900a6081c1cc8cef01721f541f08003060a0c040588d1300c507e62c8858f0b261ff40e58421051a00b4330815b0a0a161c18484a305fa21d40e085470172186c3ea85ff0b6a03f405f8003015e0eec0a988a70fea043434341e586c60dbc3da41cb805a16442c7866102b614142c987fd007e161c18484b1095e0c14325810303960d1c021804700d618e43628053040e0e6425d828b013607042d584030bfe1fa430d87388397163c2c885930ffa00fc3ca84b910ea005447941c18b22163c25784a907c204fc3ea419b85160a3436280470c95052e1188492828b0e5425c841f0bd504f613e813c827f21d447983cf123904f606a8752826312c42518386816b02d401e40d9815a000a035c06b0bf600f406c883b11ea0d7c489412d856a08ba06ac5910b1e190c06a87e881a31e041e3851281230574146842101f622ec2a3406b81a212c42548091192a04b438780610e561bc4001806b014e02bc33c412d8122164c2c88515021705b40e0818a81ab031444d40d18b26164418082fd01a20adc28a82250005034608584a906020c2409a858f09620dac01e80d101b222a406a89391226111432d40d18952164c2c885130a2a042c18084af060e07040ef816d03160f84251830905fa036c0a980d10121042e25484a3089a164c2c8810a825320e4453812910e9042e655851281b702ac63f40d78b3e170a06ac8a9107604a443b40d1896212a464a870f06d600f4068872b0de103462548301061204d401f85910b1e134c06b879d0cc2042c3bf4093807e163c27a84e7115224e448984450f8d0246183830103bd023e465892f04b6238201fc5950b1e12a41848301007e023c09b865e811f00fc2c7859509620c24183830506020bf404780bf012602942ec86370c92024401e8057100a03e441640b581b220ea049c58f0b2a00b404986490b221fec23082c501aa164c3fc8421051a02d406840d791460d8441840d182b6034206ac08f017e16542c784a909460c2417e810902a61a14086844f0fdd034607f87270259033e25784a306561032049c08f017e31da047c08f012300fc2fd408f811e00fc2ca858f060e0c0401e81df0dba036402c883a811f00fc25884a906de024c048808f0b2e12bc254803d019e035406883e1015602bc42f81291101035604785970122033c01f84af095220bc00d80d3998e0f82068c5950b1e015c31b803b0005033e01e86210b22163c2ca87fb058a11842c987f90b0e1f4c283841b0ade033c2f985b908c2056c098836307b5033e2ca858f01720342049c08f0b2e18842f985910b1e16543fd82c508c200fc2c987f90b0e12c42548791083e024c3e985070ade0dbc01e830d01b223e41ed851b02da033a04ac0d90079024e2c785950126033c04a871b016e03466518648819f024401f85950b1e164c3fc86a709a2224c41c801b02520fc44534095812205a404785970c42) (ReplayFast.packedGroup 6 0x16c02f8859125a23e425d83d50d8a126c023864b01a60a340e580fc80bf16442c785930ffa00c425784a907ca1f5402d83d1012223c4479853f191623ea02dc87b10da16641e68c8b10e5010e01b80310b22163c2c987fd095e12a4182830100b6010c43d83e510da1f541e6850b10e61c746698250808716442c7805300e61e541848305095e041c3258037006212a4021805e80e7163c2c88309060a12bc083864b0062164c3fe803f006601cc41280911015016e2c7859106120c1425781070c9600c42548301026e016c02fc0e10cc1016e416880b011a210a01dc5910b1e016c33084b1060e0c2401d80a300be18e2039c4210732081c0af84b90066026c1a085ad0bd217ba02fc58f0b220c2418284af020e192c01884b109520d241f287950faa00cc05c880a80b700dc00185910b1e016c3ca84b1060e0c2401d80a30c7200dc01885910b1e0c2425784a909460c1418081070266192c1f880af023600cc1f1840d0fea20743ea83af0fd1016e01b803b0086210c43780c110f1010e01885910b1e0c2425784a9060a0c0408381330c96000c05780ad19f609443ea80bb0e3900ee2c8858f0b261ff401f84b1095e00ec25b84b9068e1e52020c0310b22163c2c987fd060a0c042cc887b04a6219c1c7871d046a21a201dc5910b1e164c3fe803b033600ec02080d50256163c2c880430c72057c016805b0bfe16ac04c809b00e6183c2f485cd0c12182c30c85930ffa161c02f86c5008e06d4325842100d6151a039c053007e16442c78587096212a427d84fd01820794476405f833a05d4039405b8b1e1644021863900760354020802d0b261ff42e5807302ea06bc362828b0339010e01d8041005a00c42c8858f0b261ff418484b1060e0284022804300a61b14325828b02ba108402f807d0faa050436f805b0cc202e409e80ff057a16d438e85ff024e172c0b4819e8283163c2c887b5006200fc26b893511ea024443b407d8062329202fc5910b1e164c3fe842100a600c425784a900be017436f8661058201f409ec0b908ba0b0a095c02d006216442c785930ffa00fc18484b1095e12a41838499092e0e641c986390f6a0284022804300be017402986c50c961b7c330828b05820b0c070c0b900f903560fd803a80f721d412982390e39010601f85910b1e081410386c5008a18e201dc02d006216442c785930ffa00fc2c38795072a107c01d864b00f624b4429890310ea02441a085ed0bfe183406084fb18f2081c36280410c7103062c8858f0962128c1bf80c0812300c42c8858f095e12a41ec807c80f7163c2c8803b0c96164c2ca84d1035e010431c80738962128c18382fd00e501ae01885910b1e164c3fe84af09520c14180825307ca1c7428587d4807716442c785930ffa161c1468795083e00b401d80bf02ba03f42da85ff0c36151401f83950b6e17a42f7833f0c0201ac24d807b07de1a1c3f480e1196d01ee2c8858f0962128c23f80c080d700fc2c8858f0f2a0e5401685930ffa107c05f815d051a03f42db85e90bde0d042c385b50bfe186c2a38031095e12a41e9807c807716442c78795005a00c418484a305fa055c3438c770c9601ac49688530076224a035c58f0b2231dc3258795005a16542c984d1036a01ec2c8858f006212bc25483050602094c38e806b10f602ec03e407b8b1e164463b864b09460bf418481570d0e1e5401680310cde220c01d884880d716442c784a305fa0c240ab86870472217c421803b8282024201bc0310b22163c2c987fd007e0c2425884a305fa00ec3ca84b900d600b400f801b02ae1a1c03d892d10a6224c0a080910c9600dc31c807101830e243e8409182b216442c785930ffa107c01f84b9072a00c42c384af0952128c14680c30fd2104c28e85450c2a186c30b85ff0bf216d424d80ff07ae01f61f287d480f716442c784a305fa01ac00e801f09620c1c01c863900e70e240fb807280d716442c7803b0f2a0c2425884af09460c1c18282fd014618e4035802b005204140ab864b0d0e00cc403806f03ee1c2a035c06b0b1e164425883070612028c31c803b0b2a164c25182fd09a20e2467b80738b22163c3e8803f0e16139c039406b8b1e164401d823b0f2900ee01d858f0b2201ec31c830705fa1f44035807d004e07dc039c5910b1e1f44385807310ad01f62c8858f0fa201ac03d86390612128c17e81570d0e01c442b407b861212c41838c9a80d716442c7803f0b2612bc251830705fa139c38581f70b8a0614013802b0c961d4c29980c0806316442c785930ffa00fc2c3850500d612dc0488d0f0c96057414684210a8e185430b85a70c0e0354029807b007218e4103839909f6026c01980310f2a1b1401d87d10b8e07fa01dc4b109460c8c1c440398b2a164c18484b1060e028c01d803909a101ee06a80530b22163c2c987fd0a0a0244687864b051a01ac25b85870842151c30a86170c0e169c0ae803f00da025c31c807b00fa1c2c3e881fd071a139c27d4097840e0e6404b40d58b22163c2c987fd0a0a0244687864b051a01ac25b85870842151c30a86170b4e057401f8309095e12a418081370cc2035431c8207073204f4095806d004a025c04c805700661ed46808794825700fc2c785910122035431c82070b0e164c3fe85051a1e192c146806b096e10842a386150c2e)))) (q (q (ReplayFast.packedGroup 6 0xf4e4a28cc5124d0eee2ba85628773321c20940959232244c2ba809480e712a4251844f0b2a1644499891500be01cc0294399888a0d5a1cbcc830de903562c8858f01aa1da21c9c3b512410e3622183b486bf16542c9878d0fd612fc35d423d8b2a164c11e4219804208621a0c2fd060a09ec2c8893f119e24f4472892104b60fa40308741067f155c1da4333838205f446742dd85fa0c1413d81c1127a0b7446942c385fa0c1413d8907121a242c462823911b10afe49e83f3112d0aae15582c312150aae15f82aa83f307e429a42dd8b2a0b72179c7cf0dee13943e4410d8b2a163c08686f285bb05f465d8060847708ec42e42db83c205f216ac72d0a421eea162c5950b261f7c290873c858724041f6888a857f0fa41f9888e851b165414641cf995e24620e0c1c1110a073c12e88c28577052c2ca85930182156434d8779097e1d52060c5950b26164406042ab924a0fac44d428d8d6a33243c4414b8b26163c01f86a7029612f43c94261897612f4374423d8e061a2c25f86e684770bf4182827b10ae212c42d884d047315d445f4127824e24ba10cc0a7029a03d2103c5930b1e00fc3f384bb0d710816053814d024907fe290821e83f701ac2ca858f0ec213943b241f984aa087a0f2c3e7063d067e2ca8593033e332c39184bb0e49072e0108cc68383073c12d825f110d067e2ca85930d2a1a5c25c868e833b1cf434984bb0e7d066e48c88ff0b1e12bc2518105111a104c1f986fe82bf1abc35884b90d41052e2c9858f0d4e1b0a0a0c309095e0c140cb88230032040c027413d84b2087a09bc92b0f6604ae2ba84f0808b164c2c7804482530fcc44941279256224c47085750ea1046e2ac8760822b128c25784130b2a163c49f8945121a341c44e83f3021b1efc27287b8808b011408685210a3e1b82086c58f0b26011403085230dfd0416010814d011103f618282fd04f6023c03040fb89721ada070c25b11bd03563ed85590fb9034e1178c87050103063fb86bf097e1e3a020c4b1095e010205cc8cd126e096c471409b8b22018438f85570e4102662ae855b0061025e04587c70ab21f12048c93306ee2412046c06b0b1e1a7c2ac87c6811716442c7875f0eca155c3b1407d8b2200f43ac85570ead01ee1ae88a080f3163c01887010ab61b92039c83d06c224ca035c4e909ce00fa02fc8ab088a24fa02ec90d12720de41b087970ca2043433a405b896212a41b584a3089e16542c8882910a2211c42e8855088a0d840294057888a15d43e34055888a0d52029c7a70f46135436440458dc6326437e404385aa15c201dc3ab014100de0b18136806703741498429020500c61808305095212bc184858f0b2200c401b864b07ca011401987d5026e198405e85f10e3900de01d8033806e00cc00c8055000500ee01885910b1e0c2425784a906020f94022803a806700c42c8858f0b261ff418484b1095e12a41838301008a029431c815f006602fc693864b051a108402186170b6203ec1f2803b826e00ea019c58f0b2212c41838309008a029431c815f0b261ff42c384af060a0414325828d08421aa425b80430c2e18542d8854700a61e540198815012203fa029c58f0b2212c402284af069200dc012805a8087163c2c884b1060e0c2402280a50c7200fc0af803700da169c0218096808b00dc03685910b1e00fc18484a9060201140168019013a000c31c805702be081c1cc80990cc2168c0998119022a046c31381090efe1a1c3fa85bd05b211e40a440458b22163c01884af09520f943ea8037061212c418281070c96011433080570172000c436880b004a0d2443783370f29011601883050602163c2c884af09520f943ea85930ffa017c285871d04a20c24083864b008a00dc02984b1026602b4001802502960d243ca863100e61b7c31c805d0281017e2c7859106120c1425781070c9600c425483e50faa00dc180882510f602e407c8661113204cc01083f080b7000c686866100af00c42c8858f095e12a4182830107ca1f5402a80bd01721c742f8864a80ab16442c78031095e12a41f287d50b261ff4182830110f621b428583cd0e3a01e44394041800600641a5403b8faa02e43304037806e00ec02a8041068a011601885910b1e0c2425784a9060a0c04129810700d60f9438e864b00ae21ea020c055006e00c42c8858f0b261ff401f84af09520c1c182830104a6011438e84bb0d8a06f40dc804700820f94325805781761f5202ac0370b22163c2c987fd007e1e5425c81c1008b00c449688b90b22163c182830100f5010e02985910b1e12c42548d0d06de198402b87b4806f05a401d80310b22163c2c987fd007e165418484b1060e00dc31c80a300861e5425c866f0992017a021c0310b22163c2c987fd007e0d14022805f0d8a12ec4964037807600c42c8858f0b261ff401f8309095e12a4180804300b604dc3308037068a0f9402f87d5125a21ec41f80bd0976015438e86c502da1b7a01bc5910b1e0c0425483090086016c09b8661007e022c01b85930ffa12bc18287950096013425c8103036a0fc4094405b805a00fc1cc820702be00ec18b85910b1e164c3fe8053013616b42d485e90c1618042f785b300b61e5425c841f067d016e016803b006e00c42c8858f0b261ff401f8587061212bc25484a305fa0d141f287d50836) (q (ReplayFast.packedGroup 6 0x113c1f38255120e24ac48a805f00f2108418e84bd02f502462c8858f012d01e649989150b2a164c2c881c30442145449d856706aa1b6426b87ec808305d42ca84b109460c1417e8385008209ec03c893f11d62514048825b011f32ec0be407980820a3425884a3070a01e40ba85950b22023c048857505ba24bc48c893706ee13d43e5811b02ea07140e188c1020a05e42d1823a812300fc07e84f50de1023e0ba82fd060a09ec146892b011a05ec665831b063a09841f382bf043208ea020c4b109460e14146804100f202bc0ba85950b26164418282fd056a0394117843704aa0a04047891b127e251449889391a0e024427a87c90a3e14fc3dc8943076e144a047c4b109460e142ca8591011e02e44978919126e0ddc27a803f01c31d842ac87ca817312c4251838502ea15d4018803f012224443d9892909a60d42048c03f0b26163c183830509ea244c1bb87cf0a7e12ec49a86b3192a06e2047c92b08fe05ea03cc1750b2a12c425484a3060a0bf403c827b1a160e14227808f123624fc4758945126224e4683825b09ea1cc2047c4b109460e140ba82fd060a09ec04d808f011a02e427a803f084215d40e783ee811b239412d893c80f301042ca84b1095e12a425180b1070a113c1e28413012208bc12a80e901ce01e4457891b127e24c449c8d0709ea1d843e0810f0cf501e616d84a90946113c2588385051a022407081370aea01e40fd80990119038648a885700be333a048c4b109460e142ca85910386024448d893f126224e468384f50d9e1f2c26c8352812301040e284a3095e02c4254844f078a104c0708c87026e146c04841378952128c22784b1070a22b442d891904c2078c22286f4812315d4030809110a6078c09b4091807e12a4251844f09620e1404984f50ada024448940e18952128c22784b1051a05d42c984af1256245402f8ccf10ae32140e6834b10460d7c0cb84d0808305d425884af0952128c2058449070a0a3402080e50682116419f80e1092a246c683810c81c305d417e830504f603541cb80e101350cfe0ba82fd060a09ec25884a3070a12bc20581c3067e125448d8d0709e1039618282fd056a02b4117812501ca0a02020c28d0952128c22484af081605d418282fd07a6010423c827b1a160d0404d8421011e13d405c428d920e242c481890d0b4203ee2ba803e808312a42518449095e102c1e9847900820354210850709d213d431a404182ea0f4c23c84b109460e142548449095e102c2c98591054607141cb80410442145407d83e90c6a0f5c49140fb89321bec035850a808312c4251838507a612a42248397095e102c2c98591060e0c1414680450a2a325427e82250372098403587b301f6010442b445982ea0bf4182827b095e128c205830703c207dc10c8175038205f219fc4a9094611240ba834105fa0c1413d839708b20114030806b01c20cfa146c4a309521134257840b0b2612c41c283d308f20e5c02284fd0f6601ac146893b0a7e1f622dcc307060a0d940db45b78462087229cc5930b1e12bc251830505fa09e420685388adf164c2c7831f0ade05f22dac335062903861f480e08b6703a407145b18b26163c2d6c53304aa05f22d5c3f3063d16a6640853281f703ec0a545a78cd601c431645a5803e000a2d1c8d303c624f2292c5930b1e149464b80608a4b147c29287328b43241c27a89048b3f0afc1f984f51129166600e80028b2f19b4038862e8a8b19cc038863282bf16540af8545097e12ec3c145458b2a164c3e484bd0f0903ee2a280fa8adf0f9c12a85348adb164c2c786f90a421bda2adc0290005151e12f88968a8b14940cf451b81d2000a285c5930b2224f4495893b126614fc3f28567127d14262ca85930b22163c3ae87b90f7e1eec3de86ab0976156449842d585aa1efa283c28d127913c62c9858f0f7e1eec39684f10a4224da19fc5910b1e1efc3de810d12420cfc49f44fd894612a422684af081616542c9858f03c2126424a84790f861f043e3851f09ca24f224cc10d093224fa11ec5930479057e2ca859302bd06762ca8593033912564868495128911ee23d88d289e316542c887b90f7a135436644e9920624bc1f4891c89cf164c2734497918a0dfc467447f832e17944114261892e11fc483423d847a098434684b90d11139e1af84d18d7a12e435244998b22163c25484a30f7e1ef41ea8559089a0ad43ae447b918a0fa446440fb8b2603ec23d449786fa0dfc47f406f8c5a01bc33540e581ca000a24ac3e9124d124e25184b100da0e2449f8907122a0a341bc83d4851b241c1f4892081f7164c1468cc901f511fe1bc891488f70a343c584bb0d4511662ba88cf11ca248448a825b08b111e623c8d21114911e6221843f114502d6490893d119e12bc251830505fa0a0420780b5112d117625484a3089e02bc224409b8136026422e44618b26163c2ba85230fe511762c88061013615643a4445980c2164c21f87470a3e0ed2210c5950b2200fc3f685590ee50fbe2ca8591007e155c3e543e3866a23d21ebc5670ac10f562c8858f0f7a1efc2ab87b681ab16442c780d501321dc42ab876e826b11043db40b584be0fb439d40958b1e0c2425884a9060204d41b58073012a15d41bb86d10caa02d402c803c872f16542c7893d123224941bb843f072d0f4e1e98d071235) (ReplayFast.packedGroup 6 0x5da03cc6050081017e2c9858f095e128c045805f016a050403c405f8946164c2c784af00be022e29885330b66103202fc4b109460e1418282fd00be008c07a819b00060a9c06f405f895e128c205806d095211242588385060a0bf404584af0946102c254844909620e14072805f022a02e4048837700f103a665b834881c316542c984b1095e132422f8348816b12a42518449095e102c49e849310ad022e1a0827b0116023e46a88eb128a096c047408b85fa0c1413d80e901160ddc48c823911b5022e25784a308160f5404582ab0432342a048c91907d2243a03ccccd0081017e25484a3089224fc4908915087e02d405480788083024402f8041118a164c2c784b1094624341468385071e14c429988d9080a09540e2884f024e23fa048c05f1206165425884a9094602441c4884f121a1684224826107de1f02048c04100be23142c9858f095e128c07a828d04ee1a7202fc0410b26163c25884a300be024429883e7080a0e140708cad0252046c0e2c30909460bf401181b98336340c0a9412980be024402084b109460e140708cad0b26163c2998255127e2394094821f10ae0a9445580af0c8103862ca84a909460e3c46788cb11aa233446384f506ee03841f782b5089e1f020cdc1f10046022209ac37f063d04a648a812784c2087c04c83568123017c02085930b1e12bc25185330a620f9c2068277119e024408dc141063d043e1f5831e812312a4251844909620e1402f810d008216542c9830105fa233c46588d5119214e4463843f01220ddc3e087c3056e12ec05381cd0d5904362c9858f095e128c2d440d586fe331202fc05f008212c4251838511aa046c06a810d025205044a2891b06ae10dc0f2830505fa024c1e280ab04f9043606a811b0082017c46a84b109460e140878141095e128c20585950b262514498849501261eec08687b9097605fc355410f8962128c1c2810f022b12c425183851236341c09a40d58082017c46a84b109460e1425789451236049c68380b101aa08bc1368413113a04541f986f302fe1422093c05f128a046c02088d50962128c1c284af0816049c0a08495093204d4049817f056a142209ac4a30952112c257840b1236249c24a8135115d049e25784a3081612c41c281f11236125468384988237017c49f40fd886e0d5a049c5250b26163c16a405f8946024c258838500be010407e811b02520504045845d024d04a618282fd03e2008c07a80890c82037e06f827c8127017c02080930962128c1c280fd02360c0417e82b7021e050405781278b760c7c18282fd04fa049c292891906ae066c1f7411b8082024c02f84b109460e1407e84af01620354117826d082619040a080e10236066c094892e833713d42cf8936828309841bb8850823716442c787bd0eba15643df40fd8b26163c25884af1196234c463857506ee00fc3e784b9068e1e1a02fc0930082233c07e88e5127a164c2c784a909460c0417e89150236113c15b88ab00be0a943bb81ff0ee9046e25884a3070a02bc087885704c20c7c2dd82be821f0c1417e80f5021e09f207ec0930162010446784af0946245406a822f04da104c1e284370c82333c42b40d5816212bc25484a3056a113c1e285bb0825024e02084b1095e12a4251840b012603f41c2844901d2035415584e90c6a024427a81c5007e15d41cb410f83e2041206ac4b109460e1418082fd07aa0354130806b06ee0adc428891903e215d40cd40e98952128c22484af081611ec463837707a9024e07e80e9012503f625484a3089212bc20585950b2224842838933122a035421f81c30fae1f6c26a86d281eb07c4011818e81d312bc251840b061212c41c280b90556009c13680a9031e03d40f8812d19fd02e625484a30892163c1ea80d506ee0ad448c84790aea1f72049c4af0946102c0208307060a232c469847b0aea024c103853f0372325446840938b2616442c784a909461f943f385590aae1db43ec82b50899023e030893f0b2a12c42518385011d01e66438856808305d40208079195a14e42c9858f0962128c1c280930a6614c449f825501d2039c0be81e103c6022442e4093808205d403c8cad0b26163c049890111fe10fc04bccb90a61024e03c804102ea32b429c8093012e024625484a3089212c41c2808b04c20ddc46d8851040a12a425184490b1e11e44518421054a138c3bb408b811602640484097894605d465684b1070a14e42c9858f012e01ac2d6409786020bf415b82a30b26163c2b7831f03c2078c1f3810503f22132049c04102ea01e465685930b1e248448a843f0a620f9c1c940798082164c2c7853107ce01e448d890d1a0e0c7a03cc041095e164c2c78531094614cc138840d09620e1405883e704aa01e415a80930172240c2d0809701c300fc2ca859101c102e62c980410b1e14cc12a82710a620f9c25784a3081a02c404980970b26163c0f28530812705d4483831f04c2215c0e68c85125612c4257834b028205ea03cc04100f212a4251844f09620e1425785930b1e14cc0ba8591060e0c1405c8515192a08841a381b90126229c48887b3088a0242049c0930296138c15d40b98b26163c2998255012e16c4049869f1252159c496409780d605f2049c4a90946113c2ca85b10d3e024c27285570f8101e602085930b1e14c425185330952))) (q (ReplayFast.packedGroup 6 0x164c2c887f10ab21dd22e5c5751229172619a831a80ef04ec03b45c5860e0bf4012802b03ed170e1e683b08b83078c0bc45bf81620f122dec00b10450bce0128d0280d701ac2ca85930b1e0bca2ddc43f076916e64928575124d14d620485348b6f156465945b386ee0c6a2d8c1a50b4516b62ab835680d701ac2ca85930b1e1c0c27187088b53244447f833511dd168e00e818a8b4308f4035815e8b3f208c4958197119d166e14a8114841f118c2274133841e04ca2c6c02b031d0bb617680e4820f011c14e81068b1710ac21183288b0b0cc42664583933a001c55744a1869a12842074581802a277a2b8cbdd0adf00545564503802a299227cc2e704f9126e449889106150ee627c85031375084e0da8345093605bc1958213077115b62db81728aab0f9c1e383c08aa7072465e4551859a0824185454f834a05ba2a1c3e70a4d14e65f48525802a2ad228dc25b0435143e29f850e8a230d841ae8a048a17084c099450984b614060bd81910a01141e0da81708a07001c56f450187de05c227fcb6d002a29fa27eca4b002a288a27dc441191d13e600a800b12ed13c60d3818a89d3091c11541f9888207e2268cbe5002a2ac224dc1b5068a133224cc0b1045d125e1bb85aa892b12540058007153512564c9801512c9124e0098ade88ff02ac538447b816208b2230cbaf08bf00545504459802e0a0e0098ad884ff0a0c17c827e889b002c4cc444b84ba087a17ac01f05e90a36198828c8817004c55a41ad835a062a1f7c23104350f56005899087a70ddc1a943b9874204ca1cbc013001225b21c9c4f509850e1600b838487132e141e88a82870b004c56a4373976a0d7e00a8aa68697004c5574349801226921a0c015152d0b7600f82dc867f097c0be417782ee177a199c3b106220c72184c35d06a50bd64c7800b17190b7600b800913390b5611a821a858b005453e42c386720c7215fc53f0a21092612481a302e10af61d380a285770ba40a042ab866e0c72153c97d00162c82146c1ff065509865cd8015153108ee5d58015153907e60fc823986ae0f9c1b8832e84330cc41b8832a840f14fc29541ff86e20d4a0fec0ad045907ee1b0835283f311041da41e780520fc20f2c379063d073e15e859a839b0a5c66f41c58b263382097c15b025d07062c5854281ff057407f41b98b1a13e20bbc5ff0b8105b6300849a82d717dc24d41618bea126a0a3c159028d05260ac814882af164c67140438b22010a01dc167007505560148d0482a701ac34f40a582ce0292051c167014502860b380a0828305840ab413782c2054a099c5950a0504a62ca8500824f165427f410782ca041a081c1650205046e2c98554822b164c2a9410d8b261542074c5930a9d03960b0815481c7163c2c240e18b1e160a06fc58f0b01034e2c885708067059401940b5974202560098ac8812311041ab408f84b60172046c2f50bd2179a045c19502f502160a6808480e70274033405f813a021202ec17b02d6086a02bc09d0105010602e890d00be015c0208145080a164c2c785330b2a164425884a3060a0c041c2808b19a20e3c45a88d90996327448281831212093c03982350ace213c1308710811701742c980570b1e14cc12a80410b2a2314265819102f501762c980570b1e017c2998041028a10141f385950962128c1c2805d19a20e3c2658c9d030601cc08d8301060a093c25884a3070a164449f88e510ae22f4499893b046a09842b3871080e70c2425182fd037101762c980570b1e14cc12a8041028a0f9c2ca84cb032205ec4678c7b118d015e02080e10b1e12c4251830705fa015c483890d12162314161857501a60e1442781f704c2078c37c405b812601ac0224057808216542c984c90662015c02d823b04c20c6a02dc4a90946016c227845d00ae12c41c28041096e12bc046405b80ae023c17e830504f6164c0208595099212c4251838500be12bc02d823b04c2037c0e080ab01d1016e17e830500ae09ec25884a3070a017c257830101c6022c05580af0122104c16e82b70169015e2c980410b2a132c02f84a909460c1c18282fd0162034c0fb8057089e0ad4116822f038e0a040b685b880af034c2c980410b2a132c0c884b109460e142c780e500b609540bd88d311aa233c463889f1096125c02b405b81a6128c17e830900be03940aa84af01620f14209830703ee164c0208595099212c41c284a9060208bc0e18cb71a0204cc034805b00e6017404a813711a5017648d88af00ba2102069c05f016212a4251830505fa038c22782b501a5038e02f84af09460ee41e240df8b22018439a85570e5d023e17e830504f6023a046cc870826037c48a893d127e0bf4182827b119e0234030857900da161c10c809306660afc1b982c503fa13ec0f386030c4e175206fc2fd060a09ec10c82dd0382024c0308377017315d448d40b581260ddc48d88c704b6026a048c2fd060a09ec47488db06ee149418f408b85fa0c1413d88cf127e0234472809b0546328449e4079843e237a02fc04101c201e4086853900be23144868901120e12c425484a3060e0bf41c288ff089210fc045884f03ee09840f186f48117164c2c780210a62038c29940798082038402f88c5121a241c4858575095e128c20589010b1e12c4254838511fe112421f87dd0f8e118403580790322) (q (ReplayFast.packedGroup 6 0x216c1be893c84f7128c17e81410b26097c2908545108905560ba8307060a0c0417e8853093624bc12f817b1962167a05cc025094612c41c38328813723bc00b88b70136002c0088819106e069416b409b8136244c48a81e1118e16542c981790322132c4888c9109ea0b5c41b88ef02de0d8c144409b8082164c2ca809b099223bc1a2800b1031026e48a8911013602e438689188173244c27a80b9007d026e4888059118e244c2ca85910952128c18282fd111a026c48a84f5007e1e3c0aa82811916246c22485570f1905562ca872304be1cac48c409b911a244446389130b2a164c18282fd01360c8448a84f5007e051448c828104be1d2c28f873c8137026c01284a305fa0cbc0448137056e000a04dc91b008221440aa809b0052236c46384b109460c1417e8915070e078c197836b081209ea1b5c36b1232096c0be436b8b26163c29a409b91b6231c25484a3060a0bf4446827904b20dac224809b0546087a1b5c0610082322c2e5891882ab010446384b109460c1417e891b06d6322c48c8915070e15d40aa888d05021b2a1b5c36b0152156c020436b8952128c224891b10a2244c2ca859105fa0504446836b056a228c23c813b0cfa19fc26a81c30cd10dae25484a30892246c2c8858f061a228c23c813b0d0219fc2ac8670861b02b409242df856a113c1e1407d8b2200f43d3855900f9014e2ca859100a50b06183830506020bf464f8361106a0d7464f42b78b26163c25784a3060a0bf405780a7015a103c13c85328513072426f428788820eca110c32b0b8a1682100c0b101561d6a0b5c02b031905861e3831482bf00fc269803082bb167447a41538b7a23da0a3c93d1916248203dc37906350166020833100b2246c03d83710656009442e837d127d01ee02c893900f6246a097c02b0659045e0eb836a819f12dc035815e81830974295407b80f60d4a04bc01d034a013a035c307060a01aa03dc91b06ba23f2035c32b003e1cda02cc5930b2201ac01f809700b2155c2b3807b0182033c1aa8513122d033e2ca84b109520d9c3d1803f0b26163c1db85310f3e147c1aa8918818316542c984b109520d9c3d5407b812e0164035803f0ab216542c984d900f61de40e186da80f7016404b84d900d600fc2ab85950952128c03d8109089e10840e186d480f701ac02c803f00f611f4060803f0b5a23ba060c097096e01ac02c803f00f615dc36385670b26164425784a906ba16a448b8c8b0ba501ee04b805900f6045c20f83910ad2161c0b580c119ae033a08bc7ff06ba200203dc07b1145033e198806b012e00fc02c85570ad215ac0678567096e164c2c88117067a0d742d489171032144c00f83b70659045e01f85950b2616442c788ef11f20d84289812f076e14c432b851f0d8d033e2ca8659025e0d8c1b088ee8183025c02c8569083e161c1c881610f5e17f425f84d90ace01ac01f85570662165425784a90946030406784490842045c363867d0af2147c0a387d7017e103a067c059012e01ac01f85570b2a12bc251830505fa02bc0678117023a19f416f8147017e1b1c290851f0e8a1f5c1408cdd0825033e04b80590ace01ac01f85570ab216542c9859108421b1c28f876b076e144c3b3830d11f1030630d84a9094614740e08287051203042ee844881831654182830109ce108436a87450e2608846894059812e01ac01f83310b2a164c2c8858f0b0e12a425187f7083e030422487ed013211dc23c877b0212136c26e839108ae057428e80590cba045c34180cf0a6101660ad82c100b2239a067c587096212bc251815905be17f40b086290f5e15fc0a4814700da02fc1c3840d019e054c2e2870482bb16542c884a9094611243f6845708f2042401f84770b261fdc2c384af0d8e15e4290851f0e9a1f8420780bf01ba039c323868302ba051c06bc0d702d9030603582b7096e0cc410080c0856f16542c8830105fa02bc058845d056e1fb404c877a840301041838305040233740dd4201808212c4251801f065632141c341b98032340a04bc06b0b2a1644489809703721fb421f891f0402177449b42018bbe00fa0dcc5910b26165403580970fee00fc0dc89370a7e147c49a87e1076e144a0dcc4a909460804224409780d600fc2c9858f0aae01044998575126e322c04b891e80d7175c19884bd097206e403584f509aa134c0208395127a0f8c26b88cf09c20cac014854702f5138625884a306e20e1c1a880250aae150c19644d78056063c196825507ce14aa1f1c0410962128c0f085c506560e1c0bc81f1119d0e5602084a90946322c22480411916164c2c78921087e1b5c3f981c30b9901ae02084b1094624cc0358387004a0cb41f3835b126e322c2dd891e86b715d4293406b8baa01aa0dcc5d70972164c2c884b1095213840dc84d706b50cee21f8920837312e42eb85db037224dc100cc8b07c624120dcc4b90bae138410085930b22163c3fe8395096212a42bb85750372183419d835b86ce1ec219dc8030b0e23d419d835b0bf913862c985910b1e1ff427085db0bba24dc2efc5751265177664580408bb7164c2c884a90946247c224843f0fe1138627a84e10bb30d7447b45d7922613d448a45d58b8a0caa2e8c00b101d16de2c985910b1e1c5438b85b70e310ede25484a3076e11222e7c00109520c0408c8cfc8b9b) (ReplayFast.packedGroup 6 0xa6e24180e2853303fc1ed8ce90b5d0a5e20083c4851715d4296428982ce058c031427b8a92132a139c43f06a9093e2348cfc847b02b4157822c82bf08040af4221866a0c72101c1f103150806196839f065d07de166824c81c3124407041eb848e14620f3c1f303d601820eec0ad045a0a3c11740c585c205cc062817082ef0f3c1d9414985b20aa40bb814880cb059c0b1806483b7091c0b841cd8662064426741c9866e0c6a0e2c549099d02861d180a083830a5c147818c837f047c234803682a30d1400f832a81cb105424f8410819f02c4067822f02a20b9407283ff037d033e05882e9019e03940dfc485078906de22183b2836710ac211832c833f076c0ee8060828f00ac0a3832f084a0d320cec02704e6063a0b2c3eb076105861d580a2824f0e840934097831a0b9c14780308077007401d829902e100ee024803b012d057e1a6832c82bb07bc030415b834e0a6c0b840a1841a01fc0504159803e084a0aac173052e05ba0a9c1b302e1052e0eb82d7052e05ca0a3c02b065505160d2813f82de0b340b840f1881203c2098c1a702dd0476015832e82330db42538368820f075466a82cf02e503ee299853b084e046a079c48d01c503ae14e80ea81df10fc1ab40e78866041a06bc1af0b450346165811d19f9031614880c4819f0ba4073848b0281031e1be8356818b084416480608187069c26740b982ce059400e81a5009102de1d481268137091c1144073813a01cc03282d119f90266213811481270a7c0e2408d886a040a03ec02908120cba03cc0ef000203ca038c46508d60f0a018c0310aa101b601881cc80d700c425a406180620c2a02dc2cf04a202b467e40598986154c26f4053832205c2020c3d1076500c6018887f0062005447e403f813a012a01ec3ed076100e621f804480630104018803f00b212c4254804100620d9c2ca859309920d1418383050996026c251803d0aea00e40db80530d8e0b04645844900c210fc0eb806a80a7016425884a906ce128c0368053089e016c224406d8072016425884a9008200c41b3803d0afa15ec2ca85930992026c2c88587060e0bf421d84450aae1eb43d884e509ee138c377879903ee0204190806d0cee1e840ac8149082e035a01cc059096212a4020803106ce00f42ba85950b2613241a28cd100721744459403d82be00f2035c5950b2201ac36486d909a61b5201cc0790062334402c84b1095201041b3809b060a0c0401c805306ba1b1c645838f00c2235c03888f9049e08d42db40538b2a00f4029807d0f4606fc27286ec80f3010401885950b2613241a2809b087e330c645881d001623c201cc03908ba000a035c1c90b2a164463e805280b3010401885950b2613241a28152807f16542c984c9068a0dec4104031806224cc020803f191600c449b8575040200e40014031808200fc645806b00b2026c2c98591006201e447d894106ba0584289407980d601e427a80fa80f300c403580590136164c2c8893b0a2623dc1e3806f86ba0c52018c5670062010401f8c8b00d601bc27a85750d8e136a037c041007e01ac1d684a90946051c29f850f0a1a08c41e38cb511ca02c416f822c80d7010401f8c8b125e24a404d84b109520d9c479835d007a15d4495403f807e247404d843f123a04fc1d9403f807e24cc01f806a808b01141a8406b80d601bc49040718b261644068406f8136010401c83b507ce0cbc1b885d906a101ae19d809a807f026c02080390b2a1644257830500d610fc04c8479123e13d401f88730aae1dec15a88df03ce0464081865d043a02dc323406b8952128c224803900d6247c27a8003007e10842dc82a30e560954113807880d7016425484a30892026c02080390b2a164c2c8858700d613d401f84210fd61fb42ba857b0afa15ac2b385690766106c00184c30b9e0a2c1da865903820f9c0ad861b0c3a0cbc2fe808d06e20d64101839a80d705741d94061923e0d74478405b8072340a022c37119720cba01cc041007216542c9802b008a05141938325099205544654045807200ac012884b09620c1c00f80a309460bf401481410b2a164c182828111a601141938325099201ac4658059019e052c0cf85210a89011601c802b11a60c1417e802905020094425809b0262024c1be88ce8073026c2ca8593096212a403884cb09920104014802506460c9401c85c706ce0514022885b126e24f436381e306fa1baa022c30505fa05d40a2828109460504049804500b6225c42b825f00c201ba038c04102ea026c25884af09460c1c18282fd0052007c0128cdb0282028c0dd80b906620c8c1928145050208840388845100e216c0cb825f0cc61a4c061863e80e30c1417e8175028a0a04062819d00e2065c413825f101901c633386ab00e218aa062c30505fa05d414084af19b608f4062880d1136065c29184c4818b097c06380c5104e065c31e423d8b2a164c03087310d2212ec399406180c2164c1be85970a3e24f2110c30505fa05d40a28281094605042c983070602214c24d892f0126097c03085a70a3e165a05cc01f0172207c00588f2817305d405c8145064e055602c80cf060e0c1400f81bb004a128c17e802902821714110823d0b3e215c03a866481730c1c1828175003e06ec2588025014600a404d82fd050202e4193815500b2033c0a5819f04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc54f835d0af2000412c821b043e0ae42ad8045087e10f40a480cd075e15aa0ffc01500b2000454f808d86ba0fe202cc213002a0abc02c800103fe2c14046850f10e2025a046c001017e002c04684e2842700541578059042602a42c48b05096a02360da8345011a0db2109c015055e016400081ff09d611fc10984b489d700045828213001613aa0ffc2af00b22f3c5e0800b03fe2662164c517059214520f3c06103ce0acc0e344eb844a26c2271c81b012e2682046c08d099d123e0058968841305142d881a50a9e06340b8820905ce070403042af802a02ac02c8001055e1384538800b04262582157c01501620164000800b055e2a64565821312d10abe005801500020abc24782131012025c1128966891f2a7c4b281ff86ba07fc0a842af802a01640008aa312e6089455b81a50acd025e27881a702e2025c0b74223838200c2079c5370a6203cc1974059802a0abc24780590446069425ac00b12e1016658484f5096a01642a844b580b2138c1128bf880b300041ae8058891f0abc00a84dd16ce2a7c1ae8355088a339a157c015055e123c25a80b100022b3c0058567034a25da25ac0b10156000427a84eb096a05c40c6818b038213e225ac191034a0e4c198833d0656161c4b7448f816202ac057848f06ba167c25a8a81044a13da2cfc355088a14065698ac1044a29ea247ca6d158e089455942af802a2a7c1ae80af14fa0d542228aaa844700040b8816f031a062c2b381c104460b9c15742ed83aa092c0b942af91ba00c2146c37d06a5089612c850080b30a3402c408183ae052c0b982250486079c0e3407980f20abc040807d091e0bb22b3c1710ace06322cec2a51941165e2b282310a3113ae20084ea8b2b29ac0558ae88b27004c5b14415882a02a40568a60810301f403c8081055d039e00b84e080f309dc2048315031a039c03c4591858e09422c7c01113f9161e1b883088b0308dc10d421984320e4a2bfc401065d0e0e2038383065d0b46168804c8afb0cc414e44eb865a13ac197457b8022274a2bbc577150915e654c80ad14f915de0568ac48ad70ec41f381ff065d0fe6220804486870fe41a1832c818314fc1f680c08ad30cf41c9456784aa0fba2adc259196113ae1988371098213ac29e85730a61156629b80f385d603ca2a3c25d051511462a380b108a1155e25284ad06ce01ca2a9cacd01622c1a2a8cac701622bda25dc4bb015602c458f4547967602ac60d44a9802a12a214ac295023515160098a6888371514054841a8a8b2cec0538b788a872b1c0568a868a6b004c56b4527975e02ac5904523800e26f2290cb21014e2d8228fc00d1411144e53480ab15b1143e53280ab156911fe23f8b048a1b042405944f7956a02bc53f405f8272017a273c44105090c1e1ae835506660ebc18344e5951602bc58244e395ee02ac53644e194c602ac55044df960e02ac53944dd815e2a8226dcb07015e2a3225ac4db096a02ac53044db821202bc25a44d9950e029c53644d786f20c22143c3cd050d135600a801113b1134e00a8a8689930054262c01113c911e600b84788987005454f44bf8022160225ec011097112ee5d080a9164912e600a89e6896b29bc0538a888963279c05589d6826f123c09b44af801a2b0a254c9f90947003c25143a7802e0e9a251c00d1535126e24d8011001a29a224dc9f5002a275a245c48b0022003456e448b941e00544f5447d88fa00440068ae488fb285c00a89f287af110c15283d688f3004400a89da88ef0f3c1e68b1282cb0f440b24473850602c4229447196c2004c541403f885610bc01f445d802e2e8222bc25d0199114e2108b9a8683005c1a0445181522d0a21dc4f5032e130a21ac00b002a25c2219c01515910a0e1418bae884b0a3c1264423801226aa210c0131585107e1ee83bc883702b458d40ff832a03fa20bc18f0522062a20aca67014e2a02142ca63014e29f207fc25902f5032606480cd050a03fa209ca8d014e29ca208ca75014e2a3a206c1f1055d06f60c5818f052206f21ffc23304350f9654e800713290f8e00b8ad6853b0274000829c87b70f6463a43b78012005c1db429d807e040614e804c8093040402443b7802625aa1d5c0150b110e9e00a8a6287370fac18e4395802e040a165c2cb147d0bf617e8a3f0207004c51341018202040c219804c80c7018c033847119f90e46003895e871f0f9c08e42bd80c60af4034436d80020d1402742ff859e0b341b682ff059e0b34051806286f70e9c1b3436d80d20e9c031436b85c20b8c2c6436984ba086a131c35d07a503ae013826301d606321b1c49d093e0f921acc4a7095a0f921a8c01d03190cee00e8d0285270a4c081432787820c9c1e24337841a028a193c46307c90bbe17780e2864b02c4115432386ba0d42190c0ab14390c6600f8345065907f615a81fc862b1024186c02906590c2e1f58220860f0d7418a830906320cca182c43f07650c06152821c85fb005c165403b834a00ea16fc1ef0315080e011820285b30ad418642af804e0aba154c0a90551038617880e0812710c404942a181620f02046c2a10119010e239804285a710dc1f383c482bb06340c781a303420572168c0030096029c14ec29d02050b2e00a8a2085930b4c23680d28583114c24e8450856f0fcc18e42af84ee063a154c2710455) (q (ReplayFast.packedGroup 6 0x13b61e284b387820cbc100848108c606cc03544ab88020c9a19bc4310219088e03f8336830b0614111437b80e20dea0b0c20d02c1124624083868907120c224406580ca13a223bc29f00c10f6e16382e300c1088e1738222814b0e8c052439f88620e7c03543d789220f5c23b83da8923312c62b83d115b90f5e56e8477160d0dbe08e8201090201aa144c49105e2038a0e9c1d303d2071a11ac4f509d906ae6358235178906a60d481ab00c101361a2801f009903161bc80ee80cb0194062422380ca088a12bc06507ad025e032809683cf01940f3408180ca02020aec06502b9067e032819e80630194018406d80ca01b2035c06500d50186032806082cf09c4117416386ee0e6208bc401023901960328163022e12cc255828906dd058e0b381630abe335412b40658ab201942af455980ca15622afc833001a21aa048c37d012106260d3818884af22c4009886a822f12cc2558117002e095a2acc015002220aa078c02901e106ee10881ba89df068c11f8170881f121c20742e581620b9427740a181420142217c18d0416063a214c429085e0f02052c215014915461be86748a87075c0e3450d83a206c60d8816e818b091c0624501859e00da27dc277004e063227cc259043513c627884f389e611042218c4689e731442228c3c89e32e245be843f16f50f0e1e18b6b16ce10fc5b243c399ce11142218bc0850b0a146058b73088a2fe2142c285088610fc5b84285850a2dda1d0c0b1078504ce1d0813281d702a407544ef85d208ba251c1d5048605ca09bc1a10945021e0418137010d13ae011818688df11bc67e44e7804e09b40c344e3856a071a251c1d102dd0316062822c884b145429b82cf08490c0e28584cc8173007405c416d803a05b201dc30300750e0e012838288ff00442514311862211fa26cc02b02d911fe23f821d19ba11fc005821d0006007c26c800b002a13ec4ba44d9933e09643cd89c8899f0fbc0b9447f899e002c00a821d08fd133e00a8ab1002a096410f82a515e9131e12c879a88ff000c00e896c88730d1426743a98752142a213c2d713b910560a88319068a06bc24384cf084e103a1a8c1af06a1104e64289a6878f06d416b4257802a218a109c00b133d05e61bb85c8828b084c18d825702f102e60a280b9034a153c0e883c6882314f4267421d843a10e400a8411082a0c442bb441188fe087400a843906da104c26c826308210cce1f4833288ff002c00a801708720c440008a9d12da05b41128ab087af05c40b981a3033d07d613a81f5031d0f1e16f806086db2a140538a6a843b005410e8b1509f62c0a10ec21d078e110c0bb847f06260db210ec3d7054a110c10e43d7888633042218177162613ec57f421d843a0eca1e3c01507ae10e45628439002a110c1528cc107662bc410ec3c7043a165c2b0431187d60ec4188839a87af085c21c8015098e10542a1857707ae137e1f58c7a898f131c00a84df0627110418983b289bf085c581847f06d9131e00a843915ce10e427d8aec896b0ddc662447f87d60e3221cc3ad087111b61f6828a887b15d42af431386260d521e4c3ed079110e601c8001002a0bfc0568a8d03f22bea17fc05905fd026e135809a80e7129c03943e18912037a1e5c54901e50f2612f828a85ff00e400a8acc80b3005402c42578322161211cc3d9057d016611c80bf042e143401c805909b508e601c84df00b3005400b805900722a92109c4f309dd073e12d8cb080b3073c112805881f303e406541cf802a073c01c8ab880b3005402c81cf0072000420981f916022acc65082a518d9073e00a800102da00e4005897480b3005402c407985fe094202cc059002e002c03c4111800201f621f823880f300e40008aa512ea05b41128ab880b300e400a84df002a00e41e48059002a2c541528443002a005c008821f19820ecc12b83cb0222073c10e4059802a0f2402c807d00f20dc41094059802a01641e4c039082508e611c85ba86eb10fc66040798002029c03c428588823012109c01515822acc221835680b3042402c4039802e00e2104c25904ba30220dbc5490572145423683e0811b2c340558a7880bf15642984059842e02ca01cc059011a00e402f40458016261201cc1b7002a00e4000816d06ba011421f800b12f500e61ae800100722b020dbc015019200040b6800b12dd05b605c820881930054559405f802a2a9c02f8015153e0a141ae821300b1017e00a8a9f06ba017c1468a2080bf01641ae8001008a06dc21c843d075e0f24000886110ca0c241b8837502da345400589650022032402f89da87af02b454742b98a92145a0a4c1e102f1023602c80010572023400a84d906ba052405380391529052615c808d00b2052400a84d906ba05d420a82170002011421f8500836f00042b5408d85720164000808d002a0db45818443036e0a9418083d7078e15841188aff0aca14621b6cac7015229b215cc4b500b2052415c836d002a0d74000803908fd12d6112814888ff2b4c0568a9487f3005457e436d802a08942a142b982920164000808d002a2bf405f801509f604241d6800101662c0c0db838d078e0f341f38aff065a076c123851706620644263839315f10abe0eb8172842700041fc414982920d7a0ffc5490a61052600a80590002052454f835d09ce01120a4c01500b2) (ReplayFast.packedGroup 6 0x11ee12d8290887b0a9c2e243c18782001c006894a8783258400289d6854f0eb415383c1087a10ac612443d803e340c21e8b79088a031c610443d875a10ae00a8429803e000c21d855287bb12fc2578a0487830a9c1dfc0551356001c56143bb80aa26ac0028a04854f017411282a6874b001400389f2869b0d344ab800d12f10d36002800713e10a9e02e82a705ba0d3426c8bf4869b005426c8ac085bb01541a642a780ba0a9c16e84d917e6005455f42dd803e0eb412e879b1a0613645b6801509ee000a153c2a70972001c0058ae2854f09743cd82dd00aa2674153898885bb001c0058aaf15060a9e0158d0280bb01742c482dd074a2cc459782a7003e340c2ce82c485eb2c841538015003e0bd21d2c013011e29e216ec2dd163a00ac1d68b21002a0bd6270800285bb004c53d801314f200240098961003e340c16282a5088a0eec53a405d85ba017417a8ba5174e078c19f42f585ea017602e83a50ab62f621d2c2590f360b14681801f04b20e940038cb113350e966588aa685bb0b74130c26105eb0eb400b800907fa16c216ec2dd05ea0e945dc801515550bd601582f485bb005c00982dd15ca0e9668182c502760a94222811285bb00ac16e43278b4e2eda148c1d7099d08660588218837705c40dd81728433019414840ed8162100c150832708560862014c0b1080600a421480ec873b15941e2843708790ca61df8367074a0e74194434d9382001c57242d9826e018412182ad08f506fe15a82d9094606fa148c0b10781095e12b80af00561004100812f02da0a441ee834c852300ac2008201022e0e1c2488290861b057c24f83868433100c18641278056049a105c20b04310ff60b483fc8b5301542d441e983de07a22e9c25d0f3515fe00389ce868f001c56d40738afe01cc1a345d1843a2b522d9cae900b22b6202ec25900b9162e10e8534857330b401c8c1884f7005c56f41c5838a0ea413d41b7991a309a01fc019036e00fc15c44ab945216944ad43c188020a5c25583c1095a12442c543e380260f8a2d8c5a51355121e00f81f8809b054418c804d090e027e04f838688e70054270441f990a25aa007c00f0b610ff600b847286c70fd420f429187fa0d8c1de41df843a2db20c7c3390b65015e011820301ea07c4148818f04fa0ba402b81de831b00ac0c645cf87da16ea2e6ca931516081c5484133835e035c1a28151026613322e5c379026a153e1698356887306bc21c43cb8802153c00083ca8b8f0ddc07743dd894a127c22783dc84df0964137454f88020a6c14b414586ee0512238c331071d10460c88410858b0b14238438f871e0cb2259c319071f0f9c2dd42c5802e0b1206dc0290806036c05584b284df064c0bd416b84de0702095c18b02d6078412a812b05160dc41c741878b8e05c2018c1a5003a153c0188186839b0c740e6817a89a7134c5bd448d89b20152107c363041d10ee01c85a482030cf421d404b8202012a092c1bf0249037e24680de8b5b12341c3446b8b5a2b5214ac531052a14ea232cb57169e14fc5aa4085804202121dfc46508d60efa2c8c17302aa16422bfc3a5068d155661285751841095e14b84010aaa0f020cbc1970afd06660038ae2832f065c12b819917d516a62d48a268b8f064464445c580aa260c0038a688b7b08bc163822a8b1f005c2c745b9801a28122dbc007130d12e602a89be88ef003457142fb85f600340088ad885f712e450542578326065a0efc2e705c20bec17b81df038d06860d081a304ae092c0304211842211da0b3c2a902ce08fc158806083d307a41568060846b15d411a4555805615522bbc57713c116c600989e2885310a419340cd87d603320e0c1c10455086617d8218890714fc29440e181c2047c092846909050cae1958a9c87ef005455443dd87ba0fdc1de432b801a27ea10cc215010d06f60de8c37088a30a20dec441088630ca0c7c18f082e06f417d827c831b086c12a8127831e06340f08191043233e205bc0b7024e0caa2d7c007136516b60098baa8b53001c4ae45a780262b8a2d1cadb001a283229bc01315b50916122815c85d7004c572429b8a9207fc29b82eb053507060e0822e81a311a4068455588c606cc1b74533866a16d42aa831c86df00ac1b7412d815a04b20b3c0a902cd0d0e00f8342891314dc24485328b4300045f38bad012e30fa2cfc21d15bd12a600984a88b2f2d7412d8b3c8b132c7c0098a668b0f001c4d642e3972e004c55f403185c600c22bfc197137206544ce426588020ca2122c27504ca0182120c241048a01822bcc0250afd140e2818b3286830d041a58b8c8983006404e8086831700ac0c5442f8a7a13021ecc3d914ee2d241e78b5a87b310bc53783d9168510be1e883cd14d1065e4c98bb1032e2e3220ec9b9043a272a207c2e900c10f6e1928499038310bc0c781c107b50a6620e829887470cb4207832a84470e8c1114185831a05c40c5818502dd07d601181f48adb075c2a182a30ad9041e0838062886b02c40324055886a002c00a896f12ea25dc4bd835d061201541be837712c6256c179896c886b15e421a4585857a028c2538cfc8af3002c00a897b12de25d421f8c8e8ad715ac00a80110aef002c4a4456b8ad625ac00289e08ad70034003894e8acf10d44db800715b115861be8cf88abf003456a45598802))) (q (ReplayFast.packedGroup 6 0xefc0148159190a0ae408c850d0252037c21d848a81bf2cec60f8c21183a097c28884f50e51036e01480251a06023c1df40a584be3224208852a810f2b1c00a8c1880ff0984024c04900fe021c1128b5f14f216dc21d8b4a811f075c04e8106810f0124148407f809200a403f8083182600a45f980390016104a03fc07f01b60d0203fc0490052015c1714049809201fc04381590b89021e0cc807f809201fc112825d005232840bd82a303220cfc0f081c7072a05441a28381060501fe014804900fe020c0ac83d480ff097410f804900fe00a417982c5054a0b7203fc1330681012603f850900fe01241d6808f05e9012603f8225010e01fc19f81e104b601540bd8191005200940248478810f01fc014805704b600a4012817b0322065c19f81e1054e0126001809d015e021c024407f8052015c03f802916722ccc01c8c850201015e041805680ff01fc01480a5010600a412e8025043e037c01c8c8509da002c1f389a90516269206fc029004a304460a828b054a0f9c5ba80af09d902960148057068101fe014807f0239021e17c808680ff097401280b700fe020c13f8beb01be2fbc5f684f50e9d020e01281f1040603d426c841704fa0dac174854301120294041411d84ba00a402b8b8d07fe2aba080c00b12fd037e5f7857517e901fe1f080df065d014603f805081b704cc1ca407185f2038a022c01515a100a6014804500e202c451585a5072101c6022802901b6297c2008a5700e213b400f810081b700a4022811d01b628da08ec029008a294408e818714990476022802914ae058426c81018016257a076c171027e1534128404582c20114014815900aa26d40038ad6808b00a408080ed01b601ac0228b4081db03b4014811d188a31bc01481610b82064416b812a808b156400f80448257004450d410181da0584014812b01da047401481cf040230646158c2f020230b2100c029023a080412c8234839f31bc2ad8c30825708640954101807204041ab8558830f058412f821b0462061a076c257005205840e7821301620b6412a822b09d208c40768b55169e08e453642d9823a05840148cb116a610d407642578052084c08e825f046b32c41fc4213823a00a461f8c43188e078c11a8c40839f047401481cf185e30ac61981e3046a30b20e7c029023a095c12d81610052073c0bd819105ae084a12bcc19039e310a109c011143108062ad8c428257311400a8b00823b0474014820117ce04ac601420182c200a412b8c45091a0582095cbfd0072156400f8212823b00a408e80c902c200ac27782d907b5047601481610256100c064816d023904ae014812b04022ffc59a8bfb17c23004602857504ba120a100c51d02c200a426c811d07ce08045a98b5908ca0d6a08ec02b061a0472100c02b00520d8a095c02902562ffc59a8be1180a15d412e844b0516086c15283e7046214a4269853d015e0e7428a412b82c200a401584d904020f9c1b18b5316822d645a78985067a04ac0c8839316a10d8e1b18d0309a50d8e1be8c19001626ba100c02b023a057c100849106c50df609d8456819303245f343598012271a103cc69040e31c21abc01f135d0cde5d6800b0b4a265a193c23306010a0619b84ca8383005c17541618052019401483e280e3295c01c8a5c80d72d0401c8b5080cb130c5d6405d864e001c00689548053058402e856b0052007c06c402980ba070410c80b100ca058406780290ad611f4165820f093605641f383f507f613641d3813b088a0a041c3806b00e2122c1ac8c8f06ae0df45084359801a00441b0855115bd0a062538359089e0e820e0c2a702c30fdc1ca805d04320fdc1dc805d01620e5403280ed0b52070416e81d7085205840fe812d09c608fc17382808853111406341c187ee0174058839500560704211c4ef05b3099c16c43f780ba007c66943a789fe0e9c5c28b7f170e097c103420f8b7e083c15043a7802a2a4c12f85cc86532b0400a8bf4861b0804186432793da00144bb42e19422003456f429788ee28520ccc3a703310a46193801707ed06662a28b2081a306644df405d875a017420080d1003e156419780af06e20a4414b8a5b073228ea14bc01500720a5c519429180ba1004068801f065e08042d6853b06320d0c14a85310a96036c2ac8371022e136413c82e105ce0954057832908460a44561800d0a862812211c54308f90a461cc8a83001a0a444fb432989b2100400f832f06e2156406d83ad002a00e421483ad052e2b0453d855b16310a5e1cc84da822f02bc1628117073209961758bb8822f005c00a8399155503461ca805d01b6171416e83bf01a205843cd839904b20dc408b83d482c301544c480071505034605782970ad610040eb832900d2019c06881c702c2088c13243d580aa160a1cac3b70929017606d805c864301544ce800513fd0a9e254847908fe2782046c08d002e0f52046c4231735017602e808d054e007c51a80150642000a046c08d00ba0a9c00f84d909fa340c1ca8a4f14aa28e42228c8f14a50e5600f8d0304b20e5452d879b14750e5600a8a1f0f3628ca165c2cb13aa003451342cb802a15ea153c05d0b51023602e82cb072a01761d682a700ba02342158b3a811b26040038a6680bb0a9c02e843d095e1364281801f075a11ec5a58015011a000a257c2a70935) (q (ReplayFast.packedGroup 6 0x7f4271826700da080a010c02106be2ed4010c021002a01c41318aa480e3130c010402f87e6151a010c03f17722eb41bb8021015e0e641624021975a2e6c01085cb147d00861bb8c850006264c010802316422e3412c817b005e0c6a021c3f3026900fe1b980a1008608741d580a1008601fc10e8bc106ee2e845eb8083148a01c459285c9179e02145c98259014a087426e858117a6002c10d858f133208c401f408583e2035c226407f8142010c10e809f08e501c610e80bf08e5010e021845f0141010e02180a100e201fc08780bd164501fe0878b3080e30ddc0324043808602840388271025a0b14189806480e30214038809300fd02160488085058a331405b4085856a0534102811f086e11a46608449090202145e484b517b502461b88377179a2f2c1f485c3179202141c682c4810b04b40fe8085020a09a4106824081070dfc5e0830917a101fe06a831b17960c3c1a940438086024c050801506360c3c1a98a9e8087028422f80a100862e7c5d4843f174601f61bb8322808702840218311058a0fac18585c300fa137c1f58bc3179215243208b9104b2073203ec3eb017e024403f802303e2043c1b8837703362f345e1814f010606b413e4043814201f46438b2316620ddc21f83130b92330418f82c5164e2cb41f38042817b10fc6478b28816f0c4c5e5407d990e01f2050c0a1176902960b182c481432ebc5d685c71771010e0ff829b0a920a2409080430849027e5ea84971781024e1bb837f1485024605f821704fe01fc1f5808309be2f32041c25d062e02fc072857508961d0c15180e080ff137c5e5407180e2291a03ecb25165e12d45914071896a290a035c2cf023d015e00e816a808b10141e24039823603ec24f82ee805b014401680450072169401482ff16f2106c0538ac3183e16e40ac8c1d0052306c16b8c21032230941e48c230b820e4c1a1857d149d00e601685a500ae00b4014803918350146016805100d6169410e808280d701442d2802d00af08742294051805a00a45f18c1b09b200e4016c03d008a00b426980510052169402c80a7044a2d02028c03d02d200b4049404d87a2013201ec02d005200f45d68059066d00f61f1802d80fe00f40168051003e015c1f88003022201aa02bc0290b4a029c02b406b844a2d3202bc2251685014601e805700d60a9c1a1801f06ca000c0288bb106320d140a8840705a20a7404f405180a214dc0a8837101de0baa035c03d00ae00a4016836500e205d45d78ad900d60ffa038c0711762315456d82330a3501c618c834509660f9c62e80a51699015e01e802d00a2007c1b2800300ae04445dc405781fe1512023c22513e900f6022803d058a00a45be804713ee2e245c0836104e5011e5bf802916fa007c0eb8b89170205bc0c88b8308e20e4a016c07f005900f60ac82c4805b00b401e802917d22fd402384b317d5011e00f8bed17ea00a45f48bef09ea16ec1c783e7066210bc079403d805a01145b68bf300522fa400f8003014e2ccc1f685bb17e900b603f802c80670f3c182402d80e2011426c82c5005a00f4048834309b2007c0198bb1176a2ee405b8bb31536049c27a818d087e0c1414980bd017616ec31d864507ce11a41b74033812200cc29b403d814e011a019c033003e01f2019cae50466316c0c68c58805b01c4019804509b20b1426c801f000600b42908bb707da09745da828b177100b61b2805706ca00b40098ae315be289c534803d07da097429580cb15b60a34060845b0a820a62048c31906a214bc21c4071805201c426c8050810f005455d404d846e0afa023c31509f609dc02380f0808b01340228086809b01fc0268045188e0a9401484f301210136022804d012701fc049404d802e011429a403380660132049cbe709b22eb2048cca1188a04f410f8563168209542b9809080bf07bc0ce4045808a024c02f821d1919017e014809305fe00a402f8045062e06da049c05f0052121c60d4091881214ea02fc48700bd00ce18c834502a200cc1a8405f808a017c01480591909017e022805f0052312c084808f14160d84279835480bf0114014805100b23232022c05f0626011402f8a4f01223082041c4d917b9017e0228029183600a42194045890e01fc02f804500522fa40ac802914b200a46248c4d0052078c2b08c4a80bf1364022c02900be020c0de80170089020e02f807f805201c602c85a480d708242cb8b36809b00a418c834502a210541a881af01ae037402680a080bf121c028c029050501165d280c7147900e622e8029805200946638029004a011420083830af2156419680b100fe017c218803900a20f2c0af816d057201ac112808280a310c406d4039805200940228401065a0e0c2bc805f073e10c403f8559016201c402880930632080c15c806b01be00e45fe81ab09f1037e5f38bad04de26d2041cbfd00722f9a03fc029004a01142ac80b108020cb42bc838300be10c403f808301b7014404980ec810700a4012804508020cb41c1857900be0e7c1b883df01fa0ef203fc029004a01142ac857906e2045a038c54b07be0ef42338519049a07dc17b82c701c6071c29d81f104f1014614a807102350116014802519a60112024c02503da082c0c54033835e035c0198050808b012403f8045184501fe014807f0092020c13f80db0ae2) (ReplayFast.packedGroup 6 0x6440258069002a007c52785c1184101a6286814b03ae079c047404b802a007c00389aa8033072c0dc809d0032155c039804a80c703f4049801500c6003417085c7142d018e00680150066282c508822501ae02ac4fa401b80d2007c00d8045862e028a00dc069008a03f400d81010916006c00f8063044a026c07f89e08137087403d809b0595018e03189de808b006c07489e300362b9c576801b15d2007c5628ca7044a10dc53580450a122bca074c01b01d204062628ad681d3122c019801b044a03a407fc36101e30f4c0088ade81d3278426b80cf93ae274c2588c8680f30abc0a58078803701a4049801b01fd028e2b5802d01f9006e00d82fb07a20442049c4c90a3d006e03480ff0126006c11b847d001a0c04078409b990e32141e0401b80d2006a023c1d7019e15b200dc093015e15ac00680150006006c0234093806601a60eb801f05ae16440c880a280c70044561403387ba007e00f8033048e141c157856a8067007c01982470a1a041c0b981d50592018406982b101360452019c01f048e05d40b9817103760a7c164401f803e018c08380e8803f018c034801f006612f404980ff050e1322049c4d3002a2a541ba8a9080d301a4049406380aa007e0318107003e03a616b84a30322040415880a38292150a00fc063020e14340198093058213c4051850704860184158801f015209a411740a3812600cc08d8119020e143400f80a301d20ecc1eb80ff0b460a5c020853f15ae27841b087a48237282c61e8ca71895028e154824302cd007e17d83b3076a0e241ec83eb01fa03fc00f81f900822b5a049c50d0126128c08d40638ad6016e25181d7055e052c16b806900c6085403082b10a8607cc17382bd014608bc253805a82370ad409681dd081d045e0e18228822725b400289e281a7129421680d303d50446182847c820f08fc0a940e1801a00144ba40338066038408382b5012604b40ee82e504aa01840e882db09c5041e121823c820b0034003895081c300cc01480fd01c200cc21a80fe81c300cc07081070162321408284c5002a041e07080b1190a041c51380db15ad041e05880e1190a00cc28f81058a0a083c1f381e5059503862b58033806601a615a84a3029604b42a180e105ce0182019c0b1055e075c121806300660dec0344033849e00ca081c58500c50406030819f036103fe07f8a13002a27ba07fc011001a2b8207ec0f513c6005450340f58022157a079c1b5038a050a078c4d513ed03be2dd8c1881db15741da40e183a233c40b7407b86f20d4c187807a81bf067c0b7406f866a01bc11040d9869e16d2037c06f075e323a067c1e1197d028601483a2812702b40df400f801e0caa01dc03b007901c60218b9280d705a40704059814200f2010c0210079012601480588087012401e4025804a0dca01ec06b007a010c049846080d7010c032403d875a010c032823b00d601c400e80d9007901c6021846100d60074021807116d207e45e3407180860092035c0430929015e0128b2a80870bf401e805701da037c077804300ae01c45a9806b07ce0792038c0ef01be015c09a83e700d700f42df84470542118c05882b5025a07f4035826705760904078811e80d702c415a812d03fa077415d806b04a5015e01e80df0086033c058805704da12642de8071056206a41db40578162004c004859912c1010e06f803d008602c402b83b680870a4407783f303ca037c077803d0162010c2cc835881e3074c28040ef802e00f406f80b1005200242cc89b281d70aac4e540df802e116408180df01d503b615a80ad04da08ba075c01315aa00f422c802b01b2004c16281f915ad03962428140807b00f403280e185fa004c00b8ac3076e03841f183ad06760b140098017003a2b9422282a50006044c09d851281c300f422c80df87c60de407781c081bb0de40fd40db86f2153c0f240d798f60b4c64940d586f20e6201ec03d047600b424a803d807a0e1205ec5d10b65023612e846c807b00b4046803d076d02de4d8821d135502960128aa68143012432080af004202ac03281f503e20a9c26083b6804301240148021010b0e1411d40218092190401080a10156005c009808518f62b7a050c0a1002e14d4050c0490052008411d4091805a023203fc21d013d0126024845908c10126320802300fe07c407a8417012202a4056822704ce01240e3806103b20a9a048c09100fd027e0128bb481071554611407f8c82087403f846b0c82087403280830926019410e84df02c60b140538544810701942c5864080ff190410e826480db01fc03681f1004603d4101841704ce082c03082ad045a0b340e3407f84da03d201fc281099900ce23783a0804b00fc0128029177e00cc520809f16c610a4014803f177500ce012807f016232140128029007e0f92012c461013e00941e18083018e29240198a208107027c1e18082804b027c03b8025058a0f0c0fc8082813f01dc03f80ad0b4a0e52019c033147d01160558044812700a411d4091805a0e52041ca9f02ee2eb203fc395005a01de11d806586e600fe032807f007e0084041809101260b140b1837714922e6459881e300ed024e041812d04aa0d0465882fc812300842f28394810b06641f98290810702c42cc839480ff00fc01080b1190a0e52038c4e701d607a2036c1f1025a)))) (q (q (ReplayFast.packedGroup 6 0x15c034801500ca0204000801f00b2025c01c857e80cb02040008021003e016404b80070ba6274200ac00700ca005419a801f00b205b44df802104ba014c10f82a5001a08c4157895880cb007c0324015803e016401c8021056e007c02c801502da26fa034c057003e00ec007804100aa01640248021015e01a40378171046201e40388081803e05b402c40798002007c02c809700420da45c5406f8002007c02c8097004202bc0d28079131601bc5c54079803e01640d28021015e01c6003898d07e608844c4406980aa007c01d800f0082019601c805880bf00040c2405780ae00ec057801f001e010402a805900be00e4549405f80aa000400f803b001e010402c809700ae139401080af07e60884541405780aa000400f803b001e010402c809700be2c4401d800f0082015402b805f004201941f9822115c9017e02b801f0076003c020805500b2012401082a50896017c032c01f00b205b401c8979031e2c0202fc001012e00e4587405780aa007c01d800f008201640248b19004200e42e98b1680ab00ec007804100aa13dc55d8ac102c6032202ac03b001e010400a80c900aa2fd41cc837717dd015605784fe809300ec00780410092007c5ee801f0add012600f805902da007c1df40418052007c0208ac517be2e7400f816d0b0d01060578029004201045588a85153a00e457985d315e90106014801517ca00a403b816d0b5d00ee01d801f00aa01045f180191741010601d80410092015601d840b003e0254010825907fe01042d9404980aa01245de801917ed015601d8be900322eba020c01f008202d402a80410042007c05f80b30212096402b84dd01160b542728b0b1612017c5868af7028a05ec09e81e103220a8c0e281c680bf16ac1bb8af680af008402a825907fe01042304055808201c401d840a80a70da401040418076006429c403b808600ec01cc001012e04dc020816f02e6055402982f704960b1c0e3817f01f600e424480e280a704dc122403b8076010c010801f00aa015c6138c3918ca09740b6821b18c2318c4e1823100a615a202bc04302da015c4e6800b189d015e02a802107e6088416189b680ab00ec0218001012e00846248c7318be05b41f9822101d500ee02184d90acd008602b8021014e02ac01d805516f900ee01d801900ae0084055805f08a2144c29382330602314202fc03b0032015c00a80e68077015c01d80210156033c287405780ae017c10e801f0032027c01683b680bf00ec02b801f00a1015e02f8065007603242208057043a324c5f7406580ae0064032805700be01a4220821d1926124a034c06900be087456b8327188d01a610e801f0841017e02f80210032029c162405f8076008405381de80af00ec01080a700ae2dbc1b680190b25015e10e803b004202ac00f8c17017a2f9400c8c3b064e2eaa02ac015151100ee01080550156010c02b80ab0076010a02bc05f00d10156055804302da007c2b581d7055e052c03c825103e20b1c0e3402180aa066400080191666025c5a28b41004205b45a3818f130501560cc80190a0606640b680548043015c59f821d0041015e00f802d0b8901060ea8244801f007c0074021802a165200fc0a9003e00840b481988043010400c801f01a202a4010821d1665010600f80a900ad008600f80d1015202c410b8b37003212ea00fc01f01a202c40208019015a020401040ad81a2007c02080190162301c06480ad09fa0a1406340418162007c230821707f9007e020801e81a708745f2404181be010406884a3048e076c0b982af022e0b24069821104d6166c283832081bf006400fc21d01be087400f4041843a010400fc0ad150602c4000801f15ae137c0fc8ad480830874020801901bf004c04f404181a2026c10e8aaf015a2db4020844317e903460588001008604dc27784a300c20ac413381ef05be33d411440cf802a2fa2028c05107a903060168582807700ec2b5409997c600de10e8bdc8047009c01181250132050424e8036809b0344026852315c1013602680c114d102e608281128147004455740a182b6132a04ec1f500d1011e014804681372af400a8bf080b7016c03c40998246039408f409380ca2e3a047c4ad021a030a039c15f09420282019c09902ae04ba018c03309fa00f42778073064a126401885a880e700cc27e8423007901be1f9825d01f1009600c802480d7025c02140698492068406f403b834a02e40b8803b051e07c42754063802e2b92025cc07043a2fba023c00f00ed0086500800d1569003e010804502d2010c0148059001e05a4021806b005207d40f8840d00b20e5c19d84c0804305a4010804582d20d02019c01905f9007e2cf8b088037307c10e8c348033006c0258019003e011c563401b8096040400cc01b008e006200dc01f008a122c025803300d20064025801b06c2012c00c80f10037018c00d85770a1203cc4f8406380de0d84031806f93c227a403789e68067012c019806981ea278a019c019009600cc1b0806380220f4c1704033875a278426b8225019d0066025801f159a00cc034801f00962b0c5628019060e2b2200cc01f00320f1c1df40198096007c5628ac309ae289400c848e8097018c023804a80d300b41df404b8096007c0224063803e012c016801f077d012e031804700c6006c15782d70496) (q (ReplayFast.packedGroup 5 0x107a01ac0010b4900ce00084aa805b0004642402180020f1200fc001045d006e0d180a0802b000465b40038002000a007c0010b4a0f52000c01f006a000401680508003005400d800f007200d401d858d04aa0eb4021805f034600cc0008021017e136403981b3006e0fbc28b40378072003c1d68043006a136401b8015043a008405f804c8077003c1d68043006a136400d8021017e000401c8073095a051c11184a50076042c1b380670ad500ee00783ad0086017c0bf800102ba003c1d6804303aa05ca01cc00f075a00e40214037806e006c007821d18aa00ec01c8040807700b400783ad0086006c01d4037805a006c00783ad006e010c0228b94806f00b400d800f043a2fac01a84d9006e006c4e88037000e006c5884041805a006c007803b843a2faa01bc0370036003c10e8c3e806f003c2e78020806b00d4007821d1876003c1d6803b008600d400a80210072010463383ed04ba14b40768036808300ec0078015075a010c01c816d006a008404689c5000e2bca01dc02d006a034c0074037802a112c0104035807600d401b403b801e00841f5801b043a00ec04080410092314c0b28ada8093008400783eb05850106007821d137a0ec41e8896a8077003c1d6804302da00540078021021e0fac1da8475076211541cd84190716141410e804100760b0c4088813137e33ac12e80530176032a020c00f00420e6c02083390075010600783ad0086008408783eb076a11d41d88455073610641c58505043a20444098ceb1376003409a894f013a257201dc00f075a010c00d803b02da107201dc01b001e08741a340378192003c1d6804b0042137c007401b803600b40078037043a0d2a01bc02d001e087425b85a10036003c01b8021005a0eb426f804a806f00b400d800f043a007c0608be4805b00dc01a80150042096400c800f043a0eb400f817b153602f40c9802d12d500d600a802104b205f40bd819103c2008400783eb002a096410e8001063a043c06680cb06620dc409c807501ee00d4044804f12b900de00a802104b200641ff807f001d006e00783ad000201aa00ac00f043a007c00a801b0122305a00dc0210076003a00ac00f002a006400f8036802b0054007821d075a007c0008043012e307200ac015001e08741d68021003e0264021816d0072308405b8c2300360fb41618c17024e0954041852c802b0084007801500770fac10e801f01de309200ac00f043a007c60b8019003e0242007c03b002a003c00c802907fa01da00ac00f003200ec0148077001e008412c83ff001e008400a84c700c500560078019007602bc162400f8076003c020804900aa) (ReplayFast.packedGroup 4 0x7e133801e8043070c010400580ba001405c40218036002c008813702e6055416380610562094200dc00b000600740038011026e0924010802300c20acc00d81d70205008e17680108037000c00d800a8043002c008800d0006075c00dc01d0ad500360018011001605bc0c081c6800f00ec0054005801a001c00283a513ca058c4ec400d80360034070895b01ba25ba00dc94d12a6256406a8946801f04c40c48275001d0046005803d0082011c021400f801e069c01f83a9011e142a007c01b02b60ea4061400b868200840118011001e0ccc0054021810e008a005c0230042003c064800b02f2098c60689a301e6304a011c011001e03245f785c7065100460088538804300840088be900221494010c02301460082011c00d0043026c01083d101920c1419440218136003c0648341155e002c0108967156e06d42134021879a330406c85c8801f003c2684011802200a42684011804600a40088093004200b41a4402180420322008c01117de008e02480c88043011427e40118192004401180210016011427e802d134500860648c7b00fa0f9c21b80208047032450181d718220d740058039134a050c60740018002008a026c0010249012e0008c8c8093000406b40458002036a020c00100d900ee00086408073000429940378002))) (q (ReplayFast.packedGroup 3 0x292001c0050006000400c80a5002e2b7c0168001032a022c2e08031002a289412c8a1c800b000400c83b70149000e0008019014a00240ca8003062e012c01980350b8225da001c001003202941db802d000628c45148a33145a171c51540038002006405281950006170458c40038002006405281950006170458440038002006405281950b822bbc0628afc8003002c0088007000600ac00e801b00b6008400681d5001e0be40008004801f0044010800d03aa002c001801d000e04dc00d805b004e00ac03081ef001e007c12881710306008c026800480470bc407d805d01720eec1e0834d07e6125c12e802f040d) (q (ReplayFast.packedGroup 2 0xc56c8377039225c4016807b1459000e0008005003202940018ae9001200d44b840038002001c001800b001a0064042400d80020064052800709660eda005c43f018e2bac0258a2e800f000400c806301490016000802900320214002800715ae011401b8a26800f000400c80170149001600080190012) (ReplayFast.packedGroup 1 0x180250001000e0098001000600641f180a48007000400c80a504f6000c00385c7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22841 : (runProg 6 (evenMask 217) (s22841,get4 s22841 0) p22841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h69 h74 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u168 := (R Z3691 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s22841 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5922 u101 101),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1216 32),Z6964,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2229,(R Z7609 u101 101),Z2229,Z2229⟩,Z3764⟩,⟨⟨Z346,Z6236,Z346,Z346⟩,⟨Z1411,(R Z7191 u74 74),Z1411,Z1411⟩,(R u112 Z2429 112),Z5306⟩,⟨⟨(R Z612 u74 74),Z6576,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1651 96),(R (R Z7270 u74 74) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2888 u118 118) u119 119),Z5580⟩,⟨⟨Z968,Z6768,Z968,Z968⟩,⟨Z2010,(R (R Z7448 u98 98) u118 118),Z2010,Z2010⟩,(R (R Z3258 u119 119) u125 125),Z5760⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6012 u118 118),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1281,(R Z7039 u74 74),Z1281,Z1281⟩,⟨(R u48 Z2261 48),(R (R Z7693 u98 98) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3874⟩,⟨⟨Z403,(R Z6312 u98 98),Z403,Z403⟩,⟨(R u96 Z1458 96),(R Z7208 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2474 112),Z5374⟩,⟨⟨(R Z666 u69 69),(R Z6640 u119 119),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1796,(R Z7310 u98 98),Z1796,Z1796⟩,Z3006,Z5661⟩,⟨⟨Z1016,Z6811,Z1016,Z1016⟩,⟨(R u112 Z2064 112),Z7515,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3341,Z5805⟩⟩,⟨⟨⟨Z184,(R Z6100 u125 125),Z184,Z184⟩,⟨Z1337,Z7086,Z1337,Z1337⟩,⟨Z2313,(R (R (R Z7743 u98 98) u101 101) u118 118),Z2313,Z2313⟩,Z5001⟩,⟨⟨Z518,Z6396,Z518,Z518⟩,⟨(R u32 Z1533 32),(R (R Z7226 u74 74) u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5414⟩,⟨⟨Z742,Z6704,Z742,Z742⟩,⟨Z1844,(R (R Z7354 u98 98) u101 101),Z1844,Z1844⟩,Z3061,Z5696⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R (R Z6847 u98 98) u125 125),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7539 u101 101),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3465,Z5828⟩⟩,⟨⟨⟨Z293,(R Z6177 u74 74),Z293,Z293⟩,⟨Z1385,(R Z7173 u74 74),Z1385,Z1385⟩,⟨(R u48 Z2364 48),(R Z7777 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z5192⟩,⟨⟨Z551,Z6512,Z551,Z551⟩,⟨(R u96 Z1599 96),(R (R Z7254 u74 74) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5526⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6748 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1934,(R Z7401 u98 98),Z1934,Z1934⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5728⟩,⟨⟨Z1148,(R (R Z6907 u74 74) u98 98),Z1148,Z1148⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7580 u101 101),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3615,Z5858⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z5962 u74 74),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1229 96),(R (R Z6993 u98 98) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2235,Z7616,Z2235,Z2235⟩,Z3829⟩,⟨⟨(R Z352 u69 69),(R Z6256 u98 98),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1426 32),(R Z7195 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2433 112),Z5330⟩,⟨⟨Z618,Z6592,Z618,Z618⟩,⟨(R u96 Z1657 96),(R (R Z7274 u74 74) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2959,Z5585⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6783 u98 98),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z2028 u119 119),(R (R Z7452 u98 98) u125 125),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u48 (R u32 Z3274 32) 48),Z5775⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6032,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z7044 u74 74),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2275 112),(R Z7705 u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3885⟩,⟨⟨(R u65 Z446 65),(R Z6332 u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1490 u21 21),(R Z7213 u74 74),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2479 112),Z5389⟩,⟨⟨Z676,(R Z6656 u118 118),Z676,Z676⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7315 u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5676⟩,⟨⟨Z1021,(R Z6817 u125 125),Z1021,Z1021⟩,⟨(R u112 Z2073 112),(R Z7521 u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3395,Z5810⟩⟩,⟨⟨⟨(R Z188 u66 66),Z6116,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1348,(R Z7094 u125 125),Z1348,Z1348⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z7748 u98 98),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z5053⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z6424,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1547 96),(R Z7241 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2675 u114 114) u115 115),Z5476⟩,⟨⟨Z748,(R Z6714 u74 74),Z748,Z748⟩,⟨(R Z1866 u98 98),(R Z7359 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3080,Z5700⟩,⟨⟨Z1095,(R (R Z6862 u101 101) u125 125),Z1095,Z1095⟩,⟨Z2138,(R Z7543 u101 101),Z2138,Z2138⟩,Z3512,Z5832⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6192 u74 74),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1398,(R (R Z7178 u74 74) u98 98),Z1398,Z1398⟩,⟨(R u112 Z2378 112),(R (R Z7807 u101 101) u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z5217⟩,⟨⟨Z558,Z6528,Z558,Z558⟩,⟨(R u96 Z1604 96),(R Z7258 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2807,Z5548⟩,⟨⟨Z883,(R Z6753 u74 74),Z883,Z883⟩,⟨(R (R (R Z1973 u98 98) u101 101) u118 118),(R Z7407 u119 119),(R (R (R Z1973 u98 98) u101 101) u118 118),(R (R (R Z1973 u98 98) u101 101) u118 118)⟩,Z3166,Z5738⟩,⟨⟨(R u85 Z1175 85),(R Z6911 u74 74),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2203,(R Z7590 u98 98),Z2203,Z2203⟩,Z3620,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z5989 u98 98),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1238 96),(R (R Z6997 u98 98) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2239,(R (R Z7623 u118 118) u119 119),Z2239,Z2239⟩,Z3858⟩,⟨⟨Z357,Z6270,Z357,Z357⟩,⟨(R u96 Z1444 96),(R Z7199 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2437 112),Z5355⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6608 u101 101),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u2 Z1727 2),(R (R Z7282 u74 74) u125 125),(R u2 Z1727 2),(R u2 Z1727 2)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5630⟩,⟨⟨Z989,Z6795,Z989,Z989⟩,⟨(R u48 Z2041 48),(R Z7493 u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5785⟩⟩,⟨⟨⟨Z158,Z6044,Z158,Z158⟩,⟨Z1307,(R (R Z7049 u74 74) u119 119),Z1307,Z1307⟩,⟨(R u112 Z2285 112),(R Z7710 u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z4848⟩,⟨⟨(R u65 Z452 65),(R Z6362 u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u85 Z1503 85),(R Z7218 u74 74),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u112 Z2484 112),Z5394⟩,⟨⟨Z697,(R Z6672 u125 125),Z697,Z697⟩,⟨Z1818,(R Z7319 u125 125),Z1818,Z1818⟩,(R (R Z3046 u115 115) u121 121),Z5683⟩,⟨⟨Z1027,Z6832,Z1027,Z1027⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7525 u98 98),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3434,Z5814⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6140 u101 101),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1356 u74 74),(R Z7120 u101 101),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R Z7753 u98 98) u125 125),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z5157⟩,⟨⟨Z541,Z6440,Z541,Z541⟩,⟨(R u96 Z1559 96),(R Z7246 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2680 u114 114),Z5487⟩,⟨⟨Z771,Z6722,Z771,Z771⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z7372 u101 101) u118 118),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z3101,Z5706⟩,⟨⟨(R u85 Z1122 85),(R Z6873 u125 125),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2146,(R Z7547 u118 118),Z2146,Z2146⟩,Z3528,Z5837⟩⟩,⟨⟨⟨Z309,(R Z6206 u74 74),Z309,Z309⟩,⟨Z1402,(R Z7182 u74 74),Z1402,Z1402⟩,⟨(R u112 Z2389 112),(R (R Z7816 u101 101) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z5263⟩,⟨⟨Z562,(R Z6544 u98 98),Z562,Z562⟩,⟨(R u96 Z1608 96),(R Z7262 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5558⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6757 u74 74),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1977,(R Z7415 u101 101),Z1977,Z1977⟩,(R (R Z3208 u118 118) u125 125),Z5742⟩,⟨⟨(R u85 Z1186 85),(R Z6915 u74 74),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2208,(R Z7594 u98 98),Z2208,Z2208⟩,Z3672,Z5866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6000 u101 101),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1255,(R (R Z7012 u101 101) u119 119),Z1255,Z1255⟩,⟨(R u48 Z2253 48),(R (R Z7689 u98 98) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3862⟩,⟨⟨Z378,Z6284,Z378,Z378⟩,⟨(R u96 Z1451 96),(R Z7204 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2465 48),Z5362⟩,⟨⟨Z650,(R Z6624 u101 101),Z650,Z650⟩,⟨Z1770,(R (R (R Z7289 u74 74) u119 119) u125 125),Z1770,Z1770⟩,(R (R Z2997 u114 114) u121 121),Z5646⟩,⟨⟨Z1005,Z6799,Z1005,Z1005⟩,⟨(R u48 Z2050 48),(R Z7500 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3333,Z5794⟩⟩,⟨⟨⟨Z173,Z6080,Z173,Z173⟩,⟨Z1327,Z7071,Z1327,Z1327⟩,⟨Z2300,(R Z7734 u98 98),Z2300,Z2300⟩,Z4903⟩,⟨⟨Z472,Z6380,Z472,Z472⟩,⟨(R u32 Z1520 32),(R (R Z7222 u74 74) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2645,Z5407⟩,⟨⟨Z724,(R (R Z6688 u118 118) u125 125),Z724,Z724⟩,⟨Z1828,(R Z7327 u118 118),Z1828,Z1828⟩,(R Z3050 u115 115),Z5692⟩,⟨⟨Z1037,(R Z6842 u98 98),Z1037,Z1037⟩,⟨Z2113,(R (R Z7530 u98 98) u125 125),Z2113,Z2113⟩,Z3452,Z5824⟩⟩,⟨⟨⟨Z267,Z6160,Z267,Z267⟩,⟨Z1374,(R Z7130 u98 98),Z1374,Z1374⟩,⟨(R u48 Z2351 48),(R (R (R Z7762 u98 98) u118 118) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z5183⟩,⟨⟨Z546,Z6500,Z546,Z546⟩,⟨(R u32 Z1575 32),(R (R Z7250 u74 74) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2754,Z5501⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6730 u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1927,(R (R Z7376 u101 101) u125 125),Z1927,Z1927⟩,Z3109,Z5723⟩,⟨⟨(R u85 Z1129 85),(R Z6902 u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2156,(R (R Z7563 u119 119) u125 125),Z2156,Z2156⟩,Z3566,Z5854⟩⟩,⟨⟨⟨Z331,(R (R Z6220 u74 74) u119 119),Z331,Z331⟩,⟨Z1407,(R Z7186 u74 74),Z1407,Z1407⟩,(R u48 Z2405 48),Z5284⟩,⟨⟨Z567,(R Z6560 u98 98),Z567,Z567⟩,⟨(R u96 Z1644 96),(R (R Z7266 u74 74) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2864,Z5565⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6762 u74 74),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1990,(R Z7434 u98 98),Z1990,Z1990⟩,Z3224,Z5747⟩,⟨⟨(R u32 Z1203 32),(R Z6949 u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2223,(R Z7605 u101 101),Z2223,Z2223⟩,Z3760,Z5870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R Z5934 u118 118),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1218 32),(R Z6967 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2230,(R Z7610 u101 101),Z2230,Z2230⟩,Z3826⟩,⟨⟨(R Z347 u69 69),Z6240,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1412,(R (R Z7192 u74 74) u98 98),Z1412,Z1412⟩,(R u112 Z2430 112),Z5308⟩,⟨⟨(R Z614 u74 74),Z6580,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1652 96),(R (R (R Z7271 u74 74) u101 101) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2890 u118 118) u119 119),Z5581⟩,⟨⟨Z970,(R Z6769 u98 98),Z970,Z970⟩,⟨Z2021,(R (R Z7449 u98 98) u119 119),Z2021,Z2021⟩,(R Z3260 u125 125),Z5764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6016 u119 119),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1283,(R Z7040 u74 74),Z1283,Z1283⟩,⟨(R u112 Z2269 112),(R Z7695 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3875⟩,⟨⟨Z404,(R Z6320 u101 101),Z404,Z404⟩,⟨Z1466,(R Z7209 u74 74),Z1466,Z1466⟩,(R u112 Z2475 112),Z5376⟩,⟨⟨(R Z669 u69 69),Z6644,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1798,(R Z7312 u101 101),Z1798,Z1798⟩,Z3009,Z5668⟩,⟨⟨Z1017,(R Z6813 u118 118),Z1017,Z1017⟩,⟨(R u112 Z2065 112),(R Z7517 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3392,Z5807⟩⟩,⟨⟨⟨Z185,(R Z6104 u74 74),Z185,Z185⟩,⟨Z1338,(R Z7087 u101 101),Z1338,Z1338⟩,⟨Z2314,(R (R (R Z7744 u98 98) u101 101) u119 119),Z2314,Z2314⟩,Z5028⟩,⟨⟨Z519,Z6408,Z519,Z519⟩,⟨(R u32 Z1534 32),(R (R Z7238 u74 74) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5416⟩,⟨⟨Z743,(R Z6708 u125 125),Z743,Z743⟩,⟨Z1853,(R Z7355 u98 98),Z1853,Z1853⟩,Z3075,Z5697⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z6849,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7540 u101 101),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3467,Z5829⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6178 u74 74),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1394,(R Z7174 u74 74),Z1394,Z1394⟩,⟨(R u112 Z2375 112),(R Z7778 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z5196⟩,⟨⟨Z554,(R Z6516 u118 118),Z554,Z554⟩,⟨(R u96 Z1600 96),(R (R Z7255 u74 74) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2795,Z5529⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6749 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1943,Z7402,Z1943,Z1943⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5730⟩,⟨⟨Z1167,(R Z6908 u74 74),Z1167,Z1167⟩,⟨(R Z2185 u74 74),Z7581,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3616,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z5964 u74 74),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1232 96),(R Z6994 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2236,(R Z7617 u125 125),Z2236,Z2236⟩,Z3830⟩,⟨⟨Z353,Z6260,Z353,Z353⟩,⟨(R u32 Z1431 32),(R Z7196 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2434 112),Z5336⟩,⟨⟨Z621,Z6596,Z621,Z621⟩,⟨(R u96 Z1658 96),(R Z7275 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2962,Z5586⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6787,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u48 Z2035 48),Z7477,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5776⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6034 u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z7045 u74 74) u101 101),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2279 112),(R Z7706 u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z4793⟩,⟨⟨(R u65 Z447 65),(R Z6336 u119 119),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1491 u21 21),(R (R Z7214 u74 74) u125 125),(R Z1491 u21 21),(R Z1491 u21 21)⟩,(R u112 Z2480 112),Z5391⟩,⟨⟨Z689,(R Z6660 u119 119),Z689,Z689⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7316 u119 119),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5679⟩,⟨⟨Z1023,(R Z6829 u98 98),Z1023,Z1023⟩,⟨(R u112 Z2074 112),(R Z7522 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3397,Z5811⟩⟩,⟨⟨⟨(R Z189 u66 66),Z6120,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1351,(R Z7097 u98 98),Z1351,Z1351⟩,⟨(R Z2343 u101 101),(R (R Z7749 u98 98) u118 118),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z5056⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z6428,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1548 96),(R Z7242 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z2676 u114 114) u115 115),Z5480⟩,⟨⟨Z749,Z6715,Z749,Z749⟩,⟨Z1869,(R Z7360 u98 98),Z1869,Z1869⟩,Z3082,Z5702⟩,⟨⟨(R Z1116 u21 21),Z6863,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2141,(R Z7544 u101 101),Z2141,Z2141⟩,Z3514,Z5833⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6194 u74 74) u98 98),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1399,(R Z7179 u74 74),Z1399,Z1399⟩,⟨(R u112 Z2385 112),(R (R Z7809 u101 101) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z5252⟩,⟨⟨Z559,(R Z6532 u125 125),Z559,Z559⟩,⟨(R u96 Z1605 96),(R Z7259 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5551⟩,⟨⟨(R u2 Z897 2),(R (R Z6754 u74 74) u98 98),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z7410 u125 125),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3167,Z5739⟩,⟨⟨(R u85 Z1177 85),(R (R Z6912 u74 74) u118 118),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2204,(R Z7591 u98 98),Z2204,Z2204⟩,Z3656,Z5863⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z5991 u98 98),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u96 Z1242 96),(R Z6998 u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2240,(R Z7625 u118 118),Z2240,Z2240⟩,Z3859⟩,⟨⟨Z359,Z6272,Z359,Z359⟩,⟨(R u96 Z1445 96),(R Z7200 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2456 48),Z5357⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R (R Z6612 u101 101) u118 118),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u2 Z1730 2),(R (R Z7284 u74 74) u118 118),(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R (R Z2993 u114 114) u121 121),Z5643⟩,⟨⟨Z992,(R Z6796 u98 98),Z992,Z992⟩,⟨(R u48 Z2044 48),Z7494,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5787⟩⟩,⟨⟨⟨Z159,(R Z6062 u98 98),Z159,Z159⟩,⟨Z1315,(R (R Z7052 u74 74) u125 125),Z1315,Z1315⟩,⟨(R u112 Z2286 112),(R (R Z7711 u101 101) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z4865⟩,⟨⟨(R Z455 u74 74),(R Z6364 u98 98),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1506 85),(R (R Z7219 u74 74) u101 101),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2485 112),Z5396⟩,⟨⟨(R Z720 u74 74),(R (R Z6676 u118 118) u119 119),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1820,(R Z7322 u98 98),Z1820,Z1820⟩,(R (R Z3047 u115 115) u121 121),Z5684⟩,⟨⟨Z1029,(R Z6839 u98 98),Z1029,Z1029⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z7526 u98 98) u118 118),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3436,Z5815⟩⟩,⟨⟨⟨Z247,Z6148,Z247,Z247⟩,⟨(R Z1359 u74 74),(R Z7123 u118 118),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2347 u101 101) u125 125),(R Z7756 u98 98),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z5164⟩,⟨⟨Z542,Z6444,Z542,Z542⟩,⟨(R u96 Z1560 96),(R (R Z7247 u74 74) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2748,Z5494⟩,⟨⟨Z773,(R Z6723 u101 101),Z773,Z773⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z7373 u101 101) u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z3103,Z5707⟩,⟨⟨(R u85 Z1124 85),(R Z6884 u74 74),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2153,Z7549,Z2153,Z2153⟩,Z3531,Z5849⟩⟩,⟨⟨⟨Z310,(R Z6208 u74 74),Z310,Z310⟩,⟨Z1403,(R (R Z7183 u74 74) u118 118),Z1403,Z1403⟩,⟨(R u112 Z2390 112),Z7821,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z5274⟩,⟨⟨Z563,(R Z6548 u98 98),Z563,Z563⟩,⟨(R u32 Z1629 32),(R Z7263 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2840,Z5560⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6758 u74 74),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1978,Z7416,Z1978,Z1978⟩,Z3211,Z5743⟩,⟨⟨(R u85 Z1188 85),(R (R Z6916 u74 74) u125 125),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2209,(R Z7595 u98 98),Z2209,Z2209⟩,Z3708,Z5867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z6002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7014 u101 101),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2254 48),(R Z7690 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3863⟩,⟨⟨Z379,Z6288,Z379,Z379⟩,⟨(R u96 Z1452 96),(R (R Z7205 u74 74) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2471 48),Z5363⟩,⟨⟨Z651,(R (R Z6628 u101 101) u125 125),Z651,Z651⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7297 u98 98),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R Z2998 u114 114),Z5649⟩,⟨⟨Z1008,(R Z6802 u119 119),Z1008,Z1008⟩,⟨(R Z2053 u168 168),(R Z7512 u98 98),(R Z2053 u168 168),(R Z2053 u168 168)⟩,Z3335,Z5795⟩⟩,⟨⟨⟨Z174,(R Z6084 u118 118),Z174,Z174⟩,⟨Z1330,(R Z7072 u98 98),Z1330,Z1330⟩,⟨Z2303,(R (R Z7740 u98 98) u125 125),Z2303,Z2303⟩,Z4917⟩,⟨⟨Z475,(R Z6384 u118 118),Z475,Z475⟩,⟨(R u32 Z1523 32),(R (R Z7223 u74 74) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2646,Z5408⟩,⟨⟨Z735,(R Z6692 u119 119),Z735,Z735⟩,⟨Z1832,(R Z7343 u98 98),Z1832,Z1832⟩,(R (R Z3051 u115 115) u121 121),Z5693⟩,⟨⟨Z1040,(R (R Z6844 u98 98) u119 119),Z1040,Z1040⟩,⟨Z2116,(R Z7531 u101 101),Z2116,Z2116⟩,Z3454,Z5825⟩⟩,⟨⟨⟨Z287,Z6164,Z287,Z287⟩,⟨Z1375,(R (R Z7136 u98 98) u125 125),Z1375,Z1375⟩,⟨(R u48 Z2359 48),(R (R (R Z7765 u98 98) u119 119) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z5186⟩,⟨⟨Z547,(R Z6504 u101 101),Z547,Z547⟩,⟨(R u32 Z1578 32),(R (R Z7251 u74 74) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5503⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6731 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1929,Z7380,Z1929,Z1929⟩,Z3115,Z5724⟩,⟨⟨Z1133,(R Z6903 u74 74),Z1133,Z1133⟩,⟨Z2162,Z7564,Z2162,Z2162⟩,Z3572,Z5855⟩⟩,⟨⟨⟨Z332,(R Z6224 u74 74),Z332,Z332⟩,⟨Z1408,(R (R Z7187 u74 74) u125 125),Z1408,Z1408⟩,(R u48 Z2408 48),Z5288⟩,⟨⟨Z588,(R Z6564 u98 98),Z588,Z588⟩,⟨(R u96 Z1645 96),(R (R (R Z7267 u74 74) u101 101) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2865,Z5572⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R Z6763 u74 74) u125 125),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1991,(R (R Z7445 u98 98) u101 101),Z1991,Z1991⟩,Z3225,Z5748⟩,⟨⟨(R u32 Z1209 32),Z6950,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2226,(R Z7606 u101 101),Z2226,Z2226⟩,Z3761,Z5871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5956,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u32 Z1219 32),(R Z6982 u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2231,(R (R Z7611 u101 101) u125 125),Z2231,Z2231⟩,Z3827⟩,⟨⟨(R Z348 u69 69),Z6244,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1419 32),(R Z7193 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2431 112),Z5309⟩,⟨⟨Z616,(R Z6584 u118 118),Z616,Z616⟩,⟨(R u96 Z1654 96),(R Z7272 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2946,Z5582⟩,⟨⟨Z979,(R Z6771 u101 101),Z979,Z979⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z7450 u98 98),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,(R (R Z3261 u119 119) u125 125),Z5765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6020,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1286,(R Z7042 u74 74),Z1286,Z1286⟩,⟨(R u112 Z2273 112),(R (R Z7696 u98 98) u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3877⟩,⟨⟨Z405,Z6324,Z405,Z405⟩,⟨Z1485,(R (R Z7210 u74 74) u118 118),Z1485,Z1485⟩,(R u112 Z2477 112),Z5377⟩,⟨⟨(R Z670 u69 69),Z6648,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1800,Z7313,Z1800,Z1800⟩,Z3018,Z5669⟩,⟨⟨Z1018,(R Z6814 u119 119),Z1018,Z1018⟩,⟨(R u112 Z2067 112),(R Z7518 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3393,Z5808⟩⟩,⟨⟨⟨Z186,Z6108,Z186,Z186⟩,⟨Z1340,Z7088,Z1340,Z1340⟩,⟨Z2315,(R (R Z7746 u98 98) u101 101),Z2315,Z2315⟩,Z5047⟩,⟨⟨Z522,Z6416,Z522,Z522⟩,⟨(R u32 Z1535 32),(R Z7239 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5417⟩,⟨⟨Z746,(R Z6712 u125 125),Z746,Z746⟩,⟨Z1854,(R Z7356 u98 98),Z1854,Z1854⟩,Z3077,Z5698⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z6854,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7541 u101 101) u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3509,Z5830⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6179 u74 74),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1395,(R Z7175 u74 74),Z1395,Z1395⟩,⟨(R u112 Z2376 112),Z7780,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z5198⟩,⟨⟨Z555,(R Z6520 u119 119),Z555,Z555⟩,⟨(R u96 Z1601 96),(R (R (R Z7256 u74 74) u98 98) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2796,Z5541⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6750 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1948,(R Z7403 u101 101),Z1948,Z1948⟩,Z3158,Z5731⟩,⟨⟨Z1168,(R (R Z6909 u74 74) u101 101),Z1168,Z1168⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7588 u98 98),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3617,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5968,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u96 Z1235 96),(R Z6995 u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2237,(R Z7618 u118 118),Z2237,Z2237⟩,Z3831⟩,⟨⟨Z354,(R Z6264 u101 101),Z354,Z354⟩,⟨(R u32 Z1432 32),(R (R Z7197 u74 74) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2435 112),Z5337⟩,⟨⟨Z622,(R Z6600 u125 125),Z622,Z622⟩,⟨Z1723,(R Z7276 u74 74),Z1723,Z1723⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5597⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z6791,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u48 Z2038 48),(R Z7491 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5779⟩⟩,⟨⟨⟨Z141,(R Z6036 u74 74),Z141,Z141⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z7046 u74 74),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2280 112),(R (R Z7707 u101 101) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z4843⟩,⟨⟨(R u65 Z449 65),Z6344,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1497 85),(R Z7216 u74 74),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2481 112),Z5392⟩,⟨⟨Z694,Z6664,Z694,Z694⟩,⟨(R (R Z1815 u97 97) u115 115),Z7317,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5681⟩,⟨⟨Z1024,Z6830,Z1024,Z1024⟩,⟨Z2083,(R (R Z7523 u98 98) u101 101),Z2083,Z2083⟩,Z3399,Z5812⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6128,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1354 u74 74),(R Z7099 u101 101),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2344 u125 125),(R (R Z7750 u98 98) u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z5126⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R Z6432 u118 118),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1556 96),(R (R Z7243 u74 74) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2677 u114 114) u115 115),Z5482⟩,⟨⟨Z761,Z6716,Z761,Z761⟩,⟨(R Z1870 u98 98),(R (R Z7361 u98 98) u125 125),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z3087,Z5703⟩,⟨⟨(R Z1119 u21 21),Z6867,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2144,(R (R Z7545 u101 101) u125 125),Z2144,Z2144⟩,Z3515,Z5834⟩⟩,⟨⟨⟨Z300,(R (R Z6196 u74 74) u98 98),Z300,Z300⟩,⟨Z1400,(R (R Z7180 u74 74) u101 101),Z1400,Z1400⟩,⟨(R u112 Z2386 112),(R (R (R Z7811 u101 101) u118 118) u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z5255⟩,⟨⟨Z560,(R Z6536 u98 98),Z560,Z560⟩,⟨(R u96 Z1606 96),(R (R Z7260 u74 74) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5554⟩,⟨⟨Z920,(R Z6755 u74 74),Z920,Z920⟩,⟨(R (R (R Z1975 u98 98) u101 101) u118 118),(R Z7413 u98 98),(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R (R Z1975 u98 98) u101 101) u118 118)⟩,Z3181,Z5740⟩,⟨⟨Z1180,(R (R Z6913 u74 74) u119 119),Z1180,Z1180⟩,⟨Z2205,(R (R Z7592 u98 98) u118 118),Z2205,Z2205⟩,Z3658,Z5864⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z5992 u98 98),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u96 Z1244 96),(R Z6999 u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2241,(R (R Z7626 u118 118) u125 125),Z2241,Z2241⟩,Z3860⟩,⟨⟨Z374,(R Z6276 u118 118),Z374,Z374⟩,⟨(R u96 Z1446 96),(R (R Z7201 u74 74) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2457 48),Z5359⟩,⟨⟨Z645,(R (R Z6616 u101 101) u119 119),Z645,Z645⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z7286 u74 74) u118 118) u125 125),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R (R Z2994 u114 114) u121 121),Z5644⟩,⟨⟨Z993,Z6797,Z993,Z993⟩,⟨(R u48 Z2047 48),Z7495,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5788⟩⟩,⟨⟨⟨Z161,(R Z6064 u98 98),Z161,Z161⟩,⟨Z1316,(R Z7058 u98 98),Z1316,Z1316⟩,⟨(R u112 Z2287 112),(R Z7713 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z4875⟩,⟨⟨(R u2 Z470 2),Z6368,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u85 Z1509 85),(R Z7220 u74 74),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u112 Z2487 112),Z5404⟩,⟨⟨Z721,(R Z6680 u118 118),Z721,Z721⟩,⟨Z1821,(R Z7324 u101 101),Z1821,Z1821⟩,(R Z3048 u121 121),Z5685⟩,⟨⟨Z1031,(R (R Z6840 u98 98) u101 101),Z1031,Z1031⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7527 u98 98) u119 119),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3437,Z5816⟩⟩,⟨⟨⟨Z261,(R Z6152 u118 118),Z261,Z261⟩,⟨Z1360,(R Z7127 u125 125),Z1360,Z1360⟩,⟨(R u48 Z2349 48),(R Z7757 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z5171⟩,⟨⟨Z544,(R Z6448 u125 125),Z544,Z544⟩,⟨(R u96 Z1561 96),(R (R Z7248 u74 74) u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2749,Z5499⟩,⟨⟨Z774,(R Z6727 u119 119),Z774,Z774⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7374 u101 101),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z3104,Z5713⟩,⟨⟨(R u85 Z1126 85),(R Z6891 u98 98),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2154,Z7550,Z2154,Z2154⟩,Z3536,Z5852⟩⟩,⟨⟨⟨Z320,(R Z6212 u74 74),Z320,Z320⟩,⟨Z1404,(R (R Z7184 u74 74) u119 119),Z1404,Z1404⟩,⟨(R u48 Z2403 48),(R Z7824 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z5277⟩,⟨⟨Z564,(R (R Z6552 u98 98) u118 118),Z564,Z564⟩,⟨(R u32 Z1642 32),(R (R Z7264 u74 74) u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2841,Z5561⟩,⟨⟨Z936,(R (R Z6759 u74 74) u118 118),Z936,Z936⟩,⟨Z1980,(R Z7418 u118 118),Z1980,Z1980⟩,Z3222,Z5744⟩,⟨⟨Z1191,(R Z6922 u98 98),Z1191,Z1191⟩,⟨Z2217,(R (R Z7596 u98 98) u125 125),Z2217,Z2217⟩,Z3758,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z6004,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7037 u74 74),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2255 48),(R Z7691 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3864⟩,⟨⟨Z380,(R Z6292 u125 125),Z380,Z380⟩,⟨(R u96 Z1456 96),(R Z7206 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2472 112),Z5369⟩,⟨⟨Z654,Z6632,Z654,Z654⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7307,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2999,Z5652⟩,⟨⟨Z1014,(R Z6808 u98 98),Z1014,Z1014⟩,⟨(R u112 Z2058 112),Z7513,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3337,Z5801⟩⟩,⟨⟨⟨Z175,(R Z6088 u119 119),Z175,Z175⟩,⟨Z1333,Z7084,Z1333,Z1333⟩,⟨Z2306,(R (R Z7741 u98 98) u101 101),Z2306,Z2306⟩,Z4921⟩,⟨⟨Z478,(R Z6388 u119 119),Z478,Z478⟩,⟨(R u32 Z1531 32),(R Z7224 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2647,Z5409⟩,⟨⟨Z739,(R Z6696 u119 119),Z739,Z739⟩,⟨Z1834,Z7346,Z1834,Z1834⟩,Z3052,Z5694⟩,⟨⟨Z1041,(R Z6845 u98 98),Z1041,Z1041⟩,⟨(R (R Z2130 u97 97) u121 121),Z7532,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3460,Z5826⟩⟩,⟨⟨⟨Z288,(R Z6168 u125 125),Z288,Z288⟩,⟨Z1376,(R (R Z7147 u101 101) u118 118),Z1376,Z1376⟩,⟨(R u48 Z2361 48),(R (R Z7768 u98 98) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z5188⟩,⟨⟨Z548,Z6506,Z548,Z548⟩,⟨(R u32 Z1580 32),(R (R (R Z7252 u74 74) u98 98) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5505⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6738 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1930,Z7381,Z1930,Z1930⟩,Z3121,Z5726⟩,⟨⟨Z1138,(R Z6904 u74 74),Z1138,Z1138⟩,⟨Z2165,(R Z7578 u98 98),Z2165,Z2165⟩,Z3589,Z5856⟩⟩,⟨⟨⟨Z333,(R Z6228 u74 74),Z333,Z333⟩,⟨Z1409,(R Z7188 u74 74),Z1409,Z1409⟩,(R u48 Z2409 48),Z5303⟩,⟨⟨Z590,(R (R Z6568 u98 98) u125 125),Z590,Z590⟩,⟨(R u96 Z1647 96),(R (R (R Z7268 u74 74) u101 101) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2866,Z5574⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6765,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1993,(R Z7446 u98 98),Z1993,Z1993⟩,Z3226,Z5749⟩,⟨⟨(R u32 Z1210 32),Z6952,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2227,(R (R Z7607 u101 101) u118 118),Z2227,Z2227⟩,Z3762,Z5872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5960,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u32 Z1221 32),(R Z6992 u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2232,(R Z7614 u119 119),Z2232,Z2232⟩,Z3828⟩,⟨⟨(R Z349 u69 69),Z6252,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1420 32),(R (R Z7194 u74 74) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2432 112),Z5312⟩,⟨⟨(R Z617 u74 74),(R Z6588 u119 119),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1656 96),(R (R Z7273 u74 74) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2958,Z5583⟩,⟨⟨(R Z983 u81 81),Z6777,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z7451 u98 98),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,Z3264,Z5767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6024,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1292,(R (R Z7043 u74 74) u98 98),Z1292,Z1292⟩,⟨(R u112 Z2274 112),Z7698,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3881⟩,⟨⟨(R u65 Z443 65),Z6328,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1487 u21 21),(R (R Z7211 u74 74) u119 119),(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R u112 Z2478 112),Z5381⟩,⟨⟨Z671,(R Z6652 u125 125),Z671,Z671⟩,⟨Z1809,Z7314,Z1809,Z1809⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5671⟩,⟨⟨Z1019,Z6816,Z1019,Z1019⟩,⟨(R u112 Z2071 112),Z7520,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3394,Z5809⟩⟩,⟨⟨⟨Z187,Z6112,Z187,Z187⟩,⟨Z1342,Z7093,Z1342,Z1342⟩,⟨Z2334,(R (R (R Z7747 u98 98) u101 101) u125 125),Z2334,Z2334⟩,Z5052⟩,⟨⟨Z531,(R Z6420 u101 101),Z531,Z531⟩,⟨(R u96 Z1546 96),(R (R Z7240 u74 74) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2674,Z5453⟩,⟨⟨Z747,Z6713,Z747,Z747⟩,⟨(R Z1865 u98 98),(R (R Z7358 u98 98) u119 119),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z3078,Z5699⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z6859 u101 101) u119 119),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2136,(R (R Z7542 u101 101) u119 119),Z2136,Z2136⟩,Z3510,Z5831⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6180 u74 74),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1397,(R Z7177 u74 74),Z1397,Z1397⟩,⟨(R u112 Z2377 112),(R Z7792 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z5202⟩,⟨⟨Z557,Z6524,Z557,Z557⟩,⟨(R u96 Z1603 96),(R (R Z7257 u74 74) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2797,Z5547⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6751 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),Z7404,(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,Z3163,Z5734⟩,⟨⟨(R Z1172 u21 21),(R Z6910 u74 74),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2189,(R (R Z7589 u98 98) u101 101),Z2189,Z2189⟩,Z3619,Z5861⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5976,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1236 96),(R (R Z6996 u98 98) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2238,(R Z7619 u119 119),Z2238,Z2238⟩,Z3832⟩,⟨⟨Z356,Z6268,Z356,Z356⟩,⟨(R u96 Z1440 96),(R (R Z7198 u74 74) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2436 112),Z5353⟩,⟨⟨Z634,(R Z6604 u101 101),Z634,Z634⟩,⟨(R u2 Z1725 2),(R Z7281 u74 74),(R u2 Z1725 2),(R u2 Z1725 2)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5624⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z6793,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u48 Z2039 48),Z7492,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5784⟩⟩,⟨⟨⟨(R u2 Z157 2),Z6040,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z7047 u74 74),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2281 112),(R (R Z7708 u101 101) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z4846⟩,⟨⟨(R u65 Z450 65),(R Z6348 u125 125),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1498,(R (R Z7217 u74 74) u98 98),Z1498,Z1498⟩,(R u112 Z2482 112),Z5393⟩,⟨⟨Z695,Z6668,Z695,Z695⟩,⟨(R (R Z1817 u97 97) u115 115),Z7318,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3035,Z5682⟩,⟨⟨Z1025,(R Z6831 u101 101),Z1025,Z1025⟩,⟨Z2084,(R Z7524 u98 98),Z2084,Z2084⟩,Z3433,Z5813⟩⟩,⟨⟨⟨(R Z191 u66 66),Z6136,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1355,(R Z7118 u98 98),Z1355,Z1355⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7752 u98 98),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z5137⟩,⟨⟨Z539,(R Z6436 u119 119),Z539,Z539⟩,⟨(R u96 Z1557 96),(R (R Z7244 u74 74) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2678 u114 114) u115 115),Z5484⟩,⟨⟨Z764,(R Z6721 u98 98),Z764,Z764⟩,⟨Z1873,(R Z7371 u101 101),Z1873,Z1873⟩,Z3100,Z5704⟩,⟨⟨Z1121,Z6872,Z1121,Z1121⟩,⟨Z2145,Z7546,Z2145,Z2145⟩,Z3527,Z5836⟩⟩,⟨⟨⟨Z308,(R Z6200 u74 74),Z308,Z308⟩,⟨Z1401,(R Z7181 u74 74),Z1401,Z1401⟩,⟨(R u112 Z2387 112),(R (R Z7813 u101 101) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z5257⟩,⟨⟨Z561,(R (R Z6540 u98 98) u101 101),Z561,Z561⟩,⟨(R u96 Z1607 96),(R (R Z7261 u74 74) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5557⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6756 u74 74) u101 101),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1976 u98 98) u118 118),Z7414,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3184,Z5741⟩,⟨⟨(R u85 Z1185 85),(R Z6914 u74 74),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2206,(R (R Z7593 u98 98) u119 119),Z2206,Z2206⟩,Z3660,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5996,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1254,(R (R Z7000 u98 98) u125 125),Z1254,Z1254⟩,⟨(R u48 Z2248 48),(R Z7688 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3861⟩,⟨⟨Z377,(R Z6280 u119 119),Z377,Z377⟩,⟨(R u96 Z1450 96),(R Z7202 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2462 48),Z5360⟩,⟨⟨Z647,(R Z6620 u101 101),Z647,Z647⟩,⟨Z1765,(R (R Z7288 u74 74) u119 119),Z1765,Z1765⟩,(R (R Z2996 u114 114) u121 121),Z5645⟩,⟨⟨Z999,(R Z6798 u101 101),Z999,Z999⟩,⟨(R u48 Z2048 48),Z7499,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3331,Z5791⟩⟩,⟨⟨⟨Z172,(R Z6072 u101 101),Z172,Z172⟩,⟨Z1317,(R Z7060 u101 101),Z1317,Z1317⟩,⟨Z2295,(R Z7717 u125 125),Z2295,Z2295⟩,Z4900⟩,⟨⟨Z471,(R Z6372 u101 101),Z471,Z471⟩,⟨(R Z1515 u125 125),(R Z7221 u74 74),(R Z1515 u125 125),(R Z1515 u125 125)⟩,Z2628,Z5405⟩,⟨⟨(R Z723 u74 74),(R Z6684 u118 118),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1822,Z7325,Z1822,Z1822⟩,(R (R Z3049 u115 115) u121 121),Z5686⟩,⟨⟨Z1036,(R Z6841 u98 98),Z1036,Z1036⟩,⟨Z2110,(R Z7529 u98 98),Z2110,Z2110⟩,Z3439,Z5823⟩⟩,⟨⟨⟨Z262,(R Z6156 u119 119),Z262,Z262⟩,⟨Z1362,(R (R Z7129 u98 98) u101 101),Z1362,Z1362⟩,⟨(R u48 Z2350 48),(R (R Z7760 u98 98) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z5179⟩,⟨⟨Z545,(R Z6496 u98 98),Z545,Z545⟩,⟨(R u32 Z1573 32),(R (R (R Z7249 u74 74) u98 98) u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2750,Z5500⟩,⟨⟨Z775,Z6729,Z775,Z775⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7375 u101 101),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z3108,Z5720⟩,⟨⟨(R u85 Z1127 85),(R Z6901 u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2155,(R Z7551 u125 125),Z2155,Z2155⟩,Z3564,Z5853⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R (R Z6216 u74 74) u118 118),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1406,(R Z7185 u74 74),Z1406,Z1406⟩,(R u48 Z2404 48),Z5283⟩,⟨⟨Z565,(R (R Z6556 u98 98) u119 119),Z565,Z565⟩,⟨(R u96 Z1643 96),(R (R Z7265 u74 74) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2843,Z5563⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R Z6760 u74 74) u119 119),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1989,(R Z7422 u125 125),Z1989,Z1989⟩,Z3223,Z5746⟩,⟨⟨(R Z1199 u119 119),(R Z6936 u98 98),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2218,Z7598,Z2218,Z2218⟩,Z3759,Z5869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z6008,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z7038 u74 74),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2259 48),(R (R Z7692 u98 98) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3873⟩,⟨⟨Z392,Z6300,Z392,Z392⟩,⟨(R u96 Z1457 96),(R (R Z7207 u74 74) u101 101),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2473 112),Z5370⟩,⟨⟨(R Z665 u69 69),(R Z6636 u118 118),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7309,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z3005,Z5658⟩,⟨⟨Z1015,(R Z6810 u101 101),Z1015,Z1015⟩,⟨(R u112 Z2061 112),(R Z7514 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3339,Z5803⟩⟩,⟨⟨⟨Z177,Z6092,Z177,Z177⟩,⟨Z1335,(R Z7085 u98 98),Z1335,Z1335⟩,⟨Z2312,(R (R Z7742 u98 98) u101 101),Z2312,Z2312⟩,Z4940⟩,⟨⟨Z512,Z6392,Z512,Z512⟩,⟨(R u32 Z1532 32),(R Z7225 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2648,Z5413⟩,⟨⟨Z741,(R (R Z6700 u119 119) u125 125),Z741,Z741⟩,⟨Z1843,(R Z7353 u98 98),Z1843,Z1843⟩,Z3054,Z5695⟩,⟨⟨(R u85 Z1070 85),(R Z6846 u98 98),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2131 u97 97),(R Z7538 u125 125),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3462,Z5827⟩⟩,⟨⟨⟨Z289,(R Z6172 u74 74),Z289,Z289⟩,⟨Z1380,(R Z7150 u101 101),Z1380,Z1380⟩,⟨(R u48 Z2362 48),Z7776,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z5189⟩,⟨⟨Z550,Z6508,Z550,Z550⟩,⟨(R u32 Z1582 32),(R (R (R Z7253 u74 74) u98 98) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5508⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6740 u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1931,(R Z7390 u118 118),Z1931,Z1931⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5727⟩,⟨⟨(R Z1147 u118 118),(R Z6906 u74 74),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2168,Z7579,Z2168,Z2168⟩,Z3595,Z5857⟩⟩,⟨⟨⟨Z336,(R (R Z6232 u74 74) u125 125),Z336,Z336⟩,⟨Z1410,(R Z7189 u74 74),Z1410,Z1410⟩,(R u48 Z2410 48),Z5305⟩,⟨⟨Z591,(R Z6572 u101 101),Z591,Z591⟩,⟨(R u96 Z1649 96),(R (R Z7269 u74 74) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2887 u118 118) u119 119),Z5576⟩,⟨⟨Z967,Z6766,Z967,Z967⟩,⟨Z1996,(R Z7447 u98 98),Z1996,Z1996⟩,Z3236,Z5752⟩,⟨⟨(R u32 Z1215 32),(R Z6961 u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2228,(R (R Z7608 u101 101) u119 119),Z2228,Z2228⟩,Z3763,(R Z5914 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22841 ok22841)
