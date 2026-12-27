import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s17819 : Store4 := (node (node (node (node (node (node (lf 95118293082253) (lf 141303217225838) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548473) (lf 9224317877447106904090) (lf 1548473) (lf 1548473)) (lf 140203907735787) (lf 8043492070646436053020)) (node (node (lf 86441664369572614550765582) (lf 1157555958064201778) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14027448525) (lf 66528440148023) (lf 8043735266125826129950)) (node (node (lf 16174686383) (lf 311318) (lf 16174686383) (lf 16174686383)) (lf 121510733439131) (lf 2089087) (lf 8855274920576303972398)) (node (node (lf 67624059232283) (lf 1098993767195508818) (lf 67624059232283) (lf 67624059232283)) (lf 1826977) (lf 3440993) (lf 8855355999663247949896))) (node (node (node (lf 936845490254913676) (lf 141304022384654) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1695945) (lf 1071954575231434790) (lf 1695945) (lf 1695945)) (lf 9372022478413690945710) (lf 9371765730346996776988)) (node (node (lf 98967590600869) (lf 1157555960211685458) (lf 98967590600869) (lf 98967590600869)) (lf 133055538430163) (lf 9150697582724241866934) (lf 7379517376979811090472)) (node (node (lf 1482805) (lf 134150754304026) (lf 1482805) (lf 1482805)) (lf 9224371956382669815962) (lf 1056895) (lf 9371900848231422787630)) (node (node (lf 1126004372998078618) (lf 130852890460174) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 133056612319460) (lf 3539321) (lf 9372062994310682837068))) (node (node (node (lf 10330573028833030774806) (lf 141297579245594) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 129206509478091) (lf 9224317890641246437426) (lf 129206509478091) (lf 129206509478091)) (lf 16577880243) (lf 8043744272225569259548)) (node (node (lf 376876) (lf 1157559260625666158) (lf 376876) (lf 376876)) (lf 12618104422856248672278) (lf 2056315) (lf 9371927866530652176424)) (node (node (lf 34638307680295) (lf 15972810790) (lf 34638307680295) (lf 34638307680295)) (lf 16980353229) (lf 3490065) (lf 9150666023434607001652)) (node (node (lf 12684992669) (lf 1126030756914511886) (lf 12684992669) (lf 12684992669)) (lf 65978214719560) (lf 6862900443329807499280) (lf 9372081014206750490710))) (node (node (node (lf 119859250954395) (lf 141303620075636) (lf 119859250954395) (lf 119859250954395)) (lf 61028197556239) (lf 139104933028021) (lf 7379517371482252951582)) (node (node (lf 61026049777679) (lf 16778363002) (lf 61026049777679) (lf 61026049777679)) (lf 14564368585) (lf 9372081034554964132026) (lf 9298140892434703007788)) (node (node (lf 3825541145) (lf 137453047332946) (lf 3825541145) (lf 3825541145)) (lf 17114587351) (lf 3424565) (lf 8043699252721969889338)) (node (node (lf 12819292335) (lf 1071954575231434774) (lf 12819292335) (lf 12819292335)) (lf 137454927306954) (lf 9371864807339775852568) (lf 1319052)))) (node (node (node (node (lf 94568470151309) (lf 141299189956622) (lf 94568470151309) (lf 94568470151309)) (node (lf 1515697) (lf 97867541135398) (lf 1515697) (lf 1515697)) (lf 140203907735759) (lf 9371657643955939688476)) (node (node (lf 122058542678175) (lf 945866983227408458) (lf 122058542678175) (lf 122058542678175)) (lf 14027432081) (lf 69277219209270) (lf 9150566932148176764958)) (node (node (lf 1466419) (lf 884758) (lf 1466419) (lf 1466419)) (lf 122610245066907) (lf 115457138711704186634747966) (lf 8855337970971087274030)) (node (node (lf 3959840795) (lf 2550317070) (lf 3959840795) (lf 3959840795)) (lf 1777873) (lf 3539297) (lf 9372026963314640552008))) (node (node (node (lf 14295670937) (lf 127554154201110) (lf 14295670937) (lf 14295670937)) (node (lf 1892567) (lf 1107996566926999590) (lf 1892567) (lf 1892567)) (lf 111225898279995991730552880) (lf 7896044218846057807900)) (node (node (lf 29689901285415) (lf 141302814310504) (lf 29689901285415) (lf 29689901285415)) (lf 7852433491) (lf 66528440393833) (lf 9297996775047603634216)) (node (node (lf 101716973740197) (lf 11946721330) (lf 101716973740197) (lf 101716973740197)) (lf 6241869853) (lf 2105599) (lf 8855419035764380090414)) (node (node (lf 8389107771) (lf 135247849373710) (lf 8389107771) (lf 8389107771)) (lf 134155989721252) (lf 3506557) (lf 9150666037728258162766))) (node (node (node (lf 1269787) (lf 1157552657918656538) (lf 1269787) (lf 1269787)) (node (lf 119860593524939) (lf 1099009158747635820) (lf 119860593524939) (lf 119860593524939)) (lf 9224480056519836713138) (lf 9371927859933582409756)) (node (node (lf 7315365933) (lf 1157560360539963508) (lf 7315365933) (lf 7315365933)) (lf 14967038163) (lf 69827243499579) (lf 8855220876281263800364)) (node (node (lf 65424633159703) (lf 111062620389426) (lf 65424633159703) (lf 65424633159703)) (lf 8523604059) (lf 3490073) (lf 9297996782744185028662)) (node (node (lf 4228341791) (lf 1071941381091704854) (lf 4228341791) (lf 4228341791)) (lf 136904835899593) (lf 9371783738148436525072) (lf 9298276025712291807322))) (node (node (node (lf 10537361549) (lf 141300800765990) (lf 10537361549) (lf 10537361549)) (lf 16040730831) (lf 139104664461493) (lf 7600896314765679738910)) (node (node (lf 15973351599) (lf 311310) (lf 15973351599) (lf 15973351599)) (lf 16711884953) (lf 68727732084845) (lf 9372080991117006307372)) (node (node (lf 12416639145) (lf 135255903092846) (lf 12416639145) (lf 12416639145)) (lf 17114587295) (lf 3440961) (lf 8855364999165921312826)) (node (node (lf 17114325151) (lf 1126015363751493654) (lf 17114325151) (lf 17114325151)) (lf 68726792233005) (lf 9372080980121890029592) (lf 1318950)))) (node (node (node (node (lf 918828892453732493) (lf 10805411854) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 2105521) (lf 909824992270172210) (lf 2105521) (lf 2105521)) (lf 140203773452495) (lf 8043555121041219354652)) (node (node (lf 270361) (lf 111061479817290) (lf 270361) (lf 270361)) (lf 49483795300435) (lf 136905775308983) (lf 9372026940224896368670)) (node (node (lf 3892756531) (lf 16778215446) (lf 3892756531) (lf 3892756531)) (lf 138003407855819) (lf 140204578889967) (lf 9298077843139431333934)) (node (node (lf 138001394393267) (lf 135247849242638) (lf 138001394393267) (lf 138001394393267)) (lf 1712289) (lf 3506545) (lf 8855392030659290234956))) (node (node (node (lf 14228553880) (lf 130852689133590) (lf 14228553880) (lf 14228553880)) (node (lf 15638143177) (lf 1099009158747635750) (lf 15638143177) (lf 15638143177)) (lf 1153054011731607728) (lf 9297996768450533867548)) (node (node (lf 1384489) (lf 1126027460996972648) (lf 1384489) (lf 1384489)) (lf 16443416787) (lf 113643749955258445950812216) (lf 8855355982071061905448)) (node (node (lf 134702322573477) (lf 15973253230) (lf 134702322573477) (lf 134702322573477)) (lf 8389369885) (lf 3416479) (lf 9298239972726016966702)) (node (node (lf 8389107741) (lf 1071954575231434766) (lf 8389107741) (lf 8389107741)) (lf 16577847527) (lf 3408255) (lf 9372081009808703979598))) (node (node (node (lf 50031738740763) (lf 1157560354500165658) (lf 50031738740763) (lf 50031738740763)) (lf 1679437) (lf 66528305913909) (lf 8043555122140730982430)) (node (node (lf 103365905588364) (lf 1146894) (lf 103365905588364) (lf 103365905588364)) (lf 5973401625) (lf 139105067032763) (lf 8043618180232095678508)) (node (node (lf 104465954169010) (lf 134152364916786) (lf 104465954169010) (lf 104465954169010)) (lf 8523604047) (lf 3440925) (lf 9371864823832450269238)) (node (node (lf 8523341879) (lf 97867541135382) (lf 8523341879) (lf 8523341879)) (lf 136904835670185) (lf 5829873772398985314328) (lf 9372081028500401651824))) (node (node (node (lf 8117414157133615939724) (lf 141303216980006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16040845519) (lf 9298276040563618513076) (lf 8855274911780210950174)) (node (node (lf 3288719377) (lf 15570108430) (lf 3288719377) (lf 3288719377)) (lf 52232909840411) (lf 68727329366109) (lf 7600878309163263246382)) (node (node (lf 12416622745) (lf 97865930522638) (lf 12416622745) (lf 12416622745)) (lf 761937) (lf 3547567) (lf 8855419042361449857082)) (node (node (lf 499761) (lf 801725399423041562) (lf 499761) (lf 499761)) (lf 68177036410924) (lf 6641539521041959993372) (lf 2105452)))) (node (node (node (node (lf 42884040736783) (lf 141303619682318) (lf 42884040736783) (lf 42884040736783)) (node (lf 696397) (lf 1071967772995338314) (lf 696397) (lf 696397)) (lf 9372026984762366017710) (lf 6862999529118679597084)) (node (node (lf 1319065) (lf 1157560357721391178) (lf 1319065) (lf 1319065)) (lf 120410953392339) (lf 140204310192311) (lf 7895990182247599030312)) (node (node (lf 102266796671155) (lf 111061009776666) (lf 102266796671155) (lf 102266796671155)) (lf 9224371956933029675210) (lf 9445881521099733975230) (lf 9298086850338686091310)) (node (node (lf 855787295844221082) (lf 1125984577425457166) (lf 855787295844221082) (lf 855787295844221082)) (lf 1990885) (lf 3424633) (lf 9150666036628746534988))) (node (node (node (lf 47830836387863) (lf 141303753916438) (lf 47830836387863) (lf 47830836387863)) (node (lf 5235114059) (lf 9002920932959310135346) (lf 5235114059) (lf 5235114059)) (lf 16443662547) (lf 8043699236229295472668)) (node (node (lf 127555698294953) (lf 135250735710316) (lf 127555698294953) (lf 127555698294953)) (lf 1761367) (lf 136905775456473) (lf 8855401018067335692328)) (node (node (lf 16443154597) (lf 11945787430) (lf 16443154597) (lf 16443154597)) (lf 14832853149) (lf 3547567) (lf 8043618184630142189620)) (node (node (lf 16980091067) (lf 1098989367538040846) (lf 16980091067) (lf 16980091067)) (lf 66528037642313) (lf 3539327) (lf 9150666042126304673878))) (node (node (node (lf 120409073885339) (lf 141301338374226) (lf 120409073885339) (lf 120409073885339)) (lf 120960239378634) (lf 68177573347380) (lf 8855220868584682405918)) (node (node (lf 3154436111) (lf 11946524722) (lf 3154436111) (lf 3154436111)) (lf 8120901657) (lf 138005018534075) (lf 9371864818334892130348)) (node (node (lf 135252682399922) (lf 137452510462026) (lf 135252682399922) (lf 135252682399922)) (lf 14967070927) (lf 3408159) (lf 9298276005921082507318)) (node (node (lf 12819325111) (lf 97859890626582) (lf 12819325111) (lf 12819325111)) (lf 9150666052578913616040) (lf 8043492068447412797464) (lf 17247862817))) (node (node (node (lf 52228882915351) (lf 1157536166854606898) (lf 52228882915351) (lf 52228882915351)) (lf 7583965261) (lf 9298276040562678857908) (lf 8043681222930297585694)) (node (node (lf 3288670225) (lf 16509747214) (lf 3288670225) (lf 3288670225)) (lf 67626072694811) (lf 114852675792889672121417788) (lf 9371765740242601426990)) (node (node (lf 16711622809) (lf 97865930522662) (lf 16711622809) (lf 16711622809)) (lf 1827037) (lf 3424599) (lf 9150666026733141884986)) (node (node (lf 1564857) (lf 801725403315453978) (lf 1564857) (lf 1564857)) (lf 62129856700463) (lf 7526983236581629083676) (lf 17248124966))))) (node (node (node (node (node (lf 112710479126669) (lf 141303754096758) (lf 112710479126669) (lf 112710479126669)) (node (lf 1548465) (lf 1125984577426128922) (lf 1548465) (lf 1548465)) (lf 132507192090831) (lf 8855148809891132719132)) (node (node (lf 104464343359642) (lf 1157559256599134258) (lf 104464343359642) (lf 104464343359642)) (lf 14027448465) (lf 69826975031351) (lf 8043744273325080887326)) (node (node (lf 11879686313) (lf 11945787414) (lf 11879686313) (lf 11879686313)) (lf 138003542139083) (lf 69827243729007) (lf 9150422825756193669166)) (node (node (lf 4228341787) (lf 1126034056657453172) (lf 4228341787) (lf 4228341787)) (lf 1810649) (lf 3473761) (lf 8855401035659521736776))) (node (node (node (lf 114361021759633) (lf 141297579147286) (lf 114361021759633) (lf 114361021759633)) (node (lf 1761481) (lf 945866977925742630) (lf 1761481) (lf 1761481)) (lf 62129856946281) (lf 7527109337371195686940)) (node (node (lf 125355869667493) (lf 1157559258746617938) (lf 125355869667493) (lf 125355869667493)) (lf 133055538446547) (lf 9372063017957162926262) (lf 8855256902879259574312)) (node (node (lf 64325255864371) (lf 135250265948186) (lf 64325255864371) (lf 64325255864371)) (lf 6241869909) (lf 1056893) (lf 8855401021365870575662)) (node (node (lf 4094124085) (lf 97859890626574) (lf 4094124085) (lf 4094124085)) (lf 16443580645) (lf 3391869) (lf 9372081008709192351820))) (node (node (node (lf 10330573028833030774806) (lf 1157522971104264218) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 129207314784459) (lf 1125997771565662258) (lf 129207314784459) (lf 129207314784459)) (lf 16846315731) (lf 8855419025868775440412)) (node (node (lf 475180) (lf 1157560360137310318) (lf 475180) (lf 475180)) (lf 14564384979) (lf 69827377979483) (lf 9372026945722454507560)) (node (node (lf 30239992635415) (lf 16375513126) (lf 30239992635415) (lf 30239992635415)) (lf 14832738461) (lf 3522833) (lf 9298239976024551850036)) (node (node (lf 16980091053) (lf 1126034055449444366) (lf 16980091053) (lf 16980091053)) (lf 65978214719528) (lf 8043492064049366286352) (lf 9150666044325327929434))) (node (node (node (lf 1286173) (lf 141303754293366) (lf 1286173) (lf 1286173)) (lf 12322920488879407095822) (lf 136905641205973) (lf 7527091324072197799966)) (node (node (lf 91277957943850287122137102) (lf 180238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16711885013) (lf 9298289549712696230074) (lf 9371927868729675431980)) (node (node (lf 8120639529) (lf 15972810860) (lf 8120639529) (lf 8120639529)) (lf 14967038111) (lf 3359031) (lf 8855355991966666555450)) (node (node (lf 12819292319) (lf 1125997771565187094) (lf 12819292319) (lf 12819292319)) (lf 68727060930637) (lf 9371909843336049639448) (lf 2105358)))) (node (node (node (node (lf 112160656195725) (lf 141300800765966) (lf 112160656195725) (lf 112160656195725)) (node (lf 1515681) (lf 111061680865318) (lf 1515681) (lf 1515681)) (lf 140203907735727) (lf 6862945485923151052828)) (node (node (lf 1318945) (lf 1157540566511796298) (lf 1318945) (lf 1318945)) (lf 14027399313) (lf 136905775538391) (lf 9298140884738121613342)) (node (node (lf 32439284441139) (lf 15972810774) (lf 32439284441139) (lf 32439284441139)) (lf 138003676356811) (lf 115457138711704186634616894) (lf 9150485876150976970798)) (node (node (lf 8254873651) (lf 97859890495502) (lf 8254873651) (lf 8254873651)) (lf 2105561) (lf 3375473) (lf 9372062992111659581512))) (node (node (node (lf 14295670941) (lf 141302814277654) (lf 14295670941) (lf 14295670941)) (node (lf 126458200178888) (lf 1126010965704917030) (lf 126458200178888) (lf 126458200178888)) (lf 111225898279994892218925104) (lf 8043618171436002656284)) (node (node (lf 3087335463) (lf 1157555961688080488) (lf 3087335463) (lf 3087335463)) (lf 12544308438262711230546) (lf 66528440393817) (lf 9371783751342576058408)) (node (node (lf 12416622771) (lf 13557334090) (lf 12416622771) (lf 12416622771)) (lf 8389369941) (lf 2105597) (lf 9298140893534214635566)) (node (node (lf 4094074909) (lf 137447141064718) (lf 4094074909) (lf 4094074909)) (lf 16040927463) (lf 3539325) (lf 9298239990318203011150))) (node (node (node (lf 32437673631771) (lf 141297579819034) (lf 32437673631771) (lf 32437673631771)) (node (lf 128656686547147) (lf 1126034055449444460) (lf 128656686547147) (lf 128656686547147)) (lf 2007157) (lf 9372026939125384740892)) (node (node (lf 97318390243469) (lf 1157562559563251828) (lf 97318390243469) (lf 97318390243469)) (lf 16577650899) (lf 68177976049722) (lf 9297942734051098345516)) (node (node (lf 93696104730989123407855638) (lf 115460666966066) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376087583) (lf 3522841) (lf 8855337975369133785142)) (node (node (lf 8523341883) (lf 1098962979258581014) (lf 8523341883) (lf 8523341883)) (lf 136905372803273) (lf 9371864802941729341456) (lf 9372063002007264231514))) (node (node (node (lf 121506572230797) (lf 141301337702438) (lf 121506572230797) (lf 121506572230797)) (lf 14966972619) (lf 139104664330421) (lf 7822257243650597011486)) (node (node (lf 130854635831471) (lf 11945787406) (lf 130854635831471) (lf 130854635831471)) (lf 1794139) (lf 68727732084797) (lf 7822230230848925761582)) (node (node (lf 12416639129) (lf 137454926381166) (lf 12416639129) (lf 12416639129)) (lf 778329) (lf 3473729) (lf 9371873833230728282170)) (node (node (lf 516153) (lf 1108016358136594454) (lf 516153) (lf 516153)) (lf 68177238007884) (lf 6198817663272125448220) (lf 11946696754)))) (node (node (node (node (lf 25840603766799) (lf 17247862798) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105505) (lf 1071954578855804978) (lf 2105505) (lf 2105505)) (lf 140203773452463) (lf 9297933718055750565916)) (node (node (lf 270353) (lf 141300801044554) (lf 270353) (lf 270353)) (lf 5772050515) (lf 140204310421719) (lf 9372080983420424912926)) (node (node (lf 102816619602099) (lf 11007115290) (lf 102816619602099) (lf 102816619602099)) (lf 120410684874907) (lf 140204578889919) (lf 9371864819434403758126)) (node (node (lf 105015911276699) (lf 84664945688590) (lf 105015911276699) (lf 105015911276699)) (lf 9445732885817342951584) (lf 3539313) (lf 9371900864724097204300))) (node (node (node (lf 14228553884) (lf 141303216979990) (lf 14228553884) (lf 14228553884)) (node (lf 127557846040777) (lf 1126034055449444390) (lf 127557846040777) (lf 127557846040777)) (lf 1153054011328954544) (lf 9371783744745506291740)) (node (node (lf 1333122668064800809) (lf 1157562558757945448) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 16443449557) (lf 113643749955258445145505848) (lf 9150503887250951602216)) (node (node (lf 16443154611) (lf 16375906420) (lf 16443154611) (lf 16443154611)) (lf 14832853205) (lf 3449251) (lf 9298276001523035996206)) (node (node (lf 12685107381) (lf 1107983372787269646) (lf 12685107381) (lf 12685107381)) (lf 1958119) (lf 3441023) (lf 9150666041026793046100))) (node (node (node (lf 31887850700827) (lf 1157562553523453978) (lf 31887850700827) (lf 31887850700827)) (lf 7315497035) (lf 68727329169461) (lf 9371720695450234617886)) (node (node (lf 846773498580074636) (lf 1146902) (lf 846773498580074636) (lf 846773498580074636)) (lf 8120901717) (lf 140204578857179) (lf 9297996777246626889772)) (node (node (lf 1107989974287311026) (lf 135251876560946) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 6375989279) (lf 3473693) (lf 9150512902146787754038)) (node (node (lf 4228243487) (lf 111061680865302) (lf 4228243487) (lf 4228243487)) (lf 9150666052579048063176) (lf 6862891440528599253016) (lf 9372081032898448162936))) (node (node (node (lf 1302559) (lf 141303619682342) (lf 1302559) (lf 1302559)) (lf 1071978771065200842) (lf 9298276040563618382004) (lf 9150422816960100646942)) (node (node (lf 7583703087) (lf 884750) (lf 7583703087) (lf 7583703087)) (lf 67626341195803) (lf 68727329366077) (lf 7896026214343152943150)) (node (node (lf 16711622837) (lf 801725405462937626) (lf 16711622837) (lf 16711622837)) (lf 1056857) (lf 3359055) (lf 9150566947541339553850)) (node (node (lf 466993) (lf 945840589646381082) (lf 466993) (lf 466993)) (lf 1957999) (lf 6715326497336932417564) (lf 15973228654)))) (node (node (node (node (lf 10035389090458612408334) (lf 135250735710222) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 5637767240) (lf 1126010968523882570) (lf 5637767240) (lf 5637767240)) (lf 8855513644349823500462) (lf 8043591149838238384156)) (node (node (lf 1319057) (lf 1157562556744679498) (lf 1319057) (lf 1319057)) (lf 133605361361107) (lf 9372063017957968363734) (lf 8855220874082240544808)) (node (node (lf 133053122248883) (lf 115459056353306) (lf 133053122248883) (lf 133053122248883)) (lf 9224371956933029675162) (lf 9445881521099197104318) (lf 9371873826633658515502)) (node (node (lf 1126004373065261234) (lf 11006165006) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1925351) (lf 3449251) (lf 9298239989218691383372))) (node (node (node (lf 47832447000599) (lf 137449758998550) (lf 47832447000599) (lf 47832447000599)) (node (lf 6040420427) (lf 9224281861844227407922) (lf 6040420427) (lf 6040420427)) (lf 16443662515) (lf 9371864809538799108124)) (node (node (lf 1044936280432255140) (lf 141303753916524) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 65427317907539) (lf 9445854497302812229816) (lf 9150548923247225389096)) (node (node (lf 9002857885867424759972) (lf 13556596774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832804045) (lf 3408145) (lf 9297996781644673400884)) (node (node (lf 12685058221) (lf 1126010965704917006) (lf 12685058221) (lf 12685058221)) (lf 66528037642281) (lf 5829873768000938803216) (lf 9372026971011221946454))) (node (node (node (lf 102265185861787) (lf 141302814769256) (lf 102265185861787) (lf 102265185861787)) (lf 120960239378572) (lf 139104664576213) (lf 6862999530218191224862)) (node (node (lf 7449468967) (lf 13557137482) (lf 7449468967) (lf 7449468967)) (lf 14564384981) (lf 9372081034555501134042) (lf 8855364991469339918380)) (node (node (lf 3825655833) (lf 14093746258) (lf 3825655833) (lf 3825655833)) (lf 17114587355) (lf 3424553) (lf 9372062982216054931510)) (node (node (lf 12819325103) (lf 130849265991702) (lf 12819325103) (lf 12819325103)) (lf 16846282987) (lf 6862972505321892069400) (lf 141303216980001))) (node (node (node (lf 34636696870927) (lf 1157540564901183538) (lf 34636696870927) (lf 34636696870927)) (lf 5436448785) (lf 2023543) (lf 8043699237328807100446)) (node (node (lf 7583703081) (lf 16778215438) (lf 7583703081) (lf 7583703081)) (lf 67626072629275) (lf 114852675792886373586534460) (lf 7600896323561772761134)) (node (node (lf 1531963) (lf 115458116829222) (lf 1531963) (lf 1531963)) (lf 1827033) (lf 3539287) (lf 9298239979323086733370)) (node (node (lf 1564849) (lf 8781451904489196240922) (lf 1564849) (lf 1564849)) (lf 69826438094895) (lf 7600770212876601507868) (lf 115459526590546))))) (node (node (node (node (node (lf 112711552868493) (lf 17247158286) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548449) (lf 9076870025646728658970) (lf 1548449) (lf 1548449)) (lf 132507192090799) (lf 9150296715071022415900)) (node (node (lf 122056529404058) (lf 1157560356110778418) (lf 122056529404058) (lf 122056529404058)) (lf 14027432137) (lf 69277286588502) (lf 9371909846634584522782)) (node (node (lf 11879686289) (lf 13556596758) (lf 11879686289) (lf 11879686289)) (lf 121510733373595) (lf 69826975227999) (lf 9297996778346138517550)) (node (node (lf 8254906427) (lf 84664140349454) (lf 8254906427) (lf 8254906427)) (lf 2105565) (lf 3490145) (lf 9150548940839411433544))) (node (node (node (lf 936845490254913676) (lf 17247289366) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1892553) (lf 1071967769371164710) (lf 1892553) (lf 1892553)) (lf 62129722695729) (lf 7600896313666168111132)) (node (node (lf 125356406538405) (lf 1157560358258262098) (lf 125356406538405) (lf 125356406538405)) (lf 1744981) (lf 9372058511608756486326) (lf 9150404808059149271080)) (node (node (lf 64325524299827) (lf 137449289236506) (lf 64325524299827) (lf 64325524299827)) (lf 6241869901) (lf 1056889) (lf 9150548926545760272430)) (node (node (lf 4094124077) (lf 111055640772622) (lf 4094124077) (lf 4094124077)) (lf 15638241445) (lf 3416479) (lf 8855419053356566134862))) (node (node (node (lf 1261056277933719577) (lf 1157536165243994138) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 129207314800843) (lf 9224471026222716846154) (lf 129207314800843) (lf 129207314800843)) (lf 16846315699) (lf 9150566931048665137180)) (node (node (lf 475182) (lf 1126030759531855982) (lf 475182) (lf 475182)) (lf 135804250415315) (lf 69827377979451) (lf 9372062974519473537064)) (node (node (lf 65424633258023) (lf 16509747238) (lf 65424633258023) (lf 65424633258023)) (lf 6376087639) (lf 3408153) (lf 9372026952319524274228)) (node (node (lf 4228341815) (lf 84664945688598) (lf 4228341815) (lf 4228341815)) (lf 132506789404873) (lf 9371765723749927010320) (lf 9298239996915272777818))) (node (node (node (lf 10478164998020239958042) (lf 141304022728826) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 14027448523) (lf 136905641074869) (lf 8043600158137004769310)) (node (node (lf 12752126127) (lf 10334978062) (lf 12752126127) (lf 12752126127)) (lf 14564368537) (lf 9372076526007534436538) (lf 9298239971626505338924)) (node (node (lf 8120639513) (lf 16375513196) (lf 8120639513) (lf 8120639513)) (lf 17114587343) (lf 3375425) (lf 9298077849736501100602)) (node (node (lf 17114325175) (lf 945866977925742614) (lf 17114325175) (lf 17114325175)) (lf 68727060930605) (lf 9372026936926361485336) (lf 10805788698)))) (node (node (node (node (lf 112161729937549) (lf 141301337702414) (lf 112161729937549) (lf 112161729937549)) (node (lf 2105529) (lf 130852890460198) (lf 2105529) (lf 2105529)) (lf 132507191861423) (lf 8043537106642709839900)) (node (node (lf 270367) (lf 1044946175029739594) (lf 270367) (lf 270367)) (lf 1728595) (lf 140204444672215) (lf 9371927861033094037534)) (node (node (lf 3624304691) (lf 16375513110) (lf 3624304691) (lf 3624304691)) (lf 122610245001371) (lf 115457138711704186097745982) (lf 7896125293534955274286)) (node (node (lf 67623924949019) (lf 115454224023566) (lf 67623924949019) (lf 67623924949019)) (lf 1777825) (lf 3457393) (lf 9372081006510169096264))) (node (node (node (lf 12080873624) (lf 10805411862) (lf 12080873624) (lf 12080873624)) (node (lf 1646665) (lf 115455969345574) (lf 1646665) (lf 1646665)) (lf 132507192074417) (lf 8855274910680699322396)) (node (node (lf 3624206375) (lf 1157559260223012968) (lf 3624206375) (lf 3624206375)) (lf 14564368595) (lf 66528440393785) (lf 7896107275837910876200)) (node (node (lf 103915996995749) (lf 14094205010) (lf 103915996995749) (lf 103915996995749)) (lf 6241820701) (lf 2105593) (lf 9371927869829187059758)) (node (node (lf 8389107765) (lf 909824986230177806) (lf 8389107765) (lf 8389107765)) (lf 16577798375) (lf 3359103) (lf 9372026966613175435342))) (node (node (node (lf 50029859676187) (lf 1157555956453589018) (lf 50029859676187) (lf 50029859676187)) (node (lf 128657491853515) (lf 1126035154961088620) (lf 128657491853515) (lf 128657491853515)) (lf 68727597867093) (lf 8043537107742221467678)) (node (node (lf 103915460010125) (lf 1126035157578367094) (lf 103915460010125) (lf 103915460010125)) (lf 1108007568621101266) (lf 69277487677498) (lf 9371729710346070769708)) (node (node (lf 135802102669491) (lf 11946262578) (lf 135802102669491) (lf 135802102669491)) (lf 8523604055) (lf 3375389) (lf 9150485880549023481910)) (node (node (lf 4228309039) (lf 1107970178647539734) (lf 4228309039) (lf 4228309039)) (lf 136905372803241) (lf 9372026932528314974224) (lf 9298276037806919712880))) (node (node (node (lf 12684861581) (lf 141302814277670) (lf 12684861581) (lf 12684861581)) (lf 16040714443) (lf 134705544077493) (lf 7896044219945569435678)) (node (node (lf 130854635831471) (lf 13556596750) (lf 130854635831471) (lf 130854635831471)) (lf 67626206978075) (lf 68727732019293) (lf 9297969756748374245422)) (node (node (lf 16711622839) (lf 137455329034356) (lf 16711622839) (lf 16711622839)) (lf 778321) (lf 3506497) (lf 8043735281518988918842)) (node (node (lf 516145) (lf 1126034055449444374) (lf 516145) (lf 516145)) (lf 68177238007852) (lf 6346391615862070296604) (lf 17248632906)))) (node (node (node (node (lf 43432789811215) (lf 141303216979982) (lf 43432789811215) (lf 43432789811215)) (node (lf 9445588753034933305504) (lf 1107983375874834482) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 140203773255855) (lf 6862972507520915324956)) (node (node (lf 1319071) (lf 1157555959674814538) (lf 1319071) (lf 1319071)) (lf 6040485971) (lf 140204310323415) (lf 7379481348182792060968)) (node (node (lf 133603213615283) (lf 10335076378) (lf 133603213615283) (lf 133603213615283)) (lf 138003407855771) (lf 140204578824383) (lf 8855364992568851546158)) (node (node (lf 138001528610995) (lf 801725399422943246) (lf 138001528610995) (lf 138001528610995)) (lf 1892581) (lf 3375481) (lf 8855401037858544992332))) (node (node (node (lf 116560313417880) (lf 134151224066070) (lf 116560313417880) (lf 116560313417880)) (node (lf 1663051) (lf 7748542335944778924082) (lf 1663051) (lf 1663051)) (lf 16577896691) (lf 8043681221830785957916)) (node (node (lf 128105521160357) (lf 141303216980076) (lf 128105521160357) (lf 128105521160357)) (lf 16443482325) (lf 113643749955257345633878072) (lf 9298077839840896450600)) (node (node (lf 12416622757) (lf 16510124150) (lf 12416622757) (lf 12416622757)) (lf 14832853197) (lf 3482023) (lf 9372062977818008420398)) (node (node (lf 12685107373) (lf 1125997771565187086) (lf 12685107373) (lf 12685107373)) (lf 2023655) (lf 3473791) (lf 9298239993616737894484))) (node (node (node (lf 49481915793435) (lf 17248321574) (lf 49481915793435) (lf 49481915793435)) (lf 114912724082829) (lf 68177774944340) (lf 6862972508620426952734)) (node (node (lf 1433647) (lf 1343628) (lf 1433647) (lf 1433647)) (lf 5973385241) (lf 140204578791643) (lf 9371783753541599313964)) (node (node (lf 135252279746738) (lf 137450899849266) (lf 135252279746738) (lf 135252279746738)) (lf 8523603999) (lf 3490077) (lf 9150666024534118629430)) (node (node (lf 8523341871) (lf 130852890460182) (lf 8523341871) (lf 8523341871)) (lf 9150666052579048063144) (lf 8043483061248158040088) (lf 10805583886))) (node (node (node (lf 17044242358287) (lf 141303753916454) (lf 17044242358287) (lf 17044242358287)) (lf 7583965263) (lf 9150688575524852891828) (lf 9297996769550045495326)) (node (node (lf 3288703017) (lf 15972810766) (lf 3288703017) (lf 3288703017)) (lf 67626072694859) (lf 114852675792889672658419772) (lf 8855256906177794457646)) (node (node (lf 12416524441) (lf 1125984578634203162) (lf 12416524441) (lf 12416524441)) (lf 729121) (lf 3539279) (lf 9298140900131284402234)) (node (node (lf 96718788214909369626001440) (lf 1107970178647638042) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69826572574799) (lf 6862900449926877265948) (lf 16778535034)))) (node (node (node (node (lf 10035389090458612408334) (lf 141303753916430) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 14430101705) (lf 130852890460268) (lf 14430101705) (lf 14430101705)) (lf 9372026984762365821102) (lf 6863008536317934354460)) (node (node (lf 99517413531813) (lf 1157552661676752978) (lf 99517413531813) (lf 99517413531813)) (lf 119861130461395) (lf 9372063017957968363702) (lf 9150368779262130241576)) (node (node (lf 133053390684339) (lf 10335649818) (lf 133053390684339) (lf 133053390684339)) (lf 9224371956933029609626) (lf 9445881518900173848766) (lf 9150539919346505515054)) (node (node (lf 1126004373065261210) (lf 97867541135374) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1990887) (lf 3473785) (lf 9372026965513663807564))) (node (node (node (lf 47832447049751) (lf 141304022384662) (lf 47832447049751) (lf 47832447049751)) (node (lf 6040436811) (lf 945853785531105330) (lf 6040436811) (lf 6040436811)) (lf 16846348531) (lf 8043708243428550230044)) (node (node (lf 3959808045) (lf 137449758998636) (lf 3959808045) (lf 3959808045)) (lf 65426781003799) (lf 9445854497302006923448) (lf 8855419032465845207080)) (node (node (lf 1499191) (lf 14093533222) (lf 1499191) (lf 1499191)) (lf 16980353237) (lf 3440913) (lf 9150503893848021368884)) (node (node (lf 12685058205) (lf 1071972167417741326) (lf 12685058205) (lf 12685058205)) (lf 62129453998121) (lf 6862891436130552741904) (lf 9298276023513268551766))) (node (node (node (lf 119857371906203) (lf 17248321644) (lf 119857371906203) (lf 119857371906203)) (lf 1695823) (lf 139104664576181) (lf 8043591150937750011934)) (node (node (lf 7449600047) (lf 14094008402) (lf 7449600047) (lf 7449600047)) (lf 16711885015) (lf 9372081034555501134010) (lf 9371873825534146887724)) (node (node (lf 3825639449) (lf 134154512400466) (lf 3825639449) (lf 3825639449)) (lf 14967070879) (lf 3359023) (lf 9372080996614564446262)) (node (node (lf 12819325087) (lf 135247849373718) (lf 12819325087) (lf 12819325087)) (lf 16040943819) (lf 8043618169236979400728) (lf 141303619682337))) (node (node (node (lf 52228882915343) (lf 1157552659529269298) (lf 52228882915343) (lf 52228882915343)) (lf 5436416017) (lf 69827109511255) (lf 9371864810638310735902)) (node (node (lf 7583703057) (lf 10334978070) (lf 7583703057) (lf 7583703057)) (lf 121510733439179) (lf 1153060609606779068) (lf 7896044228741662457902)) (node (node (lf 4094124059) (lf 1125997772773736498) (lf 4094124059) (lf 4094124059)) (lf 1827025) (lf 3375457) (lf 9298276008120105762874)) (node (node (lf 1564833) (lf 9076599809669085937690) (lf 1564833) (lf 1564833)) (lf 61580100878382) (lf 7822131141761518780444) (lf 141301338177618))))) (node (node (node (node (node (lf 112711552966797) (lf 17247289358) (lf 112711552966797) (lf 112711552966797)) (node (lf 2105533) (lf 9224470999834437779482) (lf 2105533) (lf 2105533)) (lf 140203907735783) (lf 9297870667660967264284)) (node (node (lf 999903581619609754) (lf 1157562555134066738) (lf 999903581619609754) (lf 999903581619609754)) (lf 16174948557) (lf 69277286588470) (lf 8855419026968287068190)) (node (node (lf 16174686381) (lf 14093533206) (lf 16174686381) (lf 16174686381)) (lf 122610245066955) (lf 69826975227967) (lf 9371783754641110941742)) (node (node (lf 67624193450011) (lf 11006033934) (lf 67624193450011) (lf 67624193450011)) (lf 1810593) (lf 3514795) (lf 8855419050058031251528))) (node (node (node (lf 14295474329) (lf 141300800765974) (lf 14295474329) (lf 14295474329)) (node (lf 1761487) (lf 1098989367538040870) (lf 1761487) (lf 1761487)) (lf 111225898279995991998988336) (lf 7822257242551085383708)) (node (node (lf 125356406571173) (lf 1157562557281550418) (lf 125356406571173) (lf 125356406571173)) (lf 64327672045651) (lf 2039929) (lf 8043618178033072422952)) (node (node (lf 1387172460931514421) (lf 1343526) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 8389369947) (lf 1056881) (lf 9371909855430677545006)) (node (node (lf 4094124061) (lf 115454224154638) (lf 4094124061) (lf 4094124061)) (lf 16443547813) (lf 3473789) (lf 9371927887421373104206))) (node (node (node (lf 118759605141657) (lf 1157540563290570778) (lf 118759605141657) (lf 118759605141657)) (node (lf 1053962173398221003) (lf 9224480033421971603530) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16309182643) (lf 9298140883638609985564)) (node (node (lf 1417261) (lf 1157562559160598638) (lf 1417261) (lf 1417261)) (lf 16577667287) (lf 68727731871803) (lf 7600842279266732589100)) (node (node (lf 65424633258007) (lf 16778215462) (lf 65424633258007) (lf 65424633258007)) (lf 6376087631) (lf 3424537) (lf 8043618185729653817398)) (node (node (lf 4228341807) (lf 801725399422943254) (lf 4228341807) (lf 4228341807)) (lf 132506789388489) (lf 8043618164838932889616) (lf 9372026973210245202010))) (node (node (node (lf 1279072875734892573) (lf 141299189956646) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 131405666967755) (lf 139104664461525) (lf 7379535385880762466334)) (node (node (lf 130854635831471) (lf 1343502) (lf 130854635831471) (lf 130854635831471)) (lf 14564270233) (lf 2072701) (lf 9372026947921477763116)) (node (node (lf 12416639157) (lf 16509747308) (lf 12416639157) (lf 12416639157)) (lf 14966972575) (lf 3408193) (lf 8043708259921224646714)) (node (node (lf 17114325167) (lf 111057922768918) (lf 17114325167) (lf 17114325167)) (lf 62129722466349) (lf 9372062965723380514840) (lf 1343649)))) (node (node (node (node (lf 112161730035853) (lf 141302814277646) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450145) (lf 137449960325158) (lf 1450145) (lf 1450145)) (lf 140203773485231) (lf 6862963500321660567580)) (node (node (lf 270365) (lf 1157552661139882058) (lf 270365) (lf 270365)) (lf 50033618231379) (lf 140204444672183) (lf 9298239963929923944478)) (node (node (lf 3892740147) (lf 16509747222) (lf 3892740147) (lf 3892740147)) (lf 138003676356763) (lf 115457138711701987074490430) (lf 8855355985369596788782)) (node (node (lf 8254873627) (lf 130849265860622) (lf 8254873627) (lf 8254873627)) (lf 2105553) (lf 3482023) (lf 8855365009061525962828))) (node (node (node (lf 14228357272) (lf 17247862806) (lf 14228357272) (lf 14228357272)) (node (lf 15638077641) (lf 1071972167417741350) (lf 15638077641) (lf 15638077641)) (lf 132507191877809) (lf 9150422815860589019164)) (node (node (lf 3624255527) (lf 1157560359734657128) (lf 3624255527) (lf 3624255527)) (lf 14832804051) (lf 66528306077785) (lf 9371846801737359360040)) (node (node (lf 12148170917) (lf 1343596) (lf 12148170917) (lf 12148170917)) (lf 8389369933) (lf 2105585) (lf 9150666020136072118318)) (node (node (lf 8389107757) (lf 97863783038990) (lf 8389107757) (lf 8389107757)) (lf 1908967) (lf 3383707) (lf 9372062995410194464846))) (node (node (node (lf 50031738724379) (lf 1157559254988521498) (lf 50031738724379) (lf 50031738724379)) (lf 128657491869899) (lf 68727597867061) (lf 6862963501421172195358)) (node (node (lf 103365905588388) (lf 1157562559697469558) (lf 103365905588388) (lf 103365905588388)) (lf 5973401685) (lf 140204713140459) (lf 9371765739143089799212)) (node (node (lf 135802505322675) (lf 130853829984306) (lf 135802505322675) (lf 135802505322675)) (lf 6376054815) (lf 3391773) (lf 9298077847537477845046)) (node (node (lf 4228309023) (lf 1125984577425457174) (lf 4228309023) (lf 4228309023)) (lf 132506789159081) (lf 9372080975723843518480) (lf 9372063014101892137072))) (node (node (node (lf 14832345229) (lf 17247862822) (lf 14832345229) (lf 14832345229)) (lf 131406606491851) (lf 9298276040563618513108) (lf 8043618172535514284062)) (node (node (lf 15973466287) (lf 14093533198) (lf 15973466287) (lf 15973466287)) (lf 52232909905947) (lf 68727732019261) (lf 6863008546213539004462)) (node (node (lf 12416622761) (lf 137455463252086) (lf 12416622761) (lf 12416622761)) (lf 761945) (lf 3522881) (lf 8043744288718243676218)) (node (node (lf 1056831) (lf 801730903960600602) (lf 1056831) (lf 1056831)) (lf 61579966644268) (lf 6420178592157042720796) (lf 17248878696)))) (node (node (node (node (lf 43433863553039) (lf 134151224066062) (lf 43433863553039) (lf 43433863553039)) (node (lf 630857) (lf 1125997774384349234) (lf 630857) (lf 630857)) (lf 9372026984762366017742) (lf 8043564128240474112028)) (node (node (lf 1319069) (lf 1157559258209747018) (lf 1319069) (lf 1319069)) (lf 6040502355) (lf 140204310323383) (lf 7600842277067709333544)) (node (node (lf 133603213631667) (lf 97866870046746) (lf 133603213631667) (lf 133603213631667)) (lf 138003407790235) (lf 9445881521099734106334) (lf 9150512897748741242926)) (node (node (lf 138001260109979) (lf 1071941381091704846) (lf 138001260109979) (lf 138001260109979)) (lf 1925349) (lf 3408249) (lf 8855419052257054507084))) (node (node (node (lf 30238650343447) (lf 141303619682326) (lf 30238650343447) (lf 30238650343447)) (node (lf 49483258363979) (lf 909824988512075826) (lf 49483258363979) (lf 49483258363979)) (lf 16846332147) (lf 9371846795140289593372)) (node (node (lf 101166882300068) (lf 141303619682412) (lf 101166882300068) (lf 101166882300068)) (lf 1098999269854716114) (lf 136905775554793) (lf 9371864816135868874792)) (node (node (lf 12685058213) (lf 16778559610) (lf 12685058213) (lf 12685058213)) (lf 16980353243) (lf 3514795) (lf 9372080992216517935150)) (node (node (lf 12685107357) (lf 945866977925742606) (lf 12685107357) (lf 12685107357)) (lf 1908841) (lf 3506559) (lf 9372026969911710318676))) (node (node (node (lf 49481915809819) (lf 141300801503306) (lf 49481915809819) (lf 49481915809819)) (lf 121509793849485) (lf 68177774944308) (lf 8043564129339985739806)) (node (node (lf 3288719399) (lf 1146918) (lf 3288719399) (lf 3288719399)) (lf 5973286937) (lf 140204578660539) (lf 9150503889449974857772)) (node (node (lf 135252682408119) (lf 130855440597066) (lf 135252682408119) (lf 135252682408119)) (lf 14967070935) (lf 3359007) (lf 9372026953419035902006)) (node (node (lf 8523341855) (lf 137449960325142) (lf 8523341855) (lf 8523341855)) (lf 9150666052579047833768) (lf 6862900447727854010392) (lf 141302814277665))) (node (node (node (lf 34636696870935) (lf 141304022384678) (lf 34636696870935) (lf 34636696870935)) (lf 5436465169) (lf 9298262528114529304756) (lf 9371783745845017919518)) (node (node (lf 3288702993) (lf 16375513102) (lf 3288702993) (lf 3288702993)) (lf 50033349713947) (lf 114852675792889672658288700) (lf 9150404811357684154414)) (node (node (lf 16711622825) (lf 134151425589364) (lf 16711622825) (lf 16711622825)) (lf 106390194915959185433296928) (lf 3391829) (lf 9371927876426256826426)) (node (node (lf 1564861) (lf 7748434236359582302234) (lf 1564861) (lf 1564861)) (lf 69826572574767) (lf 7379409283991684235292) (lf 17249026170)))) (node (node (node (node (lf 1225023082331373585) (lf 137449758998542) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 15503843529) (lf 1126030759733182574) (lf 15503843529) (lf 15503843529)) (lf 9372026984762097385646) (lf 8043600157037493141532)) (node (node (lf 125906229502117) (lf 141301337915474) (lf 125906229502117) (lf 125906229502117)) (lf 133055269994707) (lf 9372063017957968232630) (lf 9371729708147047514152)) (node (node (lf 133053390700723) (lf 130852219371546) (lf 133053390700723) (lf 133053390700723)) (lf 9224362949183415074970) (lf 2105473) (lf 9298113871936450363438)) (node (node (lf 1126003273486450842) (lf 111061680865294) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1990891) (lf 3506553) (lf 9298276018015710412876))) (node (node (node (lf 1261038684137005078) (lf 141298251284506) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 120410416455883) (lf 9002956961756329164850) (lf 120410416455883) (lf 120410416455883)) (lf 16577880275) (lf 8043735265026314502172)) (node (node (lf 3892690988) (lf 141304022384748) (lf 3892690988) (lf 3892690988)) (lf 103367511432038939215151126) (lf 9445854496202495295672) (lf 9298140890235679752232)) (node (node (lf 31339772796967) (lf 884774) (lf 31339772796967) (lf 31339772796967)) (lf 14832803997) (lf 3457297) (lf 9371864822732938641460)) (node (node (lf 16980091061) (lf 1108016358136594446) (lf 16980091061) (lf 16980091061)) (lf 66527500509225) (lf 8043483056850111528976) (lf 9372062999808240975958))) (node (node (node (lf 981886983952629915) (lf 141303217422446) (lf 981886983952629915) (lf 981886983952629915)) (lf 61028331806795) (lf 139104933028053) (lf 6863008537417445982238)) (node (node (lf 7449468943) (lf 16375709812) (lf 7449468943) (lf 7449468943)) (lf 14564384921) (lf 9372081034555501002938) (lf 9298113870836938735660)) (node (node (lf 8120639541) (lf 135254024044626) (lf 8120639541) (lf 8120639541)) (lf 14967038159) (lf 3391797) (lf 8043681238323460374586)) (node (node (lf 17114325179) (lf 137447141064726) (lf 17114325179) (lf 17114325179)) (lf 16846250187) (lf 9371846792941266337816) (lf 137449759055994))) (node (node (node (lf 34636696838159) (lf 141299190431794) (lf 34636696838159) (lf 34636696838159)) (lf 7583965201) (lf 69827109511223) (lf 8043708244528061857822)) (node (node (lf 11879702701) (lf 1343510) (lf 11879702701) (lf 11879702701)) (lf 138003542139091) (lf 1153060609204125884) (lf 8043618181331607306286)) (node (node (lf 8254890043) (lf 1098989369148997706) (lf 8254890043) (lf 8254890043)) (lf 2105567) (lf 3408225) (lf 9372062984415078187066)) (node (node (lf 2105535) (lf 9224173762259030786074) (lf 2105535) (lf 2105535)) (lf 69276682272814) (lf 7895918118056491204636) (lf 17248125036))))))
set_option maxRecDepth 524288 in
private def p17819 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14a43d0852f0f3a004435b83bb115a0f541d586ce80ff14b429487a10a5e1e7400886b7077614ac3d1873f014a113c1d383a51159009e1ce847080230044294852d0f4214ac3d18027089e113439f8793013a00ac0074027802214b429487a10a561e8c01385cb00fe18ec00783310362027439f815f011e2a5203fc0110a5214ac3d1852f0f3a00043ab40278a5214ac3d1852f0f3a009c04e86d907ca04e445b40278a5e14a43ce827f01fa024c008852d0f4214ac3d1851f0e7e06b40af807f0bc2049c2af85610a6214cc29d85670aa2006c0fa8027158e18ea013c52d0a5614a41098069004e2ad4239867d00f6213a03fc52d0a521e8416c815f0a561e8c0d6852f0f3a09fc07e80930a3e0dfc10981ff024e157c298853b0a8a159c00d804103ea01fc044867c8023084410380d1002214a4297879d0a561e8c3abc6d907ca22dc2c6c3a714c50046294852d0f4214bc3ce875707761adc3ae852b0f46113c226873f0f26027436c80110b191d761c78213042200923abc52d0a521e8429587a30a5e1e743ab873f15a21d7404e8acf0db218ec1f288b7005611343c9475d8eba0e94108820701a2028a568c5290eae04e439f4acf8a521d5c39f852b0f4614bc3ce838f0426084404e86d9004a00423abc75d074a14b429487a10a561e8c10681ff0242113c3ab88b714b611c443f843511762b36566886e8eaf14a429587a30a5e1e7410882070ead2b360a981450b2d1d7610382110a5214bc3ce852b0f4622a43abc3e501a21b623a8c10d09020a4a367c8c10a5208440ff80e710e6036c389458d805618ea27dc5350b1911e616c84fa87b3084410380ce8023018c06383e500221ffa1ebc3d9072a0f5a239c479073211ca310c52f0a5a14ac1d1846f073a0f4a2e2c01f0a7a14cc2a380448b2f14a429787570a561d741c783850fe20f941f186cf0ea2096c00280070b8a188404980fd066206c42cb853b0a62153c03345a5813a0f522cbc0050b8a024c13f801e89f706c419884b509f6165c2bbc5a50b450aae15585770b2d2b2e1d783d49593084410680b88a9714e42a54ac78662019a20fc8cb0316220a20ec41f0736107255dc44315752b162228197023d2b0e1cc811e958322d406d886e94b70e9c21d8a5a957f0ec420b4abd893a22ea55dc52b0a52136c18a84d8957308440ff80e4956f050c0574613818e0302307c60f03520694309460f8c1e06bc3184ab583fe0dfc0434ab388820542558c3770a1616b42be4aaf874a0292556c44502352aae0a3811092f3051c0a48978886714bc2194aa9887a1272553c56703e92a9621183fc953b2a740fa40bb813a02ea251c3b50935127e24f839d09452a8e220811c8a9b16b42a64aa18a7216222ccc5330b312a7e04b8343000e01c22bbc5a50aed161629b858506ed2a762b285ad8b5e16b254dc3d1097d2a661ef8258952f0264543838b04292a5603381270aa2166c2b04a93887a0e820ddc09d037604ea041c09501050d061a084fe952307640cc4a8d805a2a340194a8f825e0472546c2e5150d2a2e097802c951311141d0404781320b9c0234a878132011a542c1b114fd2a0e1d883a095030f6c1d0450f8a42143a53fc523066207d4033856714fb16942a74a7b8a4e10a42c7c1f50b1a163c2b54a77887e0a8a53ac3a70741299e22083a08b17162c2b9c5af0ae5298e09c80a68e2314bc29585290f620fdc3d546cb8a561b2c3884845842207fc1ee80e689b314bc294821103fe13641ed884501ca106252fc0d901891ee6297852d0f7121161d984d88eab14bc29683bd077e1d523dcc3bd077e1ee226cc52b0a52081c0ff884509b2138426d844503311366422852b0a520bac52f84d90732137453188a114da23041d3885e89b3299c26c838514be0bac422852d0a520e2c108820d03fe039c1d08437087a111415b888502a621ec440888301b60aa453d872108fe1c72533ca5f108a14ac294839d09ba05ec5338a531141299e422852b0a520e7426e8a67072a14b452b82eb14c62304536c2a90529299e422852b0a520e7453a4847889e043a3adc4530529136652f8a77086e10f426c8a67108e22940a288a1021207fc1068153042203b440680e103121bba3a9c52f0a5a14a43ad875507ea1d4a533ca67109e23240c48a6a94cf29b408481ff041a054c175852d0a560434533829494f714b429480db0df21bdc53cc47d052d29de08488450a5614a453ac20703fe29ce0cc84dc94e303840574a6f8552232252fc8450a5614a4221831114be1372536c145107129ae0a2811094d314a410681ff02a21272533c45108a61d6241cc1431071299606380c294c705ec5294a6189061cd252dc52d0a5604c423846cb8a5e14ac52d86ca94bf05ec529889505d622d452ac253047521162958529073e0f7c52a84df108a0bac52f88b5047a09844094a5f908a0bac0ff821101ce0e7c1cd823b14c6036c52f8a6094c7296c0604a5d8a5a14a452e4a61815e036440a4a5f8a5a14a409e849d1186051408f888094b714bc29583e707d21cc2422c39f072e211444a80db14b52976165849a94b703140608189018e21e442b811f014604f405880a88d971b2c1f186c894ab081c0ff819902f60e5c0618a55018e296609780a694af04cc2384a5590be294e06d80c494a32284527c0db10d5) (q (ReplayFast.packedGroup 6 0x1b12355c14302211a4e1d986928b9b14b429485cd0d5611fc23e86f28d5714a429685cd0b2e120439346939042205440e85030d191a4606d88068d1b00041d7880f0846204a342c3b90d7519f6435814510f5192e24184cc8c93132426380388c7713a4254877c8c6f14a401c872d098e1c1a310c6c907ea1b1a304c38f06fe0ecc13945e98da2131437043fb87f60fe400045e7909a063c46345e5802a005c32b45e1811e0584022445b88b6119c1d04021820a00822e7c35b0a39173637b8a610e4917161428335072510a629384288b4714ac0b984610975163e22082a28a7f0ddc29f80808b0f10e415882a088f310f426e4213876a10fc52e4039800214ac294852d0fa611e43c683b904260e3c1bf821103fe008c2e780890d261f8c3f780130b1e14bc296803907ad11e6110852b0a521ec42d184790b9e14bc109837f03fe02243498015102a2ae420e45418b0e15022d1c52b0a52000410881ff07e60fe42c7c0ed0e6d006e07e827f003515a621a83a30aab0eb41d045518a5e14b41c7837f04e60eac11083d28a9f161c2aa4547886a0e82012c0250c9218cc0288608804b009433b804d0eed151642684231091150e2a1818f0312221a2a1c8530316210a215c3bb02c6163c2154027800214b4294877f07761aaa012c04f00961a32001c3b3082d000601385290a5e0e3c10882130002009400185cc804f14a4297821103fe081c1068a970bca0e3c1098001004a173401385428a7b0cc4033c08f00cd14ce04883310aa111b642484a910a10dc6220849c84f7166c2a341f18ad207d201cc52f0a5a084410683ab07a60e9405b40278a5e14a4296837f0426084410681ff011202e405b8691075e0e942f483d30f76088401c87ad002a2012001c52f0a520dfc10981ff04421eb43f18089002a1a42000c5290a5a14bc3e7846d0bca059416c852b0fa2081c00181f1036206bc32586e700d22a7c00080110b9a09ec29840038a5214b429787cf08da17940b282d90a561f44013837106620cbc3258011000e000c37385cd01ee14c604885c48083151c2cd853c804f14a4297846d0bca0dfc10981ff01121a440138041007217a43dd40418a5214b429787cf08da17940b282d9012214ac3e8851f070a0dfc41380410bce151422585310a9e168c2a884f70c961304034831d10460bec3e340278a5214bc1bf81ff04260224348852d0f9e11b42f2816505b2024429587d10a3e009c31087bb0072201402085450a8e14c429985e10ad2192c03480070006208c37385cd00f603dc0fa46218a5214bc1bf81ff0426022434885e98a5e14a41c782130422089c3d680230b9a00543f140278a5214bc1bf81ff04260224348846d0bca14b4108820d004e179c01c87bb044e092c1cb839b0446150c1e980b88bcf14a4296852f0f9e11b42f2816505b2024429587d1106e0104226844f0a8a1edc3a285310056153c2a8864a8bc7037c43845638b5e158a2f0c54f0aa115262c385488aa306c403345378a6e02442a4804481a714bc29480d307721542069c52f0a52034c3c4453f8aae15f229ac5350a7d155e2d785568bbf137445f45cb841a07fc0a841278a5a14ac093456785f20a5a2afc87f117608340ff8acc8aa30efc3614029874e0292013c011071e0e2c108820d0052154401382330172150c1f187f08a73094c44c40d387761aba013c0290aa20044296852907160dfc109820d03fe0e8c01380d3044610d421d815701122a1c2cb85390abe179c24085e28abf14bc29485670d0a1eec01b855e8acf14bc2968529090200ec3e7855f87c620ba2a8c52b0a520e3c1c5837f0426084410681ff0046022454385cf0d2617a42a880270442088c3d887c1002a00e440245518a5614a429687d30a5e1f441c7838b04661e341dc87ee81a714b42958471005611ba014c029041a034c09c8a8c81a7004423c800b01a511e61c782130422008a069c52b0a5214bc3e88211040e034c37483e70ffd00a6108820d040e07fc0148a97005d00a6014802d08db0844106820703fe2a5a014c44b002204e423680290a5e14b41c7838b0422083405b8479159608ca23cc20d042202dc297852d0a520f5c2a183e308f21e2c36283bd0fdd11e61068211016e150c297852d07ae14a428f85510d5e18dc2ef8163077611e22a8c3b910b5150e297852d07ae14a43e786c30f120efc3f74539910a20e443a4027874614bc296852b0c420f4c015802687b3084410680b6839b01a418d40118a5214ac3d180110a5e1e743f883e507b21b62093c43b14ad01fe29c8542802314a429687a10a561e8c297879d00221adc1dd807f0db2028c1f283a5115101fe093813900fd049e03f809f018e048429685290f4214bc3ce80110d6e0eec29587a3024e11343c981cd115213a427988b30aa2157c389856107b60e84222843d088621f445787511139158610881ff01cd157e29685290f4214bc3ce80110d6e0eec2af83db1156037c407455f81aa14b429487a10a5e1e7400886b707761f5c03f80fb02c614ac3d18419115603740158a7f0c751546295852907360e7426e853b82f6030a0e6c5290a5a1e8429587a3024e11343c9807f013e14bc3ce80110d6e03ec0b18211041a07fc1ea83ab075a039c3898ac109e604bc01581530c76165c04781cd14fd049e03f809f0a5a) (ReplayFast.packedGroup 6 0x8a4146863b918e1f8c42f88b50a5a14ac1d383a5118218ec45546a58d4a1b723f7c2b1053d1f8e4618213114113ce279856e8f93062c0884371843e14b429483708d9b140c46046c18ac21b3235fc09d019d1aa6295852909ba05ec06240278d52009c32486c08d5314bc296852b0d7e1924261877b0efa0eec35446bf8a561b0c3e483bb0d7e131435347c98a5a14ac3e484c50ee5089610381ff08f208940cc4229888608a23ebc21f0a5e14a413684168fa70bac18986c7031e213a3e8c21f07411f3e1c5838505320ada375c52d0a561baa148c2a905211f2e06283fb0479178e2f188148d6f14bc29586b68f8f15dc2be46938d9a14bc29685290d251c7e06d80ae8e3b0fd439846fb913a0aa445646dd8df614bc29486dd0e0d1bae38e871f089e1baa3e1c8a50a06229a380c0df10311b761fa87008db722cc28188ae8d23037c34846218a5e14a431045378a6e07d2366c3fb0a5e14b4294872f07ea1cd2310c6db0c421b3236dc3fb0a5e14a436d83f70db907ce20a851c8127024c2c0857f0a6a09ec00e81f3008906f603881bd00610c76199831c8f83111454741c1838203423ddc2e105b608aa3dcc42307dd0f0e25483c28f6f20ac41482148f6313dc2bb8aa68f5f0af414943e787ce03023d6c0d903211ea60a480ac8f470c543ab47a18ffa1fec10a479d855211620c8c78303211e4e14384328323184c051412d888a04b40c84107820e10c23c6c145021b02b4058810d01491e2e27983270add1d4e17587528f132a7428443e784720f9c1fe4787922a062449c478589ca136c0dc84fe82b305b425d415582b207e40aa4783816202aa3b5c2af05411da62218a808ebb138c27f81f70a391d5e22182a2821b04840864755824211ca3a9c17b0d5901ae02e809700d60e4a3a8c43707460e82270c22d0435137e270839f09bd1d3606f80c08e9703643a2c149015d1cfe06c80ae8e6f0364060419183220472393c28900451c9617480308e47048408747178a02108238ac1c309fd1c4e0c486f28e230f6c1d985ce8e170bdc52a47098b0a16da379c10f01860484378c0c7014d1ba6034800e8dcf094c11c46e1888a065c08e46d985520a4a2f0c453021d173e21b8a748b3704cc08e442b80d200ca07dc0fb0855023e0478a7e8b13023c542458385aa1782286c52d153512d629284b4896714942594065811e0192285c5210a151426290850c89eb148428444b18a4a12c2048c52309e9007e049801e808b0244022403f812200fa021c091008513de29184f689f3148c27c44278a4e109a2bcc59b0af10dde2c483768b03160c1bb457f8b020dda2bec57f06ed15b62be837683eb15b40fa456b8ad607d2046c52f043e14a420b401d81260072040c08d010108961ef8224868314a42e740218136008200dc093003506ee295834082df05bc0dd46d187f61c42011c09b004501c604b80708113025404444318a5e10c227fc52b09fd12fe29684be8a3b14a428e44bd8a5a12f225dc52d0975021604a8084810f0254043451b8a52146a28cc5290a31145e294851689fb14ac27e455b8b36156a367c4e709c515be0fa8377154215ba356c06900c1192e0a280ae8acb15940fa457183ea15c42b740ef8222192c14b40e981d207ec07745af8d5a21c22aec5af0ab91b2615c82968d8f140c26644798a5614a423c46c589d222b2356c881028a230a350c503000108962958529062e10f426d40d3844a034a10fc211041a087c1d780b88d3f04f434ec17b023d089611286848d2f0c4c12746098de214b4294871b08fe1c5a114c52b0a520c4426d422589061a8210fc6090766178c11481ff042203b41da83af07361a7410f869f0d5a22bc34b82611132093c34a82248d5b0ebc1da860903fe08441d980ed0452178c34e821f0d8e1a7e296852910da21d434b86c50d3d089634e86090766178c0ff821101da0ed41d786ad0d8e089445746978a5e14b434b871707761c52363c69d0c120ecc2f18229057207fc10880ed0b9a04f453846c58a5e14b423e83f50e5d1ab6296852910da21d443b85030d3f000439a83bb0d3d087e30483b30bc608a415c81ff042203b41da83af043e1a3443688af0b9a04f4057469d8c120ecc2f181ff042203b41d788ab044b0894346422984220ebc10680b904511a5618b84d8845318241d985e3045207fc10883b301da0ed41d7839d073614ac294820d0e4e1a6443688ab115e140c2e688b30d2a054a346c52d0d191a6e18b84da8d2b13740cb84d88d1b1a6c35d869d07721a522f1c0d90bc51a1629686ad0a5a1a343dc86848d5b1a343c283bb0d591b06296852900021f2c1dd86c08d8714bc29580010f8a13143b846bd89d2132a35cc3e300211abe297852d0f0e1f0c1df86bc8d3714bc296869a8d271ebc38b83f70f5118261da86088d1b14bc35746098a520e741cd852b0d26136c17584dd041a07fc403881d09b22aec18b8197101a18241d98153101220540a282970d1a11f43a946af8d721ee43c140d38a5a14a400080d30d5e0ef43c546998a5e14b434c46bb87760ef4385469b8e5e1a6c1df87088d331c9434c83bb0e451a961fd852f0a521da41fb876a8d4704f408846a18a5e14b435087550e960eec3a646a18a5e14b435186a507721a82349c3b50d251ade38084c50e611abe296852901a6))) (q (q (ReplayFast.packedGroup 6 0x7362cc857e835f0064046885682c70fd435c40f5811a2172064c399072e14ac29484db09ba0bac0bd87ca811b1fc404680190fd902361c78019070a09641d283a700ce0e641cb852f0a5a14ac294808d115a094c00880c9115e140c45984db01ea1e6c3cc81cd08fa1f3c3ca40f587320e5c1fb86a881930e6410f85290a5a126c15c83a5074e084c44e86fb05250236129842300020e3c00c838504b20e9c1cc821f0a5e14b4294851f01921e643588163077e1e0404687dd054e1e44169832b01ea2324258849b0b3e08743c7835104be161207ac1630a06141c3dc81af01ea1ec2153c2a504350236297852d0f32113410d406780320e641cb821f0a5a14ac294838f070a225445a806711560234461849b10be0e9c12c88c104a6032427488c709b613743e7817b039a0f9406141cd8a5e14b43cc844d0f210326297852d0a561e6c35a83bb0f3d023603388ab116a006444a852f0a5a14ac1c7838504b2094c42f83a7118212a43cf86b30f320f941de86d70436027c229873c80cf0e9442f401980320e5c3eb8067011a217c1d386d91181023603383970fae00641cc821f0a5a14a415c849b11860af4419401980320e5c03387d71141019e00c808d00ce0a9c2a682a7011a0064064842309122272064c067054e006426080c9018e02341cb838506fe0844106820703fe0fac12887a1049a073400742a78192019c0468397054e108c1e083eb04a20934125825d05d60ff405e84ca8783019c04682a70846000428184e9078218ec46443c1884600042618484854f019c04682a707460e941e084e910c10f0603380390a060a9c1d288630732087c294852d09361a441138ab9057700e4297852b0e3a1c62153c067011a0e6410f852d0a520a9c22580dd0a0622bc24e813d10da29c440742a7854e22b2064c067011a032415d8067011a032401c84e90781032600c808d00ce03242a2889d08460fb42a6c4e911460e9c42c454580320324244c3a510b103260648067011a122424284c307e112161cc821f0a5214b42424489872e094412682eb0732087c294852d01921216364849a8193019c0468019098203241e187c30a0614ac1c583850422081c31d88c909d211b41d282b70552033c36f446d915e108c1f643c380020f8c01c40c98192140c01c84e905760f061d183a510c10aee000842301ba0a9e1d3885a81bb000401c84230d8903263dc88af07e20e8c27488c880cf023400c8399072e14ac294806709b6037446780c910c90376294852b07320e5c03384db0032087c296849b05722194294852b07320e5c26d88a7074e1b6446540678912019a064c8a70a5e14b41c58385074e0e9415b88cb11660aa421184a90f65019e2ef848505d6023400c8399072e14ac294838506fe0c6c26e869510d605ec1538067074e2152033c17b07e6153403388490a8a213c23683c3078202c4116852b0a5a14bc3e682970eb60ae43a0811301a5019e14b80c5052a030c02b8055057a0aec06f80dd065a0324040855914fa019a2a6c3a514da2182153c8510c76232415383a510c50a9e45784230002015c02a82950186075c1aa82a70192142c2a680668c770e9c43145df80320e641cb852b0a520e141bf820703fe1224539831a8913121417580190bbe229c4678297057a20f2242c2eb00320e6410f852d0a52126c15c8485052e229a242c52907320bac1cb852b09ba1a542ef817b10822094403807500ad0236046882e847f14b429585030072121414b8293089a192415288b70eaa043a046c019113e0e64296852907160dfc31d808d1096196416688bb047e21fc2ef88bf0a0600e43df8489052604f4226811b026622da2efc399072e14ac294869a847f22ec1cc83970a5614a4084823f0abe05ec28185de8cb30e6410f852d0a52127409e83f310de2b04057423f873208fc088463b843e14b429482b9057a126c45d423f843e14b4294813d028e2af2046c019113e0e641cb852b0a52023445f84db0d2a21ba046c0490a520e141bf820703fe130417c818f063606743bb86c300e70fdc0624019872e14a41bf820703fe08a431d8019105e22fc4028087033a212c0c7821311761ff428180750ced00661cb838f070a0064039808d047e0e5c114863b04261ff4329c0df018908fe1cb822903fe081c0ce86dc811b0c4c404805d00d2096a00cc37f03fe0064046823f01120e5c11488050a5e14ac347820703fe067442984c50ce108fe00c863b07e620142a283a5107d023600c863b07e602341bf81ff000200e41f18011047e0224000803907c600441f285290422081c32980cf01a2001c1d2805d0a8900661cb8229073214a41bf8211040e07fc0248087033a006400080390cee0f942a18653023a027c0674019872e08a40ff804906fe021c31d83f3011a09742978211042603ac3fe80df0cb20fdc00c4805872e201440447fd9026208440e8503000200e421184e9101e0e8c40c463b872e20144048229051a1ff455c81ff040e06741cb821f0a5e14a420c863a8ffb0e5c402880904521ff2404c313049920161cc808d047e089c15147fd843e14bc2948ab90832179a3fdc66d0cbe00ec2eb408d872e08a410381ff0d2e067404681ff072e1a5c11486dd841a150c561821302ad02360ff8397011a084436e87e381ce1a9236ec397011a) (ReplayFast.packedGroup 6 0x22d43fb8211040e07fc43f819b03161f8a051c7050e0e130c37f409d801a006410f83a1048a009c3fb852b01462114560872b0c920272051c027001a006410f83a1048a1fdc04e8845158205ec2628636813b009c4378a5f1025009e0518019043e0e841de809d004e299400c8a58813b028c00c821f004e0e843fb8211040e05ec08e809d024604bc067412382f6003400c821f07420f742f387f70c9214ac09180bd108a1cac12186ca824700e408e800d0032087c1d083dd0fee14ac2f48313114204840068019043e0e841ee81270f3a230204ec649001a0f742948211040e13a426288c10002004452d8290804f006410f83a1014600341ee87f7004e13a446088810a5a0064295847102421fdc0c5810e804f028c00683dd0fee22040c5820703fe066c120852b04221b4c06784cb0a561fdc0c586d30a5a1df4297877b007200341ee87db0032147c175834907821d94192827907b2009c212809d08e21cec05f88c1024604940ea84af0add0f66295852f0ef600e400683dd0fb6006410f852d11560f5404e884510e211c439d870501ae2304091812503aa29ea1e0c25107e10906006824107ba22040c583c10a5600341ee8845035e1c121e0c00d0a5e0f941f480010ec6130c12186c2848300643e840a38032087c1d087f7014619241e084e9098600041f2800d002209041f987f70032087c297852d0422081c0ff80e70c421a94067819b14b6037443983d501b61e0a1e0c7f7014619241f9800d042207fc34880e70576090436580c7017d028e1f9800d0032087c297852d0a5614a410881ff01460e841e083d9093a04f407383e714b60fac15d82450e560fdc3e242bb8da20aea1f5c7f709d21c7c43943e787b214b410f8529093a04f438f885487b31fdc0518019043e0e841e0850310c61fdc1e0850307e60034297852b042207fc52d88c909d20f643e282450da2039c15d43d987e60034295821103fe0fdc1fa80e70e32091439543c187e60034294821103fe004412082430f4e0fec073872c8523033c1f283c081471fdc05184e90072140c10381ff0336087c29685290d7a062c2a188850936127415c829108460fdc43e80190a5e087c29683d501621fdc0c5813d0152219a148c7f7001a1b0c189829110f50f0e12083a08783090c37140a3803214b429583c107b211bc23882a502421fdc00c821f0a5e14b41f3818b110a028c281887d078613841e943e78fee1b1c087888487b31fdc464841f0d8d0f06296821f14d10efe35b8000877b00341ee885e871f00341ee87d686e3111c151432b86aa075c55842a783ae1422139c8a1057a230a093c019024d097e31c867b00961d82109c31500b9034e2f68651009e193a032c065003614d42a940b788462282008c3c30021028e21186a0811b063c062400d803214bc2948211041a07fc55c800d035e10742a88227044202e41098157011a036440780d31039023643680d310e900363098019043e14bc2968529042208340ff80e5011a0ae400683d907aa216c109815710c6173406981af04421072006c08d057208440ff80e5003214bc294838f070a08340518213004602e40ab855104b2107400681af0b9a200a046c08d042207fc072852f0a520f6405b825f035e107411382210d09097e34682230d3106be34885e2811b08440ff80e5035e006410f852f0a5a14a41c78385041a028c01180b907a615441118259083a003404688010ff2036c38640b78032087c297852d0422083442d80b707a9084e10f852d0a5208340ff849f1566126a0d7c869101606bc44d821310f208de0c58a5e842706bc44d88691016036410881ff01ca224c00c821f0a5e14a41c7837f0426106444a8273057613a444b843b0741084e0d7880b10d2036410881ff01ca14bc29483e1083a08dc44580af042622640a48826846f226c00c821f0a5e14b41c2837f051a0c6411b80af027a0dc444c85cd043a0f4c44786bb015508de297852b00021cc42618728835f202c434852b0a5213640d78197088a2b1426e813d07b629c444a41af846e21e4434880b01b208440ff80e5071e0dfc10683db112a09cc0a881ae846f21e4405886901b208440ff80e5043e14bc294838f06fe083420c889504e606bc09e8153022205ec23c41af843e14b429481af155222620d7c52f028a18242cb83f50de9058e3ba804b0c8d00661cb852f0a52087c00c80f595721062064c2fb0475023612987fe8033006404683a507b10236564801880cf0bdc14a401981ea0064033808d00720fdc0b183e7035d00660468163003214bc295838f06fe09cc3d5408d82c603d4046806700320e64297852d071e0e1412c81af046e0ea41eb825f00020a9c12987990f1e08743ca847d119213a406488ce854f087c297852d0a52126c10e82530f1d08de07a823702c606bc12fc3e3047108de12f85290a560e641cb84db05d606bc0b180f504a608da12fc001035e058c07a808d00ce097c43280190a06130c29c823684bf00041d1838f00320e1412c852f06fe084c18c825f1166094c261879684bf0e1400c837f04260c641cc821f0a5214b424d800104be130c432425f8a5e1e9410e86ae82c7019c00c852f0a560e3c1c2825904be00440b183f50f35097e0d7825301e9058e03380f5071e00641c2825902c60fec29785610e1d)) (q (ReplayFast.packedGroup 6 0x21a114c33709f908960f2851a843f0e9c2a3421589be139421b84fe8203105c2108101086508463e384f6841b0d9428d41f386ca07ca103c3110ead07fe0b481bf820606d400641af812e026454541a1888e0a7a0cfc3630109061616d817f86be00420afc3b10a22126a0a9c2dd0979049e16d8299059904961ed83ab0ea1048e1b7837306ea13140e587b0822f05dc286411582be113c25840f5880a10c2077c433086213f41e283db01bb1d4427f40bf88ba06fc1d083db09f902f6188824c816f10f454140a9866a0cec150406b801e002c082802280cb0e0c03782af007300cc0178171150d009e1ee825704950006000806a803300042e2401180020e4a006c0010429001e0cf81f7034100060008011086e001c00c8883001a0f7c11288c9071e230443980db0c9500661068007001a00041ef822503fe054c00c8065015212a401c838f001a00041ef8007044a14bc2968ab90e5e009c37b40a9800e00e4006800107be08941c788c3154a097443a8695049d01961c781ae804f108c2d74019871e06bc006800107be001c1128019043e14bc296802710ea22bc3c183d4804f2ae42e682b90db2009a01cc85d0072001c43f838f0032043c56081210de202fa01cc00710fe0004006852b0a5205ec0c484df062e212a013c00d00020f7c1148011086e228c44f8007044a2294013889d09520e3c45086c1149e2a92013c52d0a5e087c00c83d50162003400083df0452001c11288a510d619f40564011800e003400083df0a5614a410381ff09b6137418b8198800f003400083df0032087c5444001804e0e7c2978529043e03d401387f7017a10d421d8001118622040c58a6b10e1000605e80ef0002009c21d87f701b6062c43340018fee02dc01380bd087602a401c800101ba03bc27684ef07ca004410381ff033614a410886d5099a0344002800705f2037c2e480650c65037601380bd086a0372077c027017a10d407780dd81ba22ea077c0a9007200041f280c081bb081c0ff8027017a10ec0cd80a9016e1fdc296852910fe062c11f811109021dfa05ec7f7015200e405e800101ba22dc1f287010181037610881ff01ba039c0548039016e0a34296852907160e1439a844d056e1c8206ec0a900721fdc2748ac0817b05fc45a40a9816e1fdc013852d0a56081c0ff80a9086a11040cd80ef10fe22dc0c580bd01de1fdc01380a9088221fc0c58435116e037410381ff033614bc2968211108e1de41fb80e70e0503be05b80270152110421a87f701de13a444184c3098a14b4294829705721a8c24f40ef822a0ae407787f70c920a5c05b4115815214a4296849f004e11042e540ef81ba081c0ff8027015211040cd852f0a56084409340dd840e07fc01380a90882066c21a80b70fee14b429588b511822204274818b017b1df42968529022204f424f810f0572114414940a9816e1fdc013839f001a006410f852f0a5a02a446180bd01de10ec1228a7909520bac45580dd07a503be05488c3017a11fc07787f70222049205ec0ef0152009c296852b040e07fc08a88c10876066c05e877c822b03bc05488c3116a02dc14687f7004e14b4295838b06fe112c27484490efa045c3ac8483059a1ef2077c7f70152230c05b8649098a29e405b828d0a5a14ac07787bd04e620ca077c38b06fe0b3205ec0a9116a02dc01387f7098613a4077843b118102a63fb85030152036c43a40a98fee140c05488c9017a031c2c68862817b1fdc28180270152232421d8125031602fa054c7f70a0622ec297852b042207fc274811502f602a409181850dca02f407383be830b22ec00c821f0a5e14b41088207018e033c2d2846c824702dc146844b11761fdc274838b070a0adc0c240a98fee04540bd8027016e0a3422584490a0622ec00c821f0a5e14b41fb824107aa02c40918119027a02a443a4123889622ec3fb84e9024229bc22c4115804e02dc146844b08921fdc28188bb09d214bc295821103fe048c08a8126824702dc3fb8503117613a4091852d0a5608440ff818507ee039c37686eb08a21cca0c2c52f0a5a14ac3e6874308a21ed2091c44b051a0e2c1c282b6816f009c3fb80b7024610e421f8245030a22d428188ba848b1b344644185816e009c091843f0fee111c092818b09d20612120c4230db504960928880830b081c0ff80270246111c0cd843f016e14bc2958211041a1dec07381530e0a1d241fb85ae824702dc3fb80270a5e14ac108820703fe227c4508123086a1104451819b10f613a40c581278ef60fdc0758704816f009c3fb8039016e10d421f88a309d2227a05bc03900021fdc01380b7024e227c1f284e9114610ec43d818b14a202fa093c027088e157c0138439003214bc10f852d07a600e41cf87f7001a13a446488c10fa60376110824e816f009c3fb8127016e22a4455889d0872037205bc20703fe066c00080270fee14b429480b70872061443f88b71176062c254877e830b00e4000842302ff13a446040b7816e227a093c0270fee111c21d889f01ba2282092c5031109048e3e188a081f7058c34540ef918603bc440409d809a18c2013c00d0032087c01383dd0741009e0138ac10246027401388b50fee1f64294851f042207fc062817b030a05fc08f813d01ce21bc34983bf0576131438d827501f602a2091c09d004e) (ReplayFast.packedGroup 6 0x19140b282d902de137c03c83b7012203dc07880fd0c22185c321840b020d024627384df05b205942918097013616fc04a86010702022c0fe85710b4215d42c984b308f614741f9838b14f6190c204863d06a60054131407989ce059416c816f09be148c04b809b0b7e0e040458391041e07f4219864301fa09fc2b881f50b42152403c84b314f611ec1f9851c80f316ac04b839109ce137c0498095070e01e404884f909520cbc45c825f087a2a642714079812e083c1c884330c86168404d85bf04fe0b640b28523012a180404583e304be06041bb804380f2010a0c0c2d907020e441c381fd09e208fc23d851d04b209b419b416f8a46025c04d85bf012a1804049838101160e4410781fd117a05bc28c802506aa06041db84330c8603f421187888303025404b860106aa148c04d85bf0116060432180fd04fe15c42b785a109e212d20c0c095012e18041aa8523013616fc0458391041e10c41f985090b6616dc2dc85990ae212d407884f10c2e161420682770c7905be2918097013616fc049809501160e4423d816f076e12cc2ca85a10b5a15c407b80f101fa184430b8643020e102c1f984f5004905be23d8093117a148c04b809b0b7e0e3404a808b07220e1c10784331162190c21180fd07760f942b8860d0c2216e42d084f509620b4c08a8025089618fc30d816f056e110408f84990b1d028e27380a30297137c04987f48147139c1c68381041607f4051851d0a3212ec1ed843709c5028e0d48523012a025c30081c9013616fc0e6809301160e44107847b091e187c01b815b10761444218864301fa06242b285630295024e1c081fd0982024c28c80a3091e12340c0818f012a02641c38205098213f404d808b012e0e44107866f0b8e1dd431585dd0ede1d1c2918331036200f4168834f02b6073c41684e9106a12dc219877101fa09fc2b7418189820e040fe851908f6146c1c3820509fa0254045809905da0be41798181030e027429183bf009a07bc3fd866d05a215fc2bc82be877f025404b85f50c3a18a401b815b05a20afc2bd854b0085060604a8097077d028e0498387040a130427e8095012e028c0c083bf80a2013c2638606830313041c081fd0a3211ec28d809b012e0ef40c083bf03de01342de827f04ee18b42048624877f061c16c8165070e081426084fd013a148c17982ed0136022c04b8391041e03ec2c283b70b3e10cc25884eb0ade0e4c02685bd01fa18b21c9c09b012a170407e867083030e1c10284c109fa02740c3838103fa146c1f9851908f60e4c0c043bd812a025c339804d0c5d027604a809701390e4e04d809703de01340e985bd0c2a09fc205862c83df026c04a85c104fe09dc33884090cd1061e04a80970132174c02685d6830307b40f581ef05e60bb404a808b012e0e4410782d901f616141db859f0b2210cc25884e9084e19c4026862c814713041c081fd0126146c1f9851908f60e1c10284fd013602540458391041e02640518433077e060433785c70eea17743b987710a4606c40b282d901fa09fc1c9854b0ae201dc0214181813602540458181030e073402586890d16170c1de8686877f026c0458097013218ac32386450b7e17543218181030e0ef6291816505b203f413f8571072716842c984b109d2109a051c4c1070207f4049851908f6146c1c3820509fa0edc0c780a287170fcc04d80970b7e090413b8643081218f2167c04b06621a2a0e6c095012e02642ec804b0ba903ee292816505b2073425940a387e6026c04a808b012e026433785c70eea18ac2ee87730a460cc40b282d9096616742cf84fb04821dc4204876706a609dc2c24093870e081426084fd0136025404b8391041e0264012852101f60e2c33785c70eea18ac2ee835506620e4c16780f701fa03e407885e90ee21a9c051810708660f341e7840d0ee61d7c3b382d904fa005404942cf812e18ac1c38205098213f43ba833103620254337835503ae02642ee809b0b8e14840458391041e0b3c0fa85710b72143c23d83bd0ee210cc1df877307961d7c13e82d70add0efe04b862b070e081426084fd0eea0cc404a866f06aa02642ee809b0b8e1484045847d05b21dbc2c2827d04ee1d7c10e8766877b022c2b885930132177404d85c7071a082c13f82410ade0edc16c84bd0ee50b3e04a866f06aa075c04c85dd0136171c290838d0416022c0b0815b02ca057435387470ee61ce41d5877104fe0ef425e817308f612443b6850f0ede0b3c38443bd876e0f44214875f0b220b5c2c243ab8722083c1e6843287270e1c10284c109fa025404b802501f60e2c1c8820f07e610c43b883f70146083c0fe80e6871f007429a856a81f7025404b84c9098a03ea1c5c095012e130c04ec09d0ce90e1623184be81db079c20980ec85a70b4c22684b086730ce4038437f8a32049428e417382e6119425f437585ca0ada1b4c26104790d961268281049d0d7e34b831303ff0e7c151418583b2029c0ff802881530a0422180a908861d5c0c282a0866f0f7412742dd87220e1c12c8278857b144455f42bb857a0a5a148c09b012e002213cc09b012e002a139c1b109ed0916104820102ce0344050424181fa09fc214404182ca0b6402180410039020600981d3010108fe0b284b081970be414a400d8196033400641e980d2016a043c1e906d2)))) (q (q (q (ReplayFast.packedGroup 6 0x82c0458391041e00543168431086605bc2038409080202cc30a862500ee0274078801304ee204440f85230a22049440d84bb102e0ef425584ad09e5005604b801b009a061c049838d0702082c0fe8015008600741de81830c3a00dc41d851101e9007604d8097009a16f430a801304fe03f4293834b030e022c16c807906ee01fc00e4079812e08141c383270c6213f426783b300ed010e00d804d012e005430a8041013616f41a58187070208141c381fd0a3a146c021847b077a0b6403c83270c6213fc267844b00ee08fc24a84970b2a18a430e8557007a020200ac041003601341c08097041e07f400a851d0a3611ec02183bd00f20c9c31884cf01da01da03cc01b030e0b640b2809b012e01342de827f01fa149c020834b011608141c3820f01f615bc2c283bb0b3e182c258844b09fe027430781ad0d7e1862021c38103fa147404d8097009a16f413f80fd0a4e0d2c0c3820b011608141c3820f0306071430e8629006e056c41682d11062108c3db84b709fe20d43c5809c802b026c04b804d0b7a09fc293834b030e022c1f9840f08261054312801500ee010c1de8183038a1874314803705a214fa021c2d9008501de04b8205070e0c9c19186310c4e012e22d84fe8087026c04b85bd04fe149c045856d0ae6098a020c09b012e006c02685bd030e02540f681d700f601dc0e981cf004a185430e816f030618b41de827f0081006e04a8097003619bc03c87710086075c0e9802502de1bfa021c097003618ac04a866f0722083c03c8771086210cc059816303620cc41f980990bba010c3b982d902ca012c04d85c70126022c07b802506aa14242db85b90b0a15c413b80f10ece103437f40f78722083c218809b0b8e0254337808b02de102437f876701e20d4c13b856e81bb0d5415340b3840a0e1c27e812509fd01e604c801b0bba010c3b982d902ca026c2e380fd0349010e025801b0132177404b862b0136171c04a866f01260e34105808b040a0e1c07b804302c2056c0ae86a70e8e1ce41d581830ee2009413f835500f213fc25d811702c611ec3af833105ae0caa03cc0990bba025c31580950cde022c225846508c21db40b1832d05aa0842025c01b012a19bc0498097040a0e441c3820f0a4e148429187df0ee200940b184cf086210cc20380dc8087006c07c80f7009602642ee80970c5602543378093071a082c04581f5154e07c42a485770ab6010c35385830eda01e425f83b70165010e00d80f901ee012c04d85c701260eac021827f0ee103e604a866f012e075c0e7802503061d1a07bc097003618ac04a866f040a0e1c0d581b10e7207240b140438132177404b862b012a19bc1c6808b03ea2a9c2a4857701461d7c08b80790eda0cb416a80430add028e2a482d7008901e6225845f02c60cc427b404b8136171c07c80fd0d4e0eac3b8401b8126026c04a808b012e073400d804b034e170c03c836b06e60dbc16a82d105ae0b6434086830cf21a2405181c5004a06040f5857101f203f432680f70d0d07ae1c6809502c20574326865d08ca045a0c0c38d041602542dc85ab0a1611ec25d844b08be06020e2c38d0702082c0fe848d01eb12f41bf84ba8147025404b81c5039619940c1802480f3025400d804b0136170c0d381cd012e01e432680f902c2028c01280f50d0e069613f853081eb026c04a85c301160e441078431081205bc33f865704ee17940e387d5071d028e0e681610136025402585c3034e022c29081cb014501e604a801b0096026c2e181cd0126022c04b8205070e01e407a81eb02b605940ae86650d1219741d5868704fe060c01281a508f61244341834d0a1616dc2c282cf0393118427f41a5812a025c0258183004a026c2e1827f034e0e34105808b0b4612f40ac82cf0d16137c1db844b119a13dc2d385a909f61614282824083070e341c0820b03fa123c25e837f02b103d60c180f482df0e44107840b086103d600d804b00f2026c04a85c30126022c04b820507220e1c107816f01e203f432b868701ea10c407b83f3081a102c33c867f004a085413e835109fa14241678708830313dc345416f8116006c0258079034e07c413d8045039903de1c8820f079e10ca03cc0950a4e149434383ab0d11006e04b8205070e026403c864709fe006c071c46108be00d2051c0f90a6d006e1c38205012e01e432384ff0896025430081c9013616fc0e68391041e19140b282d9014610cc32180fd04fe03dc00d81a50346184430d80e30c1a0eec25a859d020f14d400f40e3840a083c35f401b812e026c2df80fd05b20594292844b011615c42b281f50b42155c2ae8541096a08fc1dc83bb0c6a006c04b80950c020d4c1a7863d043a190200dc38103fa11ec28e83f3012e026c2df80fd012a1804071861703e618f400a801a81c7020400987a901c503de04b809b0b7e083c1c880790c8e0734322816505b2028c219864301fa14941c3820509fa13fc21b844b012a18040e480930116139401283df06aa05f42b885b90b42142425a842307ea08f444840a3812e19142928387040a13f427f84370896025430081c9013616fc0458391041e0edc09283a3096a10c42d0864301fa15c40d281a30c22186c04884e507361afc1ea4091870207f4267856906fd01e604a80970c02072404d85bf039a0e4427381a90146) (ReplayFast.packedGroup 6 0x13dc21482d908960edc25f8604806f00d41f9801f012e006c00980510136025402785bb002a180c13f8527011608141c38037076600ec12085910b0a0c9c19186070bfa13f427f84cf08b500ee00d801300a2013c01b8035003e025c04d80950b760054301827f0a4e024c1c6820b011608141c3820f076e00ec23d851109fa22f4303832703520f942be857f01a615dc2cc84f7089612fc30283bb022a17ac05d85f080770edc1d98097012a02642e8838d0702082c102838703fa146425e83db0c0a059401d83270646181c02585fc807700dc04b809b012a16ec13f8527013217440458072806b025404b801b0026014402780150c0602642e8838103fa00d41cd80410086147424a8569092e17fc2f9803b106220b42118828808700d41cd80970036004c0288095009e00543018093040a0e1c10a88bd118a108c1d788b0808300d41ce839b003e025c00d801300a2026c04a804f0b760054301827f01fa149c04c85d101260e341058205070e13fc020860709c6009419381a9117a23140e58423008622c416c83ad0976181201ac01f012e006c00980510136025402785bb002a180c13f80fd0a4e02642e88093071a082c1028391070e00d427f8607064e06a4020802509be072c45e88c507c60fd421185f90bf622c402182d105ae0b642ff85f70c0a12ec1e4848b07860962021c0950132025c2e8838d011615b42b785ad02b6059428585f30c0a11ec0ac4041812e006c0098051012a013c1c3820509fe181c193801f013616ec00a860304fe03f4293808b006e041c2c04037812e025404c85d105a20b642ff81c50c0900d600f80970036004c028809b012a013c2dd80150c0609fc07e852701321744049808b089600d43038327035213dc2d4858505aa0b4416c85fd0bfe181423281c50be200940ae8122806b007c04b801b0026014404d8095009e16ec00a860304fe03f429380990ba2022c102838709fa10dc01a846108d611a430285fd0742059416c8323099e161401281cb02fa07d201ac01f012e006c00980510136025402785bb002a180c07e852701321744049808b041e07f42f881a302ba00d401281cb0ae216e428483f701d617ba01ac097070e081427e8099099e116c01a401f8036004c0288097012a013c04c8381040a0e1c0fe834506920bc417785ff004a007c28e851b0926125402183df0742138c27f846708d200d200fc0970036004c0278051012a0d1c2fd8349004a08141c38411003e06a40d186070be213fc23480be803f004c00d8051009e025404b8349004a0d1c2fd84150bde071c1f980990ba20d142ff81c50c0a059404d85bb002a180c13f80fd011629ec1dc821d0bed005600d8013009e014404a80970722083c218801506920d1c01284090bf5005600d801300a2013c00f8015012a025c1c8820f086210cc059860703520c9c2918093071a082c045858506ee16a42a584f7089600dc30284bb0fea144426f4037812a026404b85d102ca011200fc0950132025c2e882d705b217dc0208604802b004c04a801b00a2013c04b8391041e10c421980b30c0e06a429183f3013616ec04c85d10126022c1b6827704fa17ec2fb801f081a010401285ef0c0a072c07881650f11004e00d8093013602540458097040a0e441c3820f030e004c2fa85c1009a00541de8165006e0db413f827704fa19c433486670862007c20680ef07e6009432a809d03aa03c40d88788806f0254009801b030e025c2fa8015077a059416c804d0652022c01b8025069201ce0398376806f0254009804d0036061c00a83bd05b2025c2fa8329011600dc1bb816500e7152c0224037803600541de8095012e004c2fa8329030e0d1417882ef068e19b4334801f0ce200dc0398095043a09b433383b9111901ce16c8095070208141c381fd0a3a146c23d84950926010c1ef84e3074213fc2258467047e0aac33540438596222201bc013012a006c1a38669003e0d143368187002a0ef416c8165070207f41db80370a3a11ec259859f014608743334037876e004c04a86710036026c2e083f30166090404e85910a9e00da00fc391041e10242184015809a0254009801b012e010c00f8015068a0d2433681c50049013604a80130126025c1028391070e083c29385210a461f7c33880250cea10cc04884fe803f025400980970bea006c0c3838d04160b5416882d70cd619b433381c5004a01041c9801f097a12fc0b9849108be196c32f809d035a05740e8808e803f01041c980950ce2010c04d85c1041e07f41db801f0a82164421483f307ee039c32a40418722083c0204043812a026c2e08391041e09fc13e86710cce01061e58432802b006c04a8097002617d4194808b0b0a15f41bb85a914fa152c00d8095012e004c2fa8329030e024c1028387002a112c27f8533013900de04a80970bea06c429e4015812a025c2fa8205070e09cc33a84ff08c2196c0ae80448027006c04b8205070e026401b84ff0026038c1de4013870e081401b84fd002608541ef8097003601341c88041012e006c02680150c5a0d2c04a8013004a148404d85bd04fe061c16c8093011616142db807301b9010619282590c4500de009814a803b08141c383db0429005600980930722083c21884330166137c3fa40138082026c04b801b009a16f41a58093071a)) (q (ReplayFast.packedGroup 6 0x79c28c41eb88721fba0bcc17905d22a1a0eec1dd0111074619d828500210016144800482bb05744d341c7821e0a5422984ca8387131c0614167828e059a0dfc29908ed06be1348010833306644be818912e906660c7818b12e5044e18a8ac502261b8207ac29f01ea0a8a0b7c2f5047901e6500818b13ed0006000807881cf00040e340e38002039a068c00103a102f600081c2816700040594073800201ca04dc00102dd013e000804e8103000404040998002026a006c0010019025600081be8033000400c401180020042010c00106660e5400881d106b21294251822b02da0f241c24005800a0082037c2cb0f45005617a823a8003005404a8001071a0e041c8838700de096a00ac0150129025e22382b1026611da04ac2790fc1004e21e80e280030004102820f01a1000600982dd012a066404b8099035e02f40178001013e0c4c14d83a107661fa43f987e502c61faa0ccc38d012e0e1c04c80bd005e04e415b4095871a0e0404a8205072207f412183df03d5004e102820f019d00061c68381012a08141c881fd002600040cc41eb802600040ce41e18882046a081c1770173040c05c41cf839e02920ebc2e30e49073e1cc811a82a712f40a982e3053d070628e834106c20dc20a6c1030381044e08981cf00560182037c29100220204037412b829a04ac08d41d3887604720e8c33306b600420e7c4470541071e04e81c6825304a40a68131888e046a03cc43b0262046c03c811c8397002c141806a838f0b6c07340e387b6038a0e1c33305b60d5c00841918336077402e415d81b2037c51740bb81760f7c0a181908177057405d8143007a09b412782eb03221c4418b8a6d1241064639f81878f9223ea0aec1430e3e1cfc47a40bb807a05741d9826d11aa244c3f38069017601ca0aec1430e3e24c2014c13900510426034800e809f0f7c027403584ea00d2048c3dd012103be03480bb8f7601ec017407380e60c34077407b85ce01ea059c231003101ce07783050165015e034802c807b01cc0248109030e04440c48191038601d4329815d144a1c4c55583a7145200f402b80bb1455070e088819102ba26920c8c1890222061c474865312820ecc13683dd066e0bac15d8295128a0aa410f8942830f249c08388e682fb0ed40c8407380e607244a2811182860624088416782862512039c07302bb0bdc0e5407382ce057403983a5125501ce49d816300e6255a0aec17d074a04240c383df02b9061e21e83ad07120b1c11884b90942126c02680410a26070a0a8c18702a1057646a87e702b9070e0a88431030f05a41eb417d87be071a0b3c17d02ce25641ee8569030e0aa44b6418784da0a54175833682fb073c0c68167030e070c06582a502f9070e0c680cb05521aac513418787ba070c0c341cd831a04420b3c167074a074450f81d102ce0e940e641d182ce073e1d18187831a1aac0e880ca82cf059c4b58167031a032c15282a902fa06343558a3082cf073c15282a902ce074c21a8187027207320eac1631355074e0b18a3282cf059c0e7417d886a1c8c0c34167831a1aac15283ad0212159c15c81d1086a12dc0c384a10936059c0be41d18552250a0e7c0cb0e2607360b18a0e81fb0f7c07e41cb852a086411d41c983122aaa0e3c3ad152503de09080f6838b0b6c25041c38762151a01ec2f90ace015c01e811083630d8428b41ad81b226f20d5c1450e7d06a60a1871e834f063c52f41a586c2146a0b2c14702c9052e0a5849a83470f7c127419187be2a4a0c3c4b708e90616309858c8307036c0c84181888a2a020bfc4b7014e11d4021c04308e105f60f2815082e7077c28e410d828604320b7c3df02b905964e6814313e9058e0c48a5282c328741d38a4882bf0624329415d81de0c2c18180b281df093c077824c82b707840724159828629c20a5c4a103ca083205dc2eb0175049e0b684be817714441cc839709ca136c0dc84ff03322a441c181f9097e02ea091c37b0111045e0c580c480cf0aa403340f981f2129208ac2f9031a1af2083c0d9156d03fe05c80a081fb0c5c12740fb85d61b3c22c40f98a020ffa07bc4e90f3903d61ac831c81e701a401740f1849e092c1ab8335063503be1358080801f0024393800e81db018c02a40bb87320e5405d406f80de003a075c25900d5020612a808081cf093c1b2817e81c7144426d40dd86ba0212069c98b0312261205fc2af00de00ca05ec099012e00b205dc511093902de06d87448167004412a8265049502a60c78a5281470894250409d86660cec126409b872e0e5411883c700220d6c20b409386220a82048c26704aa092a027c311009e02a4127408f85d608ea045c2f50529020612b801080ff2a1c023807b85be08aa03cc3a7030900d6079803480ef05a4122407387b602da02fc3db057901461ab8126809f0f7c05e404d887a057a025c447151d00960ef8024808b111c08e404383860cf427e404183f608240a8403b86420de418f403781fe039201ac3f90851009626b835b0a35007e21f82cb0545007621d859a8027004c04a809700be1f9200dc261047100561c8838704b1004e1c6820b013602540458097040a0e1c04c80930036004c028804f0ba216ec00a86030a4e03f413f801f006a0fcc01b8025003a072c27e85090c0e16c42da85ad064e06a42bb84fb0ada) (ReplayFast.packedGroup 6 0x29a068c09501a1056e059812f009601645464151808a111c097804b023607640ab820102d6067402b8076829b02940a680a6826b04d4557409187661da422182cb03ea05fa010c3b30ed20b2c00f8091034209a4156802081a30b2c00f83b501660c240514051888e05b2017c2c903e201a41138051005d026621f809907420b2c00f829f0666034411081af080612e41e940d1803e10fc165829f048208bc06880f1094a0f2c020815b08390266165843f003e0a7c1998091044206bc25c81c50946079420481508123007c21f82cb053e0ccc04c407b8122096414282810455009603d82cb0342007c1da8447055a040426a802514ce1f041d4407b859606841da83db030201ec2e7826681470684223812b03d60ab425f80a30201076e03b815682ff10fc0df829e81cb000c0724153886a05fa04bc153012d06fe21e81da817b11041224021817a0082023c28d008d04ae220812a82ff0e940bf4103874e040a0d2c01106020a7419f81f281d70df4075413380d20c543d1821303ba1ab207dc2a901f500762c381eb02a6007409981be81330264120407b85960692039c0d9041501360f6804c808f0f7c03d8073008d084600189fa8373000c4ea40938006268203fc44502d900ce152828f0065011e049820708860c441ef801f059201fc19e84e3008e136a04bc0970b0e00740dc822883fb037c329836904c208920a9c13302a507d614f84630099069622081db0341047e22081a5023d07be00a8219011502ce165843f003e03d414f80b3063907b62538454815b04f405641e7816202b2098c3a50aa902561d28045825e04c404a804483b70ec4288804d05c604020d1c1b3033505ce17a82fb13ed049e093818b0312280a093ca43031e27e2080c49b024e1292078c3b5087e126c0688a7681670df405940ef947613a451b40ed85020cec0f64091866a0242072c3b5087e08f40a5409186760a7203fc78502e61d72019c0ed0065011e03d804680e70ebc3a8405f88860bfc3b54047859605ca013c39d02d9000e13683b307ba079c00180ef00e5000e13683dd03ce0cdc175802700f60a3402f83b301ba03c418d822b06b604042108003034610b41e780d502b603940fc81db008e024403f896f0e8a251a048c07f0576248c47c818f00ea1fea03fc8ff01222aba017c03300fe00ba0f3c8d111aa09b419b82eb00f6235c06c8a6d030a237a0e8c12f03c101ee136807b066d068e13683dd04960cd402f83b301e20c6c115835b0842000c21683cb02b6127a080c35b043901ee1ee83b300f6241c175805f12c223bc4ad893d01b21d14057892d12be04f40a1821f12962574220869d0d7902ce1bd8357046608aa04ec30704bd01ee13683dd0496017c13683b307ba02741158285066e0c1c05981d103ea01ec080409d80be09b41d983dd05960b24161833704860a1c0f7407b83ce146420d81fb0f25017e13683dd049609b41d9809d01360dec0d183dd00be07e4104807b01ca08ac20d80b30f25017e02f807b813a026c16382b904da01ec0d1804f05d60a5c496893d12be23bc09781ab129506f6108893881232404471890f11fe06ac097890280bf09b407e83b3013a068c04d837b009e02441ee822b0166040402f851509ae134c0ab811f037a07f4123c8eb01b224e20fec1fd01b208420dec1bd03fa084455b82158356243a108c901127a00f448a41bd9206254c3a28938813b0ecc136807b00fe03f404e81a3060606f203fc17100fd0496154897680f709b41d9807b0402027403f8030813b0ecc13687bb07ba027203dc26d07660f7403d87bb013b013c0d1824b013a0c2c15b8211059a049402f407b84da03f41ee8031006601ec04d807106720d0c12341538562054a0b4c1690141042e0bd810b01f5054e1cc82a10746047410a815282db297c34f873e82a7111c14f813108e605b424881528437094c10d416b873205ac0b8811a84cf0ac41d4426587320e5c3c242638952121a116c22d04ba08aa07dc399072e03ec14a40f994e2038409e80f884bf0bf400840d185c2034201dc03b033a001c0ec8130848b047404a81e080430e64010416582ca0912108c26d0421017e1d8805e82d305a40ab40938886024a10ac1b90429074617081d0813308bc04c4257828a051c4ed424982762a32122c9c5028a27320b9c36102e5090e19a8357002109061da82cb045508fe0708744847b09ac132801105c607d211dc0df022d08761be83dd043908e6034800884630c4c4048249073e09ac13282a1054607cc16d833f0021089626483fe843b09bc080421589a208a20efc7c1025e0254556410382721634014810308e90696250849d03be0692108c3dd076608ac0e8824a837f10e426881be8027139c1ed843d0a22004c26e82eb02f6178414a41dd86c607720d7c271035d083e107811c83a704cc0e9820f82f6297a106c91904a62472105c189018908160ec81e300b507f647788e311d600f447241cf825e073a04ac1d9014e02940b48094838b0b8c0e241f5887e0a8414f82fd058a004202fc51107b6017c080842f0f2507ce02e81dd00c107c603486ad03ba01720f7c41b03ce000a09dc203041204ea073c3990626039c15141ed855a00420dec1bd005d039e1cc83970626039c15041cb80d2072a01ac27507f200d42c5826283cf))) (q (q (ReplayFast.packedGroup 6 0x1b9c52a8347018200d41f740498f5a26e2023c0db0359011608687ad131d00ce51a89b7020e00ca020c7ad135900fe0568118807728fc51a89f7031e05cc35e4037816a04d2019c00713c900664738007003224b2018c37901d5009652a875301890066493801903a623fc08389288033235400c8031004a244a018c073125100960348025001e009e0638736803301fc00c8937004e04940454027802a094439b81a7018e1ba44894019806224ac49989371252000c0198a71027a23fc11f892f126a009c00c4033800624c2018c031046e287c0ac89d68063000c018401385520a4c00982b9009900c611b8a1a805f0d74044402b86ba0c62012c2090491008606580330acd007e21582e500ad006e0ce81b71519006627481e1023e04842538456802f062c0614007802e00ec00d8007000600ba00bc03b000e05440104007800e006c0018041002e264c4ca89850352265a00bc01b000e000c47a8017003600dc0038019134602a44da4019800e010400c898901a6294a00cc1a911d1005e00b80070036000c0208997002e001c0208995002e001c020899302ca1c7a00bc0070036000c04a80070036000c00b89bf04ae00ec0124017800e005c0c68019132229ac4c44019831a2aac0d489a8802f001c01d81d4800f006c001803b002e006400d8003002e00ec0248007003e00ac4ec89e10152278a015c3b5087e0124165804708f6006c00180e9051a062401580d9015e1bf432a813d027e01f425082c10af6152c01f81790bb500ae4ef803113b5007e01d801b0006005c00f89d9034e278a00fc189003e277452989ea803f06ac48040198082273c4e3823b1391005e020804b008201141da82cb087e011c00d8003007603a4003802100ea007c14f82fd060e039412087bb00320274125822f05160e5c00b8199001607ac0158101017207e428d40178caa19a400b85c0808f021c04181e309490116020801b0006011402389f5140a06a44fe4047807601144a9807502aa010400389450286011c0c4819f0cbd01160208045009724540838916808b01d4022801b000600ec020815501d2001c02589551272091c0a4818f0ddd012e0aa8041000e051c023c01b0312197c04280dd04d607fc12740458036000c01d804102aa03a416182c9033e06c41118045008e051c39f8914808b01d40228081016e05240a38938808f27fc4f882110292036428186f8808b01d4003819912f2197a020c01b062608c4020835f053a09ac07640418036039c118831300420b0c164808103e60d0c071839f054200ac0a6403b809e006a01bc2cb040d006e00d88ed0036241401b8051003600dc0838948806f006c49d4031831e194a010c02111cd00be1da82cb003e00c40174021804201444934031808e0ebc165801f03420bf407282410f7600c2017c3070145008600d80210006252401080030036267c01080030036274c01080030036041c50540258f922702010c02f142600bc4ce802f004a008450b8a0913a200dc4f78313003e05b201bc0e1011900c6117809c805f00940178a0d0372041c049402f805e266c0d48986805f249c0ac88fe805b0514538402580362864508899f141605644e94021809e006c495401d84a2023a00dc01b046a008401283b3003a01140a883a50252056c00f40258036008411a801d01a2054200ec01b0226008400d801d025a111c097805f023601c403b8a8c8043235400ec01b088e00941d98065004200740178045025e012c0a88397074a046c0bd8195022604f40ab816902d600dc018802d055a018c0d784210a0200ec47c88f704c623c201dca5f1202245403a80528043006c01283b300ca08d4165801f02fe06840f582ad035e090401080b3045e01ec035802b00da00ec55140218596068401081be805f249c47388ff0e9624d2012c01b046a00bc09780bf004a006c0258447025e046c0ec817b008a00040a881570382044c132816b05d600b4031804100aa2392020c055041e2452017c8e7005e010400f402f805e239a020c2eb06d224c2017c92711fe24c411f8934803b007404b401b803600bc020801f012223ac1758369129d006e017804100de024400d890111c623f448580e10415006e0788099046a247c106801a813304440af894081230ed404c809081e323d4474816311c902de33182170cc102564c589b3136202dc4d14041805e010447588d1026623e447181c911c9010604a8041120624e44a982470e8901060788041042903c64a289010f0e2aaa04ac02f0266234c46b88d90083059c39f402f846a00bc1da843f012a0104468817f016602641f081308083025411a802f076a10fc165829f003e0abc0c380b301ea0c741d2824106fa0d6c07884a507a2010405280230056060412c800a830f00bc0bf818191ae234c08388d8812b0254473417f887e0b2c14f82ad003e08d40348309034a05fc0e5800b051609020bfc2cb076a01ea04ac92911fe041c493402f805e238c01788e911d6050c0c3402f805e240c0178215120200be04a802f0e96254a04ac939005f041c4a38945028e073401781fd128100be1d988d7046a055448a8065005e05fc0f58715128624fc03d809482ff00bc03d86e882db08fc50a4025804a03420b4c12f02d2046a04ac25309d21d3a012c001012a009205cc0a50172) (ReplayFast.packedGroup 6 0xc474800504762502002c01311d2000c00889430552032c00d8005122900462c68001018e1d34008401b8026235a005c007002607bc005800703de08d400989f30036032200bc0df11d1003e003800f03790056007891480230054510400f800a235a006c1df1271002e002897a8013004c49d4005801e001400b8009005a1ba411c800d00420cd4008835d03d200a40d1400580120014006801f001603cc159801c8017008c0f480090016007a011c0170012007c00681a303f60422010c017001a00ba00bc0090dd2005c18b802d066a096200ec13b0211005e004802d0dd201a40f8803306f6026c12c400f801200b411c8057003e008c1048a86801705c40074009800a00240fb81fb019d0026034802500410016003800d00d200c40028009001603340288017066a0df412a8318802f01a4002800b0012003401880cd00a20cd412c8069000a00340188009019a014400382eb018e004c001802b03f22a3409c88e9128603043a6815d055200d2002c031000e0034034801d051200142c68017066a009c09b802b005307ec011401d803a008c1be8389005100d614a8a2e806301a4018803507060e2403581f3062e096201ac0310053001c034803903e60ccc15b81390052015c0ba8a8c806301a4187805d06ce03f4018403387060cec01c402f8d5a06cc028402d84720a24374402b83360082013c42b06ea015a007c069001e2a1c0fd8122804b031c29d400d801a006200ec069001604143744017802e01441d2801c801b01a40978033014a015c0538175001a064c102811880430184017805a8037288c1298a2c802f012c02840158032004e0038015002e000c010812f0026006c01280b1039e02940508399023a06d40ec81db00660672012c0470155006e09780bd154604ac00d8397151a01641278227004d006e0978aa303a204ac0a7801a8043005400b812f00420094154801311c61ebc53686d905d60ae447c8027825e02f40958441072e2a341da8003049e0d94126826b02960d0c12d81d701010096000812f11ee00861078399004d005e00b894b002a005c0098003008e2adc4c6823713d1005e0108025005202c409c83a70026005c013898b0f5226ca012c0150176008409c83a70026009c00b878d1321005e09c80290b1a0e9c21a8153002d0086010801312a223ac06c87370156031c05880a112aa03dc4a64021802a004c05d804d004200740128a6d05d6014448488fd022a2442012c01501762432010c3a50096005405d80130f5a1c4c0108a6d05d601444c2402193da272c0c58723007d00761018201026e00ea00ac01d00020054009801d0b1a031c0108a35148228f41298a5503860fc2010c015002600742c68025074e012c06381390e26030c0bd802b00f1005e05c810302ee010a00ac013003a163401283a70096031c09c80210e6e005c4d680c302f600ac09382530e1600544ff402b885601440f482b50055005e2c680c7074e005c389813900520e9c00980b902ea015c4924021802600742c680c7076e1cdc01089ad005a0bd452a89ae805b00d45214021802600742c6813902a60edc0638021002e00b41d3878c805b00d45264021804a007401b80130272054c1d3802d004201a4546402d8f1a291a012c01d0b1a031c39b8025002e25c2012c01311c100860c58020803b004c016802507320e9400e812f023604740ec8033033a080c100803b819a03fa019c12f00d2015c0b58a8c8043008448c401d802600b40128041006600744b08045007628f2022c18b0f92045c48d8141027e035c17d80550b12132a020c025005a01041cb83950026007402282f502de295412e8127018a294c2668a6d01aa1c5c0b04045808a292c3858a06808b019c0278a02803b00fc09b809f003901060098041148a28e411b89b88083004c01682a912b2032c48c803f024204dc22c805101de0bac022403f8856015c17282b706660cec02880cd0dd10096012812f014e031c05280b1018605ec01f4025809200940208063005a012c0098a3d14aa014c01d404980c6062c379401d80a200743744025804a010603181ef0092018c01682a90082012c009810d00be279a031c01300c62904009810d13d1018e0168063002601943d689c280cb004c3d680650186031c0538121021e26d2032c17b00ce1eb41548013052a0bac356899880c7004c3d689ba80bf045414a891900a70bac028c06903221ab2025c137019a029a022c18b038d00b60228981002600b44bf404591ba004c15488db01162382016c1ef1305004e0038045005a004c4a5402d805a0116222812f0f8205ec08d804514ca0282022c13d03cd00b600988eb01b21eb439b8a5f030a02ac063817b0162028409080fb12a1009e01380a68027004c4778107120d00963d689b6802700b4025801300a60144385804f004a0e9c3888044809f0aa436c82b9009d014e47981ab12cd01461ca83b3008b060c3c689688027004c02288f312ca0e9c3d6404580261c2c01283a70e22060c022402591ee248406c802480270ed421e82a900261b6415c804f11e6258c13080f8809f1b9c116821a8097234c0a1873f11a100b60258003017600b405d83df076a05f410f88e3121a1cfc52f82a90215013605d88d2809724140a1873f11d900b6487890b005a238a01ac2530e6e)) (q (ReplayFast.packedGroup 2 0xc004803d120100260098014800700240098947000e002c1cc83a7001a04b4009894314da0bac1ef824d0376138c0bd8003018a005c4a0400d802624e2005c013128e004c00640018032004c002800f000e004c4a387c10002065c4a180671229001600c8005000f001c009893c800b006400580090026) (ReplayFast.packedGroup 0 0x3200140008013000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17819 : (runProg 6 (evenMask 217) (s17819,get4 s17819 0) p17819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h34 h50 h51 h53 h57 h67 h74 h85 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have good : Claims4 f s17819 := ⟨⟨⟨⟨⟨⟨Z287,(R Z6088 u6 6),Z287,Z287⟩,⟨(R u96 Z1648 96),Z7473,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2815,Z5068⟩,⟨⟨Z749,Z6520,Z749,Z749⟩,(R u112 Z2058 112),Z3009,Z5293⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z6766 u4 4) u68 68) u75 75) u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2328,Z3211,Z5538⟩,⟨⟨Z1476,(R Z7019 u6 6),Z1476,Z1476⟩,(R u112 Z2476 112),Z3760,Z5757⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z6168 u71 71),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u99 (R u67 Z1798 67) 99),(R Z7584 u83 83),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,Z2839,Z5137⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6640,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R (R Z2134 u73 73) u97 97),Z3049,Z5353⟩,⟨⟨Z1307,(R (R Z6790 u4 4) u68 68),Z1307,Z1307⟩,Z2347,(R u48 (R u32 Z3274 32) 48),Z5571⟩,⟨⟨(R Z1518 u85 85),(R (R Z7091 u18 18) u71 71),(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3864,Z5815⟩⟩,⟨⟨⟨(R Z588 u10 10),(R Z6300 u83 83),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1900,Z7717,Z1900,Z1900⟩,(R u113 Z2934 113),Z5178⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z6692,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R Z2215 u35 35),Z3105,Z5411⟩,⟨⟨Z1371,(R (R (R Z6814 u4 4) u68 68) u83 83),Z1371,Z1371⟩,(R u112 Z2388 112),Z3397,Z5647⟩,⟨⟨(R u96 Z1559 96),(R Z7169 u71 71),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4773,Z5862⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R Z6392 u18 18),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1993,Z2985,Z5248⟩,⟨⟨Z1167,(R (R (R Z6730 u4 4) u6 6) u68 68),Z1167,Z1167⟩,(R u112 Z2279 112),Z3155,Z5501⟩,⟨⟨(R u32 Z1430 32),(R (R Z6868 u4 4) u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2433 112),Z3566,Z5720⟩,⟨⟨(R u96 Z1603 96),(R Z7349 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2731 u85 85) u118 118),Z5028,(R (R (R Z5954 u4 4) u6 6) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6128 u71 71),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1652 96),(R (R Z7490 u18 18) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2821,Z5072⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z6602,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,(R u112 Z2071 112),(R (R (R Z3025 u51 51) u57 57) u187 187),Z5304⟩,⟨⟨Z1254,(R (R (R (R Z6774 u4 4) u68 68) u75 75) u118 118),Z1254,Z1254⟩,Z2334,Z3233,Z5547⟩,⟨⟨(R u21 Z1483 21),(R (R (R Z7055 u71 71) u75 75) u83 83),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2481 112),Z3764,Z5785⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6270 u75 75),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u99 (R u67 Z1811 67) 99),(R Z7610 u83 83),(R u99 (R u67 Z1811 67) 99),(R u99 (R u67 Z1811 67) 99)⟩,Z2865,Z5142⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6656 u118 118),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,(R u34 Z2144 34),Z3054,Z5371⟩,⟨⟨Z1335,(R (R (R Z6795 u4 4) u18 18) u68 68),Z1335,Z1335⟩,(R u48 Z2352 48),(R u112 (R u96 Z3300 96) 112),Z5577⟩,⟨⟨(R u32 Z1523 32),(R (R Z7105 u71 71) u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2574 u98 98) u118 118),Z3878,Z5832⟩⟩,⟨⟨⟨Z618,Z6328,Z618,Z618⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7843 u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2942,Z5186⟩,⟨⟨(R u21 Z1104 21),Z6704,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u99 Z2226 99),Z3121,Z5427⟩,⟨⟨Z1380,(R (R Z6831 u4 4) u68 68),Z1380,Z1380⟩,(R u48 Z2404 48),Z3437,Z5661⟩,⟨⟨(R u32 Z1575 32),(R Z7303 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2668,Z4858,Z5866⟩⟩,⟨⟨⟨(R u74 Z702 74),(R Z6420 u83 83),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u99 Z2009 99),Z2990,Z5260⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R (R Z6735 u4 4) u68 68) u71 71) u83 83),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,(R u112 Z2287 112),Z3163,Z5508⟩,⟨⟨(R u96 Z1444 96),(R (R Z6879 u4 4) u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2437 112),Z3616,Z5728⟩,⟨⟨(R u96 Z1608 96),(R Z7382 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2754,Z5056,(R (R (R Z5978 u4 4) u68 68) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R Z299 u66 66),(R (R Z6150 u71 71) u118 118),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1656 96),(R Z7514 u18 18),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2830,Z5097⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6610 u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),Z3035,Z5309⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R Z6778 u4 4) u68 68) u75 75),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2338,Z3248,Z5557⟩,⟨⟨Z1499,(R (R Z7066 u71 71) u75 75),Z1499,Z1499⟩,(R u112 Z2485 112),Z3831,Z5798⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6278 u75 75),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u99 Z1852 99),(R Z7627 u83 83),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R Z2890 u118 118),Z5146⟩,⟨⟨Z989,Z6670,Z989,Z989⟩,(R u74 Z2172 74),Z3075,Z5386⟩,⟨⟨Z1342,(R (R (R Z6802 u4 4) u18 18) u68 68),Z1342,Z1342⟩,(R u48 Z2364 48),Z3331,Z5582⟩,⟨⟨(R u32 Z1535 32),(R Z7124 u71 71),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2612 113),Z3882,Z5837⟩⟩,⟨⟨⟨Z634,Z6344,Z634,Z634⟩,Z1924,Z2962,Z5217⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R (R Z6713 u4 4) u6 6) u68 68) u71 71),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u48 Z2249 48),Z3141,Z5459⟩,⟨⟨(R (R Z1407 u75 75) u83 83),(R (R Z6836 u4 4) u68 68),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,(R u48 Z2409 48),Z3454,Z5679⟩,⟨⟨(R u32 Z1579 32),(R (R Z7309 u18 18) u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2674,Z4904,Z5871⟩⟩,⟨⟨⟨Z721,(R Z6436 u83 83),Z721,Z721⟩,(R u99 Z2020 99),Z2994,Z5264⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z6742 u4 4) u68 68) u71 71),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2310,Z3175,Z5524⟩,⟨⟨(R u96 Z1451 96),(R (R Z6890 u6 6) u71 71),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2462 48),Z3620,Z5743⟩,⟨⟨(R u32 Z1633 32),(R Z7412 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5060,(R (R (R Z6012 u4 4) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z6160 u71 71),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u34 (R u2 Z1730 2) 34),(R Z7542 u18 18),(R u34 (R u2 Z1730 2) 34),(R u34 (R u2 Z1730 2) 34)⟩,Z2835,Z5116⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6624,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2110,Z3044,Z5334⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6785 u4 4) u68 68),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2342,Z3260,Z5564⟩,⟨⟨(R Z1513 u85 85),(R Z7081 u71 71),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u113 Z2508 113),Z3860,Z5811⟩⟩,⟨⟨⟨Z519,(R Z6288 u75 75),Z519,Z519⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7709,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2927 113),Z5160⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R Z6682 u118 118),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,Z2189,Z3086,Z5404⟩,⟨⟨(R u74 Z1353 74),(R (R (R Z6807 u4 4) u68 68) u83 83),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2378 112),Z3339,Z5603⟩,⟨⟨(R u96 Z1549 96),(R Z7149 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2645,Z3886,Z5857⟩⟩,⟨⟨⟨Z654,(R Z6376 u18 18),Z654,Z654⟩,(R (R Z1971 u98 98) u118 118),(R (R (R Z2971 u50 50) u57 57) u186 186),Z5231⟩,⟨⟨(R u21 Z1160 21),(R (R (R Z6720 u4 4) u6 6) u68 68),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2261 48),Z3150,Z5480⟩,⟨⟨(R (R Z1412 u75 75) u83 83),(R (R Z6862 u4 4) u68 68),(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,(R u112 Z2429 112),Z3462,Z5705⟩,⟨⟨(R u96 Z1599 96),(R (R Z7321 u75 75) u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2680,Z4932,(R Z5934 u118 118)⟩⟩,⟨⟨⟨Z737,Z6504,Z737,Z737⟩,(R u48 Z2044 48),Z2998,Z5272⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z6746 u4 4) u68 68) u71 71),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2314,Z3182,Z5531⟩,⟨⟨(R u96 Z1458 96),(R (R Z6960 u6 6) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2472 112),Z3719,Z5747⟩,⟨⟨(R u96 Z1644 96),(R Z7439 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2797,Z5064,(R (R Z6052 u6 6) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z288,(R Z6096 u6 6),Z288,Z288⟩,⟨(R u96 Z1649 96),(R Z7482 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2816,Z5069⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z6524,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,(R u112 Z2065 112),Z3018,Z5298⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z6768 u4 4) u68 68) u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2329,Z3222,Z5539⟩,⟨⟨(R u21 Z1480 21),(R Z7035 u6 6),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2477 112),Z3761,Z5775⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R Z6236 u75 75),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u99 (R u67 Z1800 67) 99),(R Z7605 u83 83),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,Z2841,Z5139⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6644,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R (R Z2135 u73 73) u97 97),Z3050,Z5359⟩,⟨⟨Z1311,(R (R Z6791 u4 4) u68 68),Z1311,Z1311⟩,(R u48 Z2349 48),(R u48 (R u32 Z3280 32) 48),Z5573⟩,⟨⟨(R u32 Z1520 32),(R (R Z7096 u71 71) u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2550 113),Z3874,Z5816⟩⟩,⟨⟨⟨(R Z590 u4 4),Z6308,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1905,(R Z7726 u118 118),Z1905,Z1905⟩,(R u113 Z2936 113),Z5183⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z6696,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u99 Z2217 99),Z3108,Z5414⟩,⟨⟨Z1374,(R (R (R Z6815 u4 4) u68 68) u83 83),Z1374,Z1374⟩,(R u112 Z2389 112),Z3399,Z5648⟩,⟨⟨(R u96 Z1560 96),(R Z7171 u71 71),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4779,Z5863⟩⟩,⟨⟨⟨Z671,(R Z6396 u18 18),Z671,Z671⟩,(R Z2002 u35 35),Z2986,Z5249⟩,⟨⟨Z1173,(R (R (R (R Z6732 u4 4) u68 68) u71 71) u75 75),Z1173,Z1173⟩,(R u112 Z2280 112),Z3156,Z5502⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z6874 u4 4) u68 68) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2434 112),Z3572,Z5721⟩,⟨⟨(R u96 Z1604 96),(R Z7352 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2748,Z5046,(R (R (R Z5960 u4 4) u68 68) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6140 u71 71),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1653 96),(R (R Z7493 u18 18) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2822,Z5077⟩,⟨⟨Z777,Z6604,Z777,Z777⟩,(R u112 Z2074 112),Z3028,Z5305⟩,⟨⟨Z1255,(R (R (R Z6775 u4 4) u68 68) u75 75),Z1255,Z1255⟩,Z2335,Z3234,Z5548⟩,⟨⟨(R u21 Z1484 21),(R (R Z7057 u71 71) u75 75),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2482 112),Z3826,Z5787⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6272 u75 75),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z7611 u83 83),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2866,Z5143⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6660,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,(R Z2159 u10 10),Z3055,Z5372⟩,⟨⟨(R u74 Z1336 74),(R (R (R Z6798 u4 4) u18 18) u68 68),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u48 Z2360 48),(R u112 (R u96 Z3306 96) 112),Z5579⟩,⟨⟨(R u32 Z1531 32),(R (R Z7106 u71 71) u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2602 113),Z3879,Z5833⟩⟩,⟨⟨⟨Z621,(R Z6332 u118 118),Z621,Z621⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7847 u118 118),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2946,Z5189⟩,⟨⟨Z1133,Z6708,Z1133,Z1133⟩,(R u99 Z2229 99),(R (R (R Z3130 u53 53) u57 57) u189 189),Z5429⟩,⟨⟨Z1383,(R (R Z6832 u4 4) u68 68),Z1383,Z1383⟩,(R u48 Z2405 48),Z3439,Z5668⟩,⟨⟨(R u32 Z1576 32),(R Z7304 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2671,Z4875,Z5867⟩⟩,⟨⟨⟨Z706,(R Z6424 u83 83),Z706,Z706⟩,(R u99 Z2014 99),Z2991,Z5261⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R (R (R Z6737 u4 4) u68 68) u71 71),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2295,Z3165,Z5514⟩,⟨⟨(R u96 Z1445 96),(R (R Z6880 u4 4) u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2457 48),Z3617,Z5731⟩,⟨⟨(R u32 Z1628 32),(R Z7393 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5057,(R (R Z5986 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨Z308,(R (R Z6152 u71 71) u118 118),Z308,Z308⟩,⟨(R u96 Z1657 96),(R Z7518 u18 18),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2831,Z5100⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6612 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3037,Z5312⟩,⟨⟨Z1281,(R (R (R Z6779 u4 4) u18 18) u68 68),Z1281,Z1281⟩,Z2339,Z3250,Z5558⟩,⟨⟨Z1504,(R (R Z7069 u71 71) u83 83),Z1504,Z1504⟩,(R u112 Z2487 112),Z3832,Z5801⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6280 u75 75),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z7631 u83 83),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R Z2892 u118 118),Z5147⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z6672,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,(R u74 Z2178 74),Z3077,Z5387⟩,⟨⟨(R u74 Z1343 74),(R (R (R Z6803 u4 4) u18 18) u68 68),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u112 Z2375 112),Z3333,Z5584⟩,⟨⟨(R u96 Z1546 96),(R Z7126 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 (R u99 Z2613 99) 113),Z3883,Z5847⟩⟩,⟨⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z6348,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,(R u34 Z1930 34),Z2965,Z5221⟩,⟨⟨(R Z1147 u118 118),(R (R (R (R Z6715 u4 4) u6 6) u68 68) u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u48 Z2254 48),Z3143,Z5462⟩,⟨⟨(R Z1408 u83 83),(R (R Z6837 u4 4) u68 68),(R Z1408 u83 83),(R Z1408 u83 83)⟩,(R u48 Z2410 48),Z3455,Z5684⟩,⟨⟨(R u32 Z1580 32),(R (R Z7312 u18 18) u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2675,Z4910,Z5872⟩⟩,⟨⟨⟨Z724,(R Z6440 u83 83),Z724,Z724⟩,(R Z2027 u71 71),Z2995,Z5265⟩,⟨⟨(R u32 Z1210 32),(R (R (R (R Z6743 u4 4) u68 68) u71 71) u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2311,Z3176,Z5526⟩,⟨⟨(R u96 Z1452 96),(R Z6935 u6 6),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2466 48),Z3680,Z5744⟩,⟨⟨(R u32 Z1636 32),(R Z7416 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2787,Z5061,(R (R Z6014 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R Z377 u6 6),(R Z6162 u71 71),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R Z7545 u18 18),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,Z2836,Z5122⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6628,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2115,Z3046,Z5336⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z6786 u4 4) u68 68),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2344,Z3261,Z5565⟩,⟨⟨(R Z1514 u85 85),(R (R (R Z7082 u18 18) u71 71) u83 83),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u113 Z2511 113),Z3861,Z5812⟩⟩,⟨⟨⟨Z522,(R Z6290 u75 75),Z522,Z522⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7711,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2928 113),Z5164⟩,⟨⟨(R Z1041 u68 68),(R Z6684 u118 118),(R Z1041 u68 68),(R Z1041 u68 68)⟩,Z2201,Z3101,Z5405⟩,⟨⟨Z1355,(R (R (R Z6810 u4 4) u68 68) u83 83),Z1355,Z1355⟩,(R u112 Z2385 112),Z3393,Z5606⟩,⟨⟨(R u96 Z1556 96),(R Z7151 u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2646,Z4751,Z5859⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R Z6380 u18 18),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R Z1976 u98 98) u118 118),Z2978,Z5236⟩,⟨⟨(R u21 Z1161 21),(R (R (R Z6723 u4 4) u6 6) u68 68),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u112 Z2269 112),Z3152,Z5484⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z6864 u4 4) u68 68) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2430 112),Z3510,Z5706⟩,⟨⟨(R u96 Z1600 96),(R (R Z7328 u75 75) u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2718 113),Z4968,Z5938⟩⟩,⟨⟨⟨Z738,Z6508,Z738,Z738⟩,(R u48 Z2045 48),Z2999,Z5280⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z6747 u4 4) u68 68) u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2315,Z3184,Z5534⟩,⟨⟨Z1466,(R (R Z6964 u6 6) u83 83),Z1466,Z1466⟩,(R u112 Z2473 112),Z3724,Z5748⟩,⟨⟨(R u96 Z1645 96),Z7440,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2807,Z5065,(R Z6074 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z289,(R (R Z6108 u71 71) u75 75),Z289,Z289⟩,⟨(R u96 Z1650 96),Z7484,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2817,Z5070⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z6528,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,(R u112 Z2067 112),(R (R (R Z3020 u51 51) u57 57) u187 187),Z5302⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z6771 u4 4) u68 68) u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2330,Z3228,Z5540⟩,⟨⟨(R u21 Z1481 21),(R (R Z7053 u71 71) u75 75),(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u112 Z2479 112),Z3762,Z5776⟩⟩,⟨⟨⟨(R Z405 u68 68),(R (R Z6244 u75 75) u83 83),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u99 (R u67 Z1801 67) 99),(R Z7608 u83 83),(R u99 (R u67 Z1801 67) 99),(R u99 (R u67 Z1801 67) 99)⟩,Z2853,Z5140⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6648,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z2136,Z3051,Z5360⟩,⟨⟨Z1314,(R (R Z6792 u4 4) u68 68),Z1314,Z1314⟩,(R u48 Z2350 48),(R u48 (R u32 Z3283 32) 48),Z5574⟩,⟨⟨(R u32 Z1521 32),(R (R Z7099 u71 71) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2552 113),Z3875,Z5828⟩⟩,⟨⟨⟨(R (R Z591 u4 4) u10 10),Z6320,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨Z1911,Z7816,Z1911,Z1911⟩,(R u113 Z2937 113),Z5184⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6698,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2218,Z3109,Z5416⟩,⟨⟨Z1375,(R (R (R Z6816 u4 4) u68 68) u83 83),Z1375,Z1375⟩,(R u48 Z2402 48),Z3433,Z5649⟩,⟨⟨(R u32 Z1573 32),(R (R Z7294 u75 75) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2660,Z4848,Z5864⟩⟩,⟨⟨⟨(R Z694 u10 10),(R Z6400 u18 18),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u99 Z2004 99),Z2988,Z5253⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z6733 u4 4) u68 68) u71 71),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R u112 Z2281 112),Z3157,Z5504⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z6875 u4 4) u68 68) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2435 112),Z3614,Z5723⟩,⟨⟨(R u96 Z1605 96),(R Z7370 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2749,Z5053,(R (R Z5970 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6144 u71 71),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1654 96),(R (R Z7497 u18 18) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2823,Z5083⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6606,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2083,Z3031,Z5306⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R Z6776 u4 4) u68 68) u75 75),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2336,Z3235,Z5553⟩,⟨⟨Z1485,(R (R Z7061 u71 71) u75 75),Z1485,Z1485⟩,(R u112 Z2483 112),Z3829,Z5788⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6274 u75 75) u118 118),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1818,(R (R Z7613 u83 83) u118 118),Z1818,Z1818⟩,Z2873,Z5144⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6664,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,(R u74 Z2166 74),Z3056,Z5376⟩,⟨⟨Z1338,(R (R (R Z6799 u4 4) u18 18) u68 68),Z1338,Z1338⟩,(R u48 Z2361 48),(R u112 (R u96 Z3309 96) 112),Z5580⟩,⟨⟨(R u32 Z1532 32),(R Z7120 u71 71),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2603 113),Z3880,Z5834⟩⟩,⟨⟨⟨Z622,Z6336,Z622,Z622⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7848 u118 118),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2958,Z5203⟩,⟨⟨Z1138,Z6710,Z1138,Z1138⟩,(R Z2238 u75 75),(R (R (R Z3131 u53 53) u57 57) u189 189),Z5430⟩,⟨⟨Z1390,(R (R (R Z6834 u4 4) u68 68) u118 118),Z1390,Z1390⟩,(R u48 Z2407 48),Z3451,Z5669⟩,⟨⟨(R u32 Z1577 32),(R Z7305 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2672,Z4900,Z5869⟩⟩,⟨⟨⟨(R u74 Z714 74),(R Z6428 u83 83),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u99 Z2015 99),Z2992,Z5262⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R (R (R Z6740 u4 4) u68 68) u71 71),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,Z2305,Z3166,Z5519⟩,⟨⟨(R u96 Z1446 96),(R (R Z6882 u4 4) u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2458 48),Z3618,Z5733⟩,⟨⟨(R u32 Z1629 32),(R Z7396 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5058,(R (R Z6000 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨Z309,(R Z6156 u71 71),Z309,Z309⟩,⟨(R u96 Z1658 96),(R Z7520 u18 18),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2833,Z5104⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6616,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3042,Z5330⟩,⟨⟨Z1287,(R (R (R Z6780 u4 4) u68 68) u83 83),Z1287,Z1287⟩,Z2340,Z3252,Z5562⟩,⟨⟨Z1505,(R Z7071 u71 71),Z1505,Z1505⟩,(R u113 Z2506 113),Z3858,Z5803⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6282 u75 75),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1871,Z7705,Z1871,Z1871⟩,(R u113 Z2921 113),Z5152⟩,⟨⟨Z1030,(R Z6676 u118 118),Z1030,Z1030⟩,(R u74 Z2181 74),Z3078,Z5388⟩,⟨⟨(R u74 Z1347 74),(R (R (R Z6804 u4 4) u18 18) u68 68),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2376 112),Z3335,Z5585⟩,⟨⟨(R u96 Z1547 96),(R Z7127 u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 (R u99 Z2615 99) 113),Z3884,Z5848⟩⟩,⟨⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R (R Z6352 u18 18) u83 83),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,Z1954,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5224⟩,⟨⟨Z1148,(R (R (R (R Z6717 u4 4) u6 6) u18 18) u68 68),Z1148,Z1148⟩,(R u48 Z2255 48),Z3145,Z5463⟩,⟨⟨(R (R Z1410 u75 75) u83 83),(R (R Z6838 u4 4) u68 68),(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,(R u48 Z2411 48),Z3456,Z5702⟩,⟨⟨(R u32 Z1581 32),(R (R Z7316 u18 18) u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2676,Z4916,(R Z5883 u71 71)⟩⟩,⟨⟨⟨Z735,(R Z6444 u83 83),Z735,Z735⟩,(R u48 Z2038 48),Z2996,Z5266⟩,⟨⟨(R u32 Z1212 32),(R (R (R Z6744 u4 4) u68 68) u71 71),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2312,Z3180,Z5528⟩,⟨⟨(R u96 Z1456 96),(R Z6945 u6 6),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2467 48),Z3688,Z5745⟩,⟨⟨(R u32 Z1642 32),(R Z7421 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2795,Z5062,(R (R Z6026 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R Z378 u4 4),(R Z6164 u71 71),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u99 Z1796 99),(R (R Z7557 u18 18) u118 118),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2837,Z5127⟩,⟨⟨Z920,Z6632,Z920,Z920⟩,(R (R Z2131 u73 73) u97 97),Z3047,Z5337⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R (R Z6788 u4 4) u68 68) u118 118),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2345,Z3262,Z5569⟩,⟨⟨(R Z1516 u85 85),(R (R Z7084 u18 18) u71 71),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u113 Z2512 113),Z3862,Z5813⟩⟩,⟨⟨⟨Z531,(R Z6292 u75 75),Z531,Z531⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7713 u118 118),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2930 113),Z5167⟩,⟨⟨(R u21 Z1044 21),(R Z6686 u118 118),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2205,Z3103,Z5408⟩,⟨⟨Z1360,(R (R (R Z6811 u4 4) u68 68) u83 83),Z1360,Z1360⟩,(R u112 Z2386 112),Z3394,Z5622⟩,⟨⟨(R u96 Z1557 96),(R Z7154 u71 71),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2647,Z4757,Z5860⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6384 u18 18) u118 118),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1977,Z2979,Z5242⟩,⟨⟨(R u21 Z1163 21),(R (R (R Z6724 u4 4) u6 6) u68 68),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u112 Z2274 112),Z3153,Z5487⟩,⟨⟨(R u32 Z1425 32),(R (R Z6866 u4 4) u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2431 112),Z3536,Z5707⟩,⟨⟨(R u96 Z1601 96),(R (R Z7330 u75 75) u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2719 113),Z5007,Z5942⟩⟩,⟨⟨⟨Z739,Z6512,Z739,Z739⟩,(R u48 Z2048 48),Z3005,Z5284⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z6764 u4 4) u68 68) u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2326,(R Z3208 u118 118),Z5536⟩,⟨⟨(R u21 Z1474 21),(R Z6991 u6 6),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u112 Z2474 112),Z3758,Z5750⟩,⟨⟨(R u96 Z1646 96),Z7442,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5066,(R Z6076 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z293,(R (R Z6120 u71 71) u83 83),Z293,Z293⟩,⟨(R u96 Z1651 96),Z7487,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2818,Z5071⟩,⟨⟨(R Z774 u71 71),Z6532,(R Z774 u71 71),(R Z774 u71 71)⟩,(R u112 Z2070 112),(R (R (R Z3021 u51 51) u57 57) u187 187),Z5303⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z6772 u4 4) u68 68) u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2332,Z3229,Z5541⟩,⟨⟨Z1482,(R (R (R Z7054 u18 18) u71 71) u75 75),Z1482,Z1482⟩,(R u112 Z2480 112),Z3763,Z5779⟩⟩,⟨⟨⟨(R u74 Z498 74),(R Z6264 u75 75),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u99 (R u67 Z1809 67) 99),(R Z7609 u83 83),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,Z2864,Z5141⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6652,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z2142,Z3052,Z5368⟩,⟨⟨(R (R Z1333 u10 10) u18 18),(R (R (R (R Z6793 u4 4) u18 18) u68 68) u83 83),(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,(R u48 Z2351 48),(R u48 (R u32 Z3284 32) 48),Z5576⟩,⟨⟨(R u32 Z1522 32),(R (R Z7100 u71 71) u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2557 113),Z3877,Z5831⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u75 75),Z6324,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R Z1918 u97 97),Z7817,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u113 Z2939 113),Z5185⟩,⟨⟨Z1095,Z6700,Z1095,Z1095⟩,(R u99 Z2223 99),Z3115,Z5423⟩,⟨⟨Z1376,(R (R (R Z6817 u4 4) u68 68) u83 83),Z1376,Z1376⟩,(R u48 Z2403 48),Z3434,Z5658⟩,⟨⟨(R u32 Z1574 32),(R Z7296 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2666,Z4854,Z5865⟩⟩,⟨⟨⟨(R (R Z697 u6 6) u10 10),(R Z6408 u83 83),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,Z2006,Z2989,Z5258⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R (R (R Z6734 u4 4) u18 18) u68 68) u71 71),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u112 Z2286 112),Z3158,Z5505⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z6876 u4 4) u68 68) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2436 112),Z3615,Z5727⟩,⟨⟨(R u96 Z1607 96),(R (R Z7372 u75 75) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2750,Z5055,(R (R (R Z5974 u4 4) u18 18) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6148 u71 71),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1655 96),(R (R Z7500 u18 18) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2828,Z5091⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6608,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2084,Z3032,Z5308⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R Z6777 u4 4) u68 68) u75 75),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2337,Z3236,Z5555⟩,⟨⟨(R u21 Z1486 21),(R (R Z7064 u71 71) u75 75),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2484 112),Z3830,Z5792⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z6276 u75 75) u118 118),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u99 Z1850 99),(R Z7614 u83 83),(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2876,Z5145⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6668,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,(R u74 Z2169 74),Z3066,Z5381⟩,⟨⟨(R u74 Z1341 74),(R (R (R (R Z6801 u4 4) u18 18) u68 68) u118 118),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2362 48),(R u112 (R u96 Z3310 96) 112),Z5581⟩,⟨⟨(R u32 Z1534 32),(R (R Z7123 u71 71) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 (R u99 Z2604 99) 113),Z3881,Z5836⟩⟩,⟨⟨⟨Z628,Z6340,Z628,Z628⟩,(R (R Z1923 u69 69) u97 97),Z2959,Z5211⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z6712,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u48 Z2243 48),Z3133,Z5453⟩,⟨⟨Z1399,(R (R Z6835 u4 4) u68 68),Z1399,Z1399⟩,(R u48 Z2408 48),Z3452,Z5678⟩,⟨⟨(R u32 Z1578 32),(R Z7306 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2673,Z4903,Z5870⟩⟩,⟨⟨⟨(R u74 Z715 74),(R (R Z6432 u83 83) u118 118),(R u74 Z715 74),(R u74 Z715 74)⟩,Z2017,Z2993,Z5263⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z6741 u4 4) u68 68) u71 71),(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,Z2308,Z3167,Z5521⟩,⟨⟨(R u96 Z1450 96),(R (R Z6883 u4 4) u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2461 48),Z3619,Z5738⟩,⟨⟨(R u32 Z1631 32),(R Z7400 u18 18),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5059,(R (R Z6008 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨Z310,(R Z6158 u71 71),Z310,Z310⟩,⟨(R u34 (R u2 Z1725 2) 34),(R Z7521 u18 18),(R u34 (R u2 Z1725 2) 34),(R u34 (R u2 Z1725 2) 34)⟩,Z2834,Z5110⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6620,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3043,Z5332⟩,⟨⟨Z1293,(R (R Z6782 u4 4) u68 68),Z1293,Z1293⟩,Z2341,Z3258,Z5563⟩,⟨⟨Z1511,(R Z7078 u71 71),Z1511,Z1511⟩,(R u113 Z2507 113),Z3859,Z5807⟩⟩,⟨⟨⟨Z518,(R Z6284 u75 75),Z518,Z518⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7707 u118 118),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R u113 Z2924 113),Z5156⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R Z6680 u118 118),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,(R Z2183 u98 98),Z3080,Z5389⟩,⟨⟨(R u74 Z1350 74),(R (R (R Z6805 u4 4) u18 18) u68 68),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2377 112),Z3337,Z5586⟩,⟨⟨(R u96 Z1548 96),(R Z7145 u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2628,Z3885,Z5849⟩⟩,⟨⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6372 u18 18),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,Z1959,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5230⟩,⟨⟨(R u21 Z1149 21),(R (R (R (R Z6718 u4 4) u6 6) u68 68) u83 83),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u48 Z2260 48),Z3147,Z5478⟩,⟨⟨(R (R Z1411 u75 75) u83 83),(R (R Z6859 u4 4) u68 68),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,(R u112 Z2428 112),Z3460,Z5704⟩,⟨⟨(R u32 Z1582 32),(R (R Z7319 u18 18) u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2679,Z4926,Z5930⟩⟩,⟨⟨⟨Z736,(R Z6448 u83 83),Z736,Z736⟩,(R u48 Z2039 48),Z2997,Z5267⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z6745 u4 4) u68 68) u71 71),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2313,Z3181,Z5529⟩,⟨⟨(R u96 Z1457 96),(R (R Z6956 u6 6) u18 18),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2471 48),Z3708,Z5746⟩,⟨⟨(R u96 Z1643 96),Z7437,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2796,Z5063,(R (R Z6028 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z379 u4 4) u6 6),(R Z6166 u71 71),(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u99 Z1797 99),(R Z7563 u18 18),(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2838,Z5133⟩,⟨⟨Z927,(R Z6636 u118 118),Z927,Z927⟩,(R (R Z2133 u73 73) u97 97),Z3048,Z5339⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z6789 u4 4) u68 68),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2346,Z3264,Z5570⟩,⟨⟨(R Z1517 u85 85),(R (R Z7087 u18 18) u71 71),(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u113 Z2515 113),Z3863,Z5814⟩⟩,⟨⟨⟨(R (R Z586 u4 4) u10 10),(R Z6296 u18 18),(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨Z1899,Z7715,Z1899,Z1899⟩,(R u113 Z2933 113),Z5173⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R Z6688 u118 118),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,Z2212,Z3104,Z5410⟩,⟨⟨Z1362,(R (R (R (R Z6813 u4 4) u68 68) u83 83) u118 118),Z1362,Z1362⟩,(R u112 Z2387 112),Z3395,Z5624⟩,⟨⟨(R u96 Z1558 96),(R Z7168 u71 71),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2648,Z4763,Z5861⟩⟩,⟨⟨⟨(R Z668 u69 69),(R Z6388 u18 18),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1980,Z2984,Z5247⟩,⟨⟨(R u21 Z1164 21),(R (R (R Z6728 u4 4) u6 6) u68 68),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2275 112),Z3154,Z5492⟩,⟨⟨(R u32 Z1426 32),(R (R Z6867 u4 4) u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2432 112),Z3564,Z5712⟩,⟨⟨(R u96 Z1602 96),(R (R Z7331 u75 75) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2724 113),Z5020,Z5951⟩⟩,⟨⟨⟨Z741,(R Z6516 u118 118),Z741,Z741⟩,(R u48 Z2050 48),Z3006,Z5287⟩,⟨⟨(R u96 Z1229 96),(R (R (R (R Z6765 u4 4) u18 18) u68 68) u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2327,(R Z3210 u118 118),Z5537⟩,⟨⟨(R u21 Z1475 21),(R Z7013 u6 6),(R u21 Z1475 21),(R u21 Z1475 21)⟩,(R u112 Z2475 112),Z3759,Z5751⟩,⟨⟨(R u96 Z1647 96),Z7443,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5067,(R (R Z6084 u6 6) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17819 ok17819)
