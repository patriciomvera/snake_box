import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39185 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3227955) (lf 1071965570347876372) (lf 2113540)) (node (lf 24741763391493) (lf 1117009266760155220) (lf 115462277578826) (lf 24741763391493)) (node (lf 13691846788) (lf 9371873843126332932172) (lf 13691846788) (lf 13691846788)) (node (lf 6376087583) (lf 82472499068936) (lf 6376087583) (lf 6376087583))) (node (node (lf 95117487743115) (lf 3244399) (lf 111060741341206) (lf 95117487743115)) (node (lf 846773498580074636) (lf 6420169582758764707864) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679563) (lf 88520215904270) (lf 1679563) (lf 1679563)) (node (lf 131956832010408) (lf 76968632680460) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 29138736029701) (lf 900809545872900120) (lf 7748380198661611896868) (lf 29138736029701)) (node (lf 103366442524836) (lf 9371765730346996776988) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948497) (lf 909817289648668705) (lf 16174948497) (lf 16174948497)) (node (lf 1693423836756607064) (lf 693632409685622798) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 120407194820755) (lf 900815593925050414) (lf 9003083055948826001446) (lf 120407194820755)) (node (lf 4094009373) (lf 8043618178033072422952) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 141300532723782) (lf 14564384981) (lf 14564384981)) (node (lf 3326217) (lf 8781559984283183562766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 999444) (lf 11074084997)) (node (lf 1368103) (lf 5829855753602429288464) (lf 1368103) (lf 1368103)) (node (lf 126458200178887) (lf 9372081032898448162936) (lf 126458200178887) (lf 126458200178887)) (node (lf 17114587295) (lf 738665113867026440) (lf 17114587295) (lf 17114587295))) (node (node (lf 1171471) (lf 3473785) (lf 7748371185964799000602) (lf 1171471)) (node (lf 105015105872015) (lf 7822131139562495524888) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 141297310679060) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 6125012663782550487052) (lf 1957999) (lf 1957999))) (node (node (lf 1252047977422454807) (lf 927831143905607708) (lf 1098968476816916516) (lf 1252047977422454807)) (node (lf 104465954168982) (lf 9372026939125384740892) (lf 104465954168982) (lf 104465954168982)) (node (lf 1089988771796639890) (lf 141298384584742) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1702429936633724986) (lf 82472901722126) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 51131384569883) (lf 981883685752750132) (lf 13288128554) (lf 51131384569883)) (node (lf 4228341791) (lf 9371765740242601426990) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905995) (lf 17248927854) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211543) (lf 1071939182068416532) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205152083657170948) (lf 3490125) (lf 9002749780780306956310) (lf 9740205152083657170948)) (node (lf 89462576903014139050622984) (lf 7895909104260166680592) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1712329) (lf 1157540562082611208) (lf 1712329) (lf 1712329)) (node (lf 1810649) (lf 74774978314248) (lf 1810649) (lf 1810649))) (node (node (lf 113811198697611) (lf 3359103) (lf 1071941381091835930) (lf 113811198697611)) (node (lf 3288670225) (lf 9371864807339775852568) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 1157515274254319638) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855513644349823500462) (lf 7305658327697637818380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13745439023113) (lf 981874339568369694) (lf 945846089889234980) (lf 13745439023113)) (node (lf 12416639145) (lf 7822203200455068467230) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 108860308766762) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140754602934462) (lf 7453223274187839537166) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 52231030431771) (lf 900822190994817082) (lf 999466) (lf 52231030431771)) (node (lf 17114325167) (lf 9372080992216517935150) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867210) (lf 76974940848136) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408159) (lf 909817289648668692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10403029131) (lf 3359067) (lf 1071939182068580374) (lf 10403029131)) (node (lf 6789194545579406164104) (lf 7600833256674315042832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314768011) (lf 1157533965281181708) (lf 129207314768011) (lf 129207314768011)) (node (lf 133056612319394) (lf 9002956938666584981512) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 114908697059469) (lf 927831143100301328) (lf 9002920919765170602010) (lf 114908697059469)) (node (lf 168228903354419) (lf 9150296715071022415900) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465169) (lf 84671052791834) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 1098955282677383180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 1144006675268616232) (lf 1071947978161668134) (lf 50031738724379)) (node (lf 67623924949035) (lf 9371783745845017919518) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191327264458147414166) (lf 141300800766002) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 1071934784022069262) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 1117002669690388552) (lf 15972810802) (lf 8191210140627843104918)) (node (lf 1548465) (lf 9372062982216054931510) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 74769609424904) (lf 8389369885) (lf 8389369885)) (node (lf 3522857) (lf 108856349114388) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 945866977925742612) (lf 1204363)) (node (lf 2751766533) (lf 1080981569252753494) (lf 134153975529546) (lf 2751766533)) (node (lf 47834058006599) (lf 9372081008709192351820) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 693629112761401352) (lf 8523604047) (lf 8523604047))) (node (node (lf 95118293082253) (lf 3375473) (lf 945838393307840534) (lf 95118293082253)) (node (lf 61026184060967) (lf 7600761203478323494936) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712333) (lf 909805195020738574) (lf 1712333) (lf 1712333)) (node (lf 1925323) (lf 1098955282677137420) (lf 1925323) (lf 1925323))) (node (node (lf 46731190509573) (lf 981874339165716504) (lf 747687706284572708) (lf 46731190509573)) (node (lf 134153036538020) (lf 8855274910680699322396) (lf 134153036538020) (lf 134153036538020)) (node (lf 185823237144659) (lf 945846090358997028) (lf 185823237144659) (lf 185823237144659)) (node (lf 13872528070710125068344) (lf 891790796242714638) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 6862900449933387776138) (lf 981880387217866798) (lf 11141070886) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 8855220876281263800364) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1157555959674814538) (lf 14564368585) (lf 14564368585)) (node (lf 3244303) (lf 8781596013080202592270) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3342663) (lf 7453178242589612261398) (lf 1351813)) (node (lf 161631833489447) (lf 6641512492847125954576) (lf 161631833489447) (lf 161631833489447)) (node (lf 1477229061658452038) (lf 725157614459142152) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 778273) (lf 7453232278088559411208) (lf 778273) (lf 778273))) (node (node (lf 43433863667727) (lf 3219847) (lf 747682203357724698) (lf 43433863667727)) (node (lf 1071961176731410598) (lf 9297870665461944008728) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100949364644900102929465358) (lf 90168610816020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 84671790792716) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615582834835) (lf 1116982328255512604) (lf 7748524313849688014884) (lf 100615582834835)) (node (lf 1515577) (lf 7379454321087469649950) (lf 1515577) (lf 1515577)) (node (lf 48933972369429) (lf 891803996489564198) (lf 48933972369429) (lf 48933972369429)) (node (lf 114852675792889672658288700) (lf 693632410759413774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 1144013272338382900) (lf 1098989367538040874) (lf 85837127663781805736230924)) (node (lf 8523341879) (lf 9297996778346138517550) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 141303619731572) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 738675003700232212) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001325701) (lf 3162451) (lf 747680004871340054) (lf 92919001325701)) (node (lf 92919941079177) (lf 6420178585559972954128) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646729) (lf 639588115115261964) (lf 1646729) (lf 1646729)) (node (lf 1777873) (lf 1071931485487251464) (lf 1777873) (lf 1777873))) (node (node (lf 927837190414786698) (lf 3506559) (lf 891797393312727066) (lf 927837190414786698)) (node (lf 11879702697) (lf 6198817663272125448220) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 891795194289332246) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 747674512145039372) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 810740302842593320) (lf 1098968477220110372) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 7379508364282998194206) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 115459526115370) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056893) (lf 90169483231246) (lf 1056893) (lf 1056893))) (node (node (lf 87421577519247) (lf 963872585778118714) (lf 1098987168514752562) (lf 87421577519247)) (node (lf 516129) (lf 9371864822732938641460) (lf 516129) (lf 516129)) (node (lf 990912328639266970) (lf 6124958618387998687240) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522847) (lf 11006148628) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624369291) (lf 3318163) (lf 891795194289471510) (lf 13624369291)) (node (lf 163831125229611) (lf 7600878292670588829712) (lf 163831125229611) (lf 163831125229611)) (node (lf 1053962173263995018) (lf 1071933684510367756) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1892551) (lf 130851011411976) (lf 1892551) (lf 1892551))) (node (node (lf 114908697043081) (lf 1080953530431176720) (lf 9002956948562189631514) (lf 114908697043081)) (node (lf 31339638579237) (lf 8043537106642709839900) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 1157536165243994138) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 7748524300655548481548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1270064576834273307) (lf 837764099630121004) (lf 7453376409769309945894) (lf 1270064576834273307)) (node (lf 12752224443) (lf 7896134291938117009438) (lf 12752224443) (lf 12752224443)) (node (lf 999917328870719638) (lf 8187691041) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326211) (lf 891790796242960398) (lf 3326211) (lf 3326211))) (node (node (lf 270367) (lf 1080976071694614604) (lf 999474) (lf 270367)) (node (lf 1515681) (lf 9371864826031473524794) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 945830694041583624) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 134148203560980) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1071972167417741332) (lf 1089541)) (node (lf 3557072901) (lf 1080983768276009050) (lf 1071972168223277138) (lf 3557072901)) (node (lf 179226167279687) (lf 9372026969911710318676) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 738665108498317320) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479093893) (lf 3482023) (lf 134150485868566) (lf 112710479093893)) (node (lf 34637770743823) (lf 9371648634557661675544) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832738445) (lf 1071945231530573838) (lf 14832738445) (lf 14832738445)) (node (lf 16980517037) (lf 6124994649384040972300) (lf 16980517037) (lf 16980517037))) (node (node (lf 10182981059645284720644) (lf 734173611149213724) (lf 945846087204552740) (lf 10182981059645284720644)) (node (lf 34638307680295) (lf 7600977378459460927516) (lf 34638307680295) (lf 34638307680295)) (node (lf 133605092925651) (lf 1157559255659610148) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153058410180837560) (lf 9529622542) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 8043618171440365453450) (lf 1144009973803499566) (lf 130849266090026) (lf 8043618171440365453450)) (node (lf 12685058205) (lf 7600977387255553949740) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 13557309514) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 130851414065166) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134925950981) (lf 3539273) (lf 693636814174634006) (lf 40134925950981)) (node (lf 1035927981128999074) (lf 7822104113566684741648) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14564270279) (lf 725162012505718792) (lf 14564270279) (lf 14564270279)) (node (lf 729121) (lf 91268592222216) (lf 729121) (lf 729121))) (node (node (lf 1216014783430770703) (lf 3342715) (lf 7748380193164053757978) (lf 1216014783430770703)) (node (lf 1071961176664227982) (lf 7379481339386699038744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858300559) (lf 111055640731668) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735759) (lf 738667308058443788) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615985488019) (lf 783715955963707422) (lf 891802894360690724) (lf 100615985488019)) (node (lf 8120639543) (lf 9297915704756752678942) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230484) (lf 1157536166049300518) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16980549821) (lf 7748326143371455447054) (lf 16980549821) (lf 16980549821))) (node (node (lf 990879889489084556) (lf 927841589735833654) (lf 1098993765584617514) (lf 990879889489084556)) (node (lf 12819325111) (lf 7896134300734210031662) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 5239505895649074839560) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244315) (lf 1071941381091704852) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261177481) (lf 3293523) (lf 8781397859094644441110) (lf 110512261177481)) (node (lf 12416524455) (lf 7526983229984559317008) (lf 12416524455) (lf 12416524455)) (node (lf 50033081294923) (lf 1157507577001721868) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 7453376393276635529224) (lf 1712289) (lf 1712289))) (node (node (lf 9346855575561) (lf 756694357259911184) (lf 1098962979258777626) (lf 9346855575561)) (node (lf 11879686289) (lf 6862900449926877265948) (lf 11879686289) (lf 11879686289)) (node (lf 8781587041621250719886) (lf 1157559254720086038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974511) (lf 945832893065019404) (lf 1974511) (lf 1974511))) (node (node (lf 828750302635278472) (lf 918826693899681832) (lf 909818389160345638) (lf 828750302635278472)) (node (lf 16711622809) (lf 6863008537417445982238) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 344097) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105597) (lf 7453232281387094294542) (lf 2105597) (lf 2105597))) (node (node (lf 122606218076303) (lf 1135009371618508858) (lf 1071967769371164722) (lf 122606218076303)) (node (lf 401441) (lf 9297996782744185028662) (lf 401441) (lf 401441)) (node (lf 6241869901) (lf 7453124191697502322696) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 891803990382395412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42333143965709) (lf 3473761) (lf 1098960780235522070) (lf 42333143965709)) (node (lf 24741897609229) (lf 7600977371862391160848) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688525) (lf 88520215658510) (lf 51132458688525) (lf 51132458688525)) (node (lf 15503777959) (lf 6051171644292049518604) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252833928) (lf 734172511369134104) (lf 1071941381897699354) (lf 7674638256168252833928)) (node (lf 29140480991253) (lf 9297933718055750565916) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 10805788698) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 7748542315054057996300) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102815008792731) (lf 981879287706239020) (lf 891803993872318502) (lf 102815008792731)) (node (lf 12752216218) (lf 8855419026968287068190) (lf 12752216218) (lf 12752216218)) (node (lf 8120901719) (lf 1157536168196784198) (lf 8120901719) (lf 8120901719)) (node (lf 3482023) (lf 1098956382189010958) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 963883580894396494) (lf 115462009143366) (lf 1319071)) (node (lf 2105505) (lf 8043735281518988918842) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 6051207670890045292552) (lf 16980353229) (lf 16980353229)) (node (lf 3506477) (lf 111055640870932) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1409392645) (lf 3506497) (lf 1099009158747635732) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 1144046257687216240) (lf 15972909166) (lf 6641602578041397330052)) (node (lf 1035945575865450695) (lf 9372026973210245202010) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 17114587351) (lf 7748371176069194350600) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 738675004102967322) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 6641539518842936737816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139655) (lf 17248141326) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573144236) (lf 8781325796003048243212) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 47830836387863) (lf 819744752848519196) (lf 891802890870865956) (lf 47830836387863)) (node (lf 101717107859607) (lf 8855419025868775440412) (lf 101717107859607) (lf 101717107859607)) (node (lf 133604958691475) (lf 90168141053985) (lf 133604958691475) (lf 133604958691475)) (node (lf 69827243499579) (lf 675618012786769934) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025429) (lf 918833290969448500) (lf 909835981346619434) (lf 33537051025429)) (node (lf 16980091037) (lf 9372026947921477763116) (lf 16980091037) (lf 16980091037)) (node (lf 51133398278219) (lf 17248698450) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522833) (lf 738672804676943892) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926082057) (lf 3293515) (lf 7305649325995941199894) (lf 40134926082057)) (node (lf 31338833174565) (lf 5829873768000938803216) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 1157533965012746248) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827033) (lf 945830694041763848) (lf 1827033) (lf 1827033))) (node (node (lf 96217938927759) (lf 3441021) (lf 84665751126042) (lf 96217938927759)) (node (lf 3288719377) (lf 7896026202248525037592) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1318932) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 90169349013516) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 963870386017198226) (lf 900809546275553310) (lf 111061680865316) (lf 963870386017198226)) (node (lf 3825541145) (lf 8043555122140730982430) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206611) (lf 17248337958) (lf 134705007206611) (lf 134705007206611)) (node (lf 115457138711704186097745982) (lf 6125057700878335901710) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 1080963977066709046) (lf 15972810794) (lf 1302559)) (node (lf 12819292335) (lf 9371873826633658515502) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 630578717978099720) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391773) (lf 747687700647411732) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294115631236) (lf 3473749) (lf 82466727870486) (lf 900812294115631236)) (node (lf 12416524453) (lf 8043492064049366286352) (lf 12416524453) (lf 12416524453)) (node (lf 120410416455883) (lf 88520081621004) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892515) (lf 7748542312855034740744) (lf 1892515) (lf 1892515))) (node (node (lf 82209907429036952849072140) (lf 819744752043212816) (lf 7748524308352129875994) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 7822131141761518780444) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 738675003700289562) (lf 1712209) (lf 1712209)) (node (lf 16376553682) (lf 891789696731332620) (lf 16376553682) (lf 16376553682))) (node (node (lf 972878685320454280) (lf 981877088682983464) (lf 91267652730918) (lf 972878685320454280)) (node (lf 34638576115755) (lf 8043618172535514284062) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631447) (lf 17247977514) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195139) (lf 747675611656667150) (lf 3195139) (lf 3195139))) (node (node (lf 122608365592727) (lf 954873083104755784) (lf 1071972167417741362) (lf 122608365592727)) (node (lf 1564849) (lf 9371873831031705026614) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 639585922064695304) (lf 8389369941) (lf 8389369941)) (node (lf 3326247) (lf 1098969576328445972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887797112474236461060) (lf 3391845) (lf 108861718052886) (lf 9887797112474236461060)) (node (lf 11879686285) (lf 9372080975723843518480) (lf 11879686285) (lf 11879686285)) (node (lf 1495245659191222284) (lf 747686058359308302) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16174882985) (lf 675616911396077580) (lf 16174882985) (lf 16174882985))) (node (node (lf 115459056910483) (lf 783715955561054232) (lf 747687700915863588) (lf 115459056910483)) (node (lf 64324987297813) (lf 6862999529118679597084) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 141297579933722) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863540) (lf 115458116829196) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 102814874558603) (lf 1144008874291871788) (lf 909818392381833254) (lf 102814874558603)) (node (lf 8389107771) (lf 9372026940224896368670) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 1157559257941311558) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 8781541969884674048014) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 1144027565989544014) (lf 134153707094086) (lf 1351843)) (node (lf 14295834757) (lf 9371927876426256826426) (lf 14295834757) (lf 14295834757)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911)) (node (lf 3506479) (lf 409620) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 1138821) (lf 3277107) (lf 1098987168514752532) (lf 1138821)) (node (lf 3020234789) (lf 1135023665269669972) (lf 945866980610162762) (lf 3020234789)) (node (lf 14228717700) (lf 9371927886321861476428) (lf 14228717700) (lf 14228717700)) (node (lf 6376054863) (lf 675614719083724808) (lf 6376054863) (lf 6376054863))) (node (node (lf 112709673787531) (lf 3285391) (lf 909809596288811030) (lf 112709673787531)) (node (lf 1433647) (lf 6862891440528599253016) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 891790796242821134) (lf 13758980237) (lf 13758980237)) (node (lf 136354878521512) (lf 76969169551372) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 46730922074117) (lf 927831143637172248) (lf 8781397866791225835556) (lf 46730922074117)) (node (lf 1098981675520925860) (lf 7527109337371195686940) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8855378520966094717072) (lf 909817295487451172) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1693423836756607032) (lf 738668406630416398) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 102815008776331) (lf 927837191689322542) (lf 130853024677926) (lf 102815008776331)) (node (lf 8389107757) (lf 9372026945722454507560) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 945866977925742625) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 9002920913168100835342) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122437) (lf 3227975) (lf 6125012669280108625942) (lf 1122437)) (node (lf 30239724216359) (lf 6198790635077291409424) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 88520082333708) (lf 1646665) (lf 1646665)) (node (lf 9371950412022486253726) (lf 747672307753074696) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 25840603766799) (lf 3506553) (lf 9002749782979330211866) (lf 25840603766799)) (node (lf 131403384938639) (lf 8043492068447412797464) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534031) (lf 88521021014036) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574799) (lf 693631311247785996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1252047979033067543) (lf 954852741669879836) (lf 11006263332) (lf 1252047979033067543)) (node (lf 101167352037526) (lf 9372080982320913285148) (lf 101167352037526) (lf 101167352037526)) (node (lf 1089990970819895442) (lf 91262820859937) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2072701) (lf 675618017618608142) (lf 2072701) (lf 2072701))) (node (node (lf 85835946946058649289785356) (lf 1080962877555081268) (lf 108859839004714) (lf 85835946946058649289785356)) (node (lf 8523341883) (lf 7600896323561772761134) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 141303217078382) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 1098960780235292692) (lf 3277079) (lf 3277079)))) (node (node (node (lf 84122371432581) (lf 3359055) (lf 90170020102166) (lf 84122371432581)) (node (lf 10920724719606218145800) (lf 8043483056850111528976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399305) (lf 1157555955245629448) (lf 14027399305) (lf 14027399305)) (node (lf 1810641) (lf 891787497708077064) (lf 1810641) (lf 1810641))) (node (node (lf 113811198828687) (lf 3383707) (lf 1098962979258712090) (lf 113811198828687)) (node (lf 7583703081) (lf 8043744270026546003992) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 1157516373765963798) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762365821102) (lf 7748380185467472363532) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 31337759301653) (lf 1080953531370700830) (lf 130852890460196) (lf 31337759301653)) (node (lf 12416639129) (lf 9297942726354516951070) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 141300532297770) (lf 1761367) (lf 1761367)) (node (lf 1153061708313116862) (lf 7748371179367729233934) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 86441664369572614550798358) (lf 918836589504331834) (lf 909835981346619442) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 7896026217641687826484) (lf 17114325151) (lf 17114325151)) (node (lf 8191345281055680184474) (lf 639585915219591176) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440927) (lf 945846087204503572) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13624254603) (lf 3473755) (lf 1098960780235456534) (lf 13624254603)) (node (lf 32438747504683) (lf 7895981161854204739600) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398221003) (lf 909815644810723340) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 958501) (lf 115457848393736) (lf 958501) (lf 958501))) (node (node (lf 97316511015049) (lf 954852740864573456) (lf 111061009776666) (lf 97316511015049)) (node (lf 168229171789875) (lf 9297870667660967264284) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448841) (lf 141297579343898) (lf 5436448841) (lf 5436448841)) (node (lf 8121131061) (lf 9395650572) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738740763) (lf 783720904101576748) (lf 1098969576328544294) (lf 50031738740763)) (node (lf 67623924949019) (lf 7600977379558972555294) (lf 67623924949019) (lf 67623924949019)) (node (lf 999917878962176150) (lf 141303619682354) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3285391) (lf 1098956382188945422) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104910) (lf 1135017068199903304) (lf 130850071887922) (lf 8191210140627843104910)) (node (lf 1548449) (lf 9372080996614564446262) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 74770146295816) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 111055640805396) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 1098989367538040852) (lf 1335435)) (node (lf 29140078338053) (lf 1117010366271782998) (lf 1098989367941038154) (lf 29140078338053)) (node (lf 1468220762757857351) (lf 9371927887421373104206) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 84671522357256) (lf 6375989279) (lf 6375989279))) (node (node (lf 112710479126669) (lf 3408241) (lf 9003083047152732979222) (lf 112710479126669)) (node (lf 34637770743847) (lf 7895909108658213191704) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432077) (lf 1157536164438687758) (lf 14027432077) (lf 14027432077)) (node (lf 16040943819) (lf 9395404812) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 1080953530968047640) (lf 90163309264932) (lf 46732801187861)) (node (lf 1098981675520925860) (lf 9150422815860589019164) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505580115) (lf 1071946878649925665) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712114393) (lf 909805195020632078) (lf 16712114393) (lf 16712114393))) (node (node (lf 8043492070650799079562) (lf 1080959579020197934) (lf 108856349179946) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 9371729710346070769708) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 1098989367538040865) (lf 16711885013) (lf 16711885013)) (node (lf 3260687) (lf 115458251046926) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122313) (lf 3424585) (lf 7748326147769501958166) (lf 1122313)) (node (lf 161631833538599) (lf 6862873421732043227152) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101460473106039095304) (lf 1157503178686709768) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 761937) (lf 7748380183268449107976) (lf 761937) (lf 761937))) (node (node (lf 1215997190170869775) (lf 3244411) (lf 747682203894595610) (lf 1215997190170869775)) (node (lf 1071953480082833550) (lf 9371657641756916432920) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644900102929432590) (lf 10804871188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648379043718479918) (lf 693631316616495116) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 100615985504407) (lf 1134996726765027356) (lf 8781541981979301953572) (lf 100615985504407)) (node (lf 3825655861) (lf 7600815249972386922526) (lf 3825655861) (lf 3825655861)) (node (lf 51132995624981) (lf 1157533967026012198) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227422780) (lf 693632411296284686) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914386186381) (lf 837769597188259894) (lf 13556596778) (lf 103914386186381)) (node (lf 4228243487) (lf 9371783754641110941742) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 1319034) (lf 67626072694811) (lf 67626072694811)) (node (lf 3424537) (lf 747682203089190932) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187370117) (lf 3195219) (lf 7305658333195195957270) (lf 110511187370117)) (node (lf 11342766245) (lf 6641539514444890226704) (lf 11342766245) (lf 11342766245)) (node (lf 14027399305) (lf 725157614727577612) (lf 14027399305) (lf 14027399305)) (node (lf 2105561) (lf 1098953083654127624) (lf 2105561) (lf 2105561))) (node (node (lf 927837191354318991) (lf 3539327) (lf 909811792090644506) (lf 927837191354318991)) (node (lf 11879702673) (lf 6346391615862070296604) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491791) (lf 909809593067249686) (lf 131406606491791) (lf 131406606491791)) (node (lf 1657395039200722992) (lf 76969169731596) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 84628054252200188107194376) (lf 819747502097350696) (lf 11006853156) (lf 84628054252200188107194376)) (node (lf 16711622837) (lf 7600869293167915466782) (lf 16711622837) (lf 16711622837)) (node (lf 52232641372183) (lf 130852689133610) (lf 52232641372183) (lf 52232641372183)) (node (lf 1056889) (lf 738668412401909774) (lf 1056889) (lf 1056889))) (node (node (lf 105014032031895) (lf 981886984287633466) (lf 13288128562) (lf 105014032031895)) (node (lf 499745) (lf 9372026952319524274228) (lf 499745) (lf 499745)) (node (lf 999919527894007962) (lf 639585916695986184) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178789) (lf 90168141053972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 909811796654784651) (lf 3375457) (lf 909809593067388950) (lf 909811796654784651)) (node (lf 1417261) (lf 9371765723749927010320) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212746) (lf 1157559254048997388) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1892519) (lf 1071931486293049352) (lf 1892519) (lf 1892519))) (node (node (lf 114910844559497) (lf 1116982327450206224) (lf 115459056353306) (lf 114910844559497)) (node (lf 64325255864371) (lf 6862963500321660567580) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 1157540563290570778) (lf 5436416017) (lf 5436416017)) (node (lf 7852433461) (lf 9002902897670079692812) (lf 7852433461) (lf 7852433461))) (node (node (lf 1270064576834289691) (lf 900814494413422636) (lf 7748524314949199642662) (lf 1270064576834289691)) (node (lf 104466222637210) (lf 8855364983772758523934) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777753) (lf 17247977522) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 909805195020877838) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 1117004868713644108) (lf 7748542346939895201862) (lf 270365)) (node (lf 2105529) (lf 8043708259921224646714) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 1098953083653881864) (lf 14832804045) (lf 14832804045)) (node (lf 3326251) (lf 344084) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 1098993765584617492) (lf 872488965)) (node (lf 10773132750418941878276) (lf 1117012565295038554) (lf 134154512400466) (lf 10773132750418941878276)) (node (lf 179226167328839) (lf 9372081013107238862932) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587355) (lf 738665109035188232) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552966797) (lf 3506545) (lf 1098960780638715926) (lf 112711552966797)) (node (lf 61027123585067) (lf 6198817661073102192664) (lf 61027123585067) (lf 61027123585067)) (node (lf 1679501) (lf 1157555955648282638) (lf 1679501) (lf 1679501)) (node (lf 16174915757) (lf 675616913275142156) (lf 16174915757) (lf 16174915757))) (node (node (lf 10182981059645553156100) (lf 756694358065217564) (lf 1071946878649974820) (lf 10182981059645553156100)) (node (lf 30239992635415) (lf 8043699236229295472668) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211795902611) (lf 11006148641) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827377979483) (lf 5682272792713718054926) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618172539877081226) (lf 819754099167117364) (lf 134148203626538) (lf 8043618172539877081226)) (node (lf 16980091061) (lf 8855364991469339918380) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 17248632906) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 1071934784827932686) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666230281) (lf 3195211) (lf 6125057705276382412822) (lf 22541666230281)) (node (lf 1035927981531652258) (lf 7895891089861657165840) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646791) (lf 1157516372826439688) (lf 1646791) (lf 1646791)) (node (lf 663585) (lf 747672313121783816) (lf 663585) (lf 663585))) (node (node (lf 87420906365067) (lf 3375485) (lf 8781397861293667696666) (lf 87420906365067)) (node (lf 1450033) (lf 7600842268271616311320) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 111061479538708) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735727) (lf 7305649320498383061004) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782210711) (lf 810737553727979550) (lf 7748542328248197529636) (lf 118209782210711)) (node (lf 3825639465) (lf 6862963501421172195358) (lf 3825639465) (lf 3825639465)) (node (lf 14564368595) (lf 1071947981584711718) (lf 14564368595) (lf 14564368595)) (node (lf 1153060609204125884) (lf 8781343811501069385742) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 990895282853224602) (lf 954863187500105782) (lf 14093533226) (lf 990895282853224602)) (node (lf 12819325103) (lf 8043708253324154880046) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 630578715964833800) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277083) (lf 1098962979258581012) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261243017) (lf 3342675) (lf 9002758787979561713686) (lf 110512261243017)) (node (lf 11342766217) (lf 7600770206279531741200) (lf 11342766217) (lf 11342766217)) (node (lf 181424653697099) (lf 738667307118895116) (lf 181424653697099) (lf 181424653697099)) (node (lf 9445732885817342951584) (lf 8781541966586139164680) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175854093) (lf 774708755769425936) (lf 10335174682) (lf 26939175854093)) (node (lf 16174686381) (lf 7379409283991684235292) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297806) (lf 10805755926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 1098955282677317644) (lf 16175194321) (lf 16175194321))) (node (node (lf 972865490711134344) (lf 927833893154439208) (lf 945847186716180518) (lf 972865490711134344)) (node (lf 1531963) (lf 7600878300367170224158) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 1318954) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105593) (lf 7748380186566983991310) (lf 2105593) (lf 2105593))) (node (node (lf 122608365592731) (lf 1144016570873266234) (lf 1098989367538040882) (lf 122608365592731)) (node (lf 96718788214909369626001440) (lf 9371783759039157452854) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 8781289765007005958152) (lf 8389369947) (lf 8389369947)) (node (lf 3227943) (lf 909818389160312852) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217707533) (lf 3490145) (lf 10066739222) (lf 42334217707533)) (node (lf 11068316686594672508940) (lf 7896125277042280857616) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1495245659191222346) (lf 141296773791758) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 15503794345) (lf 7305550241306580729868) (lf 15503794345) (lf 15503794345))) (node (node (lf 10403111059) (lf 734173610880778264) (lf 134150754304026) (lf 10403111059)) (node (lf 64324987412517) (lf 7600842270470639566876) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 17248239642) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 9002920912068589207564) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407194837147) (lf 1080958479508570156) (lf 7748542329347709157414) (lf 120407194837147)) (node (lf 4094124085) (lf 9150566932148176764958) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 1071965570347876385) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 9529868302) (lf 3514795) (lf 3514795))) (node (node (lf 1319069) (lf 981897979403911246) (lf 945864781586907206) (lf 1319069)) (node (lf 9445588753034933305504) (lf 8855419042361449857082) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 6124994647185017716744) (lf 14832738461) (lf 14832738461)) (node (lf 3522861) (lf 115454224252948) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 2483134469) (lf 3522881) (lf 15972810772) (lf 2483134469)) (node (lf 774711505958748292) (lf 1135043456478969976) (lf 16375562356) (lf 774711505958748292)) (node (lf 117661570236615) (lf 9372081016405773746266) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038111) (lf 8781388844198808289288) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 738675004639838234) (lf 7527046286980976582794)) (node (lf 91277957943850287122137102) (lf 6862900447727854010392) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523139599) (lf 88520216494094) (lf 44535523139599) (lf 44535523139599)) (node (lf 131957100478636) (lf 9002686724887965515788) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 47832447000599) (lf 837759151358033948) (lf 909817289648783396) (lf 47832447000599)) (node (lf 105015642742935) (lf 9150566931048665137180) (lf 105015642742935) (lf 105015642742935)) (node (lf 133605361377491) (lf 90170759004196) (lf 133605361377491) (lf 133605361377491)) (node (lf 1702429936701104218) (lf 7305586271203111387150) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 51129237069845) (lf 927840490224205876) (lf 945864778902454314) (lf 51129237069845)) (node (lf 1564735) (lf 9372080991117006307372) (lf 1564735) (lf 1564735)) (node (lf 67626206978131) (lf 115456908869665) (lf 67626206978131) (lf 67626206978131)) (node (lf 3178773) (lf 747680004065902612) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061028098951421956) (lf 3342667) (lf 7453223278585886048278) (lf 9740061028098951421956)) (node (lf 22542605918217) (lf 6420169578360718196752) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270279) (lf 1157536164036034568) (lf 14564270279) (lf 14564270279)) (node (lf 1827025) (lf 1071931485487185928) (lf 1827025) (lf 1827025))) (node (node (lf 113810124972175) (lf 3473789) (lf 891797393312661530) (lf 113810124972175)) (node (lf 7583703087) (lf 9371765728147973521432) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717255) (lf 10805526548) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 738667312890281996) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 963870386419859607) (lf 918823944785068062) (lf 909817292870205476) (lf 963870386419859607)) (node (lf 8120639529) (lf 6641611579735509680158) (lf 8120639529) (lf 8120639529)) (node (lf 16443416787) (lf 141298385240102) (lf 16443416787) (lf 16443416787)) (node (lf 14093889002892771967038) (lf 738668407033200654) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 17044242358287) (lf 1116992774085738550) (lf 130850071887914) (lf 17044242358287)) (node (lf 12819292319) (lf 8855419035764380090414) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 7305541231908302716936) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 90162772344852) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652502148) (lf 3539285) (lf 891795194289405974) (lf 900812294652502148)) (node (lf 11342749833) (lf 9297870661063897497616) (lf 11342749833) (lf 11342749833)) (node (lf 113813212455051) (lf 141296639754252) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990891) (lf 8781559980984648679432) (lf 1990891) (lf 1990891))) (node (node (lf 82209907429036952849072136) (lf 837759150552727568) (lf 9002902905366661087258) (lf 82209907429036952849072136)) (node (lf 8855234388183685070992) (lf 7895918118056491204636) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465229) (lf 738678859909857306) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 909804095509250060) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1080956280485314600) (lf 891803990382493734) (lf 1269787)) (node (lf 34638576050203) (lf 8855274911780210950174) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 108856349179937) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 78068681359374) (lf 3219847) (lf 3219847))) (node (node (lf 122608365592719) (lf 963880282359513160) (lf 14093533234) (lf 122608365592719)) (node (lf 1564833) (lf 9371900852629469298742) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 675614712372822024) (lf 6241820701) (lf 6241820701)) (node (lf 3408169) (lf 11140382740) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9887797121270329483268) (lf 3424613) (lf 891795197779296278) (lf 9887797121270329483268)) (node (lf 12684992677) (lf 5829873772398985314328) (lf 12684992677) (lf 12684992677)) (node (lf 14027432139) (lf 1157516373229092878) (lf 14027432139) (lf 14027432139)) (node (lf 16711753897) (lf 693631310173995020) (lf 16711753897) (lf 16711753897))) (node (node (lf 15944596496389) (lf 810737553325326360) (lf 747687701452734500) (lf 15944596496389)) (node (lf 93091568025198314593337364) (lf 8043591149838238384156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432081) (lf 90163309215777) (lf 14027432081) (lf 14027432081)) (node (lf 1117027414004367540) (lf 945832895749701644) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 120407060603019) (lf 810743601377476654) (lf 8781596026274342125606) (lf 120407060603019)) (node (lf 4094074925) (lf 9372080983420424912926) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 13288874054) (lf 8120901705) (lf 8120901705)) (node (lf 3211529) (lf 108861181181966) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 963886879429279828) (lf 1098987168917782598) (lf 1368227)) (node (lf 14295867525) (lf 9372026955618059157562) (lf 14295867525) (lf 14295867525)) (node (lf 6376087639) (lf 7453160220494521352200) (lf 6376087639) (lf 6376087639)) (node (lf 3522863) (lf 8187691028) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 1204357) (lf 3309875) (lf 13288128532) (lf 1204357)) (node (lf 29139809902597) (lf 1144030864524427348) (lf 130855440597066) (lf 29139809902597)) (node (lf 14228750468) (lf 9372026965513663807564) (lf 14228750468) (lf 14228750468)) (node (lf 8523604055) (lf 6125012661583527231496) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049483) (lf 3309935) (lf 8781596017478249103382) (lf 95118293049483)) (node (lf 26941189349415) (lf 7379400274593406222360) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832738507) (lf 891801246435426318) (lf 14832738507) (lf 14832738507)) (node (lf 136355549610152) (lf 891789696731086860) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 46732801155093) (lf 954852741401444376) (lf 9002758795676143108132) (lf 46732801155093)) (node (lf 134153036562613) (lf 7822257242551085383708) (lf 134153036562613) (lf 134153036562613)) (node (lf 1728595) (lf 1157536165915082788) (lf 1728595) (lf 1728595)) (node (lf 13872528070710125068344) (lf 78068144308238) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120407194820747) (lf 954858789453594670) (lf 1071947978967466022) (lf 120407194820747)) (node (lf 8389107741) (lf 9372080988917983051816) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 1071967769371164705) (lf 16711885015) (lf 16711885015)) (node (lf 3244301) (lf 111060204470286) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 693636808805924886) (lf 11074117765)) (node (lf 1324087980348211239) (lf 6346364587667236257808) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120453641) (lf 725156514947497992) (lf 44535120453641) (lf 44535120453641)) (node (lf 778333) (lf 747672308289945608) (lf 778333) (lf 778333))) (node (node (lf 43432789811215) (lf 3539321) (lf 90170288537626) (lf 43432789811215)) (node (lf 131404458745999) (lf 8855148807692109463576) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556239) (lf 90162369667092) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 693631311784656908) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1252047979033116695) (lf 963859940924637212) (lf 90168141168676) (lf 1252047979033116695)) (node (lf 855785096552431766) (lf 6420223629252828135454) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1089990970954113170) (lf 91268122558502) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 14020102025499227619420) (lf 6051225688587089690638) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736280084) (lf 1116991674574110772) (lf 945866977925742634) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 8043618181331607306286) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 16375881844) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326231) (lf 10066509844) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92918464454789) (lf 3440975) (lf 738672810448420886) (lf 92918464454789)) (node (lf 10920724719606218129416) (lf 6198817656675055681552) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1777865) (lf 1157559253780561928) (lf 1777865) (lf 1777865)) (node (lf 2105565) (lf 909801896485994504) (lf 2105565) (lf 2105565))) (node (node (lf 783713206245908618) (lf 3441023) (lf 10335109146) (lf 783713206245908618)) (node (lf 7583703057) (lf 9372026936926361485336) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 88520752709654) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762097385646) (lf 9002758782482003574796) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 48929945346069) (lf 774711505823563816) (lf 1071946879455838244) (lf 48929945346069)) (node (lf 16711622839) (lf 6715425577628246376478) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587207) (lf 111061479538730) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105473) (lf 8781388847497343172622) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550798350) (lf 927843788759089210) (lf 945864778902454322) (lf 86441664369572614550798350)) (node (lf 9371806279240076607646) (lf 9371765743541136310324) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 999920078253867162) (lf 5534662808028219293704) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473695) (lf 1071946878649925652) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10403045515) (lf 3490139) (lf 10066673686) (lf 10403045515)) (node (lf 163830319906859) (lf 7379481334988652527632) (lf 163830319906859) (lf 163830319906859)) (node (lf 981897982156300426) (lf 1157536164304470028) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 23891705892) (lf 945830696726446088) (lf 23891705892) (lf 23891705892))) (node (node (lf 114908697059465) (lf 963859940119330832) (lf 909811795312066586) (lf 114908697059465)) (node (lf 168229171806259) (lf 9371657643955939688476) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965261) (lf 891797393312587802) (lf 7583965261) (lf 7583965261)) (node (lf 66528305913909) (lf 76974001635340) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1270046982769180699) (lf 810742501865848876) (lf 11140481062) (lf 1270046982769180699)) (node (lf 67623924883483) (lf 7896125284738862252062) (lf 67623924883483) (lf 67623924883483)) (node (lf 972895731106496662) (lf 1318962) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293443) (lf 9529802766) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627843072142) (lf 1144024267454660680) (lf 16375513138) (lf 8191210140627843072142)) (node (lf 2105533) (lf 8043681238323460374586) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 891787497707831304) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 115454224187412) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 13556596756) (lf 1335443)) (node (lf 3557138469) (lf 1135024764781297750) (lf 13556990026) (lf 3557138469)) (node (lf 1468220762757857351) (lf 9298239990318203011150) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 693629117593239560) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552868493) (lf 3441009) (lf 130851950936086) (lf 112711552868493)) (node (lf 25841409253391) (lf 8043483061248158040088) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432077) (lf 945844441963970574) (lf 14027432077) (lf 14027432077)) (node (lf 16980467917) (lf 76974001389580) (lf 16980467917) (lf 16980467917))) (node (node (lf 46732801122309) (lf 1116982327987077144) (lf 891802890870800420) (lf 46732801122309)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 185823505596499) (lf 1098968476816801825) (lf 185823505596499) (lf 185823505596499)) (node (lf 16712114361) (lf 945833992576466958) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618172539944263826) (lf 1116988376039227438) (lf 111055640870954) (lf 8043618172539944263826)) (node (lf 16980091067) (lf 9371765739143089799212) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1098989370558283850) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 945833995261329422) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133315338245) (lf 3457353) (lf 8781343815899115896854) (lf 40133315338245)) (node (lf 100617059377319) (lf 7526956208386795044880) (lf 100617059377319) (lf 100617059377319)) (node (lf 1477229061658451976) (lf 88519813005320) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 761889) (lf 8781397851398063046664) (lf 761889) (lf 761889))) (node (node (lf 1216014782356914191) (lf 3277179) (lf 7305658335394219212826) (lf 1216014782356914191)) (node (lf 1071961176731410574) (lf 6420223625954293252120) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300615) (lf 108862456250388) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740299874350) (lf 6125057699778824273932) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 118208171548823) (lf 756694358199435294) (lf 9002902910864219226148) (lf 118208171548823)) (node (lf 3825655849) (lf 7895963155152276619294) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158293) (lf 909818389160312865) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025498824769596) (lf 7305604285601620901902) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121506572230797) (lf 900819991971561526) (lf 111058862293034) (lf 121506572230797)) (node (lf 8523341871) (lf 9371864819434403758126) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 1056890) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490073) (lf 84665214124052) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001391241) (lf 3227987) (lf 7453232285785140805654) (lf 92919001391241)) (node (lf 97318121824393) (lf 6862900443329807499280) (lf 97318121824393) (lf 97318121824393)) (node (lf 14564270217) (lf 88520081440780) (lf 14564270217) (lf 14564270217)) (node (lf 1777825) (lf 9127215112) (lf 1777825) (lf 1777825))) (node (node (lf 927837191354310794) (lf 734170311808974864) (lf 945840589646479386) (lf 927837191354310794)) (node (lf 16174686383) (lf 6420178592157042720796) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 909815645481811990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323012656) (lf 891789696731267084) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 119307280507017) (lf 837761900606865448) (lf 91262820892710) (lf 119307280507017)) (node (lf 12416524441) (lf 7896017198347805163550) (lf 12416524441) (lf 12416524441)) (node (lf 12617996333166656897046) (lf 141303216980010) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1056881) (lf 747675606824828942) (lf 1056881) (lf 1056881))) (node (node (lf 122606218076311) (lf 1080966176089964602) (lf 108859839004722) (lf 122606218076311)) (node (lf 466993) (lf 9372080995515052818484) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 639585917232857096) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 91262283989012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155085) (lf 3408225) (lf 945838390623223830) (lf 1155085)) (node (lf 26941055131685) (lf 8043618164838932889616) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 10805673996) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 134149546344456) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252850316) (lf 1134996725959720976) (lf 945840592331096090) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 7600833263271384809500) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 1157555956453589018) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 108861046964236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421711769747) (lf 927836092177694764) (lf 8781541983078813581350) (lf 87421711769747)) (node (lf 104466222637210) (lf 9371873817837565493278) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401685) (lf 909835981346619425) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 945833992576712718) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 1135019267223158860) (lf 111063962566726) (lf 270361)) (node (lf 1450145) (lf 9298086856935755857978) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 9126969352) (lf 16980353237) (lf 16980353237)) (node (lf 3391789) (lf 8187625492) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1409359877) (lf 3440961) (lf 14093533204) (lf 1409359877)) (node (lf 99517413531813) (lf 1135026963804553306) (lf 14093860946) (lf 99517413531813)) (node (lf 118211393167559) (lf 9372026971011221946454) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 7305649318299359805448) (lf 14967070879) (lf 14967070879))) (node (node (lf 6346382602072256233604) (lf 3539313) (lf 10067329046) (lf 6346382602072256233604)) (node (lf 61026049810447) (lf 6346391613663047041048) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738445) (lf 1157559254183215118) (lf 14832738445) (lf 14832738445)) (node (lf 16980222125) (lf 7305586270103599759372) (lf 16980222125) (lf 16980222125))) (node (node (lf 1237015) (lf 783715955829489692) (lf 11006197796) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 9371864809538799108124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605361361107) (lf 11006910500) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827377979451) (lf 6124994650483552600078) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 837768497676632116) (lf 409642) (lf 1286173)) (node (lf 12684992669) (lf 9298086849239174463532) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 141300801159242) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3457297) (lf 134149948997646) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 738672805079711766) (lf 40133852274697)) (node (lf 1384489) (lf 8043465042451602014224) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 88519813185544) (lf 13490512009) (lf 13490512009)) (node (lf 106390194915959185433296928) (lf 74770146476040) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 96216999387275) (lf 3391869) (lf 91269800181786) (lf 96216999387275)) (node (lf 3288719405) (lf 6715425574329711493144) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 141303216979988) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191861423) (lf 7748371178268217606156) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 819742003801809042) (lf 819744752982736926) (lf 8781559996377811468324) (lf 819742003801809042)) (node (lf 3825639449) (lf 7527046288075924013086) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771155) (lf 1157555957258895398) (lf 134704738771155) (lf 134704738771155)) (node (lf 2089087) (lf 84671925010446) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615939724) (lf 963870386754863158) (lf 115456908869674) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 9150512897748741242926) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439131) (lf 5682227753418909384712) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293467) (lf 10334978068) (lf 3293467) (lf 3293467)))) (node (node (node (lf 756688309946753156) (lf 3391829) (lf 91269531746326) (lf 756688309946753156)) (node (lf 11879653541) (lf 7822131135164449013776) (lf 11879653541) (lf 11879653541)) (node (lf 181425459003467) (lf 738678858970333196) (lf 181425459003467) (lf 181425459003467)) (node (lf 1925351) (lf 108860778528776) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854089) (lf 783715955024183312) (lf 84670583029786) (lf 26939175854089)) (node (lf 11879653521) (lf 7526983236581629083676) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125265038) (lf 10067386390) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974481) (lf 9395585036) (lf 1974481) (lf 1974481))) (node (node (lf 972878685320454294) (lf 954855490918711336) (lf 1071947978161602598) (lf 972878685320454294)) (node (lf 33539064487979) (lf 7527109338470707314718) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311441649815) (lf 1056810) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105585) (lf 8781397854696597929998) (lf 2105585) (lf 2105585))) (node (node (lf 105014031999119) (lf 918844286085726280) (lf 13556596786) (lf 105014031999119)) (node (lf 1564861) (lf 9371846809433940754486) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 9002650693891923230728) (lf 6241869853) (lf 6241869853)) (node (lf 3260711) (lf 945847186716147732) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 7453376400973216923670) (lf 42334217805837)) (node (lf 11068316686594672459788) (lf 9371864802941729341456) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493458444) (lf 725162012908371982) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16712081609) (lf 8781289767206029213708) (lf 16712081609) (lf 16712081609))) (node (node (lf 14161207443) (lf 756694357796782104) (lf 1098962979661971482) (lf 14161207443)) (node (lf 64324987412501) (lf 8855220867485170778140) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 84670582890522) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 111060070252556) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102814874558611) (lf 1116987276527599660) (lf 8781559997477323096102) (lf 102814874558611)) (node (lf 4094124077) (lf 9298140884738121613342) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 1071965573770756166) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 78073513263118) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 1080977171206242382) (lf 130855172161606) (lf 1319065)) (node (lf 14295867593) (lf 9150566947541339553850) (lf 14295867593) (lf 14295867593)) (node (lf 16980353181) (lf 675614713715015688) (lf 16980353181) (lf 16980353181)) (node (lf 3359023) (lf 130849266090004) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 2483200005) (lf 3547567) (lf 16375513108) (lf 2483200005)) (node (lf 810740302977712260) (lf 1144052854756982908) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 126457663258823) (lf 9372063014101892137072) (lf 126457663258823) (lf 126457663258823)) (node (lf 17114587343) (lf 9002749773083725561864) (lf 17114587343) (lf 17114587343))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7305649328194964455450) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 7526983234382605828120) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534087) (lf 141296774627342) (lf 52232104534087) (lf 52232104534087)) (node (lf 138554170245292) (lf 82472767504396) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 47832447049751) (lf 900809546141335580) (lf 945846087204618276) (lf 47832447049751)) (node (lf 855785096552431766) (lf 9298140883638609985564) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1089990970954121427) (lf 141298251022372) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1702429936701104186) (lf 7453160223793056235534) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 33537051025421) (lf 954862087988478004) (lf 1071965570347876394) (lf 33537051025421)) (node (lf 4228341815) (lf 7600869301964008489006) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978123) (lf 1157559260625666158) (lf 67626206978123) (lf 67626206978123)) (node (lf 3277077) (lf 82466190835732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143287027277828) (lf 3391821) (lf 7748371183765775745046) (lf 9740205143287027277828)) (node (lf 26940786663433) (lf 6862891436130552741904) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125705) (lf 945830694041690120) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105567) (lf 1098953083654062088) (lf 2105567) (lf 2105567))) (node (node (lf 113811198713999) (lf 3506557) (lf 909811792090578970) (lf 113811198713999)) (node (lf 3288702993) (lf 8043618169236979400728) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 738672804677034006) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017742) (lf 747674506776330252) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 963870386419851410) (lf 927831144039825438) (lf 8781596025174830497828) (lf 963870386419851410)) (node (lf 8120639513) (lf 7527055295275178770462) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 17247387690) (lf 16443449557) (lf 16443449557)) (node (lf 140754603065566) (lf 738668407570071566) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 52228882915351) (lf 1135007172595253302) (lf 16375513130) (lf 52228882915351)) (node (lf 17114325175) (lf 9371927869829187059758) (lf 17114325175) (lf 17114325175)) (node (lf 122610245001371) (lf 7453115184498247565320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 90163309215764) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294652559497) (lf 3424599) (lf 909809593067323414) (lf 900812294652559497)) (node (lf 11879653513) (lf 6420223621556246741008) (lf 11879653513) (lf 11879653513)) (node (lf 120410282221707) (lf 891789696731193356) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925283) (lf 111059801817096) (lf 1925283) (lf 1925283))) (node (node (lf 82209907429036952849055752) (lf 900809545336029200) (lf 108861986488346) (lf 82209907429036952849055752)) (node (lf 32439284441139) (lf 8043492070646436053020) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 1157516374034399258) (lf 5436465225) (lf 5436465225)) (node (lf 8389599349) (lf 945832893065084940) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673631771) (lf 1116985077504344104) (lf 909818389160411174) (lf 32437673631771)) (node (lf 67624193450027) (lf 9150422816960100646942) (lf 67624193450027) (lf 67624193450027)) (node (lf 122609976533143) (lf 108862456250418) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 909805195020812302) (lf 3227907) (lf 3227907))) (node (node (lf 7010483411371519295630) (lf 981894680869027912) (lf 115456908869682) (lf 7010483411371519295630)) (node (lf 2105535) (lf 8043744286519220420662) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 738665108095533064) (lf 8389369933) (lf 8389369933)) (node (lf 3424553) (lf 91267652698132) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9887797121271134789636) (lf 3539301) (lf 7748542320551616135190) (lf 9887797121271134789636)) (node (lf 11611185293) (lf 6198808653873847435288) (lf 11611185293) (lf 11611185293)) (node (lf 14027432139) (lf 88520215838734) (lf 14027432139) (lf 14027432139)) (node (lf 136355549855944) (lf 738667307118788620) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 29139004497941) (lf 819744752580083736) (lf 7305658340891777351716) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 9371756723147742019612) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 891802890870751265) (lf 16174948553) (lf 16174948553)) (node (lf 1135041812513849524) (lf 1098955283080577036) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 120409073885339) (lf 819750800632234030) (lf 115459861659686) (lf 120409073885339)) (node (lf 4094074909) (lf 7379481348182792060968) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 17248600134) (lf 5973286937) (lf 5973286937)) (node (lf 3260681) (lf 891790799732785166) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 981901277938794580) (lf 13288554566) (lf 1351717)) (node (lf 14228750536) (lf 9372026963314640552008) (lf 14228750536) (lf 14228750536)) (node (lf 6376087631) (lf 8781325793804024987656) (lf 6376087631) (lf 6376087631)) (node (lf 3162419) (lf 909835981346619412) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1335429) (lf 3326259) (lf 108859839004692) (lf 1335429)) (node (lf 3557105701) (lf 981902377450422358) (lf 1071967770176766026) (lf 3557105701)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 693629112224530440) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093899) (lf 3342703) (lf 115458787917846) (lf 112710479093899)) (node (lf 26941189349391) (lf 7526974227183351070744) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980237) (lf 1157533965415399438) (lf 13758980237) (lf 13758980237)) (node (lf 1958123) (lf 909804095509004300) (lf 1958123) (lf 1958123))) (node (node (lf 29139004465157) (lf 963859940656201752) (lf 91270471270436) (lf 29139004465157)) (node (lf 134152768102564) (lf 8043618171436002656284) (lf 134152768102564) (lf 134152768102564)) (node (lf 50033618231379) (lf 945846087204503585) (lf 50033618231379) (lf 50033618231379)) (node (lf 1693423836756377656) (lf 78068681179150) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 120409073901723) (lf 963865988708352046) (lf 134151559610406) (lf 120409073901723)) (node (lf 12685107381) (lf 7600842279266732589100) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 1071967772794011722) (lf 14564384921) (lf 14564384921)) (node (lf 3211535) (lf 909805198242299918) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155205) (lf 3293511) (lf 693636809342795798) (lf 1155205)) (node (lf 161631296618535) (lf 6420151563962208682000) (lf 161631296618535) (lf 161631296618535)) (node (lf 48933166964745) (lf 1157502079175065608) (lf 48933166964745) (lf 48933166964745)) (node (lf 778329) (lf 7305658325498614562824) (lf 778329) (lf 778329))) (node (node (lf 43433863553039) (lf 3187075) (lf 738675009471676442) (lf 43433863553039)) (node (lf 855780697969049742) (lf 9150296712871999160344) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197523471) (lf 90170758299668) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 7305604284502109274124) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87421443301523) (lf 981874339434151964) (lf 7453376408669798318116) (lf 87421443301523)) (node (lf 104465886920854) (lf 6862945487022662680606) (lf 104465886920854) (lf 104465886920854)) (node (lf 1744981) (lf 891803990382395425) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227619388) (lf 6125012664882062114830) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127663781805736280076) (lf 1135006073083625524) (lf 1071967769371164714) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 8855274920576303972398) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 17248977012) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375385) (lf 82471559544852) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110510650499205) (lf 3457359) (lf 747680004334469142) (lf 110510650499205)) (node (lf 101716168335525) (lf 6346391609265000529936) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270217) (lf 10805641224) (lf 14564270217) (lf 14564270217)) (node (lf 1810593) (lf 945830694041829384) (lf 1810593) (lf 1810593))) (node (node (lf 927828394321764490) (lf 3473791) (lf 84670582964250) (lf 927828394321764490)) (node (lf 11879702701) (lf 9372080980121890029592) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 141297310908438) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372022478413690945710) (lf 91268860657676) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84628054252200188107210772) (lf 783718705078321192) (lf 134151425392676) (lf 84628054252200188107210772)) (node (lf 12416622761) (lf 6862999530218191224862) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 141300800765994) (lf 52232641470535) (lf 52232641470535)) (node (lf 1056895) (lf 9002749776382260445198) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550765582) (lf 954865386523361338) (lf 1071965570347876402) (lf 86441664369572614550765582)) (node (lf 516145) (lf 8043618184630142189620) (lf 516145) (lf 516145)) (node (lf 999920078253801626) (lf 6051171642093026263048) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490079) (lf 1098968476816801812) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624270987) (lf 3539291) (lf 82471559708694) (lf 13624270987)) (node (lf 163831125213227) (lf 7600842263873569800208) (lf 163831125213227) (lf 163831125213227)) (node (lf 1053955576194228362) (lf 945844441829752844) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1958119) (lf 9003083039456151584776) (lf 1958119) (lf 1958119))) (node (node (lf 97316510998665) (lf 981874338628845584) (lf 8781596019677272358938) (lf 97316510998665)) (node (lf 1482805) (lf 6862945485923151052828) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 909811792090505242) (lf 5436448785) (lf 5436448785)) (node (lf 8389566517) (lf 7453376395475658784780) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270064574955225115) (lf 819749701120606252) (lf 91267652796454) (lf 1270064574955225115)) (node (lf 104466222637210) (lf 8043699237328807100446) (lf 104466222637210) (lf 104466222637210)) (node (lf 999917878962077846) (lf 2105394) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3318163) (lf 78073513197582) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 981896879892283468) (lf 134148606820402) (lf 1318945)) (node (lf 1515697) (lf 8043699252721969889338) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 909801896485748744) (lf 16980353243) (lf 16980353243)) (node (lf 3260715) (lf 130849266024468) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 89070240874628) (lf 3350935) (lf 111058862293012) (lf 89070240874628)) (node (lf 3020201989) (lf 1144031964036055126) (lf 130855977467986) (lf 3020201989)) (node (lf 179225630408775) (lf 9372081009808703979598) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 6125057697579801018376) (lf 14967070935) (lf 14967070935))) (node (node (lf 95118293049477) (lf 3457393) (lf 1071939182874443798) (lf 95118293049477)) (node (lf 61026049810471) (lf 8855139800492854706200) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810637) (lf 1071934784021995534) (lf 1810637) (lf 1810637)) (node (lf 16980517069) (lf 6051207673089068548108) (lf 16980517069) (lf 16980517069))) (node (node (lf 10182981046451145187332) (lf 1134996726496591896) (lf 909817289648717860) (lf 10182981046451145187332)) (node (lf 31339772796967) (lf 9371783744745506291740) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410953392339) (lf 1098968477689872420) (lf 120410953392339) (lf 120410953392339)) (node (lf 16711884985) (lf 1098956382188765198) (lf 16711884985) (lf 16711884985))) (node (node (lf 8043618172539944263818) (lf 1135002774548742190) (lf 115454224252970) (lf 8043618172539944263818)) (node (lf 12685058221) (lf 8043618180232095678508) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1157559258209747018) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 9003083042754686468110) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852209157) (lf 3490121) (lf 84672461881366) (lf 40133852209157)) (node (lf 1035923583082487970) (lf 7600743184681767469072) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14027399367) (lf 141296371138568) (lf 14027399367) (lf 14027399367)) (node (lf 729169) (lf 9002758780282980319240) (lf 729169) (lf 729169))) (node (node (lf 1216014783430656015) (lf 3309947) (lf 7453232287984164061210) (lf 1216014783430656015)) (node (lf 8781505959783715618958) (lf 7527046284777389129752) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967755) (lf 141300532297748) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 738667307521572876) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 118209782161559) (lf 774708756708950046) (lf 108862657576996) (lf 118209782161559)) (node (lf 3825655833) (lf 8043537107742221467678) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 909818394999078950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549853) (lf 7453178238191565750286) (lf 16980549853) (lf 16980549853))) (node (node (lf 846764701413228684) (lf 918834390481076278) (lf 1071972167417741354) (lf 846764701413228684)) (node (lf 8523341855) (lf 7822347324439237607470) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 2105466) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522841) (lf 84665750994964) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187435657) (lf 3277139) (lf 7748380190965030502422) (lf 110511187435657)) (node (lf 11879653543) (lf 7379409277394614468624) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 141296639574028) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 74774978379784) (lf 2105553) (lf 2105553))) (node (node (lf 1187857) (lf 734173610343907344) (lf 1071941381091901466) (lf 1187857)) (node (lf 11879686313) (lf 6641539521041959993372) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 945844442500841494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657395039200477232) (lf 909804095509184524) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 119309428007063) (lf 900812295390167080) (lf 891803990382428198) (lf 119309428007063)) (node (lf 16711622825) (lf 8043591150937750011934) (lf 16711622825) (lf 16711622825)) (node (lf 12617996333166656798742) (lf 141303619682346) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2105599) (lf 7305658328797149446158) (lf 2105599) (lf 2105599))) (node (node (lf 105014032031887) (lf 1116994973108994106) (lf 945866977925742642) (lf 105014032031887)) (node (lf 466977) (lf 8043618185729653817398) (lf 466977) (lf 466977)) (node (lf 6241869909) (lf 7305550239107557474312) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 91262820859924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 24740957921293) (lf 3440993) (lf 1071939182068645910) (lf 24740957921293)) (node (lf 33538124898341) (lf 8043681215233716191248) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921869) (lf 88520082276364) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 9127804936) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252850312) (lf 1144003925214478352) (lf 130852219371546) (lf 7674638256168252850312)) (node (lf 33538661834773) (lf 8043555121041219354652) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448525) (lf 1157559254988521498) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 891789700221157388) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421711769739) (lf 963864889196724268) (lf 108862791794726) (lf 87421711769739)) (node (lf 12617998490) (lf 8043744273325080887326) (lf 12617998490) (lf 12617998490)) (node (lf 5973401673) (lf 909835987185123398) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 1071934784022134798) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 1144026466477916236) (lf 909835984567877702) (lf 270353)) (node (lf 2105521) (lf 9371873833230728282170) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 5682272789415183171592) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 108856349179924) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 2483101701) (lf 3473729) (lf 115456908869652) (lf 2483101701)) (node (lf 99517413499013) (lf 1144034163059310682) (lf 134156391448686) (lf 99517413499013)) (node (lf 127007486189767) (lf 9372081014206750490710) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038159) (lf 7453223270889304653832) (lf 14967038159) (lf 14967038159))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 6125057707475405668378) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 6420178589958019465240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 10805690382) (lf 1695823) (lf 1695823)) (node (lf 138554573144268) (lf 7453160222693544607756) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 30238650343447) (lf 810737553593761820) (lf 90168141103140) (lf 30238650343447)) (node (lf 11437260579666835849238) (lf 8043735265026314502172) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 120410819158163) (lf 17248321572) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727731871803) (lf 675618012249899022) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15944730714125) (lf 900818892459933748) (lf 8187691050) (lf 15944730714125)) (node (lf 16980091053) (lf 9371873825534146887724) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 14094180434) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 9530458126) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926016521) (lf 3260747) (lf 738672805616582678) (lf 40134926016521)) (node (lf 26940786663461) (lf 9297843639466133225488) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399367) (lf 141296371318792) (lf 14027399367) (lf 14027399367)) (node (lf 1827037) (lf 909801896485928968) (lf 1827037) (lf 1827037))) (node (node (lf 113809185431691) (lf 3416479) (lf 747682208726433818) (lf 113809185431691)) (node (lf 3288719401) (lf 7896017195049270280216) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 141303619682324) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407411798191) (lf 9002749775282748817420) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 963857191877664914) (lf 837759151492251678) (lf 9002920925262728740900) (lf 963857191877664914)) (node (lf 8120639541) (lf 7600833264370896437278) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 1157559255793827878) (lf 14832804051) (lf 14832804051)) (node (lf 14093889002893577273406) (lf 693632416128122894) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 990895282853224588) (lf 981884785264377910) (lf 1099009158747635754) (lf 990895282853224588)) (node (lf 17114325179) (lf 9298086850338686091310) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 6124949611188743929864) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375389) (lf 84670582833172) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900803498022609028) (lf 3424597) (lf 747680009703178262) (lf 900803498022609028)) (node (lf 101716168319113) (lf 7895918111459421437968) (lf 101716168319113) (lf 101716168319113)) (node (lf 181425459019851) (lf 1157516373094875148) (lf 181425459019851) (lf 181425459019851)) (node (lf 1990887) (lf 891787501197901832) (lf 1990887) (lf 1990887))) (node (node (lf 44531361882121) (lf 810737552788455440) (lf 7453376403172240179226) (lf 44531361882121)) (node (lf 16174686377) (lf 7600770212876601507868) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 17248206870) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 76974001569804) (lf 16443662547) (lf 16443662547))) (node (node (lf 7969822190145161576584) (lf 963862690173468712) (lf 11140415526) (lf 7969822190145161576584)) (node (lf 67624059232283) (lf 7822257243650597011486) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631495) (lf 2105386) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 91268994875406) (lf 3162371) (lf 3162371))) (node (node (lf 122606218043535) (lf 927851485340483656) (lf 111058862293042) (lf 122606218043535)) (node (lf 1564857) (lf 9371864823832450269238) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 78074452492296) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 1071947978161569812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9887652997286160605188) (lf 3539297) (lf 9002902903167637831702) (lf 9887652997286160605188)) (node (lf 11879686309) (lf 9372026932528314974224) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493458444) (lf 693632416597884942) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16712081577) (lf 639588121087950860) (lf 16712081577) (lf 16712081577))) (node (node (lf 14161240211) (lf 774708756306296856) (lf 10335764506) (lf 14161240211)) (node (lf 31339638464533) (lf 9371729701549977747484) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 84671053381658) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863572) (lf 909804098730672140) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 120407060603027) (lf 1135001675037114412) (lf 111061815083046) (lf 120407060603027)) (node (lf 4094124061) (lf 9371927861033094037534) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 1157555959406379078) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 7453376396575170412558) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 1135020366734786638) (lf 1071965571153510470) (lf 1319057)) (node (lf 13758963845) (lf 9298140900131284402234) (lf 13758963845) (lf 13758963845)) (node (lf 9298154428528259072156) (lf 675614714251886600) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3457327) (lf 134148203626516) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 9463472261) (lf 3162439) (lf 134148606820372) (lf 9463472261)) (node (lf 810742502000967812) (lf 5756068777307456864272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126458200129735) (lf 9372081028500401651824) (lf 126458200129735) (lf 126458200129735)) (node (lf 14966972575) (lf 90169080578056) (lf 14966972575) (lf 14966972575))) (node (node (lf 7527046286980976582788) (lf 3449251) (lf 7453223280784909303834) (lf 7527046286980976582788)) (node (lf 131403519221903) (lf 7600770210677578252312) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556295) (lf 88520752545812) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554572898476) (lf 675616918106980364) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1252030385236410391) (lf 918823944650850332) (lf 1071946878650040356) (lf 1252030385236410391)) (node (lf 104465954168998) (lf 9371927859933582409756) (lf 104465954168998) (lf 104465954168998)) (node (lf 981902380739747986) (lf 91270269976614) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1702428837122097210) (lf 8781325797102559870990) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 51129237069837) (lf 963869287243235380) (lf 1098987168514752554) (lf 51129237069837)) (node (lf 4228341807) (lf 7600878309163263246382) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978075) (lf 15973228654) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293461) (lf 82466727706644) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205152083120300036) (lf 3457357) (lf 8781388851895389683734) (lf 9740205152083120300036)) (node (lf 31338833174537) (lf 7600761199080276983824) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 945830697196208136) (lf 13490512009) (lf 13490512009)) (node (lf 1826977) (lf 9127149576) (lf 1826977) (lf 1826977))) (node (node (lf 96217938911371) (lf 3539325) (lf 945840589646413850) (lf 96217938911371)) (node (lf 7583703085) (lf 7896125281440327368728) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491851) (lf 738678859641421846) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762366017710) (lf 747674507313201164) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1253401) (lf 963859941058854942) (lf 115459727441956) (lf 1253401)) (node (lf 12416639157) (lf 7600842271570151194654) (lf 12416639157) (lf 12416639157)) (node (lf 16443482325) (lf 108862456250410) (lf 16443482325) (lf 16443482325)) (node (lf 140754603065534) (lf 7305649321597894688782) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 52228882915343) (lf 1144014371850010678) (lf 134148606820394) (lf 52228882915343)) (node (lf 12819226783) (lf 9372026949020989390894) (lf 12819226783) (lf 12819226783)) (node (lf 120410684874907) (lf 7748263089678137262088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359007) (lf 891802890870751252) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597722763) (lf 3473751) (lf 945838390623158294) (lf 9597722763)) (node (lf 12416524425) (lf 6420241635954756255760) (lf 12416524425) (lf 12416524425)) (node (lf 129207314800843) (lf 891801246301208588) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990819) (lf 909801899707416584) (lf 1990819) (lf 1990819))) (node (node (lf 79724190736521) (lf 918823943845543952) (lf 891797396802551834) (lf 79724190736521)) (node (lf 1378133375436881971) (lf 8855148809891132719132) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 141297579278362) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 1071933684510507020) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 1134999476013858856) (lf 945847186716246054) (lf 50029859676187)) (node (lf 32439015923739) (lf 9297996769550045495326) (lf 32439015923739) (lf 32439015923739)) (node (lf 999917878962176198) (lf 111055640870945) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3252619) (lf 945833992576647182) (lf 3252619) (lf 3252619))) (node (node (lf 8191075032088930599054) (lf 1080973872671359048) (lf 1099009158747635762) (lf 8191075032088930599054)) (node (lf 1548473) (lf 9372026953419035902006) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 747672307484491784) (lf 6241755165) (lf 6241755165)) (node (lf 3506473) (lf 3355787284) (lf 3506473) (lf 3506473)))) (node (node (node (lf 86321394720907) (lf 3211631) (lf 9002920917566147346454) (lf 86321394720907)) (node (lf 12684992653) (lf 6346382606463792283672) (lf 12684992653) (lf 12684992653)) (node (lf 14832738507) (lf 141296773971982) (lf 14832738507) (lf 14832738507)) (node (lf 136355549855912) (lf 747674506507747340) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 46731190542357) (lf 837759151089598488) (lf 7453232293481722200100) (lf 46731190542357)) (node (lf 134702591025317) (lf 6863008536317934354460) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 1157533966891794468) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982617780) (lf 9396240396) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 102815008776339) (lf 837765199141748782) (lf 945847189400862758) (lf 102815008776339)) (node (lf 8389107765) (lf 9371765736944066543656) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 108862456676422) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 7748542316153569624078) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 1080980469741125716) (lf 8781596046065551425610) (lf 29140078370853)) (node (lf 116561924391044) (lf 9372081006510169096264) (lf 116561924391044) (lf 116561924391044)) (node (lf 8523604059) (lf 9002686722688942260232) (lf 8523604059) (lf 8523604059)) (node (lf 3195187) (lf 945864778902454292) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p39185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e3415f838304ea1fb43f7876d0ee2222c45d872d0c561b3a5ebcbd90cb619543a787530eaa2f7c3a88be30e8a19141f883e5036e2c042f083850e5a22d43b6888b18d61bdc91d83f50d3e2f5c10a84e516fe33be16186ce98d70f941f5830497b3196c3a7875317c21d445f1864507e20f945e286f90dc2344465b8c6b036e2f645809355032e33ba6d4c36917a5363e0b0871719f135e66d48d4f06c2358a688c7550ea2311464ac27d09261a7a622c74f0ea62f843a88be307d60f941858bc50dc234449a98cb68d8b22ec3b8883f08f11b0e36286550d852f663a783e50c8a0fc40db8b01137e193c31e8c6b196e065c6779351005231140078d7900ca01a464a84cf1b1e12845ec5357836e2c029aac74f0c960fc41f583e501e60c140aa8cb7178a03f455d4c458e9e26fc32283f107d60f9465b81b71602311400780291a220c2c5e2935385e2358a9a8cd4f18d61d3c1f783e526a63442622cc6b0e9e26fc32783f107de0f949a880650ce203b4622823114d60924037828117194d4e140827117194d4669b874f07de0f740328d4f192a0a9c1468ba0988b32543a7864f07e20fbc62280ef01a229aa9a7cd81093e368a9a6c36124e94d2e0328192a6931d543a886870d2d4d1e1b48192a68b1434427c001109e220c3b052a58cda1082453c1c903151f3e01f87cf0ef3229c3bc47d98fb24a942085343862649929a0c55b08414cfe07b8065001d4cf62d3850aa6771d3c30e8652a6730ed40c181e2a63f4c7498f4af1859e08541304aeb95d60de41ba8af095d72bac1c18b0ca66f1d2c2b885fb0c694c362b8874b06620e9498653158c7a1d3c98a417987ba18f40f1417582f205d4007533587224cce0f981b2a66313bc20052f78c6a4b0c97b886aa61b0f4c9868814a65f05dc0bd800e9183230446188b2a65b07cc1c583b107e5487e1f383d7243d4cae4108410831f16242a0418d831e00240c6531789e24c5a994c58908094c5e308932726324c5c2c48652a64f178c2f28404a64b204c1e95323851a089a98cc4f12632194a990c5c70a3d4c7e130866b04654c760fc81fb04c14c6e2408468a63310c4267531788b2101298ac4cf09aa1a2c35f531386263f6a988c36105c94c3e3ba8876a4df08b418e47a1a4de1e82986c70726171dbc44e53098c6a1ee445b886c83474b940d153078bde4c162f98404a60707cc2f980930369215645b885490e71dcc4398634a60316b43b152ffa25e152489f52fd87061fc297dc639099d1fc62ee827508f21fc4420c87510814be619583d32586204497bc8c311814bd645487a0a5e745042d4913a901322dc40442fd85fa0f4c40488b710254bc63b692ef91361c12976c16b25d721343d8c8970f612a9e55486e1154d3476167838f042a0a0268dcd1b1a3a0fca974c1f525a6192c1f9480b83520bf43dd889f10154b9e10a838f060505460fa815083bb07c40ee52e58f7a0f4c3b98818a5c7347c69083f2a5c3018c2418096a5bf19ac33052dd87620d9a96dc50d251b4a343d052d991061f9a96bc0151f814b562368452a48b114c922826682af07d42c88156a5a707d40ab52d1906a2132967c869115d4b36058878910454a462a4929108214b2e00980151d154b061c292c0a59302c43e98789912e1e2239dc7470c0a1cea963c40f0eb720843ad883308a54b163a386090e754b0e3a3873aa5831d242f083d30352204c95fc8b70f714af63a686cd11570f4c4478891102d1e8e18987a28ec705ac3d98763106e115a3eac89711551e8e08f87a30ec61f5411448439186210a95dd24508a948e6146923904c94ae61e988130eda1fb413a52b78faa4ad644187a2981b1d543a8874f181e1a946064c7f851e0a5c63f52b38c8a18f41f883dd0302171407a81e0a53b4a74207482790d2209a958c28d04d1493e00c92830002493c3d852af80be49aa3f5c82904d21dae3b587ea8ecf1fa43b2c0010ece1d92956c4572557491413452a98fb24a9e20992a58ed620a23c3c8a90f0d4996932822aa547156c09e52a18eaa1d4c33e867f084608d494fc40f044e4a7641388690fad4a6e333867ca533149c2025297a51e104a94ac6670cc14a4e20992918a1a4a3e410928d9152212a41ac89710694a2e2a08bdaa51310cc20f5287804e120c202528585021a623f2c7550ea2120c34b475f8fca1d7c426850a8f37229c3cd5283832e05a2940c2e324e6142a428c86910a149fe441884ea4fb116434b527b886619f293cc28f04c949de3aa875109021a5a93ac50d05ca49ce4288869100949c614b822aa4df22a43ff526d9b42127c6be526b804e003a934c1970032044a933c22924cb1f443ad87ff05c9498e91387fea4c30b843ff875b0fa208a292fc31319ad497633484cc8f971ff445387caa4b71d4c3a883eb07ca496618086f8a4af0bcc1714783914e1e0a92ac8831005494e22a9251800220d4927c8970eb9493606f924b80be0322924d24308ad491e1f283dd06cd49163f4924390d220e2920c49f247f115c2099233106548f61358264a4771d543a9867ca4731f8c3ad87d1044d01f60cb807ca46f017c00752358fd209a2919c8a9104148c644b87e4a45f156c292522d851e4894915c22b24531f8c913c8a90fa148961478268a4470a3c1155221893e115a90fc1fb054d487627482c30d99) (ReplayFast.packedGroup 6 0xf7408a8bdf822e0c841c14bbf977e0fac1f2877306012e863a9875117412bf6079881580c2003a406c3d3029220543d5c89f0f550c5e40687550e9e28641f583dd062e0c84098926a862f0e0c406874f0eaa286418b926a91332c842f080fd19a21ee40a3480d87e2017c6d443178e9e1d549aa8ac50c9618f418b80f301ee335c2b19364862f18f41f883dd03c204545df82210e9e1d4c3aa8c1d26aa2b1419e857f0e8a0f941ee8afd0db61c1444c8777101a0c5c1ce9358977f1d543a78a19004e2f7c5df800f01e633cc6b392471b5e0d8c5fd4bbf8eaa1d443a783f107de0f7402f8061193a0a9c0bc8bbf16f2028c53b808301021a7a57ec7510e9e1d5460f8753183a192c32283f107d60f9407a80f3060a15040d98bcb18222bf43708cb697bf009c3a7875526aa2b1450c83eb07ca330c9af8c9d001e2f7c18287550ea61d443a7864b0c7a0fac1ee9357063a1bdc1c1811b182a144c2b14bdf8eaa1d4c3a8874f17964da43a8874f0eaa307c3a98c1d0dc22f7a9b4c6f926af1d543a7864b0c7a0fac1ee86d7064a158c9ab53658236305264ec7510e9e1d5460f86450c7a0f941ee805f00c2018c1b685c7193a2fec38b8c18a6bf330c3a7875526aa2b1431e83f107d60f7405081e516f2045c9af53618db60c1292fc6870d79331e34386be9987330c1f583dd063a331c92f8382a62b1d543a7864f262a1b0a9afc32507054d6e333867e8f271eac44f8792a6af305408d8382a6ab4d4c9ab87550e9e049c9aa80f316f22c849af8cf2a6af4d5c9a9811500da1d543a78a1907e20f941ee800f00be01840318bad02f22c845bc9361070604bc60a860726b64d929b3c2951a694d963a8874f0eaa307c1c285e103d60f941ee81a70f6e1ddc3df81c307424d629b0c7510e9e1d5460f83850bc207ac322863d074e4d840d387b70eee1efc0e1860126c7171c60c53618e9e1d549afc3e507ba4d6a9aec8c310194d6e0ae935986ce2fea9abc64b07e20fac00f8158a6ab19141f883e526a603cc0d94bad8c8a0fc41f28baca6a70fc41f5864b02a94c260f5815f0c024c240d3535191464d3643a87ac9ac734ac6a1828f1aed34de033800e99a30e140d44a6b8dc229aa5efcd631a6e0fac1ee8cd1063a2f7a977c7550ea61d4437b865b0d312f663aa875317b14b9e31a80d90ee221c23cad27310d51dc63b88794a5172224939c8c30f7d496e33386bea477142493982e09b5301840bc4d9d8ea61d4432f86f89af3196433e4d4f8b4e4d3210ec1f90439344631a8709261621ba603cd6724be34e2602c7550ea61a12601c3eb07ca0c02600c44908012fa63aa87530cd6094c33f4bdf86260e0a5e4c7750f31202e0f5880a975b01840d94b1587a620543b7889d0e112b063a292ee8ee71d543a9866b049619fa10bc2170ee61d443aa869f0ea62b0410a86970caa19fa10bc773042e1d443a789ef0ea6301c6048bc914ea1b845609349043a092c6ce8d4f0e9e0fbc1ee82a91a6e0a3c5d64ac18ea21d545ef869e94eb1d543a987510df2196c34b47b98f7222dc3d447738ea61d3c603875118121dcc3708ac117911dce3a887550d3e01b43a78c050e8a193c31e83ef07ba1a5c9a4868917d22c540448a7503de0b1427686cf11261dcc3cb80d901420ab42698bad014e30025f4c74f0ea230243a286450c7a0f941ee81eb0bc20e1439688bd0ee61ef40d3815b06da171c5f4816118052f863b8888e95831d443aa869f04fa0fac1f286db0615085e3a887550d3e1d4c3a78c0718121d1432583f107d60f9410b808f162a007c0ac8be115822f242bf833d188a1b6c012830a97c31d4c3a78c07066e1d4460486e10e8a192c1f883eb042e023c58a8159188a15fc56042178ea61d3c603875118121d14325864507e20fac1f28bdf0042085c5e48159036e1b8419b8ac1162a15fc6224bdf87de0f941404bd98cfa1d543a886550d312f56384842d114220b6448882c95fb041407f8afc96ff22343b7882b08591f863ba87e096031d4c3a883eb07ca1bfc202802906010f3610a830a87070e0c3a7875317c21d543a8869717b20f3255dc2c509da1b3a535c37f0e590f3653587550ea20e0c34b86990e9e19141f883e51a220f345808093036d0f363a7875317c21d545ef875117c61d1432583f107d617841c2872d188a22d41e6833b067a1db45bf8abb11160564367805309d22f52688c74f0ea62f843a88be30c96191436d86df251531161c285e117b71c243968bc591362e3645b88b494d71d543a883830d2e1a643a7875317c22f7c5f187450c8a0fc41f28b8d16fe0cec1618bc517b61c2444d889d0eda1dbc45a888d0d9e18ac276872d14d60e14046935697b71d543a883830d2e1d3c3a98be117b315dc2bd8bdb07ea2f525e2c7510e9e1d4c5f086dd17c52e363a88753171a2e8636b853b0ded2e363a78b8d0eaa1d441c1869907d62e849738bc497af165c2a1852497431d3c3a98be117aa15ec3aa8bdf09d21d445f1874507de0f7437083370e1219f43358667113a34dc6ce876f111a1b3c14482a917412e363aa875107061a643a7875317c22f8c4df83eb07ca0f745c692e7178a1b846bc8da8971b1b5c33986608fdb1dd43d743838706196c92d8c4487071d3c3a98be10ea22f8c36e8bd703fa1d3c3aa8bdf0ea22f8c3a2806d04fa)) (q (ReplayFast.packedGroup 6 0x6cc59185df0c6a11d422785c3183616842d18cea963f1d443a78af116021d1436d83f107d6192c0ac8ac70ea63084455811515ee19141f28c13080a03fc59181b3036e021c0798b1e96030fdc1fc8b0091572bc421987510e9e0fc41f5864b02b22b1c5d088aa8f7f1d443a787be95e31d443a983eb0eaa1a1433e86570cd61be45788bd896c313a42bd8bd491571d443a7864b0c7a15843dfc7bf11562f8a560c5e119a22b043964b218ab604da58fc7530ea20fac1f28b1f001e0fec01483010dfd2c7e1f583e503f20c046ce4b0f804610d420048ab8ea21d3c4558c1695ef07b419e857f028e4d443844ac58bc20e1439681a5158322f43dec8750f7929de3348420916b10d402d48ab8236335a3b6c76d163e2c3c0b18ae48edb1db45b0815f17f12266334866090af215c44c836306ca34f244ccd5906be35aa3e4c16319f11dd63ba87c890af337c67c836119c51ee645586ce8edb05840ae8b768c4f19a4219841c879b1a2493b41278e9e049c57b43179a763374690821786ca099a093c7510e9e2f045de8d8f175503560b08cf881a710cc20140498eaa1d3c32283f107ca0c5c02481b71641012618b874f0eaa193c1f883ef07d60f941ee8049022a034c07892e914ee2b1406a821700e2309c0a08c4e81ab1d3c3a98755183a0fbc1ee83e507d6012408a80d325d22b1432783f1062e03c453b8751183e035409386df0dc230445e583f517fa301401a8c2700de0f345cc41278e9e1d4c3aa8c1d07de0f741f283eb0092045406992e9158a0cf42bf8751183e1d1462240d58e9e1d4c3aa8c1d07de0f741f283eb0092045406992e9158a0cf42bf8751183e0e142f087450db62f6a069c7510e9e1d5460f8753183a1d143b68ac50afe0cf406986db1889034e3a8874f0eaa307c2f083850056034c60881270eda2b143a98c1d0afe0cf406a80fd18d62f2a06ac1eb01a9049e02481150eaa1d3c325863d07e20fac1ee815b03c22de40af81271831034e0698049022a1d3c3aa86450c7a0fc41ee862702b607845bc815f26c5189e3a787530eaa30743a88c1f009204541c285e10c960fc41f586270f2315dc0f5833d01fe03560a587b90349034e06987910eaa1d3c42b8c1900d2012406a87550e9e28643b7c023001d035608a87550e9e192c1f883eb07ba4acc0aa876f16f1034e3aa874f10ae3064024811507de0fac1f283dd25d22b1406992b317be2de2069c7550e9e03540698c1081ab1d3c3a98755183a0fbc1ee83e507d6012408a92e9158a0cf42bf8751183e1d1436f92f101a9034e3a787550f2201a450c800f0e9e1d541f783dd07ca0fac024811525d22b1432783f1062e03c453b83f917fa00d4613807101a6085a42bc5970f22204e03487f18d124c6a3dfc3eb07ba0c823c8c049022a1d543a7863d07e20fac1ee81e116f21db43b7cbdf15891db6024811526a5049e093862782aa2b12093c74f0eaa0f7431e8049022a0fc40f08b790c96049a1e3c3850bc21ca45e2870487071dbc42b8530824f046460a850f0ac5034e3aa874f00460fdc1fd8bfd1822034c093433b8eaa1d4434f404980921db445a87510e9e1d5460f83850bc21d4c60e874507d60f94535872d26c22f2a093c74f0eaa193c1f783f1062e03c453b864b07d605646178035158903563a78755116a1d4460f83850bc21d4c60e87450dbe1cb2069c7550e9e192c1f883eb01fe056456240498ea21d3c3aa8c1f070a07ac18b8753183a193c1f883ef0f52226c0698bcb00922b142bf833d0292051c01580ff01e2304453b8033006a2e0c5fe80d503fa08545cc806f057a0fd410b84e70fe103563a283eb07ca049a024c64b07e20fac0aa83170e9e1d4c3aa864f07e20fbc0248a7701e20134027868480931d3c3a98755183a035460a80d317960f1c1c1833b00922e0a1c1c74f0eaa034c5e580d5182a226c1c14127824e0c2a1c1c3eb0e9e1d4c3aa8c1d0ae21d141f28305024f1b6c382404987e20fac325815900561d3c3a98755183a15c443687910ea2307c2f081eb14321d14029804917fa13ac31a933701b6181c60c80a116f2049c0bc8185001d03563a7875510261d4460f838503d61d4c60e8745025a04bc5bc838306620e9c1e9874f0eaa034c5e587530c960fc41f5815901aa0f1c53b804d0d090f1e18b87550e9e0b0415e8b831a3a2e6206ac7550e9e013c0298a7705822e0a069c8130f821ea43a8874f0eaa307c1c281eb062e1d4c60e87450c9e0fc41f783370eee2b143df86270ae215ec60a8bfd26a604b40978b7907060e9c1e981c7014203b453b80d50eaa1d3c32583eb078e0b040698b83038e014c5bc812d25a503563a787550ea630743df857b17fa15c460a86270f521ddc562833710261f043a88c1f070a07ac18b874518a204b40978b7907060e9c1e981c7058203545c18053184d1efe3a787550ea6307419b8751183e1b845604777866e07ac2bf80fd028d0c5e3a8874f0eaa307c3a98c1d00da4d5456281ed0afe0cf45df8bcb193a226464e80270e9e1d5418b8b7926aa2b140f68a190c8a0fc41f281b302b601840ba8cc3001e2fec459817707421ddc60c87bf0c02070a661c7510e9e1d5460f8753183a2efc5e586e106fe009c50c874500c205d40078bfb02ee30642e987170e5132763a78755062e2de49aa8ac507d6) (q (ReplayFast.packedGroup 6 0x2eea5e0cb8316da2f046ab4b99978a364a22ec6550eaa1d44322863d0b8e117434b4b8396da028432a87550ea22e6422d8b82978b19543aa87510d322db4050844f1732355c32a87550ea209ac34b846d17962f142294bcb96da02842278b99094a12843348d76978b20e443487e904ca2f0614a828d0cd634d23e4c7150f912efe327863d0cde19c4266445b88b61a5a5dec64f0c7a2e642694b6d96da32640338d9297432e943898ba896db19543aa87510d322db402f8c9896db199c13586550eaa1d4434b846d17422db25d6d2bb04cd2e861f7866707ba2e8433582a89743191403283e507ba0db41f881b50eaa1d4432a869708da199c1358af5107221a43f48ba095eb113c322863d0b8e11542298bad01ab0354024c6a90d4e012206ac755024e1a8c5d38af50e3203525d6cced0b5a368a5d0cd5710ae099a5cdcced06ca368a5b6cc9316da114c24f8669190d2db66ab883910d21fa41328c7f0cd631ea5b5c7550e9e2db45b586a5167d2e6632a864f0c7a2e0c33684ce970b19c41544b838eaa1d3c1f783dd0d861af433782a696f70e540db4b798e9a33ba5bbc2d101d92d8630c855e9647140416c80ee963f007c0d84b0189ee179432946cd8e9a1b32578c4ff01d92b1e37a85ed0e6506de0f981b694f30e1439547a78c5a189408c8709038649cc3d348ab804630023f2c12f068606ca3dfc5830c2e13c432947af8d0e1b1a3ccc4e308f11e5631a8795038d1e5e0f5837702c20692384c5730232051a35bc1ef00e2177c0d4467383d60e0403781a887f31d242ec86e90e590cee17982f91fdd0c2e03184648367161c0aa4091812202843a8874f00921d543a9874507e2193c325864507de0fac1f2830b0366017c03281b5164607ac1fc80f114f20b142768abb112621d43cb80db01b201c4604833b02b22b1c01a80ff17fe0fd460943f988921a1433e825b0caa4a1219dc091061606cc02f8c4f067632dc3a8874f0c8a01941f283f1036a2c8c3a98c210c9e192c1f783eb01e205646178a79158e00cc01a807100de2e145ff8c0917360fd468e8af086170cec3a8874f0ea630841f8864f0c9619141f783eb07ca008c0138029036e03c41858159164629e45e68ac701fa32dc61786e5006a304c1fc8bfe83671d443a78a1d0366003a289c7d9045106ce339833b0ea21d3c3a98c2107e2192c1f583e5036632dc2248159158e144c60986e5060a2f32339c7510e9e0fc4325864507d60f940d9844902b22b1c2898c1301fe2c8c5bc81b68a270cec32586450a82144c07a87be83670cec3a8874f07e2192c32283eb0806150428980f50f7e05545634091812210cc0d94177886605da0d9c09102ef1d543a986690cf902463a8874f07e2193c325864507de0fac1f2870901de29e40488159036e2b1c591817701fe2d8460981b307ea1dcc9a487ae83671d3c3a8864f07de0fc438480ef14f21d543a98773115505de6278c2f01a231ca048c7510e9e28741f8863d07ba02445bd81e503c6009c57e40918ea21d3c048806d0c9e0fbc1f8870901de29e43a98c210092192c31e83eb02b22b1c013817717fe06cc0198b8516ee31cc65780a3014a2c045e08c0f196a133c35b87e483671c243a787510c9e0fbc1f880ef14f2024432580490ea6308403683eb02b22b1c0bb8bff004e1d546158c39185e028c0528b0116ee2f046078c430d7219fa0bbc57f09da0b140f7803501ba10b43cc881d106102463a8874f143a05dc5d6800f0122023c58f8b9a82ef1d443a7867317fe193c1f783f10e1203bc53c800506761d443a78a1d07e2192c322863d07d60f940ac81b3158e2bf407b8177006a15042b08c1b1882304c2838c168ce71c24325864f004e2de43a7875107de0fc40778a79143a191431e83eb07ca0f740ac8c2f18e632bc0d98ac700662c0457e8b85196a07946508673262a2dec08b926f17c52de619d87510e9e28741f8864b0c8a0fac1f2815903662b1c030800f01ee063c1828c13020a2f3240ac0f710292dde19d87510e9e0fac1f28b2301fe03f46098bcd07ea0c2c10a809e96c30cec3a8874f07e219141f583e5036e0c2c59180fd17991c262248708963f1d443aa826b0d3d2c063a8874f0c9e18f435084a709aa303a384c74f0ea21c2456387530eaa1a14129804d14f222ae94d87af8c9e18f41f783dd11551c2638481150ea21d3c3a98c2117fe15ec02484e9005607b419e81490f5e2074418842c95e32f343728c128e131d3c3a89353158e2ffc01587550ea61a1412d87090ea21d3c3a98c21067a0cec024874507d60f941858bcd15e22d82384c74f0ea24d4c563863d07ba0fc40f28b7b0e123302578c7510e9e18f41ee83f103ca2dec17c8ca10e131d443a7864b0c7a1c22455c4d5055e1d443a78c0f00922f0435387510e9e303c3aa8bc10d86029c649489d91261eb643a879681b30b1427680d888eb0fd437f433b8676112423a47098232159c60b447586761d443a9875507d60f94342867d04b6195c92c433b8ea21d3c3a98c2107e20fac3258159158e15fc19e86db0e8a1c2445188750f5a07b4455811502922bc444e889f10de226c45b883d0c9e19141f783e517422c0458f83f5181211d40db80f1164629e43bb8033179a2e1468e833a88eb012427287510e9e28743a283f10c8a18f41f2806d15fa) (ReplayFast.packedGroup 6 0x1849354c0586be2e16171826716f70b9c135821e95ef00a42024ac58052087a560c06501e6003a53cc45314d7108c23684008f432e143ac4103821a040c17087a10245230e2d4835f08ae0b9445bc807107522d62d4850c91531284209489f809e03ba44bc3a925f1068e0f581a2878f1d241e3489183d62b02405c37d1015220e3a48c4490fb175498447458d421d123c8c5db0f2121ee0f58ac490f307ac96047d180d21f4243bc74b15ed21d601188b48e1307b438447998bae1e62434c74914f121963a58a6a903b0d0493747078e961c1a381c74b0e051c063a58700834f07ac0d341a583d606920d4c1eb03511cde3a387368e731d1c39c47058e961c12393c7490e4d03760f780dc8d971d3436546cf8e9a1b3a0a5c1ed0295051e0f68146829307b40a447298e921ca2396c7490e591c963a487248e571d2439547fb903a1fea3f9c81d0fe520be43a8864901f21d441747c790ea1f1a3b4c80f0ed1201e40788068f4b203c3d24781901e1e023dac8690f691e7e434879e8eff21a43bf48479122211a41fc891107d1fde44887f68fdf22443f7486f913e21ba42ec89f10b920ae44f882a90e322dc438483d916e20f2430c8c310c11ece44187b28f3b220c3ce4785912e1e123bdc8a90ef5199643e866490e321e4332486f90f6199231ac8770c6921b6438863490d721bc31a481990da18d240bc86b0c690f4e40c83d28eaf205c1e940018eae00023b4c76900011d663ac8000838707a40e141c583d2071206dc1ef01b5071e0f481c696f313a45bc4b1f83e62c7a047c08f16f52b1e3a88ac696ef07dc5bb4af183ee2bc2600c02725c106ce0fa81b297ff00a420143f986fe0fe206cc1ef01b11e5e2ea879695771d3455d4bfd83e24ce2078c1f701e103be0fb80ee81db07dc07641b183e606c20d7c1f3035d06d60f981b483cb07c40f241e183e207825fdc74d243905660fa815882a707d40a9415583ea0552117c1fb045d08c60fd8230846707ec11947118ea61c4210dc1f9043508660fc8218843f07e410f41df83e2077a0f1c1f103c51d0e3a787428e831d3c3a0473f8e9e1cfa39ec74f0e791cce3a88732964707dc59147e583ea1f925fcc39526051f7644f87dc97df0b94401826690370f4c31a930f1035204640883d297db0f4c40e881a97c70b941348803a5b2200a5efc1c9018d2f3633684c908412ee602f80df01312ede07981c926952ed622a850b08da4a625d9c0df018d2dae0328b6a9763115c26bd2d10a19134614b8295229d0ac626b863b09a10aae15583d905611fd646187f49757369c3318d16974f0c34172488f89da18d44388891111e2aea41cc721259e20e23a2c745093e322a3b0c7610001116e048845a9747034405748ad81aa4a8242bc5ab0a151e36434878c855f16ac28640d58cd219ac06a41799aae368414a8bb081ab05e43338bdf0c7a193c05084d507de0f7415382af01aa19543a8874f07ca0da442b87d10e8a2ee45db8ba30e2a36ba42bc3e507ba0da40bc866717be18f432780a109aa0fbc15387550e9e215c5d18ba717561a8c4564bb19b2636bc5b68d568ebb1d74000485f908e224442f48ad8cce36823e8c5bf08d51b7644188ac855f19a433581790142193c325863d07de0f742af866709aa0abc5ef8d7d1a7236646d084a71762151436e474597aa2f346bb46dd8ea205e46ab828d176e1d4c5da874f17721d141f283dd1b5e1c543898ba325622ecc1b6817d0fc62bcc45487d124e21b741988c4497bf2f7c14682971a992f7e9b38d2097b7104c5ecd2330fc52f5625284a71ae12f362508d889797104c355888110452f1694e822a9103225c4404bc18b4e2efe928845687f70fec2914bbd8b5a115a5ddd2a7100d2ea62408466974b08ac5d0c7650fad2e6e13882669713000413492310eb92e1e2a48b9882f3355c335817895eb03cc0e4813c82f305e433383e507ba0da41f782a91b5e2bd46b3836117122e1a57ac66715e92e662098821800220844548758971319543aa87510e9e2eac5d4871324fa2e925c3c7550e9e2e8c5d58ba70d4636825c2c8a926552e0e02880c682f3355c0bc8d9296db1d443a78bb9176e1c5438992ac82f319ac0bc86671932193c31e83ef07ba0aa433484cd15ea0fac1ee80d516d60c949368c07173d2dae0e480cc90ff22a443f4af59b420a3c69c47c9a55208aa22ec5430825024638c871701210c5e0e4832482f30c5c6ab8d930cd2117433386450c7a171c1f283dd06da193c26687c924da05e23e4c36519e5117633383e507ba0db432a87550ea20fbc34b869908da4c0c13582650fd221a441c845315ea2e149a743178c8a18f42e383e507ba0db418b8d591a8e337c2d686671a9a012422e845b17d51176327863d24b9116e024874f181a1c54605431785060f941ee836d0caa1d543a8866708b61a5c34c846d260609ac57a883910d21fa41338b9b051e19ac18b445b8c8a18f42e38d9519d236241b2828f009234c45df817887e3009c20041798ea21d3c5f58bef0e262fb206acbc501aa01a46c9412797121a8c5c340d596da028432a87550ea2035422d8bbc81ab11741f283dd06da0fc45b680a102f20fbc5c182ad1aae1d443228b9900c606d45e08127174203545b58bb717661f245d14ba18ea2368c5cd8ba081ab049c3aa80d50d46)))) (q (q (ReplayFast.packedGroup 6 0xa0c5f14bb9867a15fc38386cd17c222825d5c02904352e5e1b2826897271b3444e80da96db0de440d48ad86260b823bec06517bd1dce5fb815d16391dc61b08be28eab16b41b292ac8ea7007c5dc47518b52142a3a7c0690b7e11a223acd2101610fbe21183eb89424b1a06ac02101a90f960db818882ef0ae40bb43dd8046100210ad2ab08a505de0e280db0ee21f1206ac24904350126024828301aa1d543a9875107de0f941ee81770cfa112410a86990d2e09ac24982810ee60aa43a7849707d6350c61c935318c10fae1f783eb07ca0f7445692e318ae4d4c619421580920fbc1ee868705521dcc5d5875501aa1d4c33e867f0efa11d410a8c0294eb305c91a474f81aa1d543a7925e903f08d495347d38d0e19823c0ccf908a511d63a9875108ea29d23bec7550ea21a7c1fa92ee8e8b0a5c113464f93221a8c4c5464b82620782322c04701e118f65c6881889af49243f443cd88da149c57b404982ee01221e3c4590b8105e638983c6824f169c26b4091974208a2024ccc71b421d5406a87530cfa108c1e6864f198e18f4266875107de0f943a2817900921dcc140869f024e11b4048845b893e4b1a048cd4319fe09c463040498eaa03543a9867d079a05e422487450cfe08d4211864f198e18f426680490122191422d828f081e30dc62d882900261da222dc3ef07d60f941ee92e318ae30cc009840f103e208c3bc9231106a00fc229845700e6165c133845b1a7519160488cc70eaa03543a9867d084619fc11a874502f20f3422480490c9e18f426683ef07d60f941ee88ad25c62db469d4091998e1d5406a87530cfa108c33f82350e8a05e41e684490092193c31e84cd0c890126024849f1a8634ac61c8c610026089c3eb87d30efe490c918803f04ca09a4039845501224d3a322cd431ac62db46c041798ea61d5406a867f0cfa05e422487550ea20fbc1f58c9504c105e63a2864f198e18f41e684cd0ee6124c01384050c8a05e46a18c871b022f5414a8b6c82f3193c31e84cd093e05e464c46458926009c0fd80d50c96191431e83dd00be4abc11980cd0262300c0f08a75267e15023a2c7530eaa035433f82350cfa108c3278cc70c7a0f3426683ef07ca35c46a38b931a0a2e5c140874500920a54645924d249630ec0678017007e103c3c088288e8b0f941e68b9307de2e5c140826b1a0a351c6b887530eaa035433f82350cfa108c3278cc70c7a13346328d3117d230ec00b8d950efa1d142078ba797b209923bec0d5249608cc067803f1ac21df41b09255174d31963a9875501aa19fc1f783eb044222b4130924d0e892e5e1e68b931a0a351c3aa864f198e18f426687510d3e049c138849318c9049e3aa874f024d2e4e6a387530eaa035433f82350ea21dcc12d8d3118760a3c11387d70fa648c491e869f092631945c5c0130ec9231e5f088c6824f2e4c0938b8a972701243aa874f17261a945cb536f8d124db6031848708cd4dae42388c6a6d30d845f74cc781aa1d543a78cc6a6cf1a2423353658bc6171a9b1c02908014d862c2867ca6bf0efc0f148219042103a9acc4230d014d5e1dc935586860c7a9a9c013259d4d2606680c726730b2c0784c158506305299bc49f08a54cae10d821d04d60b9c6d1531ba486114a98acb8d26494c3e13182e2a6131d9c13353038f0a1d7297cc28d24c94bc60fc866098ff09ac63f41678ec21ecc0b352e983c20332970c38f058e0fca96cc66d08394b3e3b38264a5830bd462152bb86924ace2c68154a54f0b9c10e529b8cd64a6a950c1350b0e157a94ed30b0e094a6e125822ea5331b0416c80c885ff096417f821ca51313ec5bb4c9399264a163f48805180949f60129236a4ef150c20f526d863e04d2935c46d080933e667c883aa4bb14ec6be525986be2f8a923c669083933ae2248ceaa43b007c0764daf850609a204fd2550ec1026e04f8003013536a600f805a9b4f12cc6794a79894229e26d1c267064f200c1714323864e0f5c1914a7994f2103a6cec4330801366629d84049b2703f40a54d8f8d0219f41a787109b13097c3884d7d9ab2148a6bbd2d5080135ae29d8d678a423566002840484a309441174d578cd6094418c82309a9b00543b04d3d88460ff269cc4571a6b4b44285424f849e08ba0d6c18b03e606b43294d218f1a1fa268ec02300b1345e427850899f31dac1324cf3885e1072677c43307f933b614a826499d7008c2014ce98cd24a22205c49f0815338e00b876489af135c22a4cdf8f8e0f4a66ec4970372033266bc28d045533469158264998708fc40d486d908e21b2660c027080610042c085eb0ca532de2c28710996b0c7c657c343026d32862118527080532761468264992700a44289243176b16a45da4c7f846a086a63dc235046131ce124821898d7100420284230a4e1044628d28f0a11313e0a080150246311695a876098871d9440282e098831da4617c83b08a530ae00a8768984f08cc11781cf18430d04190424785fe091c10e4c1f85c204142844c1d8bea306e1cc81b698330d4c13344918922101260bc0150ec9305618682329827115c2a18497084130462d4841d083e125c2a1845725a222d2607c2a3045d30361418264981716a445a835f109a49d4918830d04d20a0c119424d849a08ba03dc0d100261d743c2807a981308d4141822e980f) (ReplayFast.packedGroup 6 0xf6c0ce9409033e0ce43a687410eda0e8c5748a43058a2aec17d889511162e34537837906e6202458e4ae98e9a5044a0486db03ee07c40f3815d06ee29641628abb112a222c5f68b8d066a2d3c378877316ea1cb2537c6db03ce07cc3938bed163a0cd4404c6f115f50bee0f881f3282250343b68add0742502436d81e706ae501c1b186ef0de22c5c57d8335020a4c9440482fa833f067c0ce433983e207cc58c815d16e1067ea08940903ee07d433b867500ba067c6238033007229ba0cfc1f103e62ba40ae8b2e833b0674a108bf2833b07c45ac81f3282250343b6860d0e8e503c0fb8a6d03ea2af458381e7058a13b455d8893112a1eb40ce8b810cf62f9401a857d01ba067c439419d80660ce406e819d17d950860fb8a6d03ea2af433b867517022fd602e8033188d2c6ea088b1b17e91dcea0881f103e61dcaa0fc7410ed95076224931c9b4b16a49a246e39b4a0fa4326871107c60c14a0881f103e65074a0f816102c62b3c3718ae0a83f07c40f98b1b0dc62d3c0ae8afa963707c40f98b1aa83b5044a0e8bf50dc62f1aa0ec1f103e62c2c3718b4702be2be2a0dc06308d1497636b925ca8331b4435e54178e82496e34386d124b5505636886bea827130c9ee541183e207cc0c68cf0a52b0fb41ed82a70cde0ab2628c68725292f7e3448b7380c6121c23447b790c21eda2d8c5d30e2e16c240dc25b043507066288412837f2e3439541bd8c1a2f7a0cdc1bd09da0b1440d83d30336067c3d6934d01b206ec0a341bd858a07040df81bd07a61eb49a68b72a81f07c45ac81f3075e1db4a06c63f07b61d025aec6db0e092c2e0f881f316ba057c5854b0d83e207cc586540b83e207cc0fa8a8302be2a6a5b9c0d9032e051a58dcb1b02ba2dca5bac15d0bc22dd2a04c1f103e607d4551815d1519337e08b832f19be071aa03c1f103e61c6438a8772a80b07c40f98713161b2c345af4c11886630423adc483004e4db423493af18761002205c49f08061014211846d0eb6102a6b8c5e91ae12b4e0f581ef03d228e40278ad2a80707ac0f78076a80316340ac53ff852a1aaa60dc5ed18354ff60b993fb8bd206d29fcc1330c3607826d4c0ed1b5203ba9fbc093271914fe29e853f07e54fd69528b0125b14fce20f84f108414fc61c78300a7df0e5c163828088eb11d413452ed855e16ac97653ed88d213bc23553eb80460ffa9f4c435083d4f9e2528bbe914f001400188a6a7cb18843a053918bca2ffc27b9390a7c7196c2924491804e12429f0c48308c94f7e2998402a7bb1a2c2355237803e48da9edcd310c2211a29ecc66908661a029ebc24b046131ee1868c7b04254f561f481f107b607d493653d386a60b8a5b4c1f103ea2a7c08d8b68a7a3152466952758a920c4c93a53cf83ee07c425e80c6a79b0bc41714b2183e207d407a8b20a79718341d781c4a79303fc28453c78ef61d629ccc4f527314f161a3833f0461087e32d838f07261a72012c02504fa087a9e1c06503922edc07993c183124efe2f481b6887f10fc20e53bd89422e629ddc05b00aa160c27f83f28f270b1427686cc8ad30cf42bf81490f26036a2b2c5690c7215929dcc5830abd4ede27385d710d54ed619e8704a76718840f243f189060fc29d8c5890b02107a13dc6370c86134a13bc27b04ee0dc2563c393158d4ebe03384bd08cd4eb62108d430d854eae5c687da981f19bc60753a98d16130c233431b863608ca9d3c5490a114e9627f80eea747184426a53a184920084335929b043a0354024c23107720cfc024539f9046103a9cdd39b273e129425391c2a73f474425091c6a73b0f0c31081e2a7373dbc7b4849f1ed54e6616580bd01d94e5e1668698a72b184c3a053938c3a34ea9c8c60f07e6160c2c08bfea71f00a4202846926c6162430885e309e20fca580c60f160134e62d38d38a71b17cc0db538b8bde06da9c4c21f068e086a12bc02104ae08729c3c66f054608ca9c2c5eb07e54e0e2d3850ca70313bc2694c73804231ca9bfc61d0e854df61a68134a6f719c41195379828201029bbc5a717614dd630886170a494dce129822e9603160c5805371894a115a9b3c47f08620fca9a9c3bb0266186c0f2534f8c3e1884363532d859e0e241b84cbf997e30c498cc1f703ea00841248054a62f152494952ef86d20622970c6990d360e4c2f88732a55719c420e52a78c36077a925c12508261e963d28828a47b185c1f95235800a0044919877b244e104402082290a8604fc18681389b430ed430a818703c1365618980909b03017c06f801f0ea6025c6b8c3952665358e35e80bd0d7d358609581549a8f0afc3664d438c3234ee1de87409a6312049b34d2b8b260d440ac4d2185b203c2682c5830b2204e267fc59302a933e600f81b6998f11143414cc18cb219fa64cc49307e132563688667190e322e1e086bc990f199c36886c098cb17942f5852298c3027404b82d101dd316e368869a809301249704c57809233020d6c04903592c060248b008f7f01243df4c3b80924c5a61cc0492659194e024931887e70124329437180920fca1b7c36106ca3eba184c36f07aa0dc2183c30907be0c1a61bc01f029a2f623b9c77316e92c360af8b0c9867027c1724c03861a2f8a5f4c48311552f7e1d787389673353495a811e96672b2c59c816116652f6606f805697ab)) (q (ReplayFast.packedGroup 6 0x5542c88058990f025404c85f32665125624a83f298df18449b24c218a861ee25fbcd3508a92fd62ad841e97e74c6c3e64be788d6119c30785e50b892f96225805897b308cc610822e978f0e2c9994bc38aa24ec42904b8f86be0b8a5c0c46b27da48f25bac31926fa08c25b9c3bd0d8d2d161df86c6956b2f0c5a2811915692d7630a81de956f2d745a68117156d2dc678c8f1706be3c4a5b3c34302a92d7608e811b15312d6e1df81e496b30b2c0774b3396663c3c1788f70969f0f043a148a58eea229213fc7410d7909e613f827906e12cce17982f91e0d2c762d4845496374a340914b1984a6016a58bc4bb08d64fd42334b1386ca4892586c28f1ebd2c2e21d8555083d2c262f185eb08d122b617988ac960f04fc0204b058b52494a581c83b08a92bee2e280d695f30d8c2d5928095df2c0423544198b0e1062575c2cd054d2ba62a48d1695cf213c2854ae383da337a44bc747112d06660f6819885f707bc17d4ae187620c820d6c06103590d5e1ce8356833b07bc0ce475b80c61d6a56ec66d27592b662179366959f4e3c2334891870a224255ec4ef0b91169636b85a486730aec19c4abb89024f6a537c01f15f9290e00f8bd890f71d2443d419f8afe067a51ec44527bd22862bf93b4911f03d4917488b80c64f82441c687190d21a61a18d6090b71a1c64a481d8cda369a2f0c5e110d120361dc881c90130eec9fc47ef872a4fda3f6c067279d1ee63388420887f19a421f47a987864f923b9c3c327651db6338841e8eaf4c649d047278a02348237ac35119fd1b8e1db9394811f17bc047463d801e015c07985d5869a05522e5c4f501d9172627884008b4b14ec290859f800a100a297c4a7052e1f22273c3d907ce0c721d1c5cb0c6e17221c1c5e70e650dd616382a686af0dcc195875686731a9c366427385920ee411682a683430f9c1f08300833f0cf4383419d86ea0af45f6419b829614c442a87a8833315fc19e880c81af50440fb81f103ce07cc0fa86e30db6035c0ce8b1b0e96067c1398b59157a29b4a06857f0eda18340cd838106fa06840cc8385171e2f1c5fb86f50d2a2fc45f38383276d066e0ce81f104e62d640f994110dc650343b683af01ae2c6c0fa8abd067a15fc0fb8a6d0e961b6c0f3819b171e0af458a419b833a09cc0f3941103e22d640fb8a6d033e07d455e80d716361d2c19e81f30dc650343b683af0afe066c5f9860d0db61a44349877317ce178439684e70c7909ce0cf80d7033a2c6c37186db282250242bf833d04e6220c3b94273a82206740f380d71636067c1bb9409067a07dc0f8815d14b207cca06876d07460d5c19c874b0d1e1a445b38b33013601c415e8c6f0eae0d943f7827286af1d2c17dc2c509da1ee20cfc0d7033a2c6c3a586e30db650440fb81f103ce07cc0fa8b0714862a3456e857f067a50343b6860d033e0dd41bc837315de2c7457d86950dea2c4c58b929d276d067e17d81f103e6067456e94110dc650343b6860d160e0e8406b8b1b03ea2a3419e857f03ee290c3a586db03ce0d5c15e82c5033e2bbc19c87730d261c9c5898b8d09ce177440c43578e96079c58a42fb83e207cca0886e3033a50343b68b0715ba0e8406b8b1b03ea2a3419e857f0e961b6c0f38357280e2c540cfc1f303ee290c5839411057a0b14577869106710676a08863f03e207cc1ed819d033e1c64a0f419fa82206740b081f103ea07cc0b18a7b01ae2b8419e857f0e9607dc51c86e30db618fc0f383db033e2b5427385d10e0a22844518be110e62aec2ff8adf0eda1b443a1419f83e207d40f98a7b15c20cf42bf86db0e0a07cc0fb81f11472226c4508b8d17c214bc571868f15762b7a0cec0d70dc61b6ca0881f703e6502c585857f067a067451e819f05f62c0c382889b11422e345f08abb16121a3c586852f8ba61c9217dc1f103e62b4430081f7147a502c19e857f0e96079c27385d11a21067e0f881f3033a2b4430081f7147a5044a0580d716160cf42bf874b0dc61b6c0f3859f033e2c0c2738d10833f50442cf81f103e60674568860103ee28f4a0580d7161615fc3a586e30db6079c0cf889b11462e3443984ed16121a3c3498b0d15d61cb20cfd4112816035c585833d0afe2d74371419da822502c06b8b0b067a15fc3a581f703e2079c0af85d5149a0674586819f0b5a169417d8b550d1e223c5ad42fb89ce01c440c883d08ed067e0f881f7149a1b8c36d941103e61c144508be115762d6c347869101362d54599807318dd0676a08940b01ae2c2c19e857f0dc61b6c44140d78dc650440f881f3033a067ca0582fb02be50343b680d7280a14bc5ab80ff197514be0f886f3168e03f465d40d783e207cca08819f05f6057ca06876d0bfe1d1c0fb8a4d0baa502c36d81e70dde1bc45ab8b470af203fc19a80d685f750440cf940b0db607dc0f881e703e628f4568940d0c021db43a382fb0dde1bc45828af90b9e15e419a810501af32ec2d685ab196614bc3448b7310b6215462687ed1032035c0a542fb83e607dc51e940b03ea2c34a0285d30e4a22ec5f08abb161219dc33a8bf515cd067e36d941103ee07c40f981f502c2058c51c8a7b281a1db438c819f15c60de439388bb17c22aec56f86770cea2fd4564419f83e207d40f98a7b0dde1bc456c8acf020a32ea0cec6e3282218fc0fb81f103e6) (q (ReplayFast.packedGroup 6 0x5236a4690b6aa7f2c24a9f555d8bca11642e3555b8bca171aaacd0b30376414296dd2db0249555e24b8d30aaab15942b1858308395016062940501910cce1b98332aaa717bc99955518be606d2199c33310211fee3fd88caaa9f0b64076554d8dae148aaa5c3b9059a0dc2aa4c141002a0442aa3c55502b204d2aa2c6d12a871a6c34b83970bda1ccaaa0c6d70a761482a9fc581170154f62f185810c1e0fcaa98d5310ded5496a928402aa77001c201553989e619f2a9bc4f909ee35e2a9ac14d029e1a0ca99c67d05ae4c72a98c393060154be1dd831e8e37169c38d552da7da4cec235552b86120da41da818aaa530e1c1805527813e0b8aa92c4051602148a8acc36322b1548e0fd9156aa43001c2478404aa3f184c292551d800e100c00681fb03f219642c6858b198e04e433e82d706820982a8dc61107e5546632c834706961a0aa8bc997133610244cf5385880610042c093849b1f19646c75515831218540c85513851a0a548bd551183f6003aa87c28d052e46425d1c789174554361b08e0c95c70e9c57148978c0a225a17dc74d05f54de600a9378a90319a4a405391a7222bda448c74911210ce626f833895771a2455d4d6b8dae35aa585c6691615542e33493e8aa13007c06f8058a9fb019ca7e42fd90b609fa11fc23f047a0bf220cc5910831541e05885972a0b0d4c0dc8192aa070c8c4be55018b2e064aa2cc28d28b153fe2de846aa6870a349a154fd8fda196400752a589764a92a7dc49708c553e6344942a846319ac1298230a9ef16a490654f5892e220a3f6c067097a1fb2a79c60f0b8953c60fd8d36a9df12f420e4cc3847a330aa15c067285552f6a5e94c4a9db1b4433e4c37889a30daa75c663232553a63319076a9cf04fc09d54c5a466489c20794c5044d539684180f321c9043e0f581ed021d538e84e80f3207153860f481ed023d1c763a387490e39537e2d3849f262d537611a8680a9b7130c44154d98b2e2f7aa08c84f2821535ea2e8760a9ab075c06340498cd60122a2ed2550dba0b8ca2e871ea9a716a48d654d18b5616a48f754cf8b5647ba3a2c7d70e8953362d48456a997186439e54c98c325062a63c5972505531611a9358a987420407990e29a6b11b469a54c186820c7aa5fc35f294952f636486aa95bb1b4456e54bba06603cc84b54b988da52de135869aa4e32e8493854b59742335aa59c283110552c60a08122a95f19e434f54ada16a03cc82a54ab8b86035aa34c36128d12e96189828f174952a60dd816a9a6b16a469a8b1ca94f214442b54a5862630caa51c34d25a5528614a8268a93f16dc2344c138ed24d1441d8c12a85b0c4ca16549d8a864d12a4dc361186552663548720a85b0d84a1654978b4e0d8495654958b522efaa28c36128a1524e147949186c22e2257dc83508ad0dae1ed864707c60dac57d548f8b4e4f9aa46c5a922f1522e06f8e00a9130d9495854878c321d0aa42c31322f9404680b80f71f6d3ec680880f71f61520e80a80f51f49520621d870b0cf91fb620e87ed084151fe0dd94370ec151f686980f320e551ee85280f3208551e614a8b96a8ef17bc6305475852a2e22a39c04925360f6c1f682aca8e3411c07990a8a8df411407990a6a75f4b0c0e38aef8eea232a3f6c7ed097a2bbc9d7546d851e099463f8226a8d716b422a5469982e1fa44028b84a8cf0d8485b5465897a10fa024d29b04960874024821a95bb13241518add270d2c5e3458b16a8c740bca30c31321695176391945ca8bf0d7c1b19116a8bb0b9c37e522d86be0c4c916545b872a06baa2cc313174948963b39224a8af0bd489650e787821aec9bf5085a10a03cc07a90e6a10b40b407b908498170d7c2d48c0b0a86108424b88c3182a4ab2a2ad15301ea411aa29d06101ea46baa28c7672561513e17a944d8626310aa25c2f505c10676196819ca8930e2c0d7544785065116186937a892b123424a544387be0552a20c4c7096a0fca9edd3db05c918f631e8058981b09ac606543f8b52214c41d8c13116950f60ca8112a7671d949d9543b81be025aa1cc295259d50de3d9816aa86b0d7c912543387720a9aa15c7ed285550c61899270a85f0d8c8d1542d851e4992a15d3af097a4aac57787b8a85314b4285542789422efa91fc4a1247d50962368752a84740ec079909ea8433e6c07a8fd4a83f418c07a91b099bb0a0c66e54118a9222d2607c253181d503e89980f7213d50361b08268833f067ca05d35102915026985819e985f1da42508c2ea80f20ec99b54058c3e078222ec49708b94fe62f981b0a51f337c94793a68ffb1e6c3fe53b58eca0d7c9da53f785aa172a73dc05515e2016a417c82f11791f2e3e582e29cf339e40798e7aa7eb0bc474453e58fc222529f0c2f305e23fa2934c52d24d14f7e3c380aca7b705ac9e7c7b510092e3e17a8b8ea59b4b342074d118012344423553b7894e0a540dd8474a76b1fa413353b38fd232729d6c35f04cd4e861868bd4a72b3e640798fa8a71f04fc088537d846a01529b3c2f502214d962c38152a52f037c0029296a63716a45735297948617562ea8058a51b18dc32184cca47b325402a4d118012037c6888615018d48be16583709a2300246884da78a92104a6b0c28f259d34862a49297274d344606f924d018e33fe1df81e099bf15242084c9582a2) (ReplayFast.packedGroup 6 0x98c0bd872b11721f7452281ff0482088418f4a4583d22ca45928b2d2732106c595882f881231741388cfc82f709ac10c81e906c21c5c67d81ff125a4cbc597404b81261f941a1808503de07a40158a57009629240bd83e1072a0e2c1cc8391149a296c417858d02aa008c0f481ef1496291c1dc88cf0c5a0f441e783cb265e2b0452c8273054e1c5c522822103fe24be12093ab0e5520be0f481ef1496296c467815b0c5a0f2c52a86e900464cbc52c87170d6620bc39446b38c5a18a438b85070b5d05ee1dc81e7036e4e34aa583710bea0b1c34f404b812602146a881ef03d21acc4978a4f0096014c0bd492f836e17bc9c6842327d51ace1ca838b148e098c526417b83d207bc3f28a57119e0d0c0ad862d079618a40ba8c95149a04a41318aa1148e05ec1ca8a59036e17bc2fa8a5514b6141c38b85af10c222cc39543ff82aa03062c68402812702141a180930182007c6a881ef03d20ffc4678afd02ea3254526880d04c629221ffc0850686024c06081ab03ce013c073808b18720dc41dc81e91aa2018400f834307fe2a942c68155025229bc5aa826312610ffe29383fe8183007c0f781e9148e24bc027808b14de2f1a049c085003e0d0c0f781e9012602244678a6f02aa16442c683fe810b07bc0f4808501821acc5538aab003e037c0628a4705060b1c1ca8b42955703043598aa7068607bc0f481af03620e543208a47125e05540219588954f1acc0f681ef03d2288454a808928b51ace042826b0d660e4499981af0be61d4a359c0c1010a07b40f781e90d66007c06f88cf14422a841a181292566562a359c6b303612a860f781e9119e003a359c5f30bde19043598343018207bc0f4815502522a84467876e9543010c02783fe8d6703040428d5103da07bc0f48a211532038ca248a9b04c62a5c1dc93990d6606c42f785f315422a740f481ed07322aa41fc88bb107e06c40f481ed153e18cc31685e91546114423946b383d207b454f81ef1442079c35c93fb036a0dc454e8465154617bc2fa834508a21bfc5538d8a818302146a881ed03de07a402f86b30182288405a8a9704c6512454d40c1810a017c00180c1009e4fe40d885ef07fd2a965ab826316810306042805f03de07a406093f914a103060f481ef010a1acc6a8805f035e0e2c52682631492030452980670fca06c452b85ef0bd22954ac28a590a0e11446c146b3810a017c0f781e90d66516c52346b3aae2021402f81ed03d22a5402793f9010f000c20040858d66021c027804d008602141a18d5103d22a94036807f01ce022c61c8b3d15560f54999864102aa04a45aa8263190f24bc0074b55926e003a555c343187218cc1e881e703d20dc41cc83911556098c5aa8b2716be321c5a34aab868607a45554b3d810e2a9404580e700fe1acc0278043010a0d0c0f48b4307222cf4555c92f15552f1e95983fe967b021c55286b3008601fc0738b3d16870d0c0f381e926660dc432083b902aa24c4ac44b3d8d66021c0268043154a022c073807f00da013c31983d103d20f541cc8bc7167a2c9459d8b43190f07fc97e4bc786860a9c0fd8aab87fe16345554aa5835e06c41f0864301d9021e35981ef03d2021c3f281af0362295c1c583990bde17a45268a5b14aa561452c85070e2e366a043c1ef03d22a9452880870be6007c0428a470d660d0c6a88c87178e0f541f08a4d04c6292413982a72b0e5442552c1ef03d22a94abb8a4c954b021400f86b31aa207a40f78a4704c629241398a4506862a941c88a4b04325542552c46d03ce552cac99332810b1acc1a181ef03d20e5455288cf035e007c04293330c822aaeac481548d6707b40f781e914421acc552c39501124f1432181b48d6707bc0f481ed1442354431983d1079e0f2431481e700562a54abb8a9b04c62a5c13983b905960ab41538a930d420884aca837107222a640ff82410fba31cc66c88c5111a0d9439c8d4715561acc552559583d207b454a8d51067e035454c955183fe33641af8cfaa78b02245bb42759aa207b40f482750fe7098c54b46b98116554213acd510d7207bc0f481ed14420b2c9cc806d04e91ae60f781e903da288427a83d507c20e541c5839901da2a5454d808b04c62a5c15686b50d3d09d631983d1079607b40f381e904e60ee415682a70d6a1ae454983710d424f145528a991a8e07fc44a87f304e9564e2fa869eaaff18dc0d8521d81be039c90e4b1f877605cc30a85e903c22c7cabf559180aa0d04aba521d877607740f181310c764874007529da53a22e2ac7c5f5036d095e19f8256ab1b0eec190554f8a02553aac5c3430806013c0298c952b1304a4007558782523252ac2c7e5068606c432085e902aa04a428f558383fe427aac0c391060155fe098800eaaeb0e541b882cf2ae955f62f78540aaf71224200557982e255de1c592dcaaeb0b4402a4c45988a5382ab9d3a71942337aab8c395010a06ba553c1ed03d22a9c54c556f872206daab6c5392a9955ae0f681eb03de07a453d804314710c9e1af8327275955a61478226aacf0d7c3f48805275a2ade10682e2956b2adc55a55658bc6184c1f955639e623dfc2d68f8ca13f4bcc85390a10b4e427a979d2f30b5a16ac89955618a9244baaafc029043952368c290b30b5a45d2857d0af22fe42c42d69172a15f52342d585a7215d))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc007408183d607b45448a9103de287caa780ed16ee2a3c16a82cb14fe1a8c3618c6904e2086c68540479aa2010c02581eb03da07a453d9353151601141dd88f103de287c098800f008e29fc168808101da172c578863b09f62a2420d8a8503c62a1c2048069030a35b42288a8c808f07b40f5804311e207a453d81311aa2012c9a98a8b008a003c0f78a1f008e13fc05980ed07c20b2c54082631506060c96e40b383d607b40f78043143e011c02888f103d229ec0988d5100964d4c5458045001e0eec1868a6f0106018c9ce81e3150e2a4430a861f151a2a242288c8919ce02cc92c8d5e81670a0c354828d1b0a34b4049c66f045d011e0f681eb008623c40f48a7b0262354402593531516011400781ef143e2a1402d82d504e62a041318a8317fa18ec30a861f01da2a34544841b0106018c2048a8708a235b2022c1eb03da07bc50f86330c620f441e7802b003e0114023954f14fa2a1454780b314fe024c5bc8271112a31243f082430d020884146866705562a02059d54f151e0b442e58a8916f21024449880f0855012e0f581ed008623c40f78a1f03d229ec6a880df017602cc544804b026204cc0078a8b002200840238a850836102462e8cfd04e24c0ca01404b83d607b402181e914f60eec19081eb03da010c0f78a1f03d229ec05c8a811aa2012c53f826315060eec03fc3df06d1012e0f581ed03de010c50f80df00960f7c12b404b83d607b402181e92b1a29ea021c0430776012c03f813102da09d203fc07f0096010c1dd8d5103da079c05f833f07220dc4abc81af05a2038c0df816f02f6010c1dd80bf0722079c19f8371035e0b64168804b19f24e34ac941bf83c618dc0da41af9aa2010cabc83bb0722079c19f837100fe07b40f781af2aea0154164831c835f0e4419f8021060102fe03f80431aa218b41e883cf079607b40f7802b049a06bc11081fb10d20e2c1cc83170d661dbc5148a2514560c745118a37017e07fc58f8241146a1f6c38b81be8edf0c5c434838b0fe51ace18b8869071606bc126807f008635440f681ef045a0c7405980450fdd0c5e434839907160f8412681af03f6088403f804b00860eec6a881ed03de0c5c139831d01da011431d87ef02de078a18bc04300fe012c31683d1079e0f2c0f681ef005639ec0018b1f149228a45128a2b146a288c51b81ff0e2e24ba0d7c04b00860eec3598a210ede0c5c0d7476f9442093403f80431aa207b40f7838b0fe6233418e80bf0edd1fce126807f00861fcc6a84a21849a01fc0258d5103da07bc43483e107160e64a198a49063921a602186b3049a01fc02583bb1aa207b40f38869035e0dc40b7802302f702140bd82cb05920152359c24d00fe012c0218d51061a0f9c1ef83410d66008c73d46b3835e21a40e486b290d305c40d746b38d661fce05c80b303da008c3f7c08502f705ec00746b383da07bc5148a23144a01540ff80110042311465e431d944e28941318a2a849b01fc02580430776079c1ca82572aea079c02183bb009601fc1ca8257049a4ff40f681ef06e20b4451a862d0796023c67c81af146217d40ad8171146e0c9451587170e5604cc4598a3310c21aca126c39506e20b4c163957519f21fbc2fa824d0caa1a5a12bc3e704ae0a0203fc04300fe0c740b783bb068604ac18c876e863b010c02583bb025609d6abf81e08097010c1dd804b068604ac13a831983f60c7213ac043009601fc09583bb04ea48dc0f242758086012c0bac12b0c722d9a03fc12b077605b4434863903c1012e00f8043077607b40f7804b01be017c02a88cd0682003c098816d03c2187c937924c8097007c02183bb1aa207b40f3804b011201fc073957904ea0dc40d581dd0262021490e951111ee50cc0ba42759aa2010c025957900fe022400f81ed04ea05b4042800f243e05ea13ac0e7003e0eec6a881ed03ba04c418c9433010a48740bdc8f702eb098c47c408591fe003a025c01f00860eec6a881ed03ce07bcac88055144a09cc51382632af228aa021c1ed008607a40f78a2102f6022c54e8089152a039c06f80850356007c4798d5103ce4cbc0ba8aa31536098c13a8a97153e0c2c1dc804b054e114419f80d51962357c54c82f11a0105ee0f481ed008605ec3f98a95072a06dc9c685ef15ed1fce0bd802103d207b402188f3010a354452281751536293c3f94a4584d605ec010821a82f707a40f6804311e602146a88a4514962a540118a4d07160e641c88a9b15522a641318a97149e2a4c0ff817b1a31293e1398ac11019293601181b7271a17bc2024a4b872a0a02522c1ef03d207b40218a211aa20b441658a95152e098c54d8023010a07a40f6804311e605d210cc2cf0501024e1e883cf16f24f94122404b877248ba021c093183a012c0218093010a0864522834303d216342f78155036e04a41f08395190e0194524c0ed2a9e13ec34f4a458096013c0218402905f0b4414042198096013c049821907222924ab7421984d6012c027804d0086024c3f28343010a35440f4802b0432292c1c58a4516922d345a3826316764e645a5841b105d292e025804f012606dc524d38d0bde4faa522c26b043207a41c58a4516622d7c0ff8cfb06c23462522c38b04d608640f4830d148a2c9c0ff8ca518a633ec00c949b1a3129161ea826b043218b41e883cf0796) (ReplayFast.packedGroup 6 0x32c98c826b03e207d41828d3f18fa331461a8b21026e0c746a4854318b20344009807b015e11449a24305850609ac13287e9252a0fb41ed82ad064a002400184ab01961acc139821d09560fa41f183050f161b5c3ee46b383fa07c40fa8135197e305c64f452fa52a032c25583e907b614bc19093d68a5f0a0c00484ab04d607c40fa81370a8636446a98c97094209943c087e308da48cc206842326c50c961f483db022a0c8425580cb26320c9425580cb263209ac6238d7b1aa64dec14182650fd2305c65c43258c7e194420384cf192e0c942508d90864b193408a863f080e159c0fb81f50d661b0c6238cf100c231b40688a2f022e29a2065c0cb064a18fc32883db0a5e0dd426788828a5f203c03285ca81f711b45d640cb901e0c941358767001207c40fa80cb026e14bc2a18d2f1a3e34cc69488a90e522e9a065c1f703e218fc32884cd07da0f6c15480cb0ece170c43480fb111a0a3414a8d32911b000c0fb81f103ea09945598a67167e1f8c919840f0826108c01a811900ae30c207dc3ed07b60aa40f981f51aea13446568af3156603eca1c45c3911a35bc2e18d74911b12842538d8690d30fb41ed82a90c7e194426681f103e607d46a28d4b1a7e331465584a10e522bcc5598b3f01f6211608c8b988a5f07c40fa8135026e0c342a188311a9614bc69f4831993a20ae9148cd68ecf07dc0f8863f0ca213341f683db0552032c63c8c910ece31f2407c5cb0fb61f723f9c039006e289a3f2c1f103e62bcc0518ad68fbf108c4104325864a172a3c5c68725e10c961928d9f07b61e2c05083750c7e505a3eec63f07c6191c1ed83690b82035a3c5c26b0f16002403293d518fa31e46408c7506264da464d478b864a1e2c64b81f703e21324063478b83ee07c41f683db0552324403280c4885b18fc1f1864707b610b2192c5cb064a09ac3c5800900ca4f5463e8c79190231d4147831319a11e2e13583ed07b61a8415481f703e21e2a3edc1f103e60f8c1ed80f725dd1e961b385c701ad1e2e0628c7d18f21d9e638828f04ca1f8c91387e903ee07d460b8d612ad230a4008937c863b002431f864700c20c72192c32516424f5431f83e30c8e0f6c079842c864b0f6c31f86a10e52194405084d307da0aa41f481f103ea0c943b38ab3167e2e7c08b8cd28e530fa41f183ed07b61ca2255c1f703e60f8c1f6828109561dbe013809700c2172a3b3c4a51b211ca614a829725c51b0e0dd86b383e22da45a94633889232622e1c49f094a321218ec5c3063918c626b82648c5b098434046298a1e035a2e5c63f0c8e171c1e744ab87da0f8c2498280885b0d9ca55442b894e104a1ffc54926890f46130868280bb096c02e43cf81ae0f2e1f183db06d10f263b38216863b193431f81f107c619441ed80d7035a0d9a18bc36701ad0b462c6815284eb17ac2a042578c2e158a126c18502a9090e3d284108483162c38841bf80ce03320d7c58b0a4106162c3858d0a41060e16a80f082ff19ac119417b9ea23d5424f8f4e82eb0d940b7c361213505b62c085ed07e504be1eb83d50601047e1dd813903bd038e1c98732816f0d240aa40818c0a1c5439b88c10e51011e02290d7299e47aa022c04523e616b486c40458b52169c86f4043808a010c09583432b19010e02380450686010c0f581ef03d228e4ab5891101020ee405a800f02520c82040c1eb008607a402281ef14720134564804701be013c4888ad32ad60d0c6a886330c620f441e7862900562b340718845023e020456b80b7001e04a41ff411f922202841a1842b10621f84121824504420a3c0fe84ab15ae02dc0078129064a0f541d8882f15a2098c56540e7881212aa071c04300560114569882b0c6618c421640818686102456d812f0365011e02280431aa218cc1e881eb03de07a40158047010228e4569804d2a9e2b2456f80e315ae172c9cc82d1159a2b2c07387dd111a1b3a073c3d1079e090c122828d04e23122071c1ef03d207ac51c86330c620f441e780e315ca0ef4073833917f62b3435082cb0559039e1de83431126225440787e10856090c204822115b604bc19240e38c6618c41e886a316fe1b3205fc7e11195012e4638738808f0114023804b077604ac30f81e4809707ac02181e9008a07bc51c804d01ce013c5698d510056012c1109433159a0a341478c8f01671b4433386808127018c007404b83d607a456486330c620f441e782430fbe203c2164047808e07ac0f48043008a012c3f28ada808f150c0238045008607ac0f4808115a62b5c2048c831aa201140f7804303d207ac51c804d0126244418680ab0f164ad43d980b314de33946ad835f02c902ce0f681e9023e3322049c283051a0a5469380931ae50206022804b877604ac0ba81e4808f01141a1804308361ee42118ad3077604ac1924045808635440f681eb03de07a453d8a1f0776012c9a98a8b008a011c0f2877303ba18ec30a861f151a2a2404080b314fe0234543830b08a2332c05f8d6d0f720c8a05fc1ed03d623c42a488151b0502ce0f6804303d607a453d804b0776011c0ee8d5126a62a2c022877303ca18ec30f808100c207bc50f80e70c2a2a3454883d1079e0f2431480b315020a9c15682212a221a840bf8a830e321ce446287dd04e600ac1218a7c816701140f681eb11e207a453d82631506)) (q (ReplayFast.packedGroup 6 0x20ec037846d0c8e1152065c80f090201ba03dc59724a501d611a803a80df032c512806f189601d41b588ab185101d66428911191a15241e7859707d101be51280cb00de01ec03a8c5f18b2308c06b805d122218fc0fb81f103e619440fa8a21099e318c62684a10ac61d943b485970fd220ec0c6845306a62e2413380a3145e28fc18281450702138c43e407b944a01bc62f8c591846032c06b815b00ba244431f81f703e2079c0f9865103ea06b4510807b099e318c62684a116c62cdc2b18a5315ae1d7415e83810ba21e240d380b1153e1ef4148814307a506b6037807598ce289462f89110a9201742e583ce80df289406580d7035a193431f81f703e207cc1f183ed00ea01a451083cf0ac2165c18e806f050234c424b840d11822d9456d807114ad10369b1842303ee07d418288c1146607cc0fa8a8b00e22afa182c05d12220464039c76910521032037c31d00ba244440d806f014a21140394075835a193431f865100f6133c40d8305014a159c037c911103601bc08c81f703e6170a037c1f703ea01bc03a8a1e944b101c18e86478b2e0f3a1b5c0d7122207dc0fa8a2100f631c40a08a248197035c02e81f703e207cc03280cb031a062c1a980f7018a0a0c1b58b891a910dae1b580d700ca07c40f980cb0316191c6bd436b81ae01940fb81f1018e125c02e8b87122101ce037807314810c160f98a45060a01cc0388aec8197035c1b58597063a035c03281f703e2031c24b891100ba032a323c0051b390c7618e86471af529263b4846d1605158e02e92510ac5191e2a18ce8882f105c200456388ae318a18ec0d7063a288402e93451b2d0f6e3b4883b1492115a18ec05d0c7e07dc0f9865107b6158c6b78d7f099e32143b4883b08aa11b403d8d3f0136317c18e82830c8e35722b1cd910ac620d422b87a5892e189a323c05d2921158e02e875c87b70f6c1b580d687b718fc32385c107b50fa602e934519190f6e48881ad0c9a18fc1f481f107b607d42b18ac316de045c1908bdc81af18fc1f1864707b6035c3d2436d8b4e4d1206bc05d03ee07cc1f183db180236ac6788c6d0eba1ec465c836d1aa6035c1b294c6810f12040438d3094b3008c69b4a5585ce2b1225dc4bb0c4d29461418b88949f127c5de4a478f6605a251cc4810d121a5a3b7c5a708a910b646c822311a90fee00283fa80bb07cc0fb805d062f3004249876e80bb017418b80190036329a18bc05d18aa0074626405d80ba10b418b405d83ee07d4224805c945b11b46204a2580de287c038807580ea289250fc1f703e607d40378a7f00e6287a3b7c1f703e61dba40dc81b148d01be0f981f5150e07dc0fa8aaf00de28b240dc1f703e207cc40d8ad500de294240dc1f703e207cc03a807314710086010881a949b16b49294a4b80ce4ea2523c1f703e207cc59a8acb00e2291a524c0a9171129160fb81f314e22e440378b10948307cc0fa8a7f00e22aba51dc597262d059e0dd8166946f2e8c3ae4a35803a4d12065c0cb173128c6344869c9457142c20785271a79288607b8a20945309c41324a278a765532510c1f103e62882409c5bf1025288e17a9526944316fc034818a925f108c5ff4911835a334a460c1ad27a2032c66748a9893e4922446d3c7007d21a611d87cf8f9e08a20d6c1ad1ac920ae2a187a08fcb149c57347d98fb208aa3eecba1044d1f6e24088aa8f1711b45824767803609c498446c384e24912314cb7d14ba00d455645c39482298c03a8a72895749ac22a446190564ac21e5c35f18650dae03287da835b06b4255836a855b0bc462141ad835a11241b580f503e207d415683cf0a1e04da156c3cf06d603d41f481f107b607d4156926c862f1e2c61642ad86d62c840d683cb062e03d421183e903e20f8c1f683db03ea07ec33581370a86146c39484610fb601a4001840508da1a3462885c3055a51cc206822f0602208c33d86f9106a114c6c686631a05118631f86470ece11842e343cb86d603d431f83e903e20f8c32383db03ea04d418f81fb255e0f3c1e593c30ece019c2e34317835a108c6148c71002a0dac07a81f103ea1da441484110a8604da0d6c36b01ea07c40fa86c3026e06b464b800307c60f6c03283670c52100a0d6c36b01ea1b0c0fa81f1026e04d418681ad0942000c201850f01ae0d4c2a18bbb05c906b6326863f03e219443ee853b0a1e0c5c0d6806918c632cc6c6801925811f760018402862f0f8c1ed850f062d1e0624084008d871b0c3b387808f17004c626478186d603d49ea476786d603d40f881f503f604d4007830d002200a404f82e105ca1d9c1788cbb06c6328a3b3c3e907c60fb41ed8d1b06c6336a394c1fb25bd1b0e3ed836a8d67495c00b809e8a5f08ec113436b8a5e03cc1b545cb8b2e4d12297c36b03e207cc1f183db0fba0da4034818886d718fc1b544ab964235ea216c01500323092192c0190ed10c760fb81f1063a0c942168075148e02a452f442d83ee07c40f98a3b015228e2192c1f103e601cc052807115950c7618280710fc90c160fb81f314c201d451f407b895607e403d83050b9600a499f430580f610b4032880e819715246cb407b901e12ac065929b04d60a0c297807b0fc60c143ee8b2104ca34fa182c325060a331203dc52f064a1e1c03d8d6f199a2c843ee407b8a5e0a0c19280090956) (q (ReplayFast.packedGroup 6 0x15ec2fec33710ca1b8494e42f78e5e245c0d186410c6e197c006800b0cba07e41ad892b0d2e1a642f58c650bca121424a82cf0dfa248c49382810dd20e240c8891b151a1c5c1af91e68347001c17b81a28be33fec179901e8a730dbc4e585ad0b5640221bac2f105f2042c8e991e721a216b44fe435b800e0bde2f685f10809068e0d182f7062b178c2f582d38cba0ade34e8239871208de006800b2a55068e17b85e3056e1cbc006800b0322068c4a4895f122625344ac81610e2e435417882f305a5068e32e85eb0d3a08e411b85e30e5e17340d18207134e245c4ca838506ea0d64005800d03220d6c18a874906ea249c38b872b1ad24c521bac74903d64c945c692bf0bc20d940d24315925628540f581610f2e338497241a38bd6178c11b82390346002c00681910cba2c243978315134e24ac4e88a1505e20be40b090cb21aa2a3c2d3853921990c5611c8237001600342f181910bd61cbc2e68749062a07ac1c28375132a26840b087170bc2435445f835917d90dd63a48239046e07ec17882f90e5a22cc45d88bf10862f845f6828b06b6272c4e1897f10f60dd416386a101421b2c4e68a81138a17f41aec4db08a212a21adc35b06ba435218ac00b001a178c0c8865d16121cbc48b891b124e0bc417c871723ae43548f385a90a7247720d1c72f0b9a0e6c1ea8a8900da068c18a87491122245c48d892706fe0bc417c87171ad24c5439648918e921cbc2e681eb070a4c945c692bf0e5a17840d3875f85f20d944ca4315801600340c8872f0b9a269c49589d1142a0df417881eb02c2338497281a68347002c00681910e5e0c544d3892b13a228541be8161034633dc1b08ce0862b002c00681910e5e17343a48879122e246c493837f0e2e1cac45f8bed1ad20d7c67a42f78cc60adc39782f7062a2524489810b12a90c56397823704720c543af89a70216280a3afc1eb0e5e17343a483850e5a22ec45f8be117da0e6c145889103f619743af82a910f64e5a448c97b0216261243dc1fb058e0aa23afc6a10da21b2c4d1810b13fd0c5611d872f0cbe1bf448b8ceb14a50bde397865f0dfa0adc7fb82d30e5e197c37e823b19d637aa169c1f912be244c43d889102b60d7c0368271129a25141c4836707b20a0215bc72f056e25244af891305a6255408586e915490b4e39782b71292190c31b81fb0cc60bdc15b866303f621ec3af8fce856f198c55186430c6e07ec15b95210bd6178c16982f785e214fc8b142d38e5e173400681fb0016269c48b89a1070a1cb445e87bd034e01b4138896515120e244ca81910e2e42da15bcaa30e5e056c15b82f106be0c244ca42b78e5e173432f800703f6002c32e8d2522c6348c37e86f90a722c242f585e322be457434e86970b520b4c4938a1513420df40cb82f701fa1cb475f8909116622fc04b86f51a560d449ae811501be09e41cd8bed062a0adc4db8aa7a8662622552c65f03f61bf47ec475f8cc607ec005865d0a4e2c242f5869d04d63f647e985391faa4eb42d4875e9547198c39786430c6e197c0fd8fd90a7e1bf243dc95f10f6244a550c28d0476251a397c48f0e5d2a7e0fc90c704e2429a54ed4d323692a6e85e85a7217d29fe006800b070e54aa397c72f14fe197434e4a99952e3b941af8eaa952f0d941b08ea4952b07e4ac04a93943e42fa548c9d1139e1b7c4e34a8f82c243d4861836121a12a3687090e90b4e43d2397c1f90e5e0c1a543c053263929fe543872f071e29fc32f81f90dee0d2c1804a8b8cb21a02544c65d03f21a5c1698280829300ac0a44a8783f20c1a542c36901092a0e11d894c950307ec35a82a894ff190c31b81f90a7e0c1a53ec573103106860fc81a094f707ec7d18fd906263fda06dc2c501b529ce1a4815094e3350c3634a698ce21ee49f98a678c220dc2531c1bb2591059e00c819702cd035e09b813d0b1a035a530c1c9026d297e0c5838b06d12976189822b256e049252dc7ff1096307a2fac5f507324cca52bca531c26387417a8ddc94a7294c72582f91bc5294e17982f11bd5291630b840109de206a520c0170ed128fe1869310946714846378524945f1cbc37e4a258dae288629d805c87db122c1f64a1fa1da0d848664911851a11d243bc8f910ee2632460c9b1001d223e250937680bb017429043ef880a100c23683ee91034aa41134845800e198202ec05d2a49206e02e938482db01740b6480f80ba552a3dfc05d2a7d1d6e02e952c8de701745c0465380ba5592328c05d2a79193602e9574892b017424a404980ba0122323c05d288118fe02e8b1684f3017413c453f80ba14fa2e5c05d0eb509de02e82768b8701749dd456380ba2c022b0c05d2721106e02e932c881b017456c43f380ba2b3a1f6c05d18ad0fa602e87be87c7017461d43cf80ba4cea1c0c05d0ca50dc602e83f286d701741b8431788f60c5c18ec00308cd0c5e217847b08010c162408cee825308c458c8129057b0d0c959429180ce504a0fbc0290436557c9b184030d261a142c586f306961c420fac8812462129c14a93ff04ca1b24a5b41f380ce2aea0f8cac7295d079e03281d1269106b62508820828b072457a8143826e035e1a181588197017407a8023086a156c20d841f0cae105c201888f18ca13bc299951a80df0c1c4ca405d83e607dc18b80d7019601a46c8805d0ed2) (ReplayFast.packedGroup 6 0x224432c841d2342127c25088b91eca548c8ca865f001a1cb42928623236606e40eb90650a922972396c8910cb210748d0849f23721974a644623a32a548c0fd872b0c460c8c83288b30e5922e632c841d23424654a9181fb0c1e1854395832320ca0c4c451c9b5081226b2448c659083a46840fd889b2372228c307861513e224f445c8705112122e6a91800b1306033414b8f64914746e432c841d2342548c00588b913060a5c7b280cd0c36188445148b9a372196420e91a10cbe00340fd8283055622e42a18525114646cc31085490e0a419245cd5230cb22f2c44086c929b9228e32f800d0a4a27c431191b303ae1524832489b8cba196444d89f31166228c36348b38cbe003430c91c10a4a169c8d948a38506226c4f986a10bf24654a91865d0cb21af44fc82cd1146150c30d87c9127a0c4418992c320ca23242ac87c7236616a40e148a38cbe00340fd852513e2188c8d983bf0a920a9c0eb9064913707ec32e86590c26183c30a86c713e21c1449e88918646419408e89b090e70b2415348658b0a53b2421c5890b0614823cbc14b0cb2107c96c86170eef12cc1b8472f86464194396c313136d1ade24984048d2700747f545ed8846002c32e8659092e128424f86930bda1cac2a1861908221e844119231041e099414180cd0d8e3e422f6c1b903ae07342f68f348d27127c2508497080e14140a5865d0cb24ee439586931f2211141b884fd08861b0435b8dd68e5700340fd800b0cba196409b813d0e0a0d0c066831f16e63e42382c00d03f604dc9ab813c8d27125c0a5800b037207242f686930b120dc427f84430192382c35bc2830bf91a4e0a58007080a13dc222837087d7108c0a58007088a10cc83c86930aca1adc202846d07d64b1c79084970d9613dc2f883708d9707ec82a906503f2410c00580cd018e0a0c2fb85fd29163a7235bc1f920861a4c84385270d6e1b1600e8fa48d6f1da4429850b0b4e4252349c44503f2410c0a5844106e219cc29d8663212119ce32f800d0a42183c291462f8cbe003432c85570842184429245fd8476005c3ee45f784e2006c96745f18372419483981f92086197c006861503a2149481790870bdb16a41af816b0f6a559a2f0c0350066265c33d89488b9b042c08288f08b47286c50186e5134d15de32f81f9060e0d24a984539801a001c00589cb02be2d5223bc6590b220d34a994315859e4c7208fc11f03c50ade006800b03a203340c483b304730e341b4414b8cba54842f585ed029608e434e414baa42178c0a581f908ee14e415b8315066e16b4885945f13950c5600695210bc655b432e800b16120c5215bc00d2a42178c23b956d056e052c0fc91251f960bd48a4457593a61aa44bf4539801a54842f184772ada002c2f78191056e052c0fc909b21460bd47d44239aa4217bc2f1823888ef19740059521161217bc2f1814b001a07e40c8847713960d6c1ba910b06c642621adc1f90a710c5615b814b03f2446c89b82f51f810ade1ad82b7000e0c5498283150aea123c2fb4575800e4c9a29cc17506eb07e4892945f214d0c560a5872f001a002c0fc85e30bde0c544ca837503220d7c1b090a6862b17bc18a4477801a002c0fc8191213d0fe6358937e86eb265448b89a7001a002c4d0819102c21c5c86a43378b5a0b4e1b289ca82970b4c0a582b70c8618dc19b853f27c10cde169814b056e190c31b8fdf05f214fc8c942d382960adc16993e105ef464c17c8fde85a71cbc32f8a2e856f5484397865d0bd617b42f785e3056e268448b89a7001a002c4ca819102c21c5c863414b800e4c1c0a541eb9f660bc486841a38fd21ed40b4414b86b6068c397865f0cba54842f585e30d2e1a7411c814b0cee1be20a5c72f02960bdca9085e31342002c00689950322198c547418383f20e24140414b85ee0d6c0d1872f0c8218dc32f800d001619740fc814b0d2e1a642f585e5092a121416782810dfa0e240c1819106e9060e32086370cbe0034005865d03f21a5c34c85eb18ca179424a8485059e0a041c481910be20dbc29c89d1138e272c3748a8c82970bdc1ad81a30e5e197c003800b05ae060c0a5834d150e4c744f1804d0cee23b450d86f90af607ac17882f90216280c2f589ed012e01c477041eb866e23b41be85cd03d61c1444d92bf0d6e19cc4f6869312ed07ae476800700160bcc3728a030bd627b404b80711d05052e17b835b0306068c16b890f066a03f40f5931d005619dc50d857f02964d3445186630e0907ae17b818306b6243c07e83350e5e068c32f81fb06820d3c4de8a1b0df215fc3318ff71fb20c4c3bb93510e09060e3a481a305ae0bdc1be835b0e5e173432f86770cf21be42bb89e105a60fe445c88bb117a1eac41f87bd030627ac2f58a010d26042c4ba82710351060e3de837d03d6190c2e684e310e6060c23b81a70f32168c50085e31425060e036807111d6060c015804d121a0cd46c943f98cba0fe42f08a010bd6178c5098717056e273a169c2f706b6068c32185cd0c5e15bc2ba857d1416280448686510bd60d3450989eb263a013447585fd0bc21c5c16989ce8bfb01c4362457786fa1734003800b10ca1b842fe88bd0af615fc2bb87bd120227641a685eb263a2754026809711ba01c435b82f11dc10bde0d1872f0b9a245c17b835b125619dc33c8929123a)))) (q (q (ReplayFast.packedGroup 6 0x1fae1af86cb86c243da2f8c00d03f622cc839813d026e0ec49aa41d9808a185c30f863b029618e41e78611092e188c0fd8115064607642f886cb11363dcc8e588b3098a0d4c1558475130e04744be46cb851a0a3c7bd84c51f2117c60ec81fb022a0c8c32f800d008a185c30885250c3e18ec0a58639079e188c2f88313113626d414685491f1517c60ec865f001a011430b86110a4a187c24b86231ee622cc8ed828d06a61fac6d341d98cbe003402286170c22149430f84970c46132c0ec85f11166476c8f083531b4e0a3c3f545f183b2011426581fb022a0c8c32f800d0c2e1844292861f0c76052c31c83cf0c460c4c44d89b5051e152490741d9808a132c31c814b0c8e187c31d83cf0c22188c8e591f5051e226a022c65f001a07ec32c819d03b2108444886cb0c2a18840eb81d10a4a0c8c2f88313136a26c44db80450626188c32e86590a92127c875920f06be2f5436345f1833a1b2c0eb81d90be11b2e0ec819d0016033438286cb03f60764005819d019a1c141918283112202842fc8623001a0c4c49a8be307420d4c1af8361038a1f1c4648737137e184c4154891833a188c00581f9224623ac45a83531122031c2fb85fd1dc6037c72648918c2a074444848eb8016197432c8283051e03349a791e0916b19640ec8421239607e4891819d0c46003413487e3244e089c115823504760c3472688b520e6075c09e48b58c4609a43f1923303f2448c32f800d000e002c45a91db0a4a16ec30a8309139204745aa48b599be17dc21195091dc507660ce81fb0016197432c860f0c36186406380cd05960a0c0ec889b11660ecca0c82a89167003400581931121226e0fd81150646188c006800b062626dc49a89bf17c60d4c38c81631057064c87b41d98016067430d80cd0c36183c311800d00161cbc0c981d91122425487b855906be48542d489ca8e5f003400583090766297a0ecc61b0c1e188c006800b03260cdc448902f06c215644e585a721d50676311800d03f6002c32e8659033a0764307861b0c321cbc14182ab0d7a0b34a1982a70766064c415889b066e43742ae902e913747f42ae90949057003400581931056224631191e9066e434a415c623062626dc4df89ab24b21c6487b472f83b218640ce862303f6197432c86c710563dec7b98f91083a1574147872e9057196432e81d90c321b1c0ce862303f60a344c184a523ea478420e855d0e5f0fac1918693862625f20ecc19d0c46197c006865d0cb210847bd828d03b2260c25291f50d8e184c8fe85251312169c8f841d9833a196421091cb0c7207ec90f81d9064641e418989b50d26185449a811902aa23f2349c65f001a14944db91f10b4e47f20cec693033a07ec155800d0016197432c85430c1e186c30c86bd059a0a9c1d981930bda128491f893d13f2271438c816321ed17b63118f97066e3cd20cec1fb0d260aac35082830cbe00342f684a113e2067429289f30e5e169c2a4909503b307ec155865d0cb222cc31081d90f9f2bac35e472f8c46476c39788b30372073423a835f21d51cbe8ed81fb06462244843419d89420a0c2fc862303f6165c3098615255a115c4fc8705127a0e84419883b0e8e4b0c1918787244e1dac46589b1015e089c0ce8c9c8bdb07e47a485ed1f1619cc29d872b8cc63e522f6cf7303f61a4c15586a10bda185439583231e420c4c2a489b48bdb3dcc0fc8f490c461cbc4f98a07081215244ee85ed1e411cbe2d38f968d27188c32f800d0cba1964349828d051e3dcc7c886c7269e1864309872b1f2e149479083611f16169c93a46938cbe003432e86591306128424f8f910d8e18643098f970a4a26242d38f8a8c4707eca91872f116a33a48d086930c463d94250889b23720aac14b89828c47188c3e784491c7d1f3e05086930e5e22d467491a1105646cc311842303f2445400b87cf218a50444109065093e075c39547cf83f2445400b95230476465400581d111d6031c06787ce8d27548c39788b519d246848ca882b2366188c211800d0016125c308861f081e208c412883524aa53348628693032606b41a98f6511d60b9245ac623029622d42208370916b1114311472f9056188c0a585830e5e0dc421793b88e5f150c8ca882b2366188c211952303f6183c49485a9116a212c91984112342157439749298c36183c2a191950c46108ca91800d001643140c983530d261da4a52882920ca10442ae91a08d2707e4349911492272bbc961482b8c46108c0fc91151fd6007448991a11056188c32f800d0a4a24a427e84f1122646840fc91151fd6007421195230cba1964410849f23721b0422182830bfa38fa494c623108607e488a8feb003a4654178814b06e216ec8e090c5123b0d8ca9348438cbe003442149138296197c00686590c5e244c5e18370922719649f984390ab622f2476c2f124c123ae186831315ea4192311c1f9222a3fac00e8623092e001c3b4883b1aed22fe0a58659083e155432348bd9c7e07e488a91951fd60bc4a9181fb064641941898141132629cc47e48bb834207ec0fc812f055122e61788fea916700340fd865d0cb204dc382813d0d8e0d0c1de831e91230c4c4d846238c46001cabd46238c4607e488a8007080614fc396c6632379188e32c841d2342002c32e8891093e12848dc8f650c460a0c9a780cc8c47) (q (ReplayFast.packedGroup 6 0x1c3c1b8837f073a23f448188cd006e240433a890b0b86487c44884de8b8707ec005865d0cb20f9c1eb80c9018e0aa431086bc89bf07ec32e8659243e1b0421b86a7014e3d521cec17b02961c3c1b8837f0bc20d5c386800d03f6197432c834506a200cc4ea88d911c219d4474839d0c32186c2e186bd11de04d4467921f0d46045c21b822320a10e7601988d9001a07e409c86cd11c90dfe1f3817b005603bc2f08357001a001c0fd800b069e0d141a8832907be0f5c49c837f11fa240c26f89a3019a23cc15481e90d422a14161839d06e64af21bfc3e702f600ac07789390d92170c1ab82c301e21784386814b0cbe00340fd800b0cba07e41a7834506520f7c1eb81ed0e9a18840e8861501720d9c23585250e660dfc43c887d13e6281c4c48a170d4e225a43ed0af0476427a43cc06d137e25f44de889b075a03f443c474d8d92170c1ab82c30e9a17e4050806d0e1a052c32f800d03f6002c32e8659069e0d1419483df07ce0f5c06682a90d421af4309873306d211ac292819306fe275c4d889b5126a26dc44d84df0ae621f24ebc1ed0e9a0034003800b15c624f45aa84df073a4af21bfc37306fe274249cc3e702f600ac07781fb00160d3c1a2835107ae24e447e890b1346275c06649a38cbe00340fd800b0cba186c0e88615017211ac2928909112242ba49cc3e702f600ac07785e106ae1c341a7834506a200e44d18675125629cc08d811713b6186c49c4a7383f6002c53980cd1302075c111905494e707ec1f383d713af1b4415449a3801a07e44dc85c302722824366c11b14bd1786015817b06ae052c1a5834506a20f9c47d85e10072235c4cb80ef0b1e0dc4366867513451b362fc899b11f6264c00681fb0cba19641f383d70d920b0c26f85c30272267c08d86cd12f61b0411186a720a11b3605081fb055202e435089330d9a0e9c94581c68b8707ec005865d0cb20f9c1eb86190c361af415480cc82f70d5c1a583510b8605ec47d85e10072235c27f89968b870d3c32c8a730b86140434045c386a20d2c1a78a530b8629cc1a2899306ae07ec1f383d71512275c1544a7386a20d2c1a78a530b860d144c984d906ae13fc27e88d713460b045398a8991ae266c0fd800b12f6032411180a71b9129ce0fd83e707ae487c15480a10d422e4a529c00700aa13fc02d417b888205ec1a789d78cb21b4c340443791f200cc46a417b86a20d3c1ab83e707ae07ec154834514e6294c31d870d001619740fc87431512108c27f84f7086e0324233817b13ae23bc46a939b0d520b748c086b3220505ee0fd8033120605ec47c4a8983f6002c32e86590d02107428084f913aa0324233890311f223340bdc0a702f529ce47e892b006613fc46c4a539122088c01c8033130213fc46a49298cba196436986c0908f389471782f31c1d170e38681f914ad12a632e86590da61af21abc70d0296001c0fd81f9069e0d2c1a2835107ce0f5c4a484a9125229cc4a988470c762a241ab85c305521d0c4a389610d52386c5298e48908f0d3c386892906a223d41a58949068a052c00681f906e2211c47a894b001a07e430d8135125a045c52f4a7392520d2c1a789490e1a19641a28351151e29ca494c4a906960d3c4a4870d000e0d141a885850b1e016c4944a8f89e22a36279868094a70bcc733492991ea00340fc8139125227fe6f88df705e637fa254c34f06a223d42548a5312a618ec387834b12920d1438681fb0cb20f9c1eb835705521d0c4a389610d522a34340894f0a0227fa546c94712a6002c27f88d10192029c7c84357951218ec47a81ed1296003432e865907be0f5c350881d0da61b042b3895b1b1e487c09a874d09fe07244688367058a1e4c4a68be106ad2a2647a800d03f2211a254c34b069e25241a888f5068a1c3400681f90952211e09c892914bd12a6387870d069e0d441a2834b129229cc4a9814b06e217e447a894b001a197432c83e707ae186c30c860f026a24b44b08959022e0e9c254894f0cea256c35e86a3211912a63a3892d12a600ac0f681fb00161964211857d006a137434088d11646028406681c705521f1493987c70d42211c40b88c9037a16742544a7391ea052c00681f906e2187c30b813511d6297e839904305e64242529c4f509e22344517c035129d286e1898e3093af275c27f88e0942700dc4804a03936e268416e89ca93ff00d446849ed85e237b24f5c36306be39024ecc953129e10244ab49d5806600e446e49779c0637ec6fa83371bdd25d6317837092cb251c0ff896292bf1024023494586263e92495c94b007226b2494c94b0236255a475c8eb136a045c49f4923800e1002475c119023624d245ac10501fa248a459c0bd243d226e0fc894b1056560c4db489191ea088c47c482b92ce022448c45ed86b218342f645f183f653022f6c35f06c2070c577873683b307e418040458c4600340fc80450c3e185c0ec85ed099617c409e83eb2086423414788908be301142f684cb0c22187c30b81d90be2197c0068525092e188c0fd800b061a0c8c4158137051e0d0c907831f11860ec40c990ee8bdb0114308861f0c2e07642f88623001a07ec005889b027a04dc4158343051a0c7c1d881930bd9226e0ec862303f23c841f59043051a22462fb8c991d3920ae00681fb00160c8c09b870506860c7c1d8897f0326) (ReplayFast.packedGroup 6 0x2e9e2f2860f06e12e8e78e8f1f1e2a3c6c1ab8f1697432ffc1804b938b261bd409e861506e1153683c908109423c82274c54d0e750afe15f84e90d9d2e469a8814697032d245bfc5bb06e12df62d493e696f31204994878096af2d5c17a82f31cf9068e10b836503452dde2cb93e682a30d340a8422f8ce208ba0fbc25b089207da5b9d569245249e25b7c66929020d3a59dc433167507d625380030d121e04240842303ea4e7a5b4c0c719fe03225b3c009000628925b2d041206e0bd47cc43c78c7219041e349d7806a275a5b1c2f105f241c21a5c39306952afe1d58abe96bf03f407f899c96b325147cf485d851e0a5c78b473b87521cea2a6c85d0a992d5e75b93f51dc11bc63a3860525ed0d2e1a586f106052d4e1d7873687db158c30783ec90cb160c4324b4d88f60dc237fc6110c2a033210fc7310dee087c37f4b4b81de2b6416a822e8f7b199c3de4317895a0c5a0f9c1f300ce14fc2588d30969314942918b478aae2d0e29b83708af3025c6b88098833715e40cd4b4189e213fc0634b3f803a378259ec4b108cd2cee20f8b37948a107212bc41f04ae10721fdc53b0dae0ff41fd8402966b22545db8b31871606da597c2352abd2cb60148048965716341b84869802e21a23bbc4c50eed2ca625e862695b313d456c4b278aa20dc2592c597247d0c6e0dd930085430a8418d4b218c1e171a58fc3611b452c6627d869a88bb2dac22e8af484ab095410d4b178b5616b48d24b118c924bea129c82724861d940088a788107094c04145df884233cc2ef42c7858e4dbc1404b0b8c2a4d7a581c0d127be1d62580c1b90a8604f2579c30d18852bc621093f30c22178c9d8837095db1644060462b809e18aa53ec1ed14f92b9e30884ef06e12ab630b881a887f008ca858ceb161e10fc2c085eb0c2e1ff655e83708253149c69a40b585c21ff4aa440838cd608bc224802319d622ac094805909f6544405a808315592b961ea83e1054d24be0148ac504360b9c11a954926f2149c4974ae3837615249764adf8326062c1c5938c95b7003c32c93b108052b6605e8b58890f2f7c9b78611090e009c3c08abd080a1624993837095af0b2413083d7054d2b5602d92b317fd2b4e2408a4a90bb21744624ad18896015a567c18b114e0642566d20d06c246aa21ec555087a107a565c7bf0a452b2630885b709620dc244dc42127e60f3a315c2cb274918961e1889a82ef028c1d586250c5605da26ec04f02ad039e26e80e6958702ec3b94abf8c1a02a435493ae8ff74b0c3fd829a955f0d3413043a7874e182c0e34aad859603b2555c4330c4e33a45858617095a14fc1b8847f07f92aa64a293131f352a961e08740952f3a8c54b8eaa951314dc1fe8a7715ee105424884051afa000c01186570cb611a49468a890d6a2a8e34b93ef0d352a3e9e5928b0f252a2632184150c6e4a342678a890e4e03c435f83d90e812a2606287a924b52a1633191c894ef356428f446588ca29ce0018404869f49ec9ec834f196e33a250dc58306e1284e1c6836a82df05bc84c49ff8c2617024ebc07101fa36ca44ec793113a036a4eac34f06d5268e222840292bf001420049398e160dc2485c3f5115523be1d081c4916705641b883430c2e04f21a8c3510b264b4a453c3b503c9226e31081e0912b229c56048918bd621f627b837090f3007c02f8753072a025a423c59306a21c42073c60301cd036e27680da90573d4ca8991528fdf0a5c1478f668fc3495493f86dd05c6142c374871e8f7b1b4492f474d898a29da39acd310fe20f8c3c0470f8a660dc22efd2870ca2222a1abc49f051e4ab21a2c72104d21cd414187ae8353169c1b08d390a16213491887d5293209a201bc34f068a0d441ab8037035218ec30f861d0c2e0e742ef874d11fa24ac33a870e8e9b1d3447588f3023a241a3a6c1f90e9a08ec821474d83f64152387c02b0cb207ec32e81f907ce23f44df89b911d600cc46c88b301de358c4be86a520aa08ec81f45df83521c341a280370c2e0d441ce861f000e0d3c1a587ef06ce07e447e899311d627fa216c58f09e20dc20d4c037029619641a7870f151e0dc20bdc9d51426233201bc03702f61c340a5800703f20d3c1a5834506a21c3c1b8839d035219d402d837d86ce0ce652b899283530d441a2817b02961c3c1b8839d006e1c3419c81a906cf10b470041a987ce05ec1b38351068a0d2c3868357006e1c3c19c80ef01e2052c1b8832907be23f44c989b1137206a405c874c867311246c741a983f2264c4dc897d05860ce444988950f7a1f8412281ff12ce0a04046806d105626bc1be80fd0bbe06a23f7c44900b51b364c189f50d4a27e22f0c65d001611ac4f98a032735137e006800700161fba1cec00d026a186c09c436782f6052c3878371006e0d5c386800703f6002c0fc834f06960d141a8805506ce389442389931512286c90f94d51be50d9e1a88007069e01540bd814b0e1e0dc401b865f001a002c32e8659068a0f7c1eb839d018e170c30d81d703a2185433a842106ce11ac2928977085a26c44d689b512be26da216c1fb143639321cec357068a487c216834506ae487c1ce8351069e001c02a80370e1a07e41a584df132625f40538dd51b8e0bcc6e644df83f2295c544439d9362088c4c1437f912223f201bc17b06ae052c1a7834506a2))) (q (ReplayFast.packedGroup 6 0x4a9c0ef861f0841357e00e8ff09abb356c8ee85ad239d356e2d485ab23ad356629692809aa7125c0904803a86a200c5c74ab18b5250a2532d44526211fce6a6879d2a9118a631487f314ca00cc5584d4b8b660dc26a4c61f023d351eaa3813c9a8b002409c46538b12194a325c3bb0c952a662ff8738952f2a6454b8ecb06c63b5a025c04b0f2508b6164822d04c129a62f193b114d12cde01193e9086a2cda56acabd19e51fee1d687fa86f3008c56a408186f20202605c671181533be1588cee89d318142744b0380262c0a56dc43115b50516079814483cf18ec0f34d3f888a547269ec6872a8907c60f88ac48dd3149c3744cff875e33fa1e3c3c715cd2d4e3068b5295030b345404a6181e6298269ac66729d934ce308955c9a5f132496c4ae78bca2b9a448c58911212eae3359372847f08ec11f427d81e604da012c49304fa07c401242df86be0b7a0f8cbab005210140f893629a5b001459dc6691675104e2c28370805f214c01787688243002415180cc805f005c00a8fc9165a212c2a480151fb6005491392f5246600242088413006200bc24b8229044e04841898283037202a40668f069a53179430884590b8203dcaae4d27877e0ee409a4d25800e196402b8cfd0d6a19f2691c32f067a26ea137c26f17d92bae0fd8aea9a3733ac2248d1a95d70ecc5754d1f86021bea68dc6ef0d05346632e86590d8214044674cfb8c2e186436349a5999607ec0fc8cfa91e70d7c5c441ed83d207b447946e98dd2168c36f89a490e707ec1d988729a17148caaa46e98dd2168a4b3c96703fe264a681c4ef0d3534062798d788f2f07ec3cb855506451aa64cd86a912f51236246809899ff18340e34cfd83f602f415542a983f607e4164826107ae0aa267dd113051a440a58cc501163131160fd81f9188a3d1267cc58309fe0dc2678c935136202a44be4cefa73630ec4c14ca383f6372c1478dc890cb19644324c459e760a3c79c4c3b987631125e1c0c709962f0a470cca31af1233e467893d11c2028c4c14937926e236c051897e91ef332c4c146cd8d9a374a34bc8f70d2d339e01b8d7898d307ec63448f783f20e5c417462d91ee18b2651c03719452d7e32f81f90dee0c1a316c00700ae07ec0fc86591af200dc3164979862a1a620cfc313033d25ce15d82c511a925b64b689730d4625e245ac8b516be245a614c1fb077e0aa25a2c659096a1072487c65d0cb218945a281e0867730a48e4833b223124060fc8307120e243447d8901121e240c3708409185247225c8c33d17222282672c6592a651c06380833d281532ee0068659197232ea670c9b112fa1aa44df4cdb8cb254d266cc5930cb211da669c1ef03da2332668ccb90271308e6118370999f0c4c6414ccd8b2219f214fc00b0cba196414f929899970a5c14a952296bf22d45af88fa99931bec2e64cc58b22030265fc659001a32ee09c8d050b2654d265cc1fb2a5d307e0a58b5998aa0dc253dc007183d28be35e8955855623d6353819d83f6460c0ce920482f705ec4688a2f11e9241648289550066238a372c68f0cf9173600681390b9a2d6448688fb120a23f437288b514f52d6665c81fb03f2046c82a8b5914be2d7c48b45cd801a04e450589b513f6267c37285cd14f532e64dd899313661b94082901c996f41e452f95169967196421081fb18be07e408d9079208641cc64b8b58996319643414caf817636a245ac5cd116a2412656c0370d0532ae2c48682994f2d8c7cf4ca3862a1a0264fc2f9122d32760fd8c9c96e709c45b94c9d81860aaa64dc1fb07764d5264bc2f12a2d32561dd85f098fb07ec1df8c7c99230c5434d4569806615a2647c8d905ba236a646c00b0c9218ec0038495013123de1678a8a91a7234c01a88f6991307ec0fc82d5009a0982643c0370cb20f8498e8680990b07ec16682a8988f0d34623486d8cba1a6a1aec35d0ba221b225bc4b70016197432c80c90a021b02641d1cb0a92476a640c6f50e4931f616482a898f307ec78b8f15051e3c7a467cc791262029c4674c798152029446a4c75929604744964c7183f6419482a828d1e4131be00580c509ea0332636c65d09de13cc34b4c6985960a9a633c23511d9030600380c098c715dc37d4c5fa0aa45bc2a4917c98bb01147c243eb87d6420262bc1fb0016315a62ccc0120a9315e15482ab0596031a62ac00718451c9639288eb11e5314e09b8322989b24c408c88f8989707ec18f4c498b2254d223bc4770d05311e32c868309fa330261dcc4703f630ec7a64c4783f60a3414a9160988b548ca878f5a98770a3c7b74c3583f60c8a619d273066530c62c58402985b274c4c8826312f130a661482f105e6400a614d4571f7d30962c884029847162c60fc58f0805299e32c8a66940b283c5028507142d305e3b29566980301148404bfd823a0c4c4e4835f2a452fee331920894cf107c2c88a6697bb2f7409e4be1a20e0bc47ed4a67829619649f98a6708412f766578bba97ab45f41899086977707ec5dd4bcb83f612bc25882aa923f176c2eb891e978f1a544bc46cd84763d52353c6cd0c9f193c35486a714312f0e25b83708a7314e40b0815d128106f639c81bd0c0a24fa5ddc3b1063d2e8e5b88ba2975b0f0c0664b8d83da180c08c87948e4b06e42a188eb023a23f22eec74909c6177440c8b8d0e49) (q (ReplayFast.packedGroup 6 0x52c00685c70c2a183c0a181530bd60bdc499899f11f60464813836520b10bde3af807d05ee0d9485d836e8ebf07e41ad910a8bd707e4183800d000e002c4ca8b551392021408c8f9f16c640da037c07d0612052c00681f91c1238d4722833706ca0e8c2e3860f2a82295c03742d380fa0c241698d5f0ebe29442f590e121ae272a870c5a70b5a433286bc2d31abe1d7c52885eb00fa0c2486b89f321d20cdc8c7949d0cb2281c9f490e10f6d43a64f985eb0cb243349a2854327d24324870c4090892277286ccd8f00fa07e418381eb217e268486bc5a70b5a2a4a2f5c07d0cbe003400381f900ba289c2928d8f060e42fc0f589a113361c6422889a9133218641ee85ea83d7363c03e830905f2464c19b81eaa17f01f418489cb132a16b485dc2f921a1294603e8309001a07e4865918d06ca272c6ae8a271fe20c1c85d91d28ebf0b4c6af807d0612052c00681f90746171c30a860f0c5e550418390a314a2432c8c68ff10ebe474a85dc2f91329428e0fc830706121edc817c33b13292946a75807d061229441b2866321a129460fc8307001627144ca84a1166629440664d5f80fa052c0fd81f90cb2426c885911b21f60d6c84885ad0746171c31791190ed20d5c3b288b1223e1fa41a242d38612052c00681f905a640bc1d1860f0c5e55046af90a322163ef488c835b0032271475884a11e7a36062498d80a14700743318ff6a12301f418481f92136442c19b911aa05f01f418481f91abe363c00e909b066e442a6c7c07d06123ebc19b8fde9abf07e46af911a8887197432c86c719dd0b4e0a5865f001a001c2e382d300ba289c29285331686110c20084f91b1d0b4e0a585c700fa0c2481790cb231a3574169502f83f240bc84d801d1f5d40be03e830903f20cdc8858fb3803a3f7a03ec1f9224a01f400e8ffa993f127c5df47858cbe00340c28553032f047c09b407d80fa3b94003819723ba124c20284870a4e475c98d90d4832f07e4892865f001a001c02e853b0f0901f686a81f9224a052c003806d00fa3fec0d881971f6636648f38307193d3ece003800b1f663f4e42687349f6735741d189268f0b198c8f3407d9f664354236875d0f0a01f47fd4fb383f2465c13891248fa719bc0fd87d280e712840394fa988da149c22a8fa3a5a24cf27cacce90c4e150c24b93769f0b09c491c4f53839a0dc2765d263289519562ad80f5028512b60ac815306863b2a217c42f095a1954200457980c615e27a8c0f727c61d3a043c4f309fa021a6b5c53b1ad60fa41fe4f4f804e02727a6c36305c50e0e3448a390fe20e0c34d4d6f88820ff2586c6892a8510c62588d6e87070e5c1c1431788620c5a415c6a11055195600184670caa1072415c82b052e2c3278dc0f50ab2075c06b4f178a020322765c0f5254516ce01380630e6911962d98a8908c937fe32983e30d8d375629b8d4b06e211a46ea80090a49372e345846708d212bc6a544318a6610c41fe43179d960c5c6ff8d4b0972372a765c4150caa196c6b385330a6e3b2c217837109721082765c655083d050e0a1813c96ff03dc76584f707ea10c45bf851e9e0f50f40c8470f89263b9a2f5c5eb0e1d3b2e2f285eb0a3d3a8e011933e9cfb0dc42c2858b264139ee18682309ccf14cc6a547b78f6e462ca1790ba8f6f1edc717836523991ede864836121bd174e0cb81a28a3b14ec36b851c870b02ec02b40b5862602d20b0c3850ba605842d887b7034d38be1b1835f23452d0e2c08b42882b38bc2ab8551169a12b420a8b4707f938be2ab8551169a37fc32a8cf30aae15445a68b471a9611926ffc3171a96118a185c3e907e1024e1858027012537ee1eb82609bef0dc4248c537092137be21783fd09de33ca2b1c4050ac6100a6f0c43307f537765b480f126720f649744ba78b2e53ea242c689090a11f45d386f29baf1a241828481062e19443f88463000610543c04dd58c1e185c2314b3d80ce2cf26e6c2831755372e5448370863b0ff420284f106390f76244844307b937260478c1d0d3d1f4e36b87d28c8b2b040328b6b018e0b2c3224db98aaa0dc26d5c66927e6364c20f42818032006c0098ddc843f0a0433a821e9b4f1d0415386c69a9716e46a54b4d890a2d326cfc3612685366e7dc801b1cfd365e20e84210aba21f26c9c43b06e13646147922b24f127562198d2e90f3037c43c484d80ce12045bc87f1080a4c9c0f985408f77100c13a8400859f0b3c4ea41a5834a50243dd421d90462134ab9421b8022086c10e826b05ce2c7a6c6c06714960a4426185e516d603340eb85c496132c242c4837097b7129c5ed94a0964b550451385431649298e14b8a632861362e2a481249b0f3024514409b819e026a6c2c597249d360e30d812d03c135fe2c38ba694270ecc5094d7d8ade1bc2026c34d009a4b4a6bdc60b0389023604692889aeb182c0e14c5b80ca0332116c341045927fe44185cb0bbf125c96a45cb8d0e316a15ac28d0fb903ee15a837b04164ae204ac095012e09ac07d445f894a0a5495644178f5206240c985e913fd0c2e002800909064a1c1f8845f06162c3c20b93b1085e12f425c947706e1117e2e5865508be177a6b9c4a7104135c6004928707e24db458485891adf13041b84325864a3ab252dca5b024535b62188551083d35a62418a4a9acb005c00d8db883bf) (ReplayFast.packedGroup 6 0x516400e8fb691470e8c037830903f642bca9189cb06be519a42ec3090cba196436388a310ba260c4bf87b7094e2dc2451c06f06121d7c847906106c20a344bf489180de07ec8c29523216645b48bd905106c22b8a3c2c8eb06261c9455c475f83f63de47c98f891e3e3d847aa836124e917ae00580070e69143e35388cf1ba511660bd8dc485ef228c4d8407d8cb2210c20e865d001611ac0378309001a001c0fd81f9138202144e2807d060e428c4ca84091392143c4e38323020a2aa44d5407d80de0c2432f800d03f614d429089c70b0a0c8c37b89ab0bea2aa4038c0ff123501be184814b0cbe0034005865d0cb201bc3af807d05062d0c0388c3b05ee119c36086c709f2184c9ce83710b8a11640c287850a4214d42f542f780fa01c461d8b430ebe01bc184814b0cbe00340fd800b03f2184469985c51b9614840c285350f0a047c18385eb05ee267c47d89330232412482c828d1e3101c603e82830ebe01bc0a5865f001a1bfc2e28891086206140fc8b430ebe052c03e82830dfe171403788910862003432f85210a6a0c1c5288d330612001c0058ab5070a02ec2bc81b100e2270c4e0808511b626544eb891a80e3052c5a1875f00fa0a0c37f85c500de22442188d33000e15e40d881f9001a197c2908535060e0bdc54b8999122e01c446b4ab583f22d0c3af814b00fa0a0c37f85c500de2244218800d0cbe148429a8307061207ec09b83230bd60bdc55a907291232d0c006865f0ebe052c03e82830dfe1714290806f000e1974a7e83090016119c0648459112213ec4e089c513920dc4204853521451bfe00586fe9613271c0828994942b001c0fd800b03f2501402b8dfa87eb002c1ec82d9280901f63af807d02962c2203ec309142a25fc3af806f0296197c006807d07ea18445e585c5035f06bc1b843f580de002c32e8ba880fb0c2450a897f0ebe01bc03e814b0cbe00348699195172e1f8c91383f50c222f2c2e28371108606145a243f583f645940fc91231392002c32e865908ce10844e291cb0812089c4e0823b1c9a0fd46754a1580fa28548694b45800e196433e86830d6a0aa467e80568dcb19643724b4382961d7c584c60f0cbe1714006800715e3143c02e4acb88022946005865d09e22c2222cc75f02961714006865f0a4201bc22c8891169a19643af800d0cbe148457887b703f214d418382f72a2d23c64c18987081226023afc07d061223c44e5875f142b0d948ca49718b2633323afc30911e2272c3af806f0cba002c234846b00fa07ec85c90ab15aa25c434a8a150e2a285c30e90e70e7a2624261828d1e5523c6184807d00de07ac32e800b08d211ac0fc8acb168623c414190e713a61c4c4e8869512d2294484d827109263a92528c1fb03f216ac5cb911d22be1f8c9138203044d23c65a1806f03d62b2c32e800b08d601f418481fb12fe23c42d5915f051e0a348ec84c31ed927f61e1939d09864dfa478cb43061225fc4fe89c900de07ac565807d14a223c40fd90cd21561524146828f204e3cac6c690ce968701bc0f58acb0cba002c234846b00fa07ec3af87190e2e0d948558ad516861874873873d09863cac146898f0d2a258a5a1cbc714392b561388bdf152d2b2e03e90b90b56463a528c65d001611ac006800703f653f495284b918760aac4c4897f0e321cf44c849fd8cba052c005806f08d60fa430b93ed14a123c603781eb00fa0c2486487b7238a1dde2d589ca83d7197c006800b0cba2b2c292406f80fa0c2432f800d00de07ac8ea887d11e228cc3bb90c9066e462a3bbc65f001a148c2c0814b03f6191c3bb94cb18760aac4eec99113121c644bf48f180de21f48ea81eb00fa0c240a581fb21c2272c3db89fd07d227745a284b311e1277603e91d521c201bc0a589fd07d22774528c007103527f60f5830900de21f44e587b713ba052c6d549dd80de21f48ea81eb00fa0c2432f800d03f6185c29290e113961edc26384c511e330ec155898890fb052c30885c683d701bc0a5865f001a001c0f58a330c2e0fa42e3852305a71604998837083d701bc24b807d0612001c1d181eb21c2434c19b8457231e20cc41b923324fe142c650840e83d70e8c18490cb03d635744e541eb80fa432c1b2918c81fb27144fc871513ed01be0a5800d03f20b4c037911b14a20e8c2e3860f0c7255046af406f85a601bc03e8309029619640f583a321c242444e589f3002e03f450384210f6e128424c840913ba1104222837110fa28542fa892711e225044fe81d71eb60cdc79549fd83f6011462f48f1801a06e40ae8143219a4a44813487d9b1e01f48708a070612272c00687490e2a285c310894102860e840a989090ae605045c6906d204e176498d44898296001c20184050b0621f207ec07d21c2052c86c8d8f0912268447880fd124e4ccc1f083df072a4c744b881ff12b103f618481fb01fa24249b2812d280214e41a690ab04762562478c9a10cbe27f437d86fd020a042c69585f511e1122618489cb00fa052c00381f90912100c20289fd0b0613dc1b88619142e1c5450a85f50696249c2bb80ff121112260a580070cb214f45638a150e2a285c30c837115aa2d820f5c2d300fa197c006800703f20174299853b060e357c84885251b1e07ac85f89a113361c6422889a9133218642448b429abf07e4183807d0612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd641aa8361122e33d479b90e519ee045414685a10b32260c2fb82ab26be1a8449e81c30f821f1c95f88c9034e1ce449089f9266a0f044cd82a705d20acc1e944a9829617ac2e382c713e602a4052806f0cbe00340fd85230a4a06141b884e9218e3cdc85b828d13060aac55284a889d30034003800b0e321c5c4fc89f71a862b1c46082dd13350b1e4f985eb01520294037835f02c62944501893c84db2e347b341df80de0c2400681fb027a23dc0ef89b528c62ff449f41df80de15240eeca9306be46ca054c0a5001619740ee846708d602a423e826e81530c2405289c503ba002c32e846708d6077c4bf826d0cb210842cb806f001a001c2dc86130c2a274c363857516aa02a43af8115157d09be0a5865f001a17140c2837084db002c2c3848483bf197400581dd08d6119c05281fb0cb20aac13686bd03be13e46bf426d801a052c32f86130b8a06145a641df86122724006800b000e19740ee846b16162d540f481f903f62b94163896905561a8403789d3101e1d1c1d789ab027a047439d906520aa410c465826d061e09ba0eec309138a02940a5800d000e002c0ee8b5503be171c4f88a670c262724274880f135604f408e854c89d3077c0a585c70c2627c41d1800d00160c2400381dd16aa271432e865912fe1b1c2ba80a9188a198caa08f8e83bf02940ef84e90c32182c39e814b0b0e24a41b8460b8c322a92274c0a503be161c18489cb138a0034005800703ba2d5430581fb13a613a41d782ab243e1a8496188c90f8e055408a81fb15ca0ebc184814b1aea057c4ba41df814a00340ee865f0a4a266409e834300160c240038b5503f61c1418f83bd09d1077618489c5014a01bc32c8b711406228c59081df03ba0eec4d583130a992c861848b71139602945018a51138a19640968421008e2c8455394f724292c8679a84a121c52a9e19b85ab2401280e32f800d154e04b429240a58612003400381fb0016197432c85eb014a2d8459087cf0d8e280c4e28b5512fe15d45b889cb291a2e8c8dd91a70b5a43025d1c309051a3ccc7c083371f252dc60a586150b8d1f3e00681fb0cba19641558d270f9d280e0528b210bd6197432c8a030d8e2172590c00d273a04dc538cd430269280e0378a712a462c841b191ad1ece1fbc5014b61814a17ac037800d0cba19640dc8137026a27c46a1880f0d8e13a442e8a71162e0d8c590d0bd1e52332c5014b17aa46431c3f78163131129c603781fb06be0d8487290b71e6e0a3c501c4a5130521760378b6106be0d84878480f83f6197432c82ab15ca487c40786bc89d30c244e2865d0cb225fc363857501523ccc7c08f93066e3d82052c5eb0612052c006800703f6002c32e865910ba141455380a5010a27145aa8a031396171c4f8862f0c2627244e981190ae613a44bf86c701522e8a274c1fb05562b8c35084e91355280e006800b06122a9c0038b55138a280c4bf80a914e23d9c79485ad1eb929c618489c5001a002c553800716aa280c4bf80a90cbe165c2928a71186a26ac08b8b17066e3c72538c9c512fe02a40fd865d0cb23c8c7ac8117051e26ac5388f929407165c1848aa7029607ec5728ae31356280c58bc06f03f6518a501c53912eb4ccc48d412fa0ba40942d69066814b217455385eb00de04bc47b8a0315c60294a918313136224d40b190bd1e52431c25087190f6e26fc3178aa4814b003432f85970a4a148c2c0806f029607ec1af836121ca3cdc85b8313136224d422884a1014a26bc3db88d909f625d2571c1fb162d280e47b8aa700de07ec571835f06c23cdc85b831314052b8e47b800d0cbe165c2928aa700de197432c952306262b8c1b187191e5233c46a186c71322332c8604ae391ee01bca918313154e07ec7b38a03864633c247bc06f11ee0d7c1b1906691ef01bc8128361206104be42e8aa70bd62b8c5b888f713e227cc4a080a511ce04bc0548988825f07ec32e8659055604bc6458c68825f487c0fd8ae500de0c240fc82cd101e0a9c0978a0293e3052c59048f796e2217428285eb00de052c32f800d03f6197432c85250842171c3db861311ee0aac572921f0d421af4407854d001a001c00589f1118227e4481857309d123de32e86590d8e2d0c25388f69687423c1b0906095c7217455385eb00de052c0fd865d0cb22b8c2e3862f0c26183c3db8b432a461e1427394330d8e2d745b087ef052e2e361b18f2896c301bc860836323752d7662689869687217455385eb00de07ec1af836121ca3cdc85b828d09421e144c18b1789ce50ca571c85d154e07ec4848941022e2ad619189b6954f197c0068b5d254e149242ec5eb0cba19641d188a31332077c953939d03ba0eec1df86c7154e245c5288909136e281c08d885c954f228c1d18309001a001c00589cb010a27244d5897f14a2046c1468c789333228c1d1806f06120034003800b1332272c5aa8a5115362a742d685ab20fa367c7bf4a9d953a16a47c681bb21112a767c381bb21052a6e18483a313962944451806f153640c49a18f3695372a6c7988d9f20552a6e2d3902926863cba528c9d71536431a4ebcb17153926661d1806f122e26641b191ad236a419c7b385a9037625024ccc91711460e8c03781fb1526431c81290bd1e52169c18989f3128226dc05484e7154d245e451806f06be0d841ad90311e6e) (ReplayFast.packedGroup 6 0xcde18481fb2a4638cc70283371c5110e690f800d03f6349c9364419814a07ec09782ab04e612cc27884f5050621f4025849700de0c2457183d3062626ac3e487b684e707ec09782ab014a1ad40a5865904e60fa430b936106e109ce20c88a3014a04bc025806f001a09cc30f813715c61e1460042738832228c052812f009601bc00681fb0cb2133c08f841f0e0a0c8c3c283ea825f012c052814b001a09cc20c88a3025e10e4262cd49026d10e630b8db9099d1066052814b0cbe00340548a33164e133a097c273014a21f40378309029604bc1898439098a0fa430b84cf06e2134c2a887970831131618480a5025e01bc189843910fa197c00681fb1466245c5288ab4887307ec213c323135504664e4811916a904be052887d061223dc4bf89cb025e0a3478e8f130b5a3c8a20cc9b7122e29421e9c00700ae0c24006800b11ee25dc163c085138200d446d42738bd602920d3c27308c10586a9180a5092e01bc1b1885d11ee298c7b3404b8096029430f814b000e17ac2d0404b834e0294003804b058e05847948abd218e548c184814b001619742548cc50eb60dc425f90c1052e2772163c04b014a052c0fd865905562f2c35a84bf12e20dc20b0c04b034e0294037814b0cbe003400383d3058e1184139893102c2061405481eb06e234cc2e4416180de0d641ad8461089e002c32e8439095211a456a898912c6180434a8bf9131e24542d8816110ce006c3ba945903850b1e184814b03f625fc49b828d199613d485984a9097e07ac4e583712162161c2c682c687a7069c052806f0612052c0fd8f371e4e0d844bf828f1e6612fc25784a906e207ac4e585870b1a3cc4163c9c90a0e271a025c1a7014a0c240a5865f001a001c0fd800b10fa012c1638b55139625fc0f48601075610642628f2f1e6e07147938c770b4e1674939828f2ac63ccc0548a3307a615341f48f2d09b213d427989c1102e236c4e684271139131620c804b06120b1c4bf80a5126e0a3427a88a30152153220cc309014a21f416389cb0096069c7948a51126e02a427a854c858f012c05281a7000e0b1c55e854c858f1184052887d01520b1c3db84c510ba10647948a51052e262220cc0a508c201bc0548617001a0d841ad89171e6e04f418694b5041e20c2163c0a50152185c0ef830d0832108c163441988c2029424b806f178a103c1398823217a294457d42c788c201bc05280a91526187443e8497000e100c2938d21036209cc31190bc84e70d841468f36836301bc4c48931132217b4528404b834e029424b81fb0cb20a0c15586b503620f4c3db84610096153430b80a903be0c3413993591789012e0fd82ab0d42029435a90e710fa13d4277841911be279c49d89ef13d20b1c1d086010095118603781fb28ce548a20cc46d000e172405243d3898a12cc2a642c780de197c00681f906c21c6438b909914a228742918ac7083226a20d8c1fb05561a8405286b521ce21f4184800d000e002c32e81f916aa272c4e989cd03d20ebc163846d0ba213940d888db0f26224c420847905d301b455142c78612029443e89cb0506069c24b800d138613bc2a686170152228c54d8a51027a085418684611e5d06c687389d303f60aac35084f50c5615344e086171afa27220d3c1b1014a069c2f5854c836302940a581a70cbe00340d8818506e213c40f58d33124506c60d3814b000e10e42d041a780de069c1af80a50612052c005865d0c22187c29c891b058e11a424181b0858f0c24037835f014a18444e580a9154e029405488a3001a002c184806f06be001c30f8b550c22272c30b8a9d027a0c3497c8f870b52558a0d3c06f014a0c240a583d309d221f416389d713960d8c2f5854d0c3e14e44939335034e0ba22f5c007157915360a5865906e2133c2c38591083d13a61e9806f014a052c0038439095213a41b1854d0b432bb41b8454d9ece02940fd861f097e0aac42e8ccb162e24c2274c0a507a610e425495230612052c0fd89cb198a0dc425f82ab12fe13a42d587ef237513a60fd882b235d12a6308826e8873052c005865d0c7617149f643d3814a052c32f800d000e061405487fc85d32654499816313410b1e037830903f2517c88b910f0b5a272a054c65f001a4dd2052c06f029607e405485eb05d20294a2f835f06c60b1c5b8893d02ba248499a899b034f0bc47f640a585d2069c2f580a507a610e41d18a5113e510e686381f9213201bc184865f001a19cc20c899b158e4aec07e85592a3d10661788fac87a70ba4054806f03f60d841ad8f37216e0a344c18ae5243e01bc0fc83011f6e0bc44cd42e981520ba43db85eb00de0f4c20c83611e6e128487244199e52128485e43d386be0d8c8d684a11ecd0ba60d385eb0cb218bc210861b0aba26620d3c5eb01520294037814b0cb2069c1e9835f06c646b47b384a1094a0ba471743d3834e052c2f585c701520294037865f001a19641e9818514060dc421c83611e6e106487244398bd602a405286591e5242f420cc4a1094a1edc42e841d268210e468c921f02ad0f4e0d385eb015202940a5865907a63ca485e84a1094a1edc174c85d08320ba21e9c06f015217ac0d3814b0cb20d8448b8f3721ca128425287b710ba10842aa82e9903a0dc20d3c14b0bd6171c054806f03f607e44f982c70952228c84f8a511526)) (q (ReplayFast.packedGroup 6 0x21f413984d909ea13cc27789cb12fe236c4e689c301b607bc16285d125cd09be18489ab00fa01c4037814b0cbe00340fd85930b1604e42909463212a421c2e28776849b187439e416187360ea49bf89d2828f0c2406c89cf028e23fc03889c913560cc42b8804b00de052c0068161027a030c05d897f11b607bc126827305720664218826f132909ce03883090cbe003443e8a33052e228a137c58d0aed09360fd81f9220e450c147911483331d2c17982ed1629058618480d913560cc424b807d00de07ec0fc94632086419482a908d212a2c4c14787e30fce25fc43f925519fa1aac17188db05da0bea0a3c30900e227244d5857100fa01bc00681fb03f204fc09c94632086419482a908d212a2c4c3f3866324aa4f345c840d980fa0c24025806f001a001c0fd800b03f2036406180bb077630d44bf88db26fe04ac15c89d3010a1d1c1d6831f0be200dc19f894d00aa273c4ca803303320bb470f40d980e2036408fc00d03f632d419140d9861201c4006800b0096197c0fd865907ae0ee44bf8c6f018a0c8c09b84a9191214944e580d90b22164c34140d98096052c2188273114501f6184806f03f6045403e8313084d029600580cd0772315a03ec115061201c44e4804b0296197c006800b0cba029406c811f0a4a051c2338b6909f60dc4137807c828f01c4006865f022a029408f83091392012c0a5800703f6002c2188185010a046c213411f809601c418489c9000e003432e94fd03f6317a06cc007001a1974a7e81fb0016130423585b918bd029618480711392012c0a5865f001a001c00588a3146614942e38b710dfe2d5462b811d077226aa038c06f0612052c32f800d000e002c32e807112fe029431c86170c1e186c3798b5518ae0f5c1dc89ab01b2045408b831311fe093445140d98612029430c89d300960284006800b000e186c5aa8cff0f8e23243e0883d0c2e271406c86a3139a0ebc30789cb0bf21cdc38989d10d1e270c26d84510ba211ca06cc30900e225fc05286170c36315c1dc89ab0c32274c006800b000e2d541d7860f139618e432e814b0de617e402580a100de07ec961948d11920c4c3e38cfe814b0c24038897f0096052c32c81a706e2029428084ff01ca0aa434040a5861202944e2807112fe2d3c4e9804b01420034003800b16d2031c46d81d518fa04b4642894d010a273401986a3113902960a581a706e21364184807112fe2d3c4e98747009602840068007001610c41f484f509e613bc64e85c71382236c4e689c316aa272c0f782c50ba2183405288ff01b64b9c06c857b0f1e273c939803719fe04540d940db8cba07e417440a583de15f401a86351792036a038c04b01420c240a5800d000e07ec005865d050602946a1880913a6033463780c516aa04bc1f486170ad6161c2c08585010a271c4e7833d023e0f541918115117e154c67f84cd0b8a1f0c23487ab0d7201c40a3411f8b0a052c1f486590be21a0a052c28300960c240a5811f11fe161c052812f0c36360c1b883c302c104be0a5800b019a31bc30b8370814b0c2408f88ff13560a0c025806f00160c4c11180a5129a04b41a68c890189047e18482830096052c006813f023e04d41ce81d5290e069c1b8812f02c2171c14bc9cb04e709b4311828f243216b4877426da3560a3c902411f861226ac037814b001a001c005811f022e0c4c5aa86250c3605841b881a78b0212220b0c30913a60a0c025814b03f604bc2e389cb291a15d435289c509e62732097c00b0cba2cf425884fb0191047e2a1806f03f607e4052902320ae40cc08f82e3100a198c4289053055e0464827411f83f207ec819806f05e23e6a052c1f9014a0a3c81a866320c6046483390250612052c82f85ab29e6272a08cc65f001a001c51040a580de07e481f902d20c2559c3b2801d1f41012e184800d000e07ec005804b04e6046495380a5010a2d5408f89ab022e0584155897f18f2332c21c9558823f09cc61a40a58232150c139812f014a125c03781fb001623dc08f835f034e118418987c90f6e18fc1559502823f09cc47b806f03f6548c189811f02c20aac42e82972a050586052814b02320fa40978007095e2ab208fc26d00dd0466139812f009602940fd811f0c3e12fc155811911ee0cdc5ae81a702c23ca208cc1fb014a04bc08f84bf055612e4054861f04e6012c184811912fe31e4665889108730a34830411f825e029432f800d000e047c0f585211a662b2a0d3c06f06be069a0eec1dd00dd0466006800700160464042411f82961714006804b023e09cc037830903f60c8c1e888f7139626ac20cd463210e16ac84a43d191d61c94483433783f60aac139804b11ee21746658b5c84e7012c052800d098a02940a5827307d219645468273014a185c025800d07a204d40f183d907ae052c1f48371195e161419b4273814a185c025800d07a204d40f183d907ae052c1f48273000e07e498f805709ea0dc42aa858507a734d426a43d1814a052c1f4804b000e0f4427a84f300ae2a2c1a0931d07b217c21e8c0a502960fa40038aac866f012c00381fb03f2196402b83d084e704bc02580a5001a07ec155921f1a4e12fc0f1926c825f012c09782730c764d7c21c80a510fa012c13984f1000e13d402b812f03f207ec56b817b066e18ec9af806f15c60f4c20c85430f09) (q (ReplayFast.packedGroup 6 0x33436089f5023a217406d864e83ab03644c58071030a01bc8628363238106160e2806f01b201c4025814b0cba19641af836106b60a3c42e84b70d821afc24b84c3079e43940a78423088e208400b8e0c829f125c038835b00de0d841af8007080211b47db801d188104be038806f03f24f8408bd45f2131036603880d90cb20754005804b019203340c288f70296051c0978371022e331c0068c950272053c64441d58016012c06c80c905b201c40c288f7019a07540a58147025e0dc408b806f0cba19642c1858110121ea4363885d19c21a0c16e8149068e0dac139c39316bd052635489a881b305240258071030a23dc0a3812f022e036413942898272325465842738cb2052c1b88c490296012c05d8371001a001c09c8c9500aa34fa06cc04b0296051c09780d8830b052c0258147025e0dc408b80710cb204541fa8273092e06143db843b1b561a0c2c38a1501760522139c1c500de0c4c08a80710096002c066890f0c4a078442e83bb19c106160e2806f062604540a5804b028e04bc1b880710cbe0034003800b04e6150c2a481dd030a210c1448c3511810a26025811507ea045c0fd865906461a0c1e880bb142909ce0e2806f0626492c0dc8148838b01c4037952306be11820a4c04b028e045c097800b019a03140a4814b01b106c61478a50834f1ac439e414982960dc4038865f001a07ec0a48185026e23dc0ccc32307a1052632c814b06e201c4025800d03f6052426487b703be047c19183d7026e16440b0cc890d0505260a585c506e201c400681fb1b561edc26681df17be0c8c393814d026d04be08b804b028e01c40a5800d03f6002c32c8639023a0334062812f098e02a43db81df023e0c8c1eb813719121a0c02788b2823b012c37f807100de197c006800b0cba19649a7861b03ae188430f885d0a4a23dc61a8160822f01c4025806f0cbe0034005865d006e045c42e811d0292186c37f81db03ae188430f8525063223dc0b0cce108d60c4c45141498096307c0a3c00b09e63c5a08ec071022e217433b804b014201bc0a5865f001a002c0668c6f092e19d408c83cf025e0dc4218864714661bfc45187b703ba077c186953b0a4e34840d8839f051e0a246a88a51142e25044ac850b0e8e33fc4299273100e0ccc170411980e2052c32f800d03f618e42c585850b2636ac29081370f6e0c8c0ef411780e2012c0a5800d03f6002c25b8117019a130c26484cb1cfa1edc1b885850b26314c0ef4117809612dc0a580070cba19649a78c2281cf2d041b840858c061024073885f0a9d01f630381e9038e1f0c93987ab10220bbc384407180e2012c03783090296197c006865d03f2196403e87a913a602144bf934f096e1b1c1d68371098602ec2b5887d11b6272c0f782b9022e26ac4048cb914660ca401b833f213e273c0cc8994822f0c2403e87a913a601c432c865d010a1b1c02584c310fa272c2ff897f02964d3c25b83710ad60eb435f86a100de045c187822325862534462867726161c1c4e74117861201f43d489d300e2196432e80850d8e012c261887d139617fc4bf80bb11b60ae435080a10ff5021603e8071009601bc184865f001a07ec1df8085022a0c8c0f089ab0c36185418989c9179a149462f4085861201f402580c3138a02e446d84e101420034003800b022e326c65c8c95010a00dc4a689cf058215a208bc30900fa012c06189c501721ea44e980710d4202840a5800d001626ac08b8b6902320dc468289c1034e272439d936b01cd0466184807d0f52274c1d4804b0186271405c88db09c207bc30480710cba196435e87470d42028400584fd09f2270423389c316e2272c2e8835d1afa15f44e4812d11fd045e184807d00e2012c32f800d03f6002c30d861503ae27245e6852527ba300462f407d80e20c240a5865f001a001c0fd800b0cb22d5403e89d3022e1aec55283c10c721864309889b1392047c382852527ba26ac62f811d1801045e184807d13a60034005800716aa01c4025806f029607ec4bf80cd018a31bc26184cb0d620f3c43e8d3b0e8227342b589cb13560f5c1ec82bb0c020464a30811717fa161c47f4119861226ac4bf83ab00e21a8402580a100de0034003800b03f2071c3e187c50f561fdc14d830f04462534644931f0292021206cc00707d2206a03ec00d00160c240038b55075e183403886a100960284037814b03f607e496188c90f8e33fc0e28115064626ac08b831317fa23fca9191070b0e04bc5e18283009a2e244a68201040a0c9a038c04b06120034005865900e201f406c89c508420464052813d211a41e424f8d31210104660dc81470e7a036418489c5009601bc0fc816103aa09cc8779219228646e4ab386630f6a485c08c816b0b56483a139c9d30aea1a8c64289cc82c3051c39e830901b2271403e908d03c20efc2ba414781b201f41848071009601bc32f800d03f6051c4d581610c2a075c292841913950586184807101b2051c025816113a6271403e806f001a001c00581f9027a2d548219065212a2afc5c4826f841e084458f41618016188439f83c10199051e02580a503ae30d206dc00b0e862d3c5d640d981b201f4038804b001a036c260861f0152228c09e8c0081b70c2403889c901b226ac12689d30c0a1d1c0b08147009602840a5842d138215bc137843106e2) (ReplayFast.packedGroup 6 0xc1c19c415d8cb204bc20f865d09ea2b640778b2307b20f841b4814f09aa1d0435f414f8096003400586110c3e064a097c00714890396025800d001606241e280e4823b260447c803511a904669e0934a81cf24ac47e40e583560daa06dc38514860f9206cc9451ff1033e03783b1063101fe0fd81f905922d1401b826080e31544323406f87ae01fa02ad53906e10146834905b06c241ea025c14b000e07ec037804b00e2071406c828300a2125c05e80cf11ee0c4c07280550a861f243db86470b0e0c8c02b88d9135a23f401a80da80ab03940e2806f00e2033c47b83130096036402880bd0186125c141814b0cbe003432c841f0f6e1f242a481dd015228cc29084310b1a015440683d081cb07140378071019e23dc18980d90096014406184970506052c0fd842307d22f143db86470b220662067c0d900960144061849705060714038814b001a033c21183e9027a04dc1868591178a191c3db40cf8096036402880bd092e039414181c500e2001c45f87b7019e150c44082350476016406d40cf8096036402880c30e09014606c81fb0cb2033c02883b90be232b418f4051838a01c432c80cf083a1edc02885f901b20a0c02580a100de002c32e80e711ee0c4c4d882f70a8618643078a5d137e11ac4db83a10e32058c47790e50f8e127c4648a9881cf0144025800d001619740eb813d0ab22f9c0e2807100de011456640cf81ca0714067823b0892036a067c05101b2012c00581f901ce033c406822d03ae2e0a067c0e70232033c12f80da819f04640e2806f00e2039c06c82c9022e01441ce88f706260a0c11287d70efe108c072804b002e19e401f80cf0b85046607380d90592507208bc34d150d039e02881c500e2012c050806f001a254c08b81190d42047449683a101ce0c3418983a711ee1f1c09e88c90c324b144b040e78016012c028811d018e033c08b80e7084618e407280d905060714038814b001a19644a5812f11ee365c3db87d910d2150c06d804f026d04be0fd8115064504760e28071009601bc0eb88f7186a0c4c4a5411980a20364038885d18ae3214310811c822f254c02880d9038a01c402580a100de07e41ea83d7054a0ee40ed83c110ba252c496811d05ba0c4c18783a712921f0c33a83032616257436d870281cf039406c8283038a01c403780e702320d8c08b8fec8233039406c8283038a3eb408bc01d0fb9039e4a8800b0cba119c4a980510bf20364038804b014201bc1ac835f06c24394228895913e22dc43098c57125a258435088ef15de06f2072c07100de07e4a2f816f06e90156003805501b605ec038814b0b12210c48281dd0b8a141c4ac89090066239a06dc07100de27aca868e0680a303640258051054a1b4432e865904fd029631191aa80a30364038804b0296002c32c8051059a321461483d507ae0ee4063850106e204640528683087633e442181df0f6d029606c81c500e2012c037814b001a0aa4644802b026a037c47b81b506260f4448c88fd137624d42c0837702ba1e444d9405181b201c4025814b001a002c32c812f014a315c06383d701b60aa4644813501ca014447b83710cfa16141e840db81ce012c06d807110ba045c08e40e780e20d6c06c812f18ae0f5c005804b018e029442e81c500de003407382a9191204d406f88f7152e0c4c1388d9081cf012c0a5800b0cb219fc340811901cd04be02580db00e2217406c81c500de19741df8c7d10f607844b6811d022e0d7c1b0835b153e08ec54b869b1c1a30dc24a4117838a01c4037814b0cb2045c11d867f0d02163c1b8844b13d6381a08ec95b12c21a8c4a940d980e2012c005865d0cb2036409780cd0d82047442e80db0d4d04be038804b02960034003865d03aa04bc0a781850b8a2624528819f29fa1eda0cfc14b009607540a7812f030a17144c48a51086215ac08b807103ba125c06c81c500de06c44c387c91102161c2c2830f047623e40cf898c8363196428389850b12162c33e4185829e04bc0ea804b0dfe13045288988829f04bc03881d503ba012c037814f023a185c30e84c71262261c4c887b70a9217b20a7c071029e0d6c09781d50296002c32e85c503621edc0c285f708d2120c54b41b18096052c006800700162b6c323418580e20714037835f06c20d6c20385fd099a0f74706414f825e01bc03881d5038a012c0a581f9096e132c26183710b8a2624528909f06be0d8487285fd029e111c706412f80e207540ee84970362012c050814b073e0aec09786a10992132c26187b70b8a061414c8a510ff21fd498b92930f8e22242a381c7128202ec3c988e6825f01c40ea81dd036207140a5885d0d4a0a3c0f582970b8a04bc27883710b120934502411780e201bc0fc8116852f075402586ff052d04be0388659083e1edc0ee84970096001c20084031a66149c69088f7025e0a5e30e84c114a2285a097c007080213bc2018659083e052c00681f906e2133429f858d060e04bc09b89fd135107ae0a5800707d229120eac14b0cbe003400380a903aa012c0a5800703d506c6025814b000e0a5c0d8829b03d710c40f588431a66100214dc297036202a40a5865f001a001c0eac87d1466148c1f482d283630a5c06c898b038a01c4025800d000e19740ea87b729fa132443e885d0362284214bc0d900e2012c005865d0cb2)))) (q (q (ReplayFast.packedGroup 6 0xc7a054c5890cbe1bec01a804b02960fa42c8827d039600346828cc107f232e41ef873300a7014c05480bd8dd2168c3708a008153020432f86fb11fe2c2480e4081a3ca486c1b091bc80a7267c4ca899d12f626a44d386e9073e17640404035986a014c05e803502960fa4054842d0c3e320422481988153014c05e814b006a0fa405480c50c72210c0cf844d03310316029803509e2052c1f481fb03f20dc4308861f029e1cbc06283d1030a415482188f9131a15fc331823b0e0103160a5803509e20dc40a7806f02a902a605e803509e2052c00580db01fe0dc4308861f0152053c08b89b70e5e24d4037804f12fa031446c80cf0146141c7c540ff889a00d206dc053137602f401a84f102960fa4025815b01b623f408b83710b12210c4d981990e4a1ea44df81a7135606bc4db83c702e6247c48c80ff06ee06920d7c7190a0e48520d3c04b0cbe061c0b88a7f199106660fd81f920aa410c11d8e00822f052c01a83e90c22187c0a783d10e5e06144be40db806a13c40a5859102ae0dc4037814e80a700d4278814b07d2045c4a5819901b60dc430f814f07a201bc029815681b7052c01a83e9022e252c33d81a7033226fc05e89bb0c72164406d88fd0e4a079405d80c311b225f415c867913721a942768bb8834f13c40a5861d079e036c3a04117817a00d4278814b07d2045c30f8371034e06660c28198834f210c0a5819f9b5605be0fd8ccf18bd045e05e814b006a0fa408b819907a205bc63a4199829600d41f48423092e07ec82a83eb03324a7c83c4199829612e46d54117817a052c01a83e90096003400581990c22053c0c5838b06d20f640c283d1022e31d20ccc0bd006a13c40a583e906e216443928185806a07ec832905518e20fac14784c32119036e0fd81f907ae0f640c240bd806a13c40a583e903f607e405e8a0f0c3a0f3c2168741034e1cf41eb83d901b6255c0c2c44d04c1036e11a935a817b052c01a83e901b6255c05e89b509e207ec005818502ba16441b8814f0c3e01bc397893f09ba261c47280c50446028c7ab4185940e012c006800b03f2064453f8237133e0e241c6896f141a07fc389914a81b702f40a5803507d2036c0ae816f8b22014ca51415d940e26d40fd815d13921c648f49189062642520aeca070bfe26d41d4804b02b607ec0b883d10e5e24fc83290550386261c147891281b713c4025814b001a07ec00581f9032208dc0c5806f07c2187c130844d06e102f60a5803507d226d427881fb0c220dc42c88589120e27ec05e892501fe2aa47fc40bd809605f40b989c907a224fc83285ed20e500d601a80bd069a05540608034819f4acc4d940bd99621bd401a407f808a4754136869280fb164c6584035817a00d430e83b70e8100d605e81f903f601f401a807f05aa0984025814b001a002c06d86110c3e062c1c580cf148606da072c1fb18b1033e05e80cf025e036c30f83d10c22002c025800d031601fc03e81fb0cba4fdc045846918b1036e05e812f0cb201f403f84f5083e197406d84d510e6505206dc0bd019e04bc1a981fb006a01f40fc807f05aa09840038a43070a0f4483290430ece3a7205ec1fb006a01f40fc807f05aa098406d804b001a001c005865d017a0c8c0ae836b01ca0e140c98189078e19341cc869c81cb053c16a81fb03ca4fdc15380e482bb02f403f84f5029e07ec01a807d03f20b541308659025e107c025832302ba349433e83c5039e058e36884d482bb052c03f84f5029e0dc40038c30817b01fc06d804b001a001c0058ac303260f1c200407f806a01f40038057263a0f641f08369029e07ec27382d705660c5403f812f0e8202f40d0815c817b001c02b800d001602f41b3811d058e001c02b836719a60b741b9816311a6098c8ca416393ca276c4ef86a5112d02f6669897d135a23f44d589bf11b226e42758335073e0dcc35292bc806b01f4097800707ae00dc1a0806f068e339c54080bd00ae057401a83671c9a39bc4d583611c7d00d608e8163135a23f401a88d882c7334c0b18907119a243447f82b902dd058e0b180350572276c4f089c102df0dcc986416391ca323c08d907282bb001c02b8993132e23ec46b803506cd02f603e815d025e0d04037834707ce07e412f80ef017622f41e88fa520e6425482182f10179057601b8d0081b719640b795390cb2197c097807d02ba0d041a38163001a149402585bf0a4202a420f814b03f2133c1b8853506fa01bc1ef804b02960034003800b01b505760b7800d025e197c292804b0b7e02a403e8659083e001c67280570cfa13d40ae416f80fa04bc003865d006e19dc0b784ef09ea015c6484163825e01f432e802b02c600dc33b816f062a340a0b1c00d025e197c292804b0b7e02a432c841f0cfa13cc0aec6d1099902f61b0899480fb07ec191812f02ba058c05d83d103da02f427a80a1000e016c32c841f0096056c0fd81f90d060614073816f0072317c1bf9087065e15cc66a907920ca41cc84a90430a8e0c441b0823b129e251c4968425050a1e5403e87a70b3614ac940403992ae241c01c89da82df052c32f800d015206ba0b1c15d000e016c097865902f61a0c340818509e6012c0a581f903a2058a0aec00700b605740bd8659025e2a2c2798c350d0605bc0c2c3d11c0105be0a581f90c3e058e1b8870b06ce) (q (ReplayFast.packedGroup 6 0x6c606e816d006a19642108ac700fa08e40fc81b1212a4194839907906c227244e289950812297c4e0853f019e0faa0d8c17701ba05b401a865908422b1c03e8239029607ec0fc804506e214fc2c48199033e545c0d89165036b441c1799186836307e406c831323ca0be489140458096197c00680cf0c2a074429281a518ba01148ea91ab1b3e48320d2c0350cb210840fd952318be45948c483611391067e0fd907922de0c4c8e54199806a196421081f913260bdc80291cb05e244ba0bbc0dd00fa010c025814b03f6312c1a08177064607341b88589196105b630d816c82ef052c32f83df067e1bec39940dd80fa08e4021804b02960034005818907321ccc06e837102ee05b40a5800b001a012c11c818907321ccc24481778db600d4025815b001a001c0fd800b023e04f404c83d1212a4194839905506c2273c47f89c913562d544e288a10c060c4445281c281bb052c005800d009601f411c818907321ccc05280430cbe001c32e86590c72183c097811f027a02dc37d82d118364acc64c804f0152487c6ff807e814b012c006800b0316064c1cc836880fb052c03e80a501ba0dc40c28176825f012c0fd827d064604ba0c2c04b001a002c30983b7032505de1ec83d707aa012c00681fb001605dc1d881930c1e09f41914177806a012c006800b03f219641ce812f0c1e064c5098301019a1ebc03f414f85e2264a03fc0cf006a07ec0fc819d01ca052403f8be122c904be1ce80ff819e03c61e880e481bb029403e814b07aa1ccc1ec83d7006a012c006800b03f2196431c80dd276216242c08ac70a6a09f4078936f0b82064c50983b1076e033422183d1208641e464b8fa481e301f4052804b01ba160413e814b07aa0f641eb8035001a002c0db818914260ec406683d101da233c79040dd82960f5439983d70086197c0fc8d1e814b052c1ea873307ae010c025865f03f2074c1b880dd0776010c1e180ff006a196421080f102960f541df87af0096074c1b881cb076a073c03e873307b2001c005859500ae2b1c29a80ed0cfa1b949b786910b8202742f080a5006a196421081fb09be30b40ae8cb318be26c44be89af08a209b207fc14b0096074c1ea873307ae010c32f81f902da347a078c14b07aa012c0e9837100861ccc1ec83d703f207ec130865f196203762c48d1e80fb052c1ea87330086012c03e81d301320dc203ec14b07aa1ccc021804b001a002c03e809906e20374078818881bb0f5c06e92b307aa012c006800b076204f4307818b01e318ccac740dd82960f54399865f18c5026632f858d18c501f61ec83d7029607ec0fc826101320dc42c8807c81330f5c02cc63902b1015602581cd001a07ec00580fe8087052c02c858f06e2015402186ef00960034003800b013218540e9836903221014249958e8133010c37780550296016433d858f06e2033c3398675006e00d4025800d0016196406e836906d6105c0c4925f2b1e315c13c809905b5037602c814b0b1e0dc406780430dde19cc33a803503f60f6442d80dd01e202a44aa40f1825e052c02c858f06e219d401a804b01de03c404c82b6825f0164021867b0cb2346a07fc369063e064c307813c81bb012c006800b076e105a067c0350096002c32e94fe8177196401a841d06ce0bdc6fc40a9806a012c00581d1018d026632e808b01121a6a02cc0430dde54ea02ac0430096052c006800b07320e340c481910c2a24e2021c04b02960034003800b0e660e641c681890322185461140358096052c006803500aa00dc02c80430132033c2f583710b0a02a204cc09900b2010c003814b0176185c02a858506e213d402b84f3190d026602c8043000e052c05d861700aa16141b884f500ae13bc279800b0cb206dc4708098817701640218055006e00d4025800d0153334413e405980aa052c1f480590859010e09780550b26052c021837100b3053c054838b019d010e0c2800701fe13d402c84ef09e6136401a802b00aa0454025815b001a1974636869b01760e6460e82cf00da0e6c0e58705027a0ef402180dd141228644ef8943131623a42b787470c0a028c0bb879481bb25cc36788930f5a210406e88dd11c61e6446f4185800e03fc27a805909de13cc005865d03f2025c636869b072e086207fcd2b00a9033e01a804b001a002c0e68611031502ee27784f300aa197463686ef2a8502a601a804b001a07340a7813d07620da202ac0ff00aa00d432c80bb087a02a431c86490096033c0e483d2817b1ba405e899c822f07ec43b8f0f051a3f62067c035000e02a40258a4504f902ee08b80cf015200d40068b23017604d4658834119c9045e02a86390c9202a401a804b001a001c08b85870aaa015c0c28ce5068204d40e4886509a906160548cb0822f02a401a804b001a03fc144827c81ff01540548cdb0069033e0548d7880ab00d432c80a90296012c06781cd00a9033e054814b019e01bc0a78d0106e1033e054814b0cb2033c0a78054819f02a40a58659019e185c02a40db87b20f841b440cf806a00345dd813c815300d4025814b001a0fa427880a906e207345ee814e8153052c1f48035009600342c88d0504fa072c2f88035001a34142c481f901520cfc1398300818b0e1c1b440a982960fa400680351a0a012c2c88a6104fa072c06280a900de2eea062c1fb243e) (ReplayFast.packedGroup 6 0xdc4067808b006a197432c80b906d20edc1d986bd11e903660678035033902e6021865d07121a62045c045006a012c0a5800d000e002c32e808b08d6064c05c8c5506e2074431080dd00b619d406c40dd808a022c05c8c55006e0034025800b0326052c1b881d103a60644003867b04ba015c1b581ab01d902e6006804b0016022c0c98035008a00dc0a58007017219dc98e82c905aa032406e81cd1845037632c80350cba1b04005846b07b2003402581930ee623d40f240b9801a012c005808b0326197401a846b008a00dc0a5865901720dc40e681d303a2188430d83190842036433a8b2302f60d9c4df89b713560bdc38c8e5681b300d40fd865d0cb228ba05ccc550089022e0228037029603f4045861506e232ec025808b02e6001c022814b0c2a0dc42c5858f00a2010c07f80dd16b602e445d8c7d00ae05ec06c40dd80860114028814b0116012c0b9861506e203fc003858b0b1e00d40fc80dd00b61c2c33b83070f5222d4353901881bb010c0228051029603f4045804b02e618541b8865d006e037433b897881bb162c2c781f901ba045e32f81fb03f21bf445a80d9025e3f6411d8fc681ff00d432c865d01fe1ea436340ff800e162c2c78037006a07ec0fc8b5b01720a7c02b826102f6036406ec70b060d036632f86fd116a37aa045c14b008a2d64045814b008a03f4025827d006e0c6407f408b8096002c0068189006a010c32e83d501b2031c044808b277d03661ec804b0296011407e827d006a001c32e865901b2184c1de83c106e20f442c7873d0d8219dc6d4805b119e116206cc3d90096052c02280fd04fa00d432c842103f6197406c83b90556037435e40fd8c1e104a06ec0450cee001c1e886751b52016c0bd80ba81b30f64005800d0096062402180350cba036446793c501da022e045869c81b300d402880450096052c06c8f71088616f449c40d9808a012c0a580d90b7a2d6206cc0350cb2197436383d90736010c025815b001a001c00580d91ec23e4c7bc8f8106c203f424e8b5513a6244c6bd40d9806a011402180070d4e19dc33a805b1b5205ec6ec8dcf1ba2127c07e40a5806a07e47a28c451e823cfc24f898280a3011436d8051008a00dc53d871080a7012c0a5865f001a148c2dd84130a41014601b8240808b07ec02283230296012c02881cd06e2011409981c9008600d432c87a9192a32e43e7806f067e32ac32f86f900a501160288043006a012c0a5865f001a07e40228115039a072409c83710b021bdc3d483070f9e02f40528171203a020406c40a583f2197c37b8307017a22d408b8fe8808b03740a58051008a18541b8804b02e6368402187a902ba194445a80a482bb197c37c80350cb210842e68589120205dc0cc811b1392282c506814f933e1b8404040dd80a2011430a804303f20c1c29f8b5e808b0144021804b0296197c006800b03f2037418386f7008a0dc42c4814f14fe06420a7d5191529011602581d3018a011206ec0510086052c32f800d0df2037431c861b0a4a01142a081a681bb0144021865f0cba00d4005846b0096052c00681f90cb20dc43d480dd02f21084292817102ba05b41f5858902de320c97f814f014905e62b5865f0df200d40a5800d0cb21ea406e84210a4a17340c7890102da348c5058a0d141e24944cf8a070dc205e2044c1f9072a0224417416d806a1964210865f0df22404659819880a3010c01a804b0296197c006800b0cba1964028846b0316064c397806f0716033454a83690df20edc1d886c7026a01fc1b880dd07a20fac0bb4051800e0144328856281b32c2447f40a58cbe07e437b8307014a03644dd89bd135626fc4c986e10e2a407a052c65f0dee07eca918fd91f9e3f741b08a9080a3010c02581f904fa02940288c3507a206940b68fa51d3a41cc82183530363006c0d7c2f12a4d0696025800d00161b8c30981890e820f549c54051809609f40fd832300a104be0fc8307006a1964210894913b20cea028c043014a012c13e80350cb210840a5800d001607e41e88051031201bc097837120f23e9483990430b120bc4a94951680a3196432f83d100860294025827d006a10840fc817d035605b430986530e820f5c18086f9034a014481741a5806a07ec0fc82f72a2e2d946538b63155105de01a8659084207e465b416d8cb20f44025827d006a1084021814b025e0dc483c9065212a41cc2c4836101fa270420489c8814b052c32f800d0dee1484052812f250e1702052c04b04fa07ec191804b04fa0f440b693bf02fa0e54052416d83f20c1c2e640e38c1e286a06ec0350cbe003432c85811a1502960fc909520ca41cc8218e9d06c209c44b44045801a012c00581930cba00d4235861b008a039203ec04b001a002ca8a404380fa010c3a086210c260292021c0dd02da010c30d8488808705b432f80dd00fa08e400685210362069402180cf008a3002021c1b102ee010c0b6800d0cbe148401a86590842037403e82390096052c005865d06e206f42ca80e30df6070c0b9846b07d605740b789ab137e26cc0d789b682bb057450741c3829609cc01a804b001a002c32e81f90cb206442e0830108ce0d1c347867e81c7052c39980e3073217320dec5910dca248a0d8c17701ba012c0a581cd197e0dc20b6c17701ba012c0a5800d02da06c40e68b2b0271))) (q (ReplayFast.packedGroup 6 0xd40198983128e10dc72984a11cb500ce01a81fb014e240c4a980331c5a0a3471d400d806a013c0fd804b0efa0aac00686a7008a014c03781fb0556001c0fc86590086015c33e8dd31c5a392471d8e6b006e0a341b0826101b625fa021c0390cba010a042c039000e0f5c1ec8ad12639003601c863b0e860f0c006406f83f207ec027803500961df4155804500721a9c0378f611e8a021473a827111a611044b54085991a00e2037c035009e07ec025877d05561a9c0fc80530056011401c8007001621b4a9b803704c20f84246806f029619740fc869906961ccc37781b7010a22d41468fe680df07ec15580390cba010c08e4053808a00e432e8053008605ea029c0450072294c02781fb006a012c3be82ab00a6072c006850e80a707ec15580390c7600d40fc87430d4e374c7168e1b1c9238ec7358361051a25fc4b280c512f50036022804b001a29c413e404580720f74022804d807213e427e8922808b011401c806f0c9213dc026804b001a002c0448193090a014a044c1fb03f2196406d8aaf0d0101be02280390c9200d4025800d001619742338053032601bc0ac40538072013431d814b0cbe00340038af10b81013e01c863b006a197432c82fc809b003402280390c92050a022c0390c92011402683e702b1013602581cb039207ec153804503f22abc09687a9009e01347ab804b039204b402281fb03f22abc0e582a70f52013c026805301090136026805303f239a48dc8aa12285014e01a8659084200e4005865d0d4e332c27e84f9130623c423384a523d9013601a8659084200e47c886a709fa3dec7b2828f11e1011602581cb039207ec022804d054e013c029408583f607e4a9191611fae440c8c2807f803a01f6178805586c2549a029c0350072014c36a86a680a707ec0fc901b230648647c891e12372450c00e9450809b00e4075800704ba2f92022c0390c761d02021c4f70d3500e6025814b001a00e4026805300aa010c09e814d1ea5010e02280390296001c02187730b4218e4a21807c8087021432c80550072011401a814b0cba1b1c021837102aa0d2403f4043809a015401c86f5008607ec2c68591013215dc05e81770332461c18991e4810b00e40228007243e05549598c2481030c4c840407d8096003400581850c264d1a02ac1fb064600e4029804b02960034005812b00aa0f541d881890c6606da02ac0390686312a029c04d0072012c0a5800d00a616341b8805505a1014e01c805300fa4b4c0ab8cd880fb197c021803900a60d4437b81fb03f201bc1a4834d017a39b48a380811506461a029c04d001a00e4025814b00a616441b88055839a050a029c6590072052c02983d907c20f9c02a83710b2611da029c03903f607e45578d2b1961013e01a804b03f6197432c81cd0396369a026c04d029600e42c383710c1e186c006804b0016064c0c5838b193206da026c14b0072161c1b8860f0c360034025800b03261cbc06d8045006a013444f88ce809b052c01c858706e2183c30d800d0096002c0c9806f02b201140a580390b0e0dc4026855d006a196432e86190c1e186c006804b0016064c39786c7019e0294485800d0096052c01c858706e2186c005860f032601bc0c5838b03b200d432c865d0c321cbc36380450086197c37e8847166602f40a48f8e809b00e4006804b0296161c1b8861b0016183c0c9806f0365011601c80350096052c006800b008a161c1b8861b0c1e316c3978192808b00e4025814b001a01142c8837103a202a4027814302a5011601c80350096052c022859306e2074462d87050de9011601a804b0016013402281cf0199011602683b90089013601c8045068632e408f40458086012c57a8053008a00e432f804d1392282c03e92bb0dee27ec36f808080fb282c32f86f9029d01360258af5008a00d432c84210072052c006800b03f203041b880cf00fa074405480e5011202dc0c9804d0b7631d40b7896725fd014e01a8659084227dc50689e3137a10240cf40458072012c0a58007008a07442d04045806a1964022806f0072002c0b080c6808b01bc01c80350096052c2c9837103a2316c3978bbb008901462b78084808b052c01c800d172500e602181fb0cba07e40228037011600e433b80db04c219ec0288a4303061a62028c0450072022c01a86770296002c32e865910e61b04028858501fa0dc4235861911e9014602980350cb2011401c86770cba022c43986c100a2012c0a583b7076a0ec406c86a704fa0f441b8870b2115014e0458045006e00e433b865d0086106c34c4039811601440228043006a052c00580b901ba0dc42c2858b00a602ec06680388177014c003805b00960ecc39780c502fa045a029c00700b6012c0b8818714fe045a01cc00d008a052c06e83710b0a022c01b8bbb0272162c02980070172016c32c8035083a07ec45383d1017605ec01c80e701de317c165837f034232ca06ec0070172016c32c8035083a022c02280370cba2eec1ce868101ba2bac591817b06ce26c446c897d014e328c6e78dd319f60bda06ec08b008a00dc5dd839d019e00d4025814b03a2316c39780fd01e102e604580450296163c1b88675017200d4025800b0cba19640e880c718b60ecc3978c570c26358a06cc08b006a197432c83b707661b1c35380d88173011433a814b0b1e) (q (ReplayFast.packedGroup 6 0x1fa43eb823b04e20adc15d8266825f072409742c7a61e084a162c3130eb2513491382c1840e08a215dc2dd04510ade138876518861f342fb822304250ace14181b918b50ab63318dea855327548ec42a5804e2cea14fc883181a172a14ec0db1dc50a6e3348c1083ab006c0ea41d38036074a146cc9909260a3214cc017167d0a5e00d8ef4851b110463042898372540202bc4a10da2199c14694c50fc620cc132805708a509fe3318f7084fb198c8f242798cc6477a139c8c716a504ce24f8133034e2082136c49f29990986293859e84bf1da412ec83b105229e210ac20f04220c9a067c35f019e0852104c20f041248e2094c8ab025233aa127c5a9284d08e601384930471093698d85270f16101211cc239080909063318f828473149c98d4237894e2e62118c0191f8508b62408316844b009c1f183f0843303cc0cf420380222cea0fdc7691052019c42981d683f3387c00a8fc883db129c5ed8b01122107ae75c81e580323f220f1ce1f00263ae20f0ceaf00323eea0efceb300323efa0eec0df0015076e1eb81e283b3344407e41d789021fc46988597092e28aa09dc1b90275075600e8e8a83a7007474141d1974e142a0e6c01b003a3a020e5c01d1b6506ae0d591b6838b006c0e241c789062cf46b841c584e24eca0e1c005109906f60118734836f4ecc10182b483670fc4013848326da0f8ca0d41ab8476338c3a241a788da108c4af41a5804e1ada0d0c01d035d02eeaa080bb144d051e05b866b21c6068485290b50cce19a486290f721de437487585a7093e0a3c22b8631028e20ca0d0c0b70cd2199c87190a521de43747da849f003a198c87987df0189067e011800e833b209c9218a788333165c28e418f893e2e640e080110a4e102a0c3c5a7193d02de05b90a5218a434c87b81710106382a0b8c36102e1061633a93f10d3d060e229850902fb11b429383fc82f729ac9484179945a0ff20bbc549111d05ce14e824e80a72efc029934482e3005c0b0416f86c205820b6c0f1219d0586a4d8c151711057611893a11755055e41c845682ab00743b2414f8b3e14f494b414d8476005c6ca414b803a51320a4c7591ac2051e91382032ad104f6427933c82730bc417041338ed2501a003c0071d45024e0038092825f001c322412d800e2cd2095c0071129047e0038a58823b001c69b4117800e49f207fc0070c7903f6003923681e3001c62840ef800e29ba075c007102903a6003933e81cf001c60340e5800e2b0206ec00715f9036e00392ae801f001c00740d9800e198205ec28f093e21fca5e40b7a16a429487b90d321c6036487585a7016e382c67588ab0a4e11b45fb40b7a1a643ac87b85a7016e437405e8017047629247da88ed061a518c06d8423088206b479a80dd080a31ac293853f0a86142c0eb884b02761dec58340dda46a1d6206dc7e507f902de2d38433083a02dc20f40d9817a001c87186d70a7603140608ceb084643747da8e0b003a08ec47681ad28c63cd407a92af18a243bc8628b731d51033e23688aa819333ac7d488aa818f007415640c58a760fec2d283fd0c1e556a060c4330a7637843138d3307f902f633190f2816702cc6c48d348177165c2a192408173150c1b640b78a86125c5d840a984d627fa01cc039083d015e2368056814f496c9c98882814b09dc04cd2e11589022e1b086b281131524042c027092631aa038c62719d2185c219867127b21a0c27989390a7e01be24783fc80af09ac2e54053892e3082027c5490626144a026c549062648ea025cd1719421e82022c0071131010e00a92c0807301c420e4037892e28ea01ac53b1b32167c236842308b500ce21185430b4900362ea8056801716342c48056800f002c01c803309ee001c27d8057001a19242ea4033809a00d432e800b0072112c0218502801700e400586d3009e002e01c8035009607ec005865d0cb2013401b868109fe13dc01982ab018e073c43d869a8067002c01a865d0072013432c80370d0213dc23384ff014a02a4019863b128e032421b8cef0132014a01bc04d014a00e4154804509fe00da022c0331316003401c863b006a012c0ad800b010a235406481e50e8624c446786a7151e2642019c0330072002c14180350192051c02240338506003401c863b006a07ec4948c3b011202940538053015201bc4d280b709fe00cc467823b114e548c8c28361011502de052800d007218ec01a80b7006e233c04281e4806f00e432c850105aa19f401b931c816f00e432c86810a0205ea019c00d007218ec01a800b0cba13fc27b88cf08ce0794042803280df029c0448035050600e449481fb188a1b3403740a9807200d432c8cf2814f00d41418039125218ec0268098814b003401c864925a60d44623408980721b540228039089619643408235006a0a0c494863b000e015c09f808901331cf43534089806a0a0c01c89291876003431d81fb00de233c0dc88a701162d0c044952306c24612045c035138a029c46d4089806a0a0c01c89290f4630ea037c035050600e44948c3b001a07ec63c8f551f263d84189836124cd014e00681fb1ba638b471d8e6b1b3e37f2006c0390daa0032019c03311a1003600680458cba00e432c84ff03f607e4340867d05aa00dc130804381d22c6401c84fb0cba1a5a006c04500720034220862c8067) (ReplayFast.packedGroup 6 0x2ba1ccc49f04a622149ff41f5802a3f2a04fd143224612041eb83d5013e0f74001806700c607842008f3b084635ca04fc0830d1212043a783bd07ba019c0fa8f471e4a3c0c5c780630732027a1eec3bd09021fc41ba80871a96399c1ecc44507f90f5e88a913f090e0f5404181cb0ec21da493f882903ae01a41df41998a8606621e0c7e906c209a43b0828324aa28fc0bf42c986c60f020e0c527094e2c0c0e081b905910f568a191072296445414784811156121c0e5949122450f4e034821886070c4c66f854906050f4607b85bf144d0f3e7e490a5249e3ae21e2c4a727fd0f0e00280091fa50ef6240853b16ce0d441de43bf9f92452c8528eb9077e0f062d5924e877f05d48a543bd9ad634c21dcd3390ef90ede5a68466876b169c60943b380e20ecc00b81838ed2214c41d843319d2189c2a1849703050ece21f8e6f086619a46f6801d109e49dc9c143b1a67a0ebe2d3852709550eb61d6807119d2189c2a1849726ee46221d6cb3b002210cc955849719d2150c0be8070875309c46d143678cae51720bec7691a2e20ec0be434fa88e310a0bec17d08a50d2611d8d94868707bc01d419780ca2edc0cb4329852a17da193c3211c3105e60018b3a81ff17042f4818880e300e489f80ff00e210fc01c82a502f20c9c00b82b71df10c9e01c8e651b7e0d8413889ed1b4505e601c81719d8609c48bf8fd502cb0d841788da281ff00e48d9407181fe05e40dd8663054a189c24b8b3b000633a430b8d2d0866005c3388039064e05c4138832905e2368c1b081650632484c313849719d2185c21980710a7e08d41fe821308da2fca194c6710072404c7868319202e14fc1b083fd08da1b0a193c01719c605c40f187e904e230620b8c671007205c477d4289a6e2129414a9507294103fe0bc843f051200e459d8de9004e0bc46df82710cc6398403880ff046a0d843e58212851300e400e8de882f300e421f8e39002e19c40dd8ce91676189c6968fe50006009c24b861705e23b4433191b102f23d7c67181e3100a4f4a0bcc433063214fc0bc41e396060a245df41bb8376078a190c0151f85078e01c913e837700e42278147236606ec21f956701fe490c1a141bb99c6559a0b2c0391f19026e236875d0f621e240dd947f02ca11440ca809b015903fe01c8e648017002c07f400d804610d429e800d09f6078a029c5a700a50246048881f18850c7e33a869e862f16b41b2924e848316b4116c3652505076e331918680df0d841af9030808b220c55287bc807301143348319086633a401c836700dd065e19081cf0325034e34487ec8197004c09b404586fa0112060cfe305ea46a2022c22d008a0c7c7a083290481011611680d3045a011418f91d5063e19a421f80cb1cba020411d88ed2019011602280d3082a0c5c060910681a70c7c89c40cb832e032a022c22d008903063b687b909721032022cd2d01820c9c3348433075a076c5fa80d3008a33a41a480030aa2155c28d85110da62b3c1b885f307f90c9e18f86a1087e0c9c714915d22f2454400b839e8183051c1d480c1069e1b441d6c31f064e45d21d4c31f0d4210fc1938e2922ba454400b83a887570074178891c87530d7ca3a43a7a2363d04887913b073f0d84a3a439d9f4e00748224315862a378c00b8fbc862b007418a41e381da0f9c16a92b310e9072e0f18281002e072a1cdc39b1b8e00746e1439b802e005478143998732005c00d8db08733371c0098e70872f4b2c70043959be6004c7484393a5963932194c1db06510e369658dc1003237b21c5ce310713004c76343859be200547cc43839c1e00547dc4341803a005c6f6427b86c616b49ed41978cda0e0a0a9c7d70fd251b209bcd9506825132065c0cb01ea156c9f99341032e35b413d861f02a604da1c1c55b0e9a065a1a0c2e7165d0cce9d98c7f0569076e36b866903b501161a7804508661abc92341db818235b41a04197a6822fd407a855b019635b41998197095a076c0ac40d3869e034c67486d306cd0d0640e8340870320143f4836104ce0b8c1358a5486ff125c5de437d80522cea1bbc5331ba90dd6240838286db13d45a5434f8cd20d3a18ec47b06390d9e2998b4686bb16fc7a8435b890228c21a8c47f08c90d363388a68869711ec21741539166054a0f4c1e90f290d0607b8340863f113c1a58ce90cd20c7a194c66906510d2e36883499a5a19a45b7834f01821b5c40e834086871e945de4341970216d45a4433f8506495453243338ab6032c6b68b7f0caa187c199433d8152099a193c671064d0ce63319092866f03dc2da956c86670e042da8a888663125c1a2432999d2189c29d85571bde134a193cce9063f189c2ab827b2702134c2798d6b069d040e081923b0a12040458d4319896a33ca18ac0151c25025e2029553012d077600281dc8607209491992b514b50c06293938e85fb027c16f42fb81fa379217cc6631dc10bde2d4835f24b2230c66e93da85db085460b42e984e20c9a16dc8272486069a130c85119be09849d341dd83ba4a5a0d3c49f266e069c20742d9803a0932130c42304c10b5e3b282d3803a005c6f342d180ca067a167c0db02550b363319062825704ac2f7812c85970c4c47642c78476005c3b287cd0fae1fa4402822704520b1c10682dd04cd0b262a180d68577152402542b78eca))))) (q (q (q (ReplayFast.packedGroup 6 0xc400682ab043204040058be903bd0866008815b0432040408e9465065a44c2155d1271f8210fc00a8e168433020c080c1cb012603b67df80151c29003601882cf074e0cec1a68101001701a41a58023043210d4049800f0b3e257c005800d01da1eec16a858d10e90406018833b069a0aac080910b1c2643ec79e828f056a08d49ec866908662c8c3418d2b0c51040688a80690202024c19f434da23244c488690fd28a23cfa19dc031067601a46eb87f1069a0c121aacdd719d10cfe88b8f4b1c423aec14a9557019d0cee88c9131221a0e7c79f42eba9f244c2167c031059e0bac893910f223644ec87f843f06c20a3c1f28e16865b446488690fd285a538a175c03105d62ca4183432187722daa183d119221a524c87e42cf80620c1c893910f223644ec6968065001e0d84167833f0ec10c1e01883070cb650ac897430780620cb417583070b2e16dc2de83211f7e4464894910d225a0cec1b08d58865b00c417583070b2e16dc2de8321223244341b081f329ad0c8625e834b0ce2364c20e430780ca1fc2175cb2922610b769288a4e85b74b5c70b42c381ea047215ed3bd17ae2efa136c3bd04d900de3f880371a610ac641b8109148d0a4e00c8fca85031704096426d9a622aec1ba808709a9094e24f9494848b004400742319a7207b629383ee833b183c2e086410abd05ee0848856824f1efc2924101873e3d2207dc765078103be73d835f1b9a2f8a073c1c925422bd206bc4fb15ce1df205ec015049902be2a485a702f6049a018d1430062448a04fc49f04d900b6016840e80634454018809f07aa02bc0738147017a020c07d80d705b600d43f48805286a2e3c88240d7815e027c01880e7028e0f5405e808301f6008c05d81990c66094a05ec14701de035c05e80fb9f3248b47dc40ef86be127c00282db07c61fa44028281275a09a4149803501de32946548fc705c60bac07d40ef802a2e3c70e4035800a00d206bc14706be091406b802701dd039e05783d5093e00c404f840701ee039c0118007056202ec1838083055606741478b9d16ca0c4ca168b9f1f96127c0cc810d02022ebc15e8ab2833b0c1c79c81b50461039e07b80e7017a3e647dc942d1f9502f605d80bd004e066400a8e0f1be238741898ecb244502f605d849f039631045df8759173211b42cb854314ee14942938657017a383c81981b50fe5039e07b80d701cd066624f83e281af036c0e5849f177e2e642cb85430a4a195c0b7914a815f0f54018809f01ea035c057814706be067416180db03323c0c7dc8295180607b20ccc0f5033e2d9c1af82dd051e200c5f181991e8d0b7607a819f16ce44145c788052486293c88442c381ea067c5b38023093e0f8c1298fb9051e1d547e5425380323ab44018eb6833b051c1af80f5048a009c06d80ef893e0f8c1ef839a815f027c01883d501ae03d424f8407015e008c0cf800701de2d9c15882ab060e094c24f826d1e063ee414a8b9d033a0b0a136c01907c5094e1838e7116ae08c614a8b9c815f027c01883d501ae03d4203826d015e0ac41558307093e08c47818fb9052a2e7412982c38fae1fa491182dd294108c6183849f04620e6c00a829514ae2e72118c49f0ed21d643ae83e310761e1c918800305123d22057c0f5093e036c0e580ae81af08c41618083028e0d7c07a849f048a009c1f1839b052a2f6c23a85430372035c1f742c3810603d4073c0e70396127c5df87690eb21d745cc859710761e1c91885430a4a195c1f1816f00060a247a5426d81ea02ea118c08301ea036c1188245828e127c0e58bbf10421d842d6842324aa03147e58b8f229108c60748011093e02be07a8c41177e20842368597084602ba0ccc30d03d9063e00c924f03321e82097ca3f046504ae1868b00819f004c51b4097861a05fa018c09f0256025c89991012222127c1478031207a0c4c5d29223178a00443eb8423248635da018c0972222027c899849f0256440401880cf01de3ad424f802304620f8a067c28f2266033c0a34031822a025c888812b2202027c8998e19031e3d0c147849f025e094c1f187d70fd2221499194a10d5a00c42f692cc831f0a3c899849f064223cc0a380e5025f341c6848011004e31045df8b9910422e243ee8eb508e211bc2fd856f06b20d546614097812e445205fc129028d025e095812f07aa025c1f49042812f127c015809f012e441c147818f292e151c7a4828f093e0e6412987d7110a4c8c66b86ad065a0b0c1888737017e091204bc023012e03940a3826d06be16a441b83570f663ab49418fb8825f0f541f4904302560f5424f809f080e04bc15882ab031e441c147949707d60f8c0fac1f51c410fae0088003000a009ca4a8bbf18821d645c481470b2e141c236887f06a606445d786ab0d9237221f4c549031d04be24f8407025e03941f1814706be16a41ab838287cb29d47e0412b8256445204bc02301ca124c02f80df10f2025a1f1cc4114d62082095c12b227d0f7e12987e9294104ae04f83d50106127c2038e1f031e152482183df028e51ec0738eb9002631044108bbf08da108c2cb83fd025607047a443df86be16a446192ad061a0f5e141817e825f00440138bbf292a165c0a3812b81e604ac0e4806515be04b41fe8643251a04ba1eac09f22710b3e0088b88815f0b3c1fe402d805a) (ReplayFast.packedGroup 6 0x1ada04fc09f05e239e47d08b9b093e135a04fc3a905c63a644548804811347f40df80e70016022404f817f003a3fb204fc005028e3fb4079801d0576419a044c1bf01ce002c04482ed23ae04d47fd4089828e03cc04f8089028e03cc00294e5211e0e740cc409f800a094415d800529ca3a7c847809f1f4d039e0df800b059e19bc9c3830d04ae039c88c910d224e169c0a240e7801606fc1679387061a095c0b7911502b606fc9c3830d01cd05be9c3830d0cde02dc079816f221e40d42d3819d0372354c98b416f816e03cc002829b26222014428816f09261014293933d274e508a0b7d311100a05bc2a487651a9e040c7e0416f816e03cc7479395003205ba14dc005223602bc81b4257800a0024892913b222e44c417b8fcb28de152408182ba84a7006c00e8e8484a3006c00e8e8c8387529cab341bf8386002a0c0c2a30cde4e1c14884c30d1606fc0c0934f0c95079e901807123b9073e8ec8a4f239d06ee1bf834483630d845cd418b8cc647ea0bfd1ad04a646ea08cc307223903fe018912881a7445c956913a818718440f3405982822ce2005c00b00b219c406180ff1fe606ec06940ff801619c456e8059018603fc0bf918f0376046207fd1d9037603fa0bfc2030186002c02c94f901b6051c0bf807123ba3b74870824282ff480c8e78ef106ca06c2069c0d32011046606991a481ff034c8ff40598186073c005805901fe3fe41d9900c81ff051c07f829b23a903fe0a383b301de46aa061c1cf001610cc06d8065001619c495584c701fe095c32093b10b820ff40618ade81ff4aac3b686710632036c032843f03920a8408c8b7507c2351c0c583c70ca20ff202cc00b15ba080c7e291450ce253e421f91351c36169c00a8c12808f087c9e79282801701640058fff225247cc8cd91c505e20d846d1827101b63ba2005c00b00b24682005c059039e03fc0a3817f270e0c3400587b7008e3fbc7fe82f717de017c1388e84808f016407f81cf028e011c00582d504a103fe0bf8c0f01fd05fe02c900504a2073c02c800b02fe051c02382d5848603bc06d8ed882ff073c02c800b04a2472c178836105c620049188daf02fd094602c91fc801744c400591270b4e19bc9c3830d223205161b09311100a200492192310faa0cc422b4135803a094c8f140ef82aa559a02cc1352366073c02c8135028e0514128833b01dd0a7680b801d0eca559c8ee40ef853a03bc2d680fd202a090c77c40ef853a03bc8ee429d853a16b49078e63093e005c5df429da02e00743b287e901b63bec13893ad23b909469019009003a1d943f480db042e09c47784145839e0164850909f22820d947e1835700be493c75a41358106073c02c8135028e05148d5833b043338fc8dc801704a5051688a8135839e016409a8145054619bc05b8bab270e0c3410c85a905da47a47fc82430539086616983cb23a905160a28219028e16a417691e91ff2090c07e8ee28433438c07791d4828b05140a38219062a094c8f042198432017c1228c168433072c60b4145a1c60b4c60b91d4826b01640e780310cde4e1c18680b701cf44e41df805f05ee448a02cc065033e03fc02c81cf01ce46cc83291ab2382537c8dc40598676016207fc66f054609449c38065039e039c5ec80ff05d5016602c81cf067e019412280db242a05fc14187650fd250345148edc81cf07240e78239028a036c16a4059839e05fc19f806500b20a0c122866b01b6039c0b78134832f050455c41358bee3bfa073c5f71db63b7c1f48e9280b305cc0328d57033e07241ac80e700b204d20bfc1730cd605fc1288bab06b20bac570928d0432065a1acc065039208e40a2818a86af00c43378245069b05bc88e433f867600c207fcae109960eec07f433b8546029c9c3424384e2174a10fc2f11e99073e0e7817300ce036c34487f11576120439485c50db2179c2f18a3906b6087c1fe400b801644aa0b9c66b02e507ce12194b0839f19aca788689108a1b6434480db05a212040e781f307b10cb629e83fc839f019c0e784c108622d34a4f41cf80ce079c1db40c3839e030c5ec42eb984e316a0cec54925b5062e0c98c39031504661b48118828b06742e0863902890b560e48065176e2cc40c542398c6e19042af814284071a8400541758a5a4d9a0b3c039059d002e018800d0015042e03383dc801b00e4897400b859e10fc167800b02ea042c88e8fbd224a0c540068f3d2136446c2d5876910a6215ca14852722424a1c7588167155640da085c175059e002c16a8147060e0bac0a3810b1e820e6c78182c9047239c2085c20316fa042c7e042eb83ea3d2c5be913a82170d8c2d587690eca1d8442988050f66042c42b42d586aa0b3a0bac2cf00160b54175911d062a05d488d8315017105d688e909b0b5612f48858175244a43eca4e87b8860f01c489942eb859e0bac0388b2922650bae00582cf1652051c14d91388217042c0b442d583ea44948a0800b214e0b3c018911728be48948848c0b05d644ea085c10b1e990b3e018912e843318442e0400b806208640fc800a856b3eec00a8e10843310fc897400da23a4494a478f3c801700340058101223a449405cc0b919d104060c1807081ff03fc0cb400d801600c47df9119226244341838031225244c40d4852d225a0d842d385271c2a35341b3816e8017)) (q (ReplayFast.packedGroup 6 0x29f214dc05300ea0224803428da3de39448cc801704f70d84117c7652612201455b4089845e47f413d828d00fa19bc2d3801d0eca1da43e688051076022434386d12972115203ec01d00fa4672146c01d291d09ee00e807d233508be00e91ef00fa4662093c6d7024e55320e1c53b250d058e24185bf06ba1244185888a80eb16cc03a805302c60d843b38eec82c7014c8d0415586ea2aec698808702c501d604180531dde006c72b80d119c600043f48783234609c4676807723ee06543458663173617dc8fd83530f6e0a0c034925b0f52070c1e1818880a7055414d82a502aa0d5421f8d6504f600e402991cf23ba391c76e8d2d02f2189c24b876706a60d940f18a1e80a70a3414e843f1aca014c3ac80010ed23b6c3bd878310a609c406885f719d201dc1418ff10a864f2403a822e853b10fc6b291d71dca34b40bc8627092e2efca4a87671606165ca828146851b10fc1468e4e85370d547b580391eda3e547ba427b82aa00e413d8355087e38d48c6918f002e014a146c43f1f2a391213dc155232d079e1b0876682ab09ec01c8355087e079c146807102aa3962146c27b06aa079c0aa827b06aa079c21f8f9506c22cec146802705e20ea46de41e78072079c14d801719c61da43e6880510a619c42198ce90c4e2cec2a18497004e142429383fd08da31048078ef704e2022214dc43f04420eb472f428d9f2a379a13dc27b06aa0a347b38f951eb90a3601c80711efd04ae1b185ab055e0b94095816a84f708841aa843f1a5a05e43138b3b048a125c01383ad1c6e3f8c76782f1069e033a130c26b04e21a742498ed8828b0514ab34257804e2892112c01d002e379210ec02700c23264249828d088a55f4202421981a222320e7cce30fd105ce0e5818282cf00249b68483044a11a20aed1e31dbe0d943b3409785060bc404b8c4282ab005c07d40ff801603fc01c91cb0106059c0ae844f0016055407b8147001203fc18a87610ed21d943d9883b0fd20cec0b991e90b5a0d94527946b042e05a45cd846d04d606547a78ede82e7465c527919082ab057422780ff001600e40aa91190072198c0b991c882ab0cec0aa821d02ba113c005803101fe198c10c82570106073a12bc44f028e293c41d8a410061087601880ff02ba002c22786630432198c24f80e900222efc5cc85970a86149436b91e4843305cc8ef41cf82e6392a0aac031001603fc0ae844f0cc605cc8f340ff839e002c01c91a1039e0574227800b01fe03dc0a38167067647040aa8805043e3faa0aad243149e05547f341cf82ba113c00580ff01ee051c176816681ff0cec0ae80ff02ce002c331844f007205cc8fc40ff81fe059c331815d0016113c0b991bc81ff05740b3844f01fe002c074801102ce198c0e780fb2435073e0e7800b01d2004407d41cf8016057405d921882cf0cec0b341bb8b5a06ea0dfc031225505760e791d5039e002c10c80f7028e06fc8d5835f2ace057416b41bf8016073c01c833b037d086619d800b0072073c0df86630016073c904817380721b5c513853b2a82183c0b985670b0616141fe86f70d1a1ca20b9c53b16ce289436b866b02e6355c150836b0e621bf437b838f070e0e4410c80c507ee0c7a10cc1c90311073e085800a83871b5c39441bf8062449a0d4ca3d1bed059e0b3800a834f080c88f419d840644d20ccc01d002e37a20c0cfeb02c3001416c4145a48621440028bb4826330f461f881681ff0bb40a3408985e231ec09c400b801634b4044409d840644f2044c089001605140df814701fe02740b091c5239e4e1c00280f91fe604c400e8121092e0f8a0b0c00b011205140df814701fe02749c3830d030246d48d2836302c20b920c0c00b011205140df814701fe02740cc956724864e1c07c81310242125c5de8180833305140df8089028e0a7407f409d800a00240cc918f23ba47140e78d5d06ca20dc41d87b30ed605a410b8b9b032a09ac76e8493013906661768fe5236a466c8d791a5043e22dc527418182aa402207fc0890016450407f911d222244cc9c3830d2622058613d88050372490c1bf8120828b02248ed800b011205140df8181236619ac1b0826f02c106068f990172406477400e82f10eba1d6441a9233034e48445799386828b002c0ad80891f86450407f911d22220a8c337938703020d84186940f05ca0d34402801500322fbc9218e191d6a09ac92685df0ea502260448d2d0015039e1019144813f509422a40898676027c8d0809f0112039c0a2800b037e53448e580050386559c2939243080a11b4a358ffd04861c3a0a2c09f011206fc073800b028a472a0bfc0831c8505160a380f306c205142d3816f05e240120b7c00505c64a044028527248612aa0a2c361000a00247fe9075003a0bc41d482e31dce2014249879f080a149caa481131ca20654a1d409f81ce06fc04f81452356020c10c4145813e02240df800b028e03cc8d590650a92537c9c1802f010638ea04fc0e7013e0bb40058005028a09340418314828b06fc8ea409f811206fc073800b013e51f42a481450b4e537c51a8ff4828b00147f8801d0575027e00581bf013e0d8400280af0a9200140a2821d18d648c42498b9b1d0d051617882e30ffe20149198260813f06fc005809f026b03cc0a3409f86c20014a6185a7013e06847d081a90a4e) (q (ReplayFast.packedGroup 6 0x46c2508bc100e6411208dc027057640ea039c54900e6328457441139c42385c0bb8df08223014c019820d00610406899802704bd01e60e5803300f2044470c8eb500a6128401980310cde033c14181008223014c25080331782452a06cc24f028d01e60298033080e01e4056d13b0112443a03cc03300a6101c03c91410112444204bc4bf169901e60298033006201e404b80d9015a0efa06cc0530066101c06c8089214d025e019807902b60efa01bc781080a108c293803680f300cc88a40778b5a1c7a019c083006500de3b4882110a60742019c037073600cc03b80f7006e005c00e8011144a0ab203bc037002e0074008803300a601dc1f785270396037464c842303324a3c6ed4077806e004401982d300eb01a439a40639a7a101201bc0371ee6014c01b803300c601d403b91db024e47a203ac053006600dc0318075015a475203ad1d5080e01a43448abb1a62135418e808714721bb4394406384fa00de01b8f65045e0d847cb403780c600cc029803700ea1b5c07b84a1057901de07b8b2480eb018c01b803300a601d407b83d12a82150c117823706c21f4c903407580c600dc01980530dae0f4407b82571d9e289c2cb853b2a82150c5b391ad00021d843ac87a1046e1e0ca2e8787084605fc1a983fd01a211b403c8195031206e49a983d7015500de0198053006e025c08884a102b600046208bbf045e06b49de87830b2e17441a983610ade138c2fd85af10c6218441f813108f209c40688b0300ee06e403a4111845e06b41a9842309422efc9de85070b4e165c620846d00021e6c1f1902112be000c1788f06812f014c01b87650f9a00cc04b822f06c2480c33585b31df6405c13885f705e2302410940978ed2214c414822f06c2483403481d6806f014c0198037035a108c250875d106a114c236875924661d944028a7912be0ff40018027012e38e47f28ed105e24f4c0f140978a4e128469c91c0806f00cc01b8e39234a01a42d98d311da2125c7f28097019d00de0318033006e46ac056c0691a6212043f88abb095e16dc1b8808f888a0cb201bc03300a646ac20380690b661a241e18d31157600dc26a91b920ca38fc76a81c10639018e3958033011e014c03180ad0cc61d940458361243502b6331901d094203dc17887650ec22efc9de8c43100a1e742cb8543061a0b8c28f83530a4e044c0888195027e046c0c88d4520c5018e0318bfa811f1cac331872d00a6018c019821d0eb21e1c3b4883b0eca101c0aa84a108a62efc2368597035a022c1f193bd084615bc1a98361000600142fd83fd0322064c0478c1d2afa06e458880ad016207bc13185dd172905563b287e91de606c4905412789422f02031c05300c600ca06cc06902a9018e034840702a900ce0938315024e434c0938f73024e014c01987691076018a019c1bd00a6069c0c681270dae070c01980d902b906f602981270432063409391e906ca16cc3b38ee2834f049c13f81bd034d018e8f4806323a908666ae942723a906f6093827f031a049c02981bd0cc6477c33586d10d1216cc2408aa3020106f63ac87870eca22143f484a7052a35cca3c8ced078a1ab40588273057d069e09380530cc61da441d91d300c6479a0c6d195024f063409380170036051c2d98db4831b049c10a829882ff1f4c72d40d98cde1a2c06c40339ae600cc11b4127824e43143b2817f05e23edc1b0808a82ff1d8492a86cb05c504be3ac87870ed2221c253829528ea2e1c35685ed0161049e3b295670eca201445c8f4d2381018e2508bbc80a7014c031912e8203029c119408986c20e7c5c48761037e0a0c92a866f025d018e029803900c6447489280891f2a446a044c05300c612ec0d34063854a10fc0e5810100c501d60ca818c80c7072c0298063097644ec3b28805221e0d8498894471711018e0e58203228a1d941e0911280a705fc0298075024e3da4044807500a6018c07b8257150902267f7801d2386473486485ad011105fe03a80531db2018c0bf86630fa64722093c5b300a601d40318ed902fe1a2c0de80f70b7e01a40938a84837b462c76c87b70ecd05fe8c58f690652471a044d18b21921edc0de406380a601d48e28f69239a3fbc031918b0112470c0bf85a7003a523c3b28769238e1fa4429883b0cde4cf422a852708da10141fe802708463b646c382188113462c0348089003a3da4000878300d2121c76c80d1065217dc3b38271238e0a0c1a98077032a496c1e187a90311083634581b280c7014c03a8fef003a47147b491cd219216ac8c587b700c6470c0dec76107b650da031c5ab04863b647b48063011216ac00e8ce328ea4c2445791c70e3e1a2c3918260811306f4721407d8a4e069203ac05300ea3dea023c5ab06c6011a03ac083011201d4029807c81171fa4402820c80fb089414686630512022c07b87650fd2201403e8361041b0b8c106826680fb3f848cf87d3144e2ddc03e4289851a468c8fd87650fa62d9c3b487590fd220148fb883b0f0e0a6c07b82888537468c3db829a81170a343db81470b5a0eac7f08de50116117c80187d320010a6ea3a925723ee1f4c8fd40898106014c03a8089051a0a6c7ff86631bca005c2d387650ed21d645df93450fd2214c41d877b0936128c99e84550ada175c298885910aa20b441f842908f203440d8803d1a82) (ReplayFast.packedGroup 6 0x216c0b983e7054d01de025803b072600a43b281530fd21da4458883b00ee029407280991ff63fd47d7836f01563fc2052d06f20d241ac368868707c6125c441885b05060294132826b2711026601d839300521d940a9876910a6039404c91cd23c6475c86a83e31562125c8ee88830f7a03d40608aa48133012c01d839300521d940a980e50fd21da4458883b01323b6c76f8ea5152e02ae33381ba813303943b281530ec21ecc3f4876910a602ac04c91d1062e433a04cc0e50d0e032c87186d1042e09ac04c40cb862e03d407290c907c6125c02287bd01833c6c2ac86130a3d02ae06091cf21c6356c05540c182ce438411690cc80ef479c8e98ee11fee41c4072831721a100ee082810f00961da4000876510521e6c40280c100ee00a409b80cb237e468c8338fed1dae46eca2582f502da00ec7b3416d858603948da9269218d032e087813700521da441480cb0312063c7408fe11f3a3f9c0b68f04831f1d9440282f52a4e3d343c0807508463ca43db8d732181062603381568197043c3b4882920c646dc8cf8fe91da6032c7b1816da4e200ee01d842a8197418c08e80e5283e0b2486140c1809602b403bc1050096043c8e080290ed201dc8d5883b10523d9453c91a080ef46f43b488b101960d8ca9380c10dce01da065c0290196039486241678b4e50a2082c38d0eca04dc014810482670d84511404b86fa012a098c4811b3904161c0928506660412087c01500263a02025c04b1dc600a40258393021e1b5c1de8a250eca03c40989191231604cc8c641318fd200a429d84030846289407b86d70db6054c0b6818923c6471c1b2818e821f012c8ca804b23960e4c3b4883b10a600a48ed8131066641cc7b9884d01ca47540b390d28097012c0878ed482af1a2424083f2821f4b2c3b288050fd204dc0148c0506660e047558e7701ca3a7a082d09521ee03947cb405d80522892025c05d0026012c28286d701e22d9c1de8029026e003c07a945320b604cc82e404b83fa1b6c4378d51026e012c8d980372341012e01491a11fd604148da9067235a012c0728156820b46ac8d98d550ed2214c99e8bc10a5214ac24e849910d5017600981050dae03c43b286d70a0a00a409b853b00ba4a140a99084820b004c0c98013020a1d940148381250a213403a90f6820b004c3b281fd0db6199408781a90a4e004c3b488b110761d940828029026e10142018333250a11b421181a70f42141c22a920c820b1d9440280010ef20d849888b890e3a549c188830f04460a14177810506862fb2087c765021e06a61c09020821f1d94000879b0ed2214c36d81fd10e2043c014813707020ccc94281a70a16345c2fd85451b5a48342cc83e3093220620d3d0891f1a039487641938eca069c0c981a90eca00a4126813707020ccc0d690de8327064c8fe41ada0f603947be41a9870247ba0d3c38123e506667d1876e83270d84a288b891ef60a0c14794db23e906461898c4e83133fec7fb8faf16261b5c0788ff480d31a24034818908cd06362618044831311f4190417f8626499a0bbc7610eba0d8492a9231170905ce13b8255054d059e58e83cd0ea1032e76a9065019638fa09dc30d02750576a3588b71e99056e141845c82af3b5c7208157218d012e8cb8f671dae012c72040918b4e4882025c013012200ec0254157802609320aac837027f0d8ca2e413180260aea08dc25b08920de208cd24310a211541e6933c8227009c0d440d78c92035a088c34103f104260e681e08203094c0ef40ff838e059a06ec1fd07650366005910081a703fc01940d18a6e0d42064c1fd0065002e0058032813b006c15b403d8dae03c2006cf49001a032401e9129013a12ec08c40c9807a00cc0648203220643f433680d1166e0e0a068d0fd0406440c25d818321fd032601e912f0192080c8a140c9807a032425d910f2276446c1559450819312ec33680c9028e10fc0c181f5056a52243b5943e819310fc0b9843f0306004418a81f5056a03746cf8384815730ac429942880e7169c064403d801a44fc01e84a12296049c69c801103d900f689c85b31d72079401b403b8a860c3400087790eba1e24068803b081200fc01e8223027e04ec055403b861a004c000877901a2033c58182230372539c01d405780e60044093400d801a00c402b80af877a02b624086d11a7a29cc1ba40578066441c89c911500ae00c2051d03d007240e204dc5a707fe0044057408780720ef4344826d0902000c2028b0d010e0dda044c365037501e6135809a80a709aca1c40378eb248cc3b0927f09021a240eb8003006d00ce019912300663d24041805280e71284118406385263aea029c053006600c40398079004e124c3e9806280f3014c01981cb222a101c044914a80e700cc039832700e601e4013806d00a600cc018866f015a036406e814707460c2484f945f02021284a66876317d620dc1b687b324aa49fc536816905ca0b8c28580a30212176c19580d30fc2202a080c073015a00cc16d40d9806602b4039805300621a8408980150202128406c9045197a40d49bb85a706c2525c22b8157050e20dc41d92550ed60b94171826706f6225a080c0331f810366250854926ee07d2056c11100f101ce03c80730222014c019810080e701e401380530066101c088807301ba03640564073804e)))) (q (q (ReplayFast.packedGroup 6 0x17942e386150b4a165c69483f716ce51ac41b883b0f661dac0468121165a4534824815706ca0a0ca5480cd031d048601990fa811b02343b44033824200ca0dcc0d31f9d02360fe831503a600745d9808d1f9d06b601d8103028e442c7ef815d803a293201ad54101ee046429d86d71ace14742368597007200d4167814702ba06940dc81ad28d506e614b81af031a535a0d7c103231906b641b883b027e1da40818fb282bb00d4069954101ee14ec0d28035028e00e416786d71ace11b408c9177012a293201ac53b0dae359c01d8b2d22ee00d417386fd0d2a2b1201ac53b0dae359c236851d0b2e1154921803b2a8203dc08c8039035a057401a916082bb00ec0ae8381215106b68ad815d215906a68bb81032331035659680d2811b00cc06a8249048e02320d3d0ab2046518c7d581f31c0906567e882f122b504c600e80171bbd046601c91fd077a1b5c078920d006a4862067c0290eca4a148a94021804238aa057c10322b5017e1be805f22ee14140b580dd2299017e02f80af230d017e0bc805e815f198c05790f8817700740d7836122e102be014813080a7014c0104087815e1a2424087db077a00e40d3810b1eae02ec04380030f022de420284230232125c7188013019e20840ca41a7834e1a24240874f0fb60ef47628db71d423af41c48ec906ca4c24331826b03e23ab20d3c02701a216ca0d1c25b26550656268916c832700c487e418f80762cb47ab40bb86aa1204698837509e602ea0c6c35f06c646b20c4c35f22b104662318515023102de33380b683070a442dc818c811b023491e40b399d6112469a858b016505ee01d8313001a0b04170416b801643e20b1c03b2229039e0b1843301ce05e402f920d01ba47a202fc34b00bd058e90d84330cc6039e01d80e71a5e00320abd167229a2e5c85541198a8209d49938462820b0e042d3811881bf490c42883b08127412c0bc9047020a3c5406f904d0976024c8288e910652055c81940df887e37cc01c904f01be060a082c62706fa12f4819904d01ba412206fc0151f3502ee23493a308cd01c601c807122e500d601a80ba818703cc061409583fa00746cd405f957614fc182401f81be007c02f85ad06ca0252081c045054a040c0b181d3020a01140db8f750cd205241da8f6f09763daa081c0451652058c0e9810502c6011420381490206275405c91e2820b011401c8105054a3b72082c0450072101c0828163008a00e411d8f8516e60aa47b6416380760114006820313aa447a0a9c00d0072275489e40e78076039a0a1c9d50019031617d8f08808b050c01d80450189050e0228f72818b0034056c209036d01160538045018a0f0a053c0a7008a00140a18fef239a470c05680731c85050e053817b008a050c002803b02a600240b1824d23ad058e3ae88350f621d943f4816b23a9054e18a801d1fe201cc7fd4143814e011401d814701e6054a053c0c523b5027e002824d003a08940399006812b02540ca816903461ecc1358837013d0116062817b008a4714053811f1c8608ec24384811db2292c5b991c6814f473401d8143238601cc721823b17821d9424b87d70292089ca5991c6808b00ec0a18045023e2b4c0fd91d91c8e08ec5b984871db9011601d8143008a05248f040458076050c8ed815301b601148eb8edb04e217dc3b483c9050620a487180a708b901168ed803b0286054c022802305a2093486940458076050c8f480451781054e8ea91e9013641ca0a1c31501fa074a060cbc10ed21d9424b883b0fd2030414f412d8076051a061c1c9047204b406185c081af093489c40c5818a035c1de800501ae366407b803b028e124c01e814302c5035e002803b01ae034405582cf03a6054a055c00501a203d407b80090522130c52585170b7211ec05540d781ee00ec0a380d701e20b3c0a182f90922054c6c0831482a700ec167814902a5035e07b80050a321014249803b028e09f40c740c583120ef451395410c1e14ec36b803b01ae171c0628c65030b179c37b86fd0e1a061206bc53b0dae0cdc06b84450e160cb437b86fb0e621a3c5d083470d09063e01d8fbd1d62446c18b912482d716b41b28bbd172e33740b540d78c1e0dc42b380d71add062613e817b8076448a0adc30d02b505ce01d816d81e20b3a0b3c02701a1058e76f8edb006a3b620a9c03b04f20b3a0a1c03b059e1d9c2fb8365051e478a031c25100c504de34584c303b1043e2d587b510a205ec0b4403b804a00ea055c0ab1bb904168e2843f1c8d0386224825b004222ac0468d1c81a34a1c299816301a2120c218888b1cce03842bc4103a3a227548e14019802a00646dd40cb8b5205aa060c46d0edd02b600a8c2b027a20ec1d74045892e1ef402287a90c3218e40a140ab880a100c2238b4c807707dc01d40a586261524081409986be549a03bd52716f64c2201dc03b1c9a00ec0828e3e80971d941c0403b86fa00ec8ca804b00760e4c03b80290eca054c0c480ad06663dba03bc03b1ff200ec1c982210eca00a40a98333013201dc3f480010f361de4497826b04ca0a0c05291cd23c602ac8eb40a580760e4c014876502a60ccc00087790442026403b879b125e09ac3f4821704ca0a0c05291d521a61da4429816723c203a48e280aba9ea0f8a052c04b0076479204ccf6b1ede3da41f184971106) (q (ReplayFast.packedGroup 6 0xaec8c5401f814e007c01d80212245029e01080a702c6007a010c0210cc602f4019901c814f007c01d80a71f92007c02283130156034406b82df0ffe20049139231045208049d640d78626082c10293ad245208a2068c04506264ed417e81ff1b2902ae00f80a70076008407b8045028e4044a168d9f1f6202ac78040a7814e007a04fc0331c79007e08c801e80f300cc7f4401f9fb6033c010807901ee00e4068809f059e383c884800d212e011408a8363003e45dc09b82911b0a3ab200fc363001a16b49278ead003e43e204fc0e301d6035c04f80ef804a0e2a075c0d7000a1d9494280e383ee388a06bc0f703ee3812068c021006602048c340cf8232459203cc13f00f2035c7e74079804203dc03c80bd1f5501e603c80bd1f9901e6010835f019e01e404a822e80f3001403c917701c603447ab40e380f245dc1af8045276e038ca6c947e81c7007407f868b1fad01e61af804501c63d5c2508079003a0c6c7ee407986be01149da8079185d038e07b8c17003a005c2488d811bbd033e010835f007206847e84049841e2fba010d015019e44fc075803b1faa457c02280e3000a0124010917f008a045400282ff22a6046c7158015293500860028049230e45fc17a915300aa2c7c00a826b0041038e00280492909029e01d80bd014e44fa02cc0150626313c02c94a51b2a152c47783a1047a30ca053c0a705ea00ec0199146814f00ec01c82cf0066029c00a80b31c3d02f606780d7017a036601981fd01a6076a06bc0cf006609f2067d1db05e2007402281fd00165214621405b800a1124675830100b502f6178801d014f5134022c0a701ea0f0c022407d9c5600540674045808a02f401d80a701ea01f489f40bd82aa029c07a807d008a0364a2a8155014e03d403e942101e642c48af80cf002a38ac0aa807d014e03d48af80f32162027e1af80050345011605380f303fa051c022807d02aa508400e80a701ea457c3b09255043e45fa022c07d014e03d4696809f008a463a04fc07d014e03cc0fe8147290601f405380f50756485203ec005167601f406b809f02aa00140b691771f9a04a405e8e2280fb035c04f800502da058c03e918d05b23f7a03ec09f02da058c06b80e31fc646b40c682f10b560b24940807d1d9d038e04f81630302035e071809f02aa51c204fc0a701ea03bc0fe809f078604d4053409f81de027c06b815502da45dc0a2809f01ae05540b6917701de05847e740ef82da027c0778155013e035c8b2809f01ae05548bb809f02aa035ca568005192503be06b815522ee0014a5d90fb1f720d7c2d481070499035e05380f50206038c1af80ef02ae057c01d800525e6035c083c10f020e04340b492eb0a15043e171816f100a043c89d415f81ea00ec0778031001a040c6c68d69050607ac479415781c600ec7e480ef85da040a071c03b014e03cc07a80e2813f061401d816d02ae057c0aa80af01de3efc04f8ffc81df03bc01d912e830b05b40ab8155015e057c1af800522d23f442d48c9302de0bc487e416d814e03d41e1415f814e03d40af4157814e03d40ab815f8786029c0798155025a42b20abc0a701ea0f0c8cc8157013e44ba0abc1550076453a0aac0a701ea03aa0a9c0151f4d04fe0fe80d2814f029c09f412181ba41e2053c0a7024200340aa81531e410556085908082a7001412e86c50ed1048601280050241029e00280a7004a0486024803b021645dc824904720ae3a441c081050f6a04841209420814f029c09fc005167641e209ec505007200cca7480a2814f034c82a90430216101c0539065212a01fc7d240a7814e4162085c00500120f0c08587348243408c07b904e8233001402480d282270f0c8bb40eb965a002a071c3c3028d03368b880e3019a009487e801722d6121c8bb81a50a4e04f2071c025011a43f2066c6331c4d023601981da8103198c00a9165220e4624014817722ad017601d805c80f7054c894405d808a442a01ac03b22dd00ce29d811900660ef401a846d010201ec01d805d0ac203dc1848b2d22ee3f3c8a690ab06ca51ac2d68a4d05622fc203dc081077a034c03d81af22b901ee0698081006a11b41de811900f6051c0d690fb02ba06e203dc03508da2d9c07b8a27048a01ea040c53b19d600d423683bd0066150c08c86d70a7600e4040803b00ba2ffc07a80f708462cb48bb80cd034e42b2040c03508da0ef401981190dae14ec046802701d6095c24583ed0612051c07a811306c6186430d80d5064603348bb8081179e2d445e9815f0e262bfc2fa8bd0819b16b40aa408d823200d423683bd0066150c36b853b0396034c04680cd01c6494c8bb905d1fc6064471b40e38b2e148c07b81470b5a0d8c8bb94a520b9033604681cb006a11b41de80f5144e165c3ae883508aa46aa046c11906c2072c11786d7007205b201ac0330a760ff492e8af70dae11040c280e280670ef429d86d71ace14742f285970232550469480f716ce171c30a8035011a03348bb8b2d00650336871803b035e063409f87e7235652241348283019a00340d08f0a811b550407b81190a761b5c6b3851d08da165c0468155028e00ec5968121215105560aa946a824311549218380811b550407b81190a761b5c6b3846d035a02340a38b2d2155023608c954101ea03dc29d86d71ace11b40d680350a3a) (ReplayFast.packedGroup 6 0x14c1898765010a526c402803d28963efa051c053062600ec0378043007202743b28085100a4c4401e944b115a3efa01ec03923f600f48fb409d807600e4080406f808600e48a7803900764434024c6630066467a021c049013a03e4021806f01c50276046806f80a6012401981630cc601e49f0814a8093010c029806f006600ec0248031013a02cc710409d80760124018831306c24c44932880510020a0c9219231067a44e2024c3130092031c07f404986c20124a4d406f8066010c037809d014602060409186813b01bc019918700860274040c66301e501be019918700de020404ec1f701dd0206331803080df198c0548030808700cc0378053008600ec8c3809d01023f3204ec05300de027402140a98076028e0259188813b00ec01591890096024e012838c8087010c8c38663220d010e189814d02c6024c021814d02c600c418980ff013a4c441b08283100a2fbc92180a8812705340178d0f1a1a3f1c02cc313002a310c02d805880df014c0229177062600cc037823b0cc623b4805406fa26e3f0400a944e80a7028c029806f008a40ec331803320fd01be051805320ba034c07d908280a701bc049805301ee00cc24383970eca041c1b083812612549c006827105e63a6a083c0530126121c1cb80f71e46415c01d81b7001901be07b805301a6041c01488131c0601bc0a98076820f034c07d80f780a637d48338813204a0d8c07b80151f3903de019906314463e72049c09301a602d601480b48127024c14885b90d16130c3e88a4b00a6019c6b4847b1bb9024e0438033012600ec018810f067200cc1b086630ece059c74d4093807203dc282810b0a0a041c01c907b007203ec82d405380a6024c01e80b28127024c81f86630066422a049c03b0eae4142029c0390d42014c82d8093021e00c2049c03b0eae411a029c053022600ec3ab8092822704f4029c6a10146014c08980d30062083c1088b1f2106004405e8f230412415a089c0530022028c3ab8045017a0382029c113022a014c01d87571ead045635080a30a0a034c0188115036e0a548bb85f701490456019872a82271a8401180ab014602f40748e9721c6026417393b504d609c4018803b18e645da051c0a30076044c08a8029022e00941ca811982ee462208bc1f7014503ee125821b01f5045659680a28227028c01d8b2d208d028e06980a301f2043e01982cc8147028c0878113006200f4822904106c2288c05983848227198c019807f2125043e7cc8fa7021b0d84137822e814700e482d80a30126034c086824b043641ea086c0a3012600e482d80fb20f5028e282803b0242028a085c0930076041e33180a2820b1cac00640ff8076407c3318fca81fb00e4057918a81f3058c87c40f7806641da047c481011d03d612f917681e702cc70740ed85ba4622002c0050471031600280c481d7001408b40db800a04aa06bc00505a10346002819e819f001408f40bd800a047205ac00529e102ae00280fc814f001406d400f800a003a052c663230e00cc2438ec280d34dbc034409d8ee2040a04bc22501d902165d2810280b752fc081404f9b3e040a026d42d0205011601d9176805f02840064021813a040a00fc2c70205002600590fc800b0464026801f0a0a044c02d801f00e6001402d804f009a046400f8021010a383a002c119009a016c00f8505008a00bc08c804d000a2cec7e88119009a00248c3805b0042007c2828045002a050429681750f36212499e81128013001459d804d023245bc00f8505008a002402d804d023200be2a4802f2706044a004c05b009e001459d804d0232011408a809721fa064c0068e0f00121124429814f064a3ee204bc05b000a013408c801f0042011408a82ff0236042c8bb8085820a388a02dc119009a4622027c04d0232013c8c44009808a007c2a4804d0232001400493a72706143429391770b2e10144d1809727b9013e022801f00b61524027804d023214141e19177270600bc0398e2280b7001459d804d023245ba027c04d0232007c28283c322ee001459d8021009e45c42d38361032a05ba027c04d0232007c28283c322ee0114002854901360aec042801b1d910136010801f015601140268303000a2cec189804f0272007417888ed100a08d411d879f00b63952027c021003e02ac022804d0606001459d803b0a0a013c70a84490149013e01d80051676008400f80ab008a013418191312ac200840228313007652c497a87ff26224432026c0ab003e1414022811501f20084189803b009a1524053804f08224a4441285cf256a4954a708d8b02460b8417283a1066a1bac1038373033632a411f404d803e141402280051676008401d8fbf078601342248de5044a0d22055c01f0a0a108c052c3c3009b007c2828045022a03e42cf8527014e001459d8021062600ec0268ffd224e04e400e82f1100a02d43cf8e5118ce016a026c0051676029402640a780420114189801f0a924e9c690884b10a6125c97a9227100e049411582b302f50136002840108da167c293801f008a00ec0108199200e013415d82111f910296002840108da167c2938b3b00420114189803b003e04540cc80a5014e310c00e80ed0202077400640a780420bc489840a58042007c0228005014a0aea010c01f008a0014067803b0206442c7ef8b3b003a))) (q (ReplayFast.packedGroup 6 0x1442a285d70de2010401f87210e360cbc15c874916d9009e003801d003607f400580090032005c7678fe3035e011c165814708ba4172010c00703fa002c0048017005a006400d8026803b001c00d81fd0016002400c8017005a00740028021004f19a41da91aa8043001c0fe800b001200740738004803b47047b28007003600640fe800b0012005c01681272355006e00381fd0016002400b802d0036006600391b2802f029c00391b3002e0a940024017890e46ac8e080571ec900263319187001200848c48027006a006403280d71c46005c00e803d22ed007622785a7017200141ff90471782125c00e4035801200848c48027014200d47118017003645dc05c80570009006e1aa801a806b008c039807522ed0026004803522ee03748c48009006a10fc7128017004e02e48bb403586aa0022013c007004d00860038021004f07f48a9800922be01c425d917b1652121c7ab83291d8500860fe91890042009c0a390a9090e12040048ea1161e06c40e78e04804f0bb40138ebd008e3f32013c1a50a4e3f341788af8804346248a690ab001216ac1528ebf04863f3a00ec00701ae029c19086430c760a0200dc037000900260028009004245dc00d801d006d006e7e78005001200848bb8487004e39fc00d80368067083c1088da2804345dc010806d01490086003802122bd0026004800722be3f54013c01d05e201548c44021800e05c2004c009004e02540104027801200140138019015604c400480218eca00840454027804e049c8c44027889e07f400b801d042a051c03080d11bbd00260fe800503720074004402186c24622004d1890ed220ec04880c122c100160038035001600148a780091fa202ec0574005806a44bc01380392342040c010800503ce47ba010c007004e00e48d08271020600848f981651ffd008601a80270072468401081c5089e00cc7be80491cad00ce0f38102804f001c013919b0066468c2d380451fc200743f281a4804f001c0218045004e00cc081804b06c201340d08ffe809b0d8406f808a8097010c0229007003a06dc0538f7c808b00d489740338066010e003803500160332019c033006a0014893919905a606dc0538f768073001c766803500163b040818eb31dde0d840d08e84806b035401a4009800e0022002c0330076468401c800515a60b3a002c039020600141b087b700ce198c8fd803d9a621fc40478ac8800b001c0818e55047605fc3318767002e305c01c84871dd63a9c74a81c900d2023c0028430807300ec0068103015a3df41b086890ece06cc73940338056020c0118039017a00cc06b81a9233201140a3912705d20bc47fe40398106038400688ab090246648bb80ad1eed000e02181f7000e010c01c8003001645dc01e804981ae02fa021c0030086001c0058e248087000c5968e24807b001c0018e47000e00f48af4003800e040c8c78103007600e472680ab01a2000c03291ab028e00b4126403d8eae002a01cc0070072033c71880b5001500e608180cf1c7d00ce77380ab1ca100b601d8108803303247ab401582c645da003c0150032001c019802d0206198c086921a805b010c0034019811a001a00ac13f000f035401c8007002a00640fb90fc8033001c0198039007602cc1674015800e00cc00a803b016600c200ac00703ee001c019802b010200c2003c039002a001c07e802d21fa46248a78fd1019a00a41b0801900ed00b601c803301fa00ec89880f91f7e44b404b8132802b00e404384810076003452582ce800f00e40038657002a00ec0b1805d001a0b3c01e80a703961da43b28829107622c43f48805009200b489c40498076452a016c03b001a0224988940d02b604b200ac033230e45dc8c49165009200a4012838b005a3f3471182f52a4e00540c480e9215100b61c5804a800f00b40039164809303e41c181b500a9001e0788006805b00e40b9400781aa00b4018808d005a00c4003804380661cb2003c043000e00b401880a7039609ec0a49218808700b402180330209010e0168031000e010c3318033015a06ac04f4007800e00b4018803d0066008c319804907a607543b48663020a0974904404981a21f6c0354007805a00c40558049006622ac00380cf08da051c1af87670cc63a2477e815d1de501260168031015600cc00380cf02124f840a395270cc60d8c8df4043805a0364018402d83ee00ec06a802d1c4645540148043002a021c02240159eae097c00a8fcc808700ec01e80eb0586039475e91772152004c076402d81aa00ec0148a3d23120e041b088270f1a4cac12c80431eae1d9402480151fae129c14a802c80930d8401e8e2d094e0a545ed80b10ee2150c0ac813a8087035401d91891c6200ec01480eb07022e2ca348e7e807b0354029803d0086018c026804f00720122027c053007a010c031804d009e016c01980390cc61a24240874f21b5013e027809c809b00ec01c910d001a44c402681bf0522292c2df909d00b6120c04e4063807a010c029848700c601bc33182c5003a08441078b1f00f101be01d806e80c700ec03182c5001a2b4c018406f801a060c0184043810e00f6021803d007245ba01ec06f0086014c18980a3007a013c01c949b0066062a027c039002e0074062804f200d00f6051803b008600e400680ab012e00e401d804300de) (q (ReplayFast.packedGroup 4 0x4e00c800d15a6004a00dc0d5220e006600a8017000200a401d80d50231005e00080d50206459200ac0930221004e0188093007603548b28001000e00a401d840701aa004c173955f158a09ac00a8fd51c5645ec03e943921623d5c0728c5f064615948278bd502a2065a00ac01305ce2b1401d8017000209ac014803b01aa4ed400a40178002035400c4013800200ec06a8013002e00667ab812f2305005e0008099005200ec06a8015a16a039415d90548027001c01d80d522f9002e000810306be1d8402d8b05292a4c6c6d288f30f66136c2eb856d0c060a2c0f480ca8003001c0058001222200ec59691528017001c06a80010036002c002801702d63d5c01481f7004a21347118ebd002a004c12682bb0031005e00081628017000400e803b002e002a00ec00700020df40b5401b800200bc01d80a101c2388c01480251d7a017c0098005006e03d200cd0a901ca411a00bc0010405002e0a191128003001c00c81fd0016002400b802d00360074000843f0046035c00281470ed20aec3b2876110a620143d9824d235a06bc06d905c8003470471f80070042001400e80a103fa002c0048017005a00643ae88350ec21b7493f8759244e48cc00087791aa208ec297822905060e9418680270b4e2f0499e93830ede061c04d849d0932) (ReplayFast.packedGroup 3 0x380030002007c00240078012001c7374009801200041b08016800f001c004c0170002000c019822e800f000400b800701ae1faa003c0070002005c0018f1100fe3e5a003c005000202b4001400581aa0024001c00700060014005800d04062cec33489d5086633a4313807b002253bc2a1849702fa0672005c00b0052003a005c00302f20012001c00303ee002a001c007227e0004018800d001600ac00180cf2272035c05b835f015616a41e7400b8032387c0038019227e00040038019002a005c00d8013227200bc00684071f92344c68a80590016410c09680a70185)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39185 : (runProg 6 (evenMask 217) (s39185,get4 s39185 0) p39185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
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
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h59 h67 h74 h85 h89 h98 h116 h118 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39185 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3557,(R Z7261 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z895,Z4662,(R (R Z7801 u59 59) u123 123),Z895⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z5795,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u48 Z2405 48),(R (R Z6777 u59 59) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z276,Z3821,(R (R Z7375 u59 59) u123 123),Z276⟩,⟨(R Z1142 u85 85),Z4907,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z6126 u89 89),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z6905 u74 74) u85 85),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z473,Z4082,Z7494,Z473⟩,⟨(R (R Z1354 u74 74) u89 89),Z5137,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2076 112),Z6369,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3073 u52 52) u59 59),(R Z7038 u74 74),(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨Z657,Z4382,Z7627,Z657⟩,⟨(R u32 Z1533 32),Z5368,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),(R Z6600 u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3359,Z7148,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R (R (R (R Z7292 u59 59) u74 74) u123 123) u125 125),(R u65 Z64 65)⟩,⟨Z936,Z4734,Z936,Z936⟩,⟨(R (R Z1817 u67 67) u97 97),Z5872,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2437 112),(R Z6805 u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z300,Z3862,Z7404,Z300⟩,⟨Z1191,Z4930,Z1191,Z1191⟩,⟨Z1990,(R Z6172 u74 74),Z1990,Z1990⟩,⟨Z2787,Z6933,Z2787,Z2787⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4158,(R Z7519 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5189,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R Z2133 u97 97),(R Z6404 u85 85),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7066 u59 59) u123 123),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z681,Z4450,(R (R (R Z7658 u59 59) u85 85) u123 123),Z681⟩,⟨(R u32 Z1575 32),Z5531,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2306,(R (R Z6696 u59 59) u123 123),Z2306,Z2306⟩,⟨Z3424,(R Z7184 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3677,Z7317,(R Z165 u3 3)⟩,⟨Z1010,Z4762,Z1010,Z1010⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6004,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u112 Z2477 112),(R (R Z6828 u85 85) u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z342,Z3880,(R Z7430 u85 85),Z342⟩,⟨(R u32 Z1218 32),Z5028,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z6240,Z2018,Z2018⟩,⟨Z2836,Z6962,Z2836,Z2836⟩⟩,⟨⟨Z567,Z4234,(R Z7551 u125 125),Z567⟩,⟨(R u96 Z1444 96),Z5228,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),(R Z6459 u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7087,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z740,Z4514,(R (R (R (R Z7687 u59 59) u85 85) u123 123) u125 125),Z740⟩,⟨(R u96 Z1607 96),Z5586,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2342 u125 125),(R (R Z6729 u59 59) u123 123),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3462,(R Z7207 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3733,(R Z7339 u85 85),(R u65 Z225 65)⟩,⟨Z1036,Z4805,Z1036,Z1036⟩,⟨Z1917,Z6068,Z1917,Z1917⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6866,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z383,Z4018,Z7465,Z383⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5070,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R Z6307 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,(R Z6989 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z628,Z4310,(R Z7584 u89 89),Z628⟩,⟨Z1484,Z5267,Z1484,Z1484⟩,⟨Z2237,(R Z6504 u89 89),Z2237,Z2237⟩,⟨Z3323,(R Z7114 u85 85),Z3323,Z3323⟩⟩,⟨⟨Z773,Z4578,(R (R (R Z7728 u59 59) u89 89) u123 123),Z773⟩,⟨(R u96 Z1649 96),Z5706,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R (R Z6752 u74 74) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3515,(R (R Z7229 u74 74) u85 85),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R Z7265 u74 74),(R u65 Z28 65)⟩,⟨(R u50 Z899 50),Z4678,(R (R Z7815 u59 59) u123 123),(R u50 Z899 50)⟩,⟨Z1770,Z5816,Z1770,Z1770⟩,⟨(R u48 Z2409 48),(R Z6782 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z287,Z3826,(R Z7382 u125 125),Z287⟩,⟨Z1155,Z4913,Z1155,Z1155⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6137,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6914 u74 74),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z477,Z4102,(R Z7500 u125 125),Z477⟩,⟨(R (R Z1358 u74 74) u89 89),Z5144,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6375,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3078 u52 52),(R Z7044 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z665,Z4402,(R (R (R Z7632 u59 59) u123 123) u125 125),Z665⟩,⟨(R u96 Z1547 96),Z5427,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6616,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3385,Z7154,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3651,Z7299,(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4738,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5958,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u48 Z2460 48),Z6810,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z320,Z3868,(R Z7411 u85 85),Z320⟩,⟨(R Z1196 u85 85),Z4935,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2001,(R Z6179 u74 74),Z2001,Z2001⟩,⟨Z2807,(R (R Z6944 u59 59) u123 123),Z2807,Z2807⟩⟩,⟨⟨Z541,Z4178,Z7532,Z541⟩,⟨Z1413,Z5198,Z1413,Z1413⟩,⟨Z2140,Z6414,Z2140,Z2140⟩,⟨Z3181,(R Z7070 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z697,Z4466,(R Z7664 u85 85),Z697⟩,⟨(R u32 Z1579 32),Z5540,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,(R Z6708 u125 125),Z2313,Z2313⟩,⟨Z3433,(R Z7188 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z181,Z3697,(R Z7321 u89 89),Z181⟩,⟨Z1018,Z4770,Z1018,Z1018⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6029,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u112 Z2481 112),(R Z6835 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3885,(R Z7435 u89 89),(R Z349 u67 67)⟩,⟨(R u96 Z1232 96),Z5057,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,Z6257,Z2022,Z2022⟩,⟨Z2840,(R Z6970 u125 125),Z2840,Z2840⟩⟩,⟨⟨Z590,Z4262,(R Z7565 u125 125),Z590⟩,⟨(R u96 Z1451 96),Z5237,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2204,(R Z6466 u85 85),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7093 u59 59) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z761,Z4530,(R Z7702 u89 89),Z761⟩,⟨(R u32 Z1630 32),Z5624,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2346 u125 125),Z6735,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3467,(R (R (R Z7213 u59 59) u74 74) u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3756,(R Z7344 u89 89),(R u65 Z238 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4841,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1922 u97 97),Z6085,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z6879 u59 59) u123 123),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z392,Z4034,Z7471,Z392⟩,⟨Z1309,Z5083,Z1309,Z1309⟩,⟨(R u48 Z2047 48),Z6320,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,Z7002,Z2965,Z2965⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4326,Z7597,(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5286,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R Z2241 u123 123),(R (R Z6529 u89 89) u125 125),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3327,(R Z7119 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4606,(R (R (R (R Z7732 u59 59) u89 89) u123 123) u125 125),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5724,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R Z6757 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3524,(R (R Z7235 u74 74) u85 85),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,(R Z7274 u74 74),Z35⟩,⟨(R u50 Z903 50),Z4694,(R Z7829 u125 125),(R u50 Z903 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5849,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R Z6794 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z291,Z3830,(R (R Z7395 u59 59) u123 123),Z291⟩,⟨Z1162,Z4920,Z1162,Z1162⟩,⟨(R u98 Z1968 98),Z6154,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 Z2775 118),Z6919,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z483 u9 9),Z4122,(R Z7505 u85 85),(R Z483 u9 9)⟩,⟨Z1371,Z5157,Z1371,Z1371⟩,⟨Z2112,Z6392,Z2112,Z2112⟩,⟨(R Z3101 u123 123),(R (R (R Z7051 u59 59) u74 74) u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z669,Z4418,(R (R Z7639 u85 85) u89 89),Z669⟩,⟨(R u96 Z1557 96),Z5473,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),(R (R Z6622 u59 59) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3393,(R (R Z7168 u59 59) u123 123),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z157,Z3660,(R Z7306 u125 125),Z157⟩,⟨(R Z986 u67 67),Z4744,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u98 Z1846 98),Z5966,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u48 Z2467 48),(R (R Z6816 u59 59) u123 123),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3872,Z7416,(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1200 u85 85),Z4969,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2007,(R Z6201 u74 74),Z2007,Z2007⟩,⟨Z2821,(R Z6948 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z550,Z4198,(R Z7538 u125 125),Z550⟩,⟨(R u32 Z1420 32),Z5206,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u34 34),Z6420,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u118 Z3202 118),Z7075,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z719 u74 74),Z4482,(R Z7670 u85 85),(R Z719 u74 74)⟩,⟨(R u96 Z1599 96),Z5560,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,Z6713,Z2319,Z2319⟩,⟨Z3445,(R Z7198 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z186,Z3704,Z7328,Z186⟩,⟨(R u116 Z1024 116),Z4775,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1873,Z6040,Z1873,Z1873⟩,⟨(R u112 Z2485 112),Z6848,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z354,Z3986,(R Z7441 u89 89),Z354⟩,⟨(R u96 Z1241 96),Z5062,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2026,Z6284,Z2026,Z2026⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z6975 u85 85),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R Z612 u74 74),Z4278,(R Z7570 u85 85),(R Z612 u74 74)⟩,⟨(R u96 Z1458 96),Z5247,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2217,(R (R (R Z6485 u59 59) u85 85) u123 123),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7099,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z765,Z4546,(R Z7708 u89 89),Z765⟩,⟨(R u32 Z1639 32),Z5661,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2350 48),Z6740,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3500,(R Z7218 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z262,Z3761,(R Z7350 u89 89),Z262⟩,⟨Z1101,Z4868,Z1101,Z1101⟩,⟨Z1933,(R Z6102 u74 74),Z1933,Z1933⟩,⟨(R u113 Z2617 113),Z6887,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z405,Z4050,(R Z7485 u125 125),Z405⟩,⟨Z1315,Z5100,Z1315,Z1315⟩,⟨(R u112 Z2061 112),(R (R Z6342 u59 59) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,Z7009,Z2985,Z2985⟩⟩,⟨⟨Z647,Z4350,(R Z7604 u125 125),Z647⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5303,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2248 48),Z6572,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3335,(R Z7125 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4626,(R (R Z7780 u59 59) u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5733,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z6765,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3533,(R (R Z7240 u74 74) u89 89),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7287 u74 74),(R u1 Z40 1)⟩,⟨Z930,Z4718,(R (R (R Z7851 u59 59) u123 123) u125 125),Z930⟩,⟨(R Z1812 u97 97),Z5865,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2433 112),Z6799,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z296,Z3858,(R Z7399 u85 85),Z296⟩,⟨Z1172,Z4924,Z1172,Z1172⟩,⟨Z1978,(R (R Z6164 u59 59) u123 123),Z1978,Z1978⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6928,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z519,Z4142,(R Z7513 u89 89),Z519⟩,⟨Z1394,Z5183,Z1394,Z1394⟩,⟨Z2119,(R Z6397 u125 125),Z2119,Z2119⟩,⟨Z3121,(R Z7057 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z677,Z4434,(R Z7652 u85 85),Z677⟩,⟨(R u96 Z1561 96),Z5505,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2300,(R (R Z6648 u59 59) u123 123),Z2300,Z2300⟩,⟨Z3399,(R Z7174 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z161,Z3668,Z7311,Z161⟩,⟨Z991,Z4751,Z991,Z991⟩,⟨Z1851,Z5996,Z1851,Z1851⟩,⟨(R u112 Z2473 112),(R Z6822 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z334,Z3876,(R (R Z7423 u85 85) u89 89),Z334⟩,⟨(R u32 Z1209 32),Z4996,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,(R (R (R Z6226 u59 59) u74 74) u123 123),Z2014,Z2014⟩,⟨Z2832,(R (R Z6957 u59 59) u123 123),Z2832,Z2832⟩⟩,⟨⟨(R Z562 u67 67),Z4214,(R (R Z7544 u59 59) u123 123),(R Z562 u67 67)⟩,⟨(R u32 Z1430 32),Z5217,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2168,(R (R Z6444 u59 59) u123 123),Z2168,Z2168⟩,⟨Z3235,Z7082,Z3235,Z3235⟩⟩,⟨⟨Z724,Z4498,(R (R (R Z7683 u59 59) u85 85) u123 123),Z724⟩,⟨(R u96 Z1603 96),Z5565,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,(R Z6720 u89 89),Z2332,Z2332⟩,⟨Z3452,(R Z7202 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3712,(R (R Z7332 u85 85) u89 89),(R Z190 u67 67)⟩,⟨(R u116 Z1030 116),Z4779,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1899,(R Z6054 u85 85),Z1899,Z1899⟩,⟨(R u113 Z2514 113),Z6856,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z377,Z4002,Z7454,Z377⟩,⟨(R u96 Z1247 96),Z5066,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,Z6293,Z2030,Z2030⟩,⟨(R (R (R Z2942 u89 89) u123 123) u125 125),(R Z6983 u89 89),(R (R (R Z2942 u89 89) u123 123) u125 125),(R (R (R Z2942 u89 89) u123 123) u125 125)⟩⟩,⟨⟨(R Z617 u74 74),Z4294,(R (R Z7577 u85 85) u125 125),(R Z617 u74 74)⟩,⟨Z1477,Z5263,Z1477,Z1477⟩,⟨Z2228,(R (R Z6492 u85 85) u125 125),Z2228,Z2228⟩,⟨Z3319,(R Z7106 u125 125),Z3319,Z3319⟩⟩,⟨⟨Z769,Z4562,(R Z7714 u89 89),Z769⟩,⟨(R u96 Z1645 96),Z5686,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z6747 u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3506,(R Z7224 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3776,(R (R Z7368 u59 59) u123 123),(R Z269 u5 5)⟩,⟨(R u118 Z1137 118),Z4903,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6118,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u116 Z2673 116),(R Z6901 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4066,(R Z7489 u85 85),(R (R Z455 u74 74) u89 89)⟩,⟨Z1327,Z5116,Z1327,Z1327⟩,⟨(R u112 Z2070 112),(R Z6348 u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2994 u114 114),(R (R Z7020 u59 59) u123 123),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z652,Z4366,(R Z7611 u125 125),Z652⟩,⟨(R u32 Z1523 32),Z5309,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),Z6592,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3351,Z7141,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4646,(R (R Z7794 u59 59) u123 123),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1753 98),Z5746,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2401,Z6770,Z2401,Z2401⟩,⟨Z3542,(R (R (R (R Z7246 u59 59) u74 74) u89 89) u123 123),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R Z7262 u74 74),(R u65 Z20 65)⟩,⟨(R u50 Z896 50),Z4666,(R Z7802 u125 125),(R u50 Z896 50)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z5810,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u48 Z2406 48),(R Z6778 u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z277,Z3823,(R Z7376 u125 125),Z277⟩,⟨Z1148,Z4910,Z1148,Z1148⟩,⟨(R u98 Z1957 98),Z6133,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z6906 u74 74) u89 89),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z474,Z4090,Z7497,Z474⟩,⟨(R Z1355 u89 89),Z5139,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2079,Z6370,Z2079,Z2079⟩,⟨(R (R Z3074 u52 52) u59 59),(R Z7039 u74 74),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z658,Z4390,(R (R Z7628 u59 59) u123 123),Z658⟩,⟨(R u32 Z1534 32),Z5414,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6601,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3372,Z7149,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3645,Z7294,(R u98 (R u65 Z65 65) 98)⟩,⟨Z941,Z4735,Z941,Z941⟩,⟨Z1818,Z5879,Z1818,Z1818⟩,⟨Z2453,(R Z6806 u85 85),Z2453,Z2453⟩⟩,⟨⟨Z308,Z3863,Z7408,Z308⟩,⟨Z1193,Z4932,Z1193,Z1193⟩,⟨Z1992,(R Z6174 u74 74),Z1992,Z1992⟩,⟨Z2795,(R Z6934 u85 85),Z2795,Z2795⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4162,(R (R (R Z7520 u59 59) u89 89) u123 123),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1410 u89 89) u123 123),Z5192,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R Z2134 u97 97),(R Z6405 u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3158,(R Z7067 u125 125),Z3158,Z3158⟩⟩,⟨⟨Z692,Z4454,(R (R Z7659 u85 85) u125 125),Z692⟩,⟨(R u32 Z1576 32),Z5534,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,(R Z6700 u125 125),Z2310,Z2310⟩,⟨Z3427,(R Z7185 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z178,Z3680,(R (R Z7318 u59 59) u123 123),Z178⟩,⟨(R Z1014 u52 52),Z4763,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u98 Z1857 98),Z6016,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2478 112),(R Z6830 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z346,Z3881,(R Z7431 u85 85),Z346⟩,⟨(R u32 Z1219 32),Z5042,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,Z6244,Z2019,Z2019⟩,⟨Z2837,Z6964,Z2837,Z2837⟩⟩,⟨⟨Z568,Z4238,(R (R Z7562 u59 59) u123 123),Z568⟩,⟨(R u96 Z1445 96),Z5233,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,(R Z6460 u85 85),Z2189,Z2189⟩,⟨(R Z3261 u125 125),Z7088,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z747,Z4518,(R Z7697 u89 89),Z747⟩,⟨(R u96 Z1608 96),Z5592,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2343,(R Z6731 u74 74),Z2343,Z2343⟩,⟨Z3463,(R Z7208 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3738,(R Z7340 u85 85),(R u65 Z227 65)⟩,⟨Z1044,Z4807,Z1044,Z1044⟩,⟨(R Z1918 u97 97),Z6070,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6867 u59 59) u123 123),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z385,Z4022,(R (R Z7466 u59 59) u123 123),Z385⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5071,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R Z6308 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u50 Z2961 50),(R (R (R Z6990 u59 59) u89 89) u123 123),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z634,Z4314,(R Z7585 u89 89),Z634⟩,⟨Z1485,Z5277,Z1485,Z1485⟩,⟨(R Z2238 u123 123),(R Z6524 u89 89),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3324,(R Z7115 u85 85),Z3324,Z3324⟩⟩,⟨⟨Z774,Z4582,(R (R Z7729 u89 89) u125 125),Z774⟩,⟨(R u96 Z1650 96),Z5707,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3519,(R (R Z7230 u74 74) u85 85),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7269 u74 74),(R u65 Z29 65)⟩,⟨Z900,Z4682,(R Z7816 u125 125),Z900⟩,⟨(R (R Z1786 u33 33) u51 51),Z5831,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2410 48),(R (R Z6791 u59 59) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z288,Z3827,Z7392,Z288⟩,⟨Z1159,Z4915,Z1159,Z1159⟩,⟨(R u98 Z1963 98),Z6140,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2719 113),(R (R (R Z6915 u59 59) u74 74) u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z4106,(R (R Z7501 u85 85) u89 89),Z478⟩,⟨(R Z1359 u74 74),Z5145,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6385,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3092 116),(R Z7045 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z666,Z4406,(R (R Z7634 u85 85) u89 89),Z666⟩,⟨(R u96 Z1548 96),Z5430,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6617,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3386,(R (R Z7156 u59 59) u123 123),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z141,Z3654,Z7300,Z141⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4740,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u52 52),Z5960,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2462 48),Z6811,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3869,(R Z7412 u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1197 u85 85),Z4936,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2002,(R (R Z6186 u74 74) u85 85),Z2002,Z2002⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6945 u125 125),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z544,Z4182,Z7535,Z544⟩,⟨(R u32 Z1414 32),Z5200,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2143,Z6416,Z2143,Z2143⟩,⟨(R Z3182 u54 54),(R Z7071 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z705,Z4470,(R (R (R Z7665 u59 59) u85 85) u123 123),Z705⟩,⟨(R u32 Z1580 32),Z5541,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,(R (R (R Z6710 u59 59) u123 123) u125 125),Z2314,Z2314⟩,⟨Z3434,(R Z7189 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z182,Z3699,Z7323,Z182⟩,⟨(R u116 Z1019 116),Z4771,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1863 116),Z6030,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2482 112),(R Z6836 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3886,(R Z7436 u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1235 96),Z5058,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2023,Z6261,Z2023,Z2023⟩,⟨(R (R Z2862 u52 52) u54 54),(R (R Z6971 u85 85) u89 89),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z591,Z4266,(R (R (R Z7566 u59 59) u123 123) u125 125),Z591⟩,⟨(R u96 Z1452 96),Z5239,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2207,(R Z6478 u85 85),Z2207,Z2207⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7094 u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z762,Z4534,(R (R (R Z7703 u59 59) u89 89) u123 123),Z762⟩,⟨(R u32 Z1634 32),Z5649,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2347 u125 125),(R Z6736 u85 85),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3488,(R (R Z7214 u74 74) u125 125),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3758,(R Z7345 u89 89),(R Z244 u85 85)⟩,⟨Z1095,Z4848,Z1095,Z1095⟩,⟨(R Z1923 u97 97),Z6092,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6880 u125 125),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z398,Z4038,(R (R Z7472 u59 59) u123 123),Z398⟩,⟨Z1311,Z5091,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z6324,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u50 Z2966 50),Z7006,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4330,Z7598,(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1515 u89 89) u125 125),Z5288,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2242,(R (R Z6532 u89 89) u125 125),Z2242,Z2242⟩,⟨Z3328,(R Z7120 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4610,Z7769,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5727,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R Z6761 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3525,(R (R (R (R Z7236 u59 59) u74 74) u85 85) u123 123),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7275 u74 74),(R u1 Z36 1)⟩,⟨(R Z904 u17 17),Z4698,(R (R Z7830 u59 59) u123 123),(R Z904 u17 17)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5852,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R Z6795 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z293,Z3831,(R Z7396 u125 125),Z293⟩,⟨Z1163,Z4921,Z1163,Z1163⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6156,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 Z2776 118),(R Z6921 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z484 u9 9),Z4126,(R Z7508 u85 85),(R Z484 u9 9)⟩,⟨Z1374,Z5160,Z1374,Z1374⟩,⟨Z2113,(R (R Z6393 u59 59) u123 123),Z2113,Z2113⟩,⟨Z3108,Z7053,Z3108,Z3108⟩⟩,⟨⟨Z670,Z4422,(R (R Z7640 u85 85) u89 89),Z670⟩,⟨(R u96 Z1558 96),Z5484,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),(R (R Z6624 u59 59) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,(R Z7169 u125 125),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z158,Z3663,Z7307,Z158⟩,⟨(R Z988 u67 67),Z4745,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5980,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u48 Z2469 48),(R Z6817 u125 125),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z328,Z3873,Z7419,Z328⟩,⟨Z1201,Z4971,Z1201,Z1201⟩,⟨Z2009,(R Z6202 u74 74),Z2009,Z2009⟩,⟨Z2822,Z6950,Z2822,Z2822⟩⟩,⟨⟨Z557,Z4202,Z7539,Z557⟩,⟨(R u32 Z1424 32),Z5211,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u98 Z2164 98),Z6434,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3207 u125 125),Z7078,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z720 u74 74),Z4486,(R (R (R Z7671 u59 59) u85 85) u123 123),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z5561,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,(R Z6714 u74 74),Z2326,Z2326⟩,⟨Z3446,(R Z7199 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z187,Z3706,Z7329,Z187⟩,⟨(R u116 Z1025 116),Z4776,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6045,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),Z6852,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z356,Z3990,(R (R (R Z7442 u59 59) u89 89) u123 123),Z356⟩,⟨(R u96 Z1242 96),Z5063,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2027,(R (R Z6286 u59 59) u123 123),Z2027,Z2027⟩,⟨(R u116 Z2872 116),(R Z6979 u85 85),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R Z613 u74 74),Z4282,(R Z7571 u85 85),(R Z613 u74 74)⟩,⟨Z1466,Z5250,Z1466,Z1466⟩,⟨Z2219,(R (R (R Z6486 u59 59) u85 85) u123 123),Z2219,Z2219⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7100,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z766,Z4550,(R Z7709 u89 89),Z766⟩,⟨(R u32 Z1642 32),Z5662,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z6744,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3501,(R Z7219 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z263,Z3762,(R (R (R Z7351 u59 59) u89 89) u123 123),Z263⟩,⟨(R Z1119 u54 54),Z4870,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z6104 u74 74),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u116 Z2664 116),Z6892,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4054,(R (R Z7486 u59 59) u123 123),(R u65 Z443 65)⟩,⟨Z1316,Z5107,Z1316,Z1316⟩,⟨(R u112 Z2064 112),(R (R Z6344 u59 59) u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,Z7013,Z2988,Z2988⟩⟩,⟨⟨Z648,Z4354,Z7605,Z648⟩,⟨(R u32 Z1520 32),Z5304,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),Z6585,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3337,(R (R (R Z7126 u59 59) u89 89) u123 123),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4630,(R Z7781 u125 125),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5743,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6766,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3534,(R (R Z7241 u74 74) u89 89),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3619,(R (R (R Z7288 u59 59) u74 74) u123 123),(R u1 Z41 1)⟩,⟨(R Z932 u114 114),Z4722,(R (R (R Z7852 u59 59) u123 123) u125 125),(R Z932 u114 114)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5868,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2434 112),Z6802,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z297,Z3859,(R Z7400 u89 89),Z297⟩,⟨Z1173,Z4926,Z1173,Z1173⟩,⟨Z1981,(R Z6166 u125 125),Z1981,Z1981⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6929,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z522,Z4146,(R Z7514 u89 89),Z522⟩,⟨Z1403,Z5184,Z1403,Z1403⟩,⟨Z2121,(R Z6398 u125 125),Z2121,Z2121⟩,⟨(R (R Z3126 u53 53) u57 57),Z7059,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z678,Z4438,(R Z7653 u85 85),Z678⟩,⟨Z1572,Z5508,Z1572,Z1572⟩,⟨Z2301,(R Z6649 u125 125),Z2301,Z2301⟩,⟨Z3412,(R Z7175 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3670,Z7312,(R Z162 u3 3)⟩,⟨Z992,Z4754,Z992,Z992⟩,⟨(R u116 Z1852 116),Z6000,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2474 112),(R Z6825 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z335,Z3877,(R Z7425 u85 85),Z335⟩,⟨(R u32 Z1210 32),Z5001,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2015,(R (R Z6230 u74 74) u125 125),Z2015,Z2015⟩,⟨Z2833,(R Z6958 u125 125),Z2833,Z2833⟩⟩,⟨⟨(R Z563 u67 67),Z4218,(R Z7545 u125 125),(R Z563 u67 67)⟩,⟨(R u32 Z1431 32),Z5222,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u98 Z2170 98),(R Z6448 u125 125),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3236 u59 59),(R Z7083 u85 85),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z735,Z4502,(R (R Z7684 u85 85) u125 125),Z735⟩,⟨(R u96 Z1604 96),Z5577,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2334,Z6722,Z2334,Z2334⟩,⟨Z3454,(R (R Z7203 u74 74) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3715,(R Z7334 u85 85),(R Z191 u67 67)⟩,⟨(R u116 Z1031 116),Z4782,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1901,(R Z6056 u85 85),Z1901,Z1901⟩,⟨(R u113 Z2515 113),Z6859,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z378,Z4006,Z7458,Z378⟩,⟨Z1250,Z5067,Z1250,Z1250⟩,⟨(R u48 Z2032 48),Z6294,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R Z6984 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4298,(R Z7579 u89 89),Z618⟩,⟨Z1480,Z5264,Z1480,Z1480⟩,⟨Z2230,(R Z6497 u89 89),Z2230,Z2230⟩,⟨Z3320,(R (R Z7107 u85 85) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z770,Z4566,(R (R (R Z7716 u59 59) u89 89) u123 123),Z770⟩,⟨(R u96 Z1646 96),Z5692,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6748 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3509,(R (R (R Z7225 u59 59) u74 74) u123 123),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3778,(R Z7369 u125 125),(R Z270 u5 5)⟩,⟨(R u118 Z1139 118),Z4904,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u98 Z1951 98),Z6120,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u116 Z2674 116),(R Z6902 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z470,Z4070,(R Z7490 u89 89),Z470⟩,⟨Z1330,Z5122,Z1330,Z1330⟩,⟨(R u112 Z2071 112),(R Z6357 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2996 u114 114),(R Z7021 u125 125),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z653,Z4370,Z7614,Z653⟩,⟨(R u32 Z1530 32),Z5312,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),(R (R Z6594 u59 59) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3352,(R (R Z7143 u59 59) u123 123),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4650,(R Z7795 u125 125),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1756 98),Z5749,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u48 Z2402 48),Z6771,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3543,(R (R (R Z7247 u74 74) u89 89) u125 125),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R (R (R Z7263 u59 59) u74 74) u123 123),(R u65 Z21 65)⟩,⟨Z897,Z4670,(R (R Z7813 u59 59) u123 123),Z897⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z5813,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u48 Z2407 48),Z6780,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z281,Z3824,Z7379,Z281⟩,⟨Z1149,Z4911,Z1149,Z1149⟩,⟨(R u118 Z1958 118),Z6134,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6908 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z475,Z4094,Z7498,Z475⟩,⟨(R (R Z1356 u74 74) u89 89),Z5141,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2083,Z6372,Z2083,Z2083⟩,⟨(R Z3075 u59 59),(R (R Z7041 u74 74) u85 85),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z659,Z4394,(R Z7629 u125 125),Z659⟩,⟨(R u32 Z1535 32),Z5417,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6613,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3375,(R (R Z7150 u59 59) u123 123),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R Z7295 u85 85),(R u65 Z67 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4736,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1825,Z5954,Z1825,Z1825⟩,⟨(R u48 Z2456 48),(R Z6807 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z309,Z3864,(R (R Z7409 u59 59) u123 123),Z309⟩,⟨Z1194,Z4933,Z1194,Z1194⟩,⟨Z1993,(R Z6177 u74 74),Z1993,Z1993⟩,⟨Z2796,(R Z6935 u89 89),Z2796,Z2796⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4166,(R (R Z7521 u89 89) u125 125),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1411 u123 123),Z5194,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R Z2135 u97 97),(R Z6407 u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3179 u54 54),Z7068,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z694,Z4458,(R Z7660 u85 85),Z694⟩,⟨(R u32 Z1577 32),Z5537,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,(R (R Z6702 u59 59) u123 123),Z2311,Z2311⟩,⟨Z3430,(R (R (R Z7186 u59 59) u74 74) u123 123),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z179,Z3683,(R Z7319 u125 125),Z179⟩,⟨(R Z1015 u52 52),Z4768,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6020,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u112 Z2479 112),(R Z6831 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3883,(R (R (R Z7432 u59 59) u85 85) u123 123),(R Z347 u67 67)⟩,⟨(R u32 Z1221 32),Z5053,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,(R Z6246 u85 85),Z2020,Z2020⟩,⟨Z2838,Z6968,Z2838,Z2838⟩⟩,⟨⟨Z569,Z4254,(R Z7563 u125 125),Z569⟩,⟨(R u96 Z1446 96),Z5235,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2191,(R Z6462 u85 85),Z2191,Z2191⟩,⟨Z3264,Z7091,Z3264,Z3264⟩⟩,⟨⟨Z748,Z4522,(R Z7698 u89 89),Z748⟩,⟨Z1624,Z5597,Z1624,Z1624⟩,⟨(R Z2344 u125 125),Z6732,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3464,(R Z7211 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3739,(R (R (R Z7341 u59 59) u85 85) u123 123),(R u65 Z231 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4816,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1919 u97 97),Z6072,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R Z6868 u125 125),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩⟩,⟨⟨Z386,Z4026,(R Z7467 u125 125),Z386⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5072,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6313,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2962,(R (R Z6991 u89 89) u125 125),Z2962,Z2962⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4318,(R (R (R Z7586 u59 59) u89 89) u123 123),(R (R Z639 u5 5) u9 9)⟩,⟨Z1486,Z5279,Z1486,Z1486⟩,⟨(R Z2239 u123 123),(R (R (R Z6526 u59 59) u89 89) u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3325,(R (R (R Z7116 u59 59) u85 85) u123 123),Z3325,Z3325⟩⟩,⟨⟨Z775,Z4586,(R (R (R Z7730 u59 59) u89 89) u123 123),Z775⟩,⟨(R u96 Z1651 96),Z5712,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R Z6755 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3521,(R (R Z7231 u74 74) u85 85),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R (R (R Z7270 u59 59) u74 74) u123 123),(R u65 Z31 65)⟩,⟨(R u50 Z901 50),Z4686,(R (R (R Z7817 u59 59) u123 123) u125 125),(R u50 Z901 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5833,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),(R Z6792 u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z289,Z3828,(R (R Z7393 u59 59) u123 123),Z289⟩,⟨Z1160,Z4916,Z1160,Z1160⟩,⟨(R u118 Z1966 118),Z6142,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2768 118),(R (R Z6916 u74 74) u125 125),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z479,Z4110,(R Z7503 u85 85),Z479⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6389,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3093 116),(R Z7046 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z667,Z4410,(R (R Z7635 u85 85) u89 89),Z667⟩,⟨(R u96 Z1549 96),Z5453,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6618,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3388,(R Z7157 u125 125),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z154,Z3656,Z7303,Z154⟩,⟨Z967,Z4742,Z967,Z967⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5962 u74 74),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u48 Z2464 48),Z6814,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3870,Z7414,(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1198 u85 85),Z4938,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2004,(R Z6198 u74 74),Z2004,Z2004⟩,⟨(R (R Z2813 u51 51) u53 53),Z6946,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z545,Z4190,Z7536,Z545⟩,⟨(R u32 Z1418 32),Z5202,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2146,Z6417,Z2146,Z2146⟩,⟨(R Z3184 u54 54),Z7073,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z706,Z4474,(R (R Z7666 u85 85) u125 125),Z706⟩,⟨(R u32 Z1581 32),Z5558,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,(R (R (R Z6711 u59 59) u123 123) u125 125),Z2315,Z2315⟩,⟨Z3437,(R (R Z7190 u74 74) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z184,Z3701,Z7324,Z184⟩,⟨Z1021,Z4773,Z1021,Z1021⟩,⟨(R u116 Z1864 116),(R Z6034 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2483 112),(R (R (R Z6837 u59 59) u89 89) u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3974,(R Z7437 u89 89),(R Z352 u67 67)⟩,⟨(R u96 Z1236 96),Z5059,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2024,Z6262,Z2024,Z2024⟩,⟨(R Z2865 u52 52),(R Z6973 u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z600,Z4270,(R (R Z7567 u85 85) u89 89),Z600⟩,⟨(R u96 Z1456 96),Z5241,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2212 u59 59),(R Z6480 u85 85),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7096 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z763,Z4538,(R (R Z7704 u89 89) u125 125),Z763⟩,⟨(R u32 Z1636 32),Z5652,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,(R Z6737 u89 89),Z2348,Z2348⟩,⟨Z3495,(R (R Z7215 u74 74) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z247,Z3759,(R Z7346 u89 89),Z247⟩,⟨Z1096,Z4854,Z1096,Z1096⟩,⟨Z1924,(R (R Z6094 u59 59) u123 123),Z1924,Z1924⟩,⟨(R u113 Z2613 113),(R (R Z6881 u59 59) u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z403,Z4042,(R Z7473 u125 125),Z403⟩,⟨Z1312,Z5094,Z1312,Z1312⟩,⟨(R u48 Z2050 48),Z6336,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2978,(R (R Z7007 u59 59) u123 123),Z2978,Z2978⟩⟩,⟨⟨Z645,Z4338,Z7601,Z645⟩,⟨(R (R Z1516 u85 85) u125 125),Z5291,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u48 Z2243 48),Z6569,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3331,(R Z7121 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4614,(R (R Z7774 u59 59) u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5730,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z6762 u59 59) u74 74) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3528,(R (R (R Z7237 u74 74) u85 85) u125 125),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3616,(R (R (R Z7276 u59 59) u74 74) u123 123),(R u1 Z37 1)⟩,⟨Z920,Z4702,(R (R (R Z7832 u59 59) u123 123) u125 125),Z920⟩,⟨Z1796,Z5859,Z1796,Z1796⟩,⟨(R u112 Z2431 112),Z6797,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z294,Z3832,(R (R (R Z7397 u59 59) u123 123) u125 125),Z294⟩,⟨Z1164,Z4922,Z1164,Z1164⟩,⟨(R u118 Z1970 118),Z6160,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2780 118),Z6923,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z512,Z4134,(R (R (R Z7510 u59 59) u85 85) u123 123),Z512⟩,⟨Z1381,Z5164,Z1381,Z1381⟩,⟨Z2115,(R (R Z6395 u59 59) u123 123),Z2115,Z2115⟩,⟨Z3109,Z7055,Z3109,Z3109⟩⟩,⟨⟨Z671,Z4426,(R (R (R (R Z7641 u59 59) u85 85) u89 89) u123 123),Z671⟩,⟨(R u96 Z1559 96),Z5486,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,(R Z6628 u125 125),Z2292,Z2292⟩,⟨Z3395,(R (R Z7170 u59 59) u123 123),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3665,(R Z7308 u85 85),Z159⟩,⟨Z989,Z4746,Z989,Z989⟩,⟨(R u98 Z1848 98),(R Z5982 u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u48 Z2471 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z329,Z3874,(R (R Z7421 u59 59) u123 123),Z329⟩,⟨(R u32 Z1203 32),Z4979,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,(R Z6220 u74 74),Z2010,Z2010⟩,⟨Z2823,Z6952,Z2823,Z2823⟩⟩,⟨⟨(R Z559 u67 67),Z4206,Z7542,(R Z559 u67 67)⟩,⟨(R u32 Z1425 32),Z5213,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2165,Z6436,Z2165,Z2165⟩,⟨Z3211,(R (R Z7080 u59 59) u123 123),Z3211,Z3211⟩⟩,⟨⟨Z721,Z4490,(R (R Z7672 u85 85) u125 125),Z721⟩,⟨(R u96 Z1601 96),Z5563,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2328,Z6716,Z2328,Z2328⟩,⟨Z3447,(R (R (R Z7200 u59 59) u74 74) u123 123),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3708,(R (R Z7330 u59 59) u123 123),(R Z188 u67 67)⟩,⟨(R u116 Z1028 116),Z4777,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6046,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2511 113),(R (R Z6854 u59 59) u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z359,Z3994,(R (R Z7443 u89 89) u125 125),Z359⟩,⟨(R u96 Z1244 96),Z5064,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2028,(R (R Z6287 u59 59) u123 123),Z2028,Z2028⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R (R Z6980 u59 59) u85 85) u123 123),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R Z614 u74 74),Z4286,(R Z7574 u85 85),(R Z614 u74 74)⟩,⟨Z1471,Z5259,Z1471,Z1471⟩,⟨Z2224,(R (R (R Z6487 u59 59) u85 85) u123 123),Z2224,Z2224⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7103,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z767,Z4554,(R (R (R Z7710 u59 59) u89 89) u123 123),Z767⟩,⟨(R u96 Z1643 96),Z5671,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6745,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3503,(R Z7220 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z267,Z3763,Z7362,Z267⟩,⟨(R Z1121 u54 54),Z4875,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1946 u34 34),Z6106,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 Z2671 116),Z6897,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4058,(R Z7487 u125 125),(R u65 Z447 65)⟩,⟨Z1317,Z5111,Z1317,Z1317⟩,⟨(R u112 Z2065 112),(R Z6345 u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R (R Z7014 u59 59) u123 123),Z2991,Z2991⟩⟩,⟨⟨Z650,Z4358,Z7608,Z650⟩,⟨(R u32 Z1521 32),Z5305,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),Z6586,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3339,(R (R Z7127 u89 89) u125 125),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4634,(R (R Z7792 u59 59) u123 123),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1749 98),Z5744,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2390 112),(R Z6767 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3536,(R (R Z7244 u74 74) u89 89),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3620,(R (R (R Z7290 u59 59) u74 74) u123 123),(R u1 Z43 1)⟩,⟨(R Z933 u114 114),Z4730,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5870,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2435 112),Z6803,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z298,Z3860,Z7402,Z298⟩,⟨Z1180,Z4928,Z1180,Z1180⟩,⟨Z1988,(R Z6168 u125 125),Z1988,Z1988⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6930 u59 59) u123 123),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z531,Z4150,(R Z7515 u89 89),Z531⟩,⟨(R Z1407 u89 89),Z5185,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2130 u97 97),(R Z6400 u125 125),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7060,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z679,Z4442,(R Z7656 u85 85),Z679⟩,⟨(R u32 Z1573 32),Z5513,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2303,Z6692,Z2303,Z2303⟩,⟨Z3417,(R (R Z7176 u74 74) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3672,Z7313,(R Z163 u3 3)⟩,⟨Z995,Z4757,Z995,Z995⟩,⟨Z1853,Z6001,Z1853,Z1853⟩,⟨(R u112 Z2475 112),(R Z6826 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z336,Z3878,(R Z7426 u85 85),Z336⟩,⟨(R u32 Z1215 32),Z5007,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,Z6237,Z2016,Z2016⟩,⟨Z2834,(R Z6959 u85 85),Z2834,Z2834⟩⟩,⟨⟨(R Z564 u67 67),Z4222,Z7548,(R Z564 u67 67)⟩,⟨(R u32 Z1432 32),Z5226,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u98 Z2176 98),(R (R Z6452 u85 85) u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7084 u89 89),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z737,Z4506,(R (R (R Z7685 u59 59) u85 85) u123 123),Z737⟩,⟨(R u96 Z1605 96),Z5580,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2336,Z6723,Z2336,Z2336⟩,⟨Z3456,(R (R Z7204 u74 74) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3719,(R Z7335 u85 85),(R Z192 u67 67)⟩,⟨(R u116 Z1034 116),Z4785,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1906,Z6065,Z1906,Z1906⟩,⟨(R u113 Z2517 113),(R (R Z6861 u59 59) u123 123),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z379,Z4010,(R (R Z7459 u59 59) u123 123),Z379⟩,⟨Z1255,Z5068,Z1255,Z1255⟩,⟨(R u48 Z2035 48),Z6300,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u50 Z2957 50),(R Z6985 u89 89),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z621,Z4302,(R Z7580 u89 89),Z621⟩,⟨Z1481,Z5265,Z1481,Z1481⟩,⟨Z2233,(R Z6498 u89 89),Z2233,Z2233⟩,⟨Z3321,(R Z7110 u85 85),Z3321,Z3321⟩⟩,⟨⟨Z771,Z4570,(R (R Z7717 u89 89) u125 125),Z771⟩,⟨(R u96 Z1647 96),Z5693,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R Z6750 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3510,(R (R Z7226 u74 74) u125 125),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3783,Z7370,(R Z272 u5 5)⟩,⟨(R u118 Z1140 118),Z4905,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1953 118),(R Z6122 u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6903 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z471,Z4074,Z7492,Z471⟩,⟨Z1333,Z5126,Z1333,Z1333⟩,⟨(R u112 Z2073 112),Z6365,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2997 u114 114),(R Z7035 u125 125),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z654,Z4374,(R (R Z7616 u59 59) u123 123),Z654⟩,⟨(R u32 Z1531 32),Z5330,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),(R (R Z6596 u59 59) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3355,(R Z7144 u125 125),Z3355,Z3355⟩⟩,⟨⟨Z883,Z4654,(R (R (R Z7796 u59 59) u123 123) u125 125),Z883⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5785,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2403 48),Z6775,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3553,(R Z7257 u74 74),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R (R Z7264 u74 74) u125 125),(R u65 Z22 65)⟩,⟨(R u50 Z898 50),Z4674,(R Z7814 u125 125),(R u50 Z898 50)⟩,⟨Z1765,Z5815,Z1765,Z1765⟩,⟨(R u48 Z2408 48),(R Z6781 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z282,Z3825,(R (R Z7381 u59 59) u123 123),Z282⟩,⟨Z1151,Z4912,Z1151,Z1151⟩,⟨(R u118 Z1960 118),Z6136,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6909 u74 74),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z476,Z4098,(R (R Z7499 u59 59) u123 123),Z476⟩,⟨(R (R Z1357 u74 74) u89 89),Z5143,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2084,Z6373,Z2084,Z2084⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z7042 u74 74) u89 89),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z660,Z4398,(R (R Z7630 u59 59) u123 123),Z660⟩,⟨(R u96 Z1546 96),Z5423,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6614,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3384,(R Z7151 u125 125),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3649,(R Z7296 u89 89),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4737,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z5956,Z1827,Z1827⟩,⟨(R u48 Z2457 48),Z6809,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z310,Z3866,(R Z7410 u125 125),Z310⟩,⟨(R Z1195 u85 85),Z4934,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1996,(R Z6178 u74 74),Z1996,Z1996⟩,⟨Z2797,Z6937,Z2797,Z2797⟩⟩,⟨⟨Z539,Z4170,Z7531,Z539⟩,⟨(R (R Z1412 u89 89) u123 123),Z5197,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2136,Z6413,Z2136,Z2136⟩,⟨(R Z3180 u54 54),Z7069,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z695,Z4462,(R Z7663 u85 85),Z695⟩,⟨(R u32 Z1578 32),Z5538,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R (R Z6704 u59 59) u123 123),Z2312,Z2312⟩,⟨Z3432,(R (R Z7187 u74 74) u125 125),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z180,Z3684,(R Z7320 u85 85),Z180⟩,⟨Z1017,Z4769,Z1017,Z1017⟩,⟨(R u98 Z1859 98),(R (R Z6022 u59 59) u123 123),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u112 Z2480 112),(R Z6832 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3884,(R (R Z7433 u85 85) u125 125),(R Z348 u67 67)⟩,⟨(R u96 Z1229 96),Z5056,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,(R Z6252 u89 89),Z2021,Z2021⟩,⟨Z2839,(R (R Z6969 u59 59) u123 123),Z2839,Z2839⟩⟩,⟨⟨Z588,Z4258,(R (R Z7564 u59 59) u123 123),Z588⟩,⟨(R u96 Z1450 96),Z5236,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2200,(R Z6464 u85 85),Z2200,Z2200⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7092,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z749,Z4526,(R Z7701 u89 89),Z749⟩,⟨(R u32 Z1629 32),Z5603,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2345 u125 125),Z6734,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3465,(R Z7212 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3741,(R (R Z7342 u85 85) u125 125),(R u65 Z233 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4818,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1920 u97 97),Z6074,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6878,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z391,Z4030,Z7470,Z391⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z6317,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u50 Z2964 50),Z7001,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4322,(R (R Z7587 u89 89) u125 125),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5280,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2240 u123 123),(R (R (R Z6528 u59 59) u89 89) u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3326,(R (R Z7117 u85 85) u125 125),Z3326,Z3326⟩⟩,⟨⟨Z777,Z4602,(R (R Z7731 u89 89) u125 125),Z777⟩,⟨(R u96 Z1652 96),Z5720,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R Z6756 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3522,(R (R Z7234 u74 74) u85 85),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3613,(R (R Z7271 u74 74) u125 125),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u50 Z902 50),Z4690,(R (R Z7828 u59 59) u123 123),(R u50 Z902 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5837,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6793,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z290,Z3829,(R Z7394 u125 125),Z290⟩,⟨Z1161,Z4917,Z1161,Z1161⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6153,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u118 Z2774 118),Z6918,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z481 u9 9),Z4114,(R Z7504 u85 85),(R Z481 u9 9)⟩,⟨Z1362,Z5147,Z1362,Z1362⟩,⟨Z2110,Z6391,Z2110,Z2110⟩,⟨(R u116 Z3098 116),(R Z7050 u74 74),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z668,Z4414,(R (R Z7636 u85 85) u89 89),Z668⟩,⟨(R u96 Z1556 96),Z5459,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6620,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3392,Z7167,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z156,Z3658,(R (R Z7305 u59 59) u123 123),Z156⟩,⟨(R Z985 u67 67),Z4743,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u98 Z1845 98),(R Z5964 u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u48 Z2465 48),Z6815,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3871,Z7415,(R (R Z323 u3 3) u5 5)⟩,⟨Z1199,Z4957,Z1199,Z1199⟩,⟨Z2006,(R Z6200 u74 74),Z2006,Z2006⟩,⟨Z2816,(R Z6947 u85 85),Z2816,Z2816⟩⟩,⟨⟨Z548,Z4194,(R (R Z7537 u59 59) u123 123),Z548⟩,⟨(R u32 Z1419 32),Z5203,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2159,Z6418,Z2159,Z2159⟩,⟨(R u118 Z3201 118),Z7074,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z718 u74 74),Z4478,(R Z7669 u85 85),(R Z718 u74 74)⟩,⟨(R u32 Z1582 32),Z5559,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,(R (R (R Z6712 u59 59) u123 123) u125 125),Z2318,Z2318⟩,⟨Z3439,(R (R Z7191 u74 74) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z185,Z3703,Z7325,Z185⟩,⟨(R u116 Z1022 116),Z4774,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1871,(R Z6036 u74 74),Z1871,Z1871⟩,⟨(R u112 Z2484 112),(R (R Z6838 u89 89) u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z353,Z3982,(R Z7440 u89 89),Z353⟩,⟨(R u96 Z1238 96),Z5060,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z6266,Z2025,Z2025⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6974 u85 85),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z601,Z4274,(R Z7569 u85 85),Z601⟩,⟨(R u96 Z1457 96),Z5242,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2214 u59 59),(R Z6484 u85 85),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7098,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z764,Z4542,(R Z7705 u89 89),Z764⟩,⟨(R u32 Z1637 32),Z5658,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2349 48),Z6739,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3498,(R (R Z7216 u74 74) u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z261,Z3760,(R Z7349 u89 89),Z261⟩,⟨Z1100,Z4863,Z1100,Z1100⟩,⟨Z1928,(R Z6098 u125 125),Z1928,Z1928⟩,⟨(R u113 Z2614 113),(R (R (R Z6883 u59 59) u123 123) u125 125),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z404,Z4046,(R (R Z7484 u59 59) u123 123),Z404⟩,⟨Z1313,Z5097,Z1313,Z1313⟩,⟨(R u112 Z2058 112),Z6340,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,(R Z7008 u125 125),Z2984,Z2984⟩⟩,⟨⟨Z646,Z4346,(R (R Z7603 u59 59) u123 123),Z646⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5298,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2247 48),Z6570,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3333,(R Z7124 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4618,(R Z7775 u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5731,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6764,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3531,(R (R Z7239 u74 74) u89 89),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3617,(R (R Z7277 u74 74) u125 125),(R u1 Z38 1)⟩,⟨Z926,Z4706,(R (R Z7849 u59 59) u123 123),Z926⟩,⟨Z1797,Z5862,Z1797,Z1797⟩,⟨(R u112 Z2432 112),Z6798,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z295,Z3854,Z7398,Z295⟩,⟨Z1167,Z4923,Z1167,Z1167⟩,⟨Z1977,(R (R Z6162 u59 59) u123 123),Z1977,Z1977⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6924,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z518,Z4138,(R (R Z7511 u85 85) u125 125),Z518⟩,⟨(R Z1385 u59 59),Z5173,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2116,(R (R Z6396 u59 59) u123 123),Z2116,Z2116⟩,⟨Z3115,(R Z7056 u85 85),Z3115,Z3115⟩⟩,⟨⟨Z676,Z4430,(R (R (R Z7642 u85 85) u89 89) u125 125),Z676⟩,⟨(R u96 Z1560 96),Z5487,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,(R (R Z6646 u59 59) u123 123),Z2295,Z2295⟩,⟨Z3397,(R (R (R Z7172 u59 59) u123 123) u125 125),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z160,Z3666,(R Z7309 u89 89),Z160⟩,⟨Z990,Z4749,Z990,Z990⟩,⟨(R u116 Z1850 116),(R Z5984 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2472 112),(R Z6821 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z330,Z3875,(R Z7422 u125 125),Z330⟩,⟨(R u32 Z1206 32),Z4985,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2013,(R Z6224 u74 74),Z2013,Z2013⟩,⟨Z2829,Z6956,Z2829,Z2829⟩⟩,⟨⟨(R Z560 u67 67),Z4210,Z7543,(R Z560 u67 67)⟩,⟨(R u32 Z1426 32),Z5214,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u98 Z2167 98),Z6440,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3234 u59 59),(R Z7081 u125 125),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R Z723 u74 74),Z4494,(R Z7682 u85 85),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z5564,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2330,Z6718,Z2330,Z2330⟩,⟨Z3451,(R (R Z7201 u74 74) u125 125),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3710,(R Z7331 u125 125),(R Z189 u67 67)⟩,⟨Z1029,Z4778,Z1029,Z1029⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6052,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2512 113),(R Z6855 u125 125),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z366,Z3998,Z7453,Z366⟩,⟨(R u96 Z1245 96),Z5065,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2029,(R (R Z6288 u59 59) u123 123),Z2029,Z2029⟩,⟨(R u113 Z2927 113),(R (R Z6981 u85 85) u125 125),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z616,Z4290,(R (R (R Z7576 u59 59) u85 85) u123 123),Z616⟩,⟨Z1476,Z5261,Z1476,Z1476⟩,⟨Z2226,(R (R (R Z6488 u59 59) u85 85) u123 123),Z2226,Z2226⟩,⟨Z3317,(R (R Z7105 u59 59) u123 123),Z3317,Z3317⟩⟩,⟨⟨Z768,Z4558,(R (R Z7711 u89 89) u125 125),Z768⟩,⟨(R u96 Z1644 96),Z5679,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R (R Z6746 u59 59) u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3505,(R Z7223 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3764,Z7367,(R Z268 u5 5)⟩,⟨(R u118 Z1134 118),Z4900,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1948 u54 54),Z6111,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 Z2672 116),(R Z6900 u125 125),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4062,(R (R (R Z7488 u59 59) u123 123) u125 125),(R u65 Z450 65)⟩,⟨Z1321,Z5114,Z1321,Z1321⟩,⟨(R u112 Z2067 112),(R Z6347 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2993 u114 114),(R Z7015 u125 125),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z651,Z4362,(R (R Z7610 u59 59) u123 123),Z651⟩,⟨(R u32 Z1522 32),Z5306,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),Z6588,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3341,Z7137,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4642,(R Z7793 u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1751 98),Z5745,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2399,(R Z6768 u89 89),Z2399,Z2399⟩,⟨Z3540,(R (R Z7245 u74 74) u89 89),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3642,(R (R Z7291 u74 74) u125 125),(R u65 Z62 65)⟩,⟨(R Z934 u114 114),Z4733,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5871,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2436 112),(R (R Z6804 u59 59) u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z299,Z3861,Z7403,Z299⟩,⟨Z1184,Z4929,Z1184,Z1184⟩,⟨Z1989,(R Z6170 u74 74),Z1989,Z1989⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6931 u125 125),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4154,(R Z7518 u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5186,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R Z2131 u97 97),(R Z6402 u85 85),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7064,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z680,Z4446,(R Z7657 u85 85),Z680⟩,⟨(R u32 Z1574 32),Z5524,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2305,(R (R Z6694 u59 59) u123 123),Z2305,Z2305⟩,⟨Z3418,(R (R Z7177 u74 74) u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3675,Z7316,(R Z164 u3 3)⟩,⟨Z997,Z4760,Z997,Z997⟩,⟨(R u116 Z1854 116),Z6003,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2476 112),(R (R (R Z6827 u59 59) u85 85) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z340,Z3879,(R Z7427 u85 85),Z340⟩,⟨(R u32 Z1216 32),Z5023,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,Z6238,Z2017,Z2017⟩,⟨Z2835,(R Z6960 u89 89),Z2835,Z2835⟩⟩,⟨⟨Z565,Z4230,(R (R Z7550 u59 59) u123 123),Z565⟩,⟨(R u96 Z1440 96),Z5227,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u98 Z2179 98),(R Z6458 u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7086,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z739,Z4510,(R (R Z7686 u85 85) u125 125),Z739⟩,⟨(R u96 Z1606 96),Z5583,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2339,Z6724,Z2339,Z2339⟩,⟨Z3460,(R Z7206 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3721,(R Z7336 u85 85),(R u65 Z221 65)⟩,⟨(R u116 Z1035 116),Z4799,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1911,Z6066,Z1911,Z1911⟩,⟨(R u113 Z2519 113),(R Z6862 u125 125),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z380,Z4014,(R Z7460 u125 125),Z380⟩,⟨(R (R Z1275 u9 9) u17 17),Z5069,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2038 48),(R Z6304 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,(R Z6988 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z622,Z4306,(R Z7581 u89 89),Z622⟩,⟨Z1483,Z5266,Z1483,Z1483⟩,⟨(R Z2236 u123 123),(R Z6501 u89 89),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3322,(R Z7111 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z772,Z4574,(R Z7727 u89 89),Z772⟩,⟨(R u96 Z1648 96),Z5704,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),(R Z6751 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3514,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z275,Z3820,Z7374,Z275⟩,⟨(R u118 Z1141 118),Z4906,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u98 Z1955 98),(R Z6124 u85 85),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6904 u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z472,Z4078,Z7493,Z472⟩,⟨Z1348,Z5127,Z1348,Z1348⟩,⟨(R u112 Z2074 112),Z6368,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2998 u114 114),(R (R (R Z7036 u59 59) u123 123) u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z656,Z4378,(R Z7617 u125 125),Z656⟩,⟨(R u32 Z1532 32),Z5362,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),(R Z6598 u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3357,Z7145,Z3357,Z3357⟩⟩,⟨⟨Z894,Z4658,Z7799,Z894⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5788,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u48 Z2404 48),Z6776,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3555,(R Z7258 u74 74),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39185 ok39185)
