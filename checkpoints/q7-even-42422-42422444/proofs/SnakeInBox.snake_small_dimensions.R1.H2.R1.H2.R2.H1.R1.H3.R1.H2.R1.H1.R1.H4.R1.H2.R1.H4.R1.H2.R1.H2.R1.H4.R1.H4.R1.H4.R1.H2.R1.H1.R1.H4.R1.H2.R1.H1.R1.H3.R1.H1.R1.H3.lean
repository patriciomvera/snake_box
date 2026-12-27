import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34985 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3309929) (lf 2113540) (lf 2113540)) (node (lf 819750800968704134) (lf 9372026945722454507560) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118210990497927) (lf 1071945232067444758) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 93468555034646) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758603397) (lf 6420178585559972954128) (lf 13758603397) (lf 13758603397)) (node (lf 25841409253391) (lf 9372026952319524274228) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 1044928582843695146) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 1071972171041849380) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087519248516) (lf 9371873814539030609944) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1396149973103861782) (lf 9371900864724097204300) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 14295916693) (lf 882787994900283400) (lf 14295916693) (lf 14295916693)) (node (lf 16980353213) (lf 130855440597066) (lf 16980353213) (lf 16980353213))) (node (node (lf 121508719730843) (lf 8855274911780210950174) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 1318920) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 8707610878401625505806) (lf 14832853149) (lf 14832853149)) (lf 3473695))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 128105521160359) (lf 8043699245025388494892) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 1157552657918656538) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 8781388854094412939290) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1216014783430656015) (lf 7379508356586416799760) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 105015105872015) (lf 9372080996614564446262) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717255) (lf 1157555959272161348) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372022478413690945710) (lf 111061815083046) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118209782210711) (lf 6862972507520915324956) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 9372062995410194464846) (lf 12416639129) (lf 12416639129)) (node (lf 972895731106496662) (lf 11006148616) (lf 972895731106496662) (lf 972895731106496662)) (lf 3162371)) (node (node (lf 8191075032088930599054) (lf 8855419026968287068190) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564833) (lf 1157533965415399438) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 14094024718) (lf 14967070935) (lf 14967070935)) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 900827137522073616) (lf 40133852209157) (lf 40133852209157)) (node (lf 102815948431499) (lf 9371765740242601426990) (lf 102815948431499) (lf 102815948431499)) (node (lf 181425459003467) (lf 115459728089124) (lf 181425459003467) (lf 181425459003467)) (node (lf 15772246187) (lf 7231871364596804927524) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581174410) (lf 9372026932528314974224) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583703057) (lf 8855419042361449857082) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 1044946175029739594) (lf 5436465169) (lf 5436465169)) (node (lf 9445818463007429755056) (lf 8560199070791429079082) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878685320454294) (lf 9150566931048665137180) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12550758555) (lf 9372081028500401651824) (lf 12550758555) (lf 12550758555)) (node (lf 16711885001) (lf 115461874810888) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 1315079681447624741) (lf 7379508369780556333096) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1728707) (lf 1157515274120101908) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 7231871355800711905300) (lf 1827037) (lf 1827037)) (lf 3195205))) (node (node (node (lf 13624270987) (lf 6198790635077291409424) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577771) (lf 7896134300734210031662) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 115459862306854) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 7453367401470543560740) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190542357) (lf 6420223625954293252120) (lf 46731190542357) (lf 46731190542357)) (node (lf 1523894) (lf 9298086864632337252424) (lf 1523894) (lf 1523894)) (node (lf 120410953392339) (lf 1071986464491683948) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712016057) (lf 129755526299716) (lf 16712016057) (lf 16712016057))) (node (node (lf 837756402579759242) (lf 8043555122140730982430) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091061) (lf 141298384551944) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 15972810760) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277077)) (node (node (lf 1368103) (lf 8855337967672552390696) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 1157509776696098838) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 14094073876) (lf 1925349) (lf 1925349)) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 7600842279266732589100) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023044231) (lf 747686059164614682) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 107762206408726) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095555354756) (lf 8043492064049366286352) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 61026049777679) (lf 9150485880549023481910) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 1157555957527330858) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058063) (lf 129753378816036) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 47832447000599) (lf 9372080980121890029592) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292311) (lf 9371927886321861476428) (lf 12819292311) (lf 12819292311)) (node (lf 8117540287063797563540) (lf 10066509832) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140754603065566) (lf 15839412332) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 17044242358287) (lf 7600959365160463040542) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 725162012908371982) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 945849389765967886) (lf 16980353229) (lf 16980353229)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 9298086849239174463532) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906183) (lf 10805788698) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 93468823470106) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113809185431687) (lf 8043618164838932889616) (lf 113809185431687) (lf 113809185431687)) (node (lf 8781505959783715651750) (lf 9150485882748046737466) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532717199) (lf 1157536168196784198) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 8781695105466144456742) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 963870386419859607) (lf 7379535384781250838556) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 9150666042126304673878) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 1044926379994693640) (lf 5973401625) (lf 5973401625)) (lf 3227907)) (node (node (lf 1318945) (lf 9298239963929923944478) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 1044923633766301710) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 130851414065166) (lf 14967038159) (lf 14967038159)) (lf 3506477))) (node (node (node (lf 40134926016521) (lf 981891931754414110) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167022219) (lf 8855274920576303972398) (lf 129205167022219) (lf 129205167022219)) (node (lf 113813212455051) (lf 1071946882073083940) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930605) (lf 8707610890496253411364) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44533509398537) (lf 6862891440528599253016) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174686383) (lf 9150666026733141884986) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 1157555959674814538) (lf 5436416017) (lf 5436416017)) (node (lf 16980287669) (lf 8707908131370195288106) (lf 16980287669) (lf 16980287669))) (node (node (lf 50029859676187) (lf 9372062967922403770396) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 141302814277665) (lf 8389107771) (lf 8389107771)) (node (lf 6241869899) (lf 115462277513224) (lf 6241869899) (lf 6241869899)) (lf 3293449)) (node (node (lf 99517413531813) (lf 8855256902879259574312) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953868503918762827780) (lf 882794047583322132) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1826977) (lf 7231889370199221420052) (lf 1826977) (lf 1826977)) (lf 3162439))) (node (node (node (lf 10537279627) (lf 7600743184681767469072) (lf 10537279627) (lf 10537279627)) (node (lf 130304812884139) (lf 9298086850338686091310) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323595) (lf 1071947981584711718) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 107763145932836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981059645284720644) (lf 8855193843688383250456) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622757) (lf 8855419050058031251528) (lf 12416622757) (lf 12416622757)) (node (lf 119861130453186) (lf 738668406630367240) (lf 119861130453186) (lf 119861130453186)) (node (lf 8523849819) (lf 8707908146763358076998) (lf 8523849819) (lf 8523849819))) (node (node (lf 981886983952621706) (lf 8855220868584682405918) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341815) (lf 141300398063624) (lf 4228341815) (lf 4228341815)) (node (lf 999919527894007962) (lf 81373390077966) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326231)) (node (node (lf 161631833489447) (lf 9298077839840896450600) (lf 161631833489447) (lf 161631833489447)) (node (lf 8412670170696942895236) (lf 765700457405693974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 130851816718356) (lf 1925315) (lf 1925315)) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 7379535393577343860780) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 1157532866709061658) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 111060741341206) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828892453732484) (lf 7895963147455695224848) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318524477583) (lf 9150512902146787754038) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 1157533969039278148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191861423) (lf 7453367402570055188518) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252047979033067543) (lf 7379409283991684235292) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639543) (lf 9372062994310682837068) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 765702099425329160) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056895) (lf 130857453863016) (lf 1056895) (lf 1056895))) (node (node (lf 34636696838159) (lf 9298077834343338311710) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 1157515273717448718) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 107761669537806) (lf 6376087631) (lf 6376087631)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 32438747504683) (lf 9298239971626505338924) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044949476249747652) (lf 765702107411333156) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150634525732254580904) (lf 108861986488346) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198697611) (lf 8043681215233716191248) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 8855355991966666555450) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491791) (lf 1062958374515998790) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107217) (lf 7453367404769078444074) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13745439023113) (lf 8855274910680699322396) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 9150666044325327929434) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 882798990016725000) (lf 8120901657) (lf 8120901657)) (lf 3293443)) (node (node (lf 270353) (lf 7379472340983537303592) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 1071945231530573838) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 7231817312605183361044) (lf 14966972575) (lf 14966972575)) (lf 3350935))) (node (node (node (lf 9740205152083120300036) (lf 927851487487967304) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1053944578930204810) (lf 7600959373956556062766) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410416439435) (lf 765703206922960934) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639371844329504812) (lf 7305676355290286866468) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10035389090458612408328) (lf 6198817661073102192664) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 11879653521) (lf 9372062984415078187066) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 141303083581548) (lf 16174948559) (lf 16174948559)) (node (lf 138555109834932) (lf 8781541999571487998020) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1270064574955225115) (lf 6862945487022662680606) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107757) (lf 88520618311688) (lf 8389107757) (lf 8389107757)) (node (lf 12765570287955624935450) (lf 129756465823752) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244303)) (node (node (lf 125906229469349) (lf 8043618178033072422952) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 1044923634168954900) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 945863683819995156) (lf 1810593) (lf 1810593)) (lf 3342663))) (node (node (node (lf 13758734475) (lf 5829873768000938803216) (lf 13758734475) (lf 13758734475)) (node (lf 15906250925) (lf 9371927869829187059758) (lf 15906250925) (lf 15906250925)) (node (lf 13758980293) (lf 882798996258062378) (lf 13758980293) (lf 13758980293)) (node (lf 8855504637150434525356) (lf 8781541981979301953572) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108257235077) (lf 9371765728147973521432) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685058197) (lf 9298239987019668127816) (lf 12685058197) (lf 12685058197)) (node (lf 119311307530437) (lf 9529573384) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389353531) (lf 130855172161606) (lf 8389353531) (lf 8389353531))) (node (node (lf 10478020867438799962132) (lf 6863008537417445982238) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4228309039) (lf 141300800765960) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 82472901722126) (lf 8389369941) (lf 8389369941)) (lf 3244315)) (node (node (lf 127005338443943) (lf 9150512894450206359592) (lf 127005338443943) (lf 127005338443943)) (node (lf 1468220762757857351) (lf 1157533965952270358) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241477) (lf 90170020102166) (lf 15638241477) (lf 15638241477)) (lf 3408225)))) (node (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 9371783753541599313964) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 40136939708425) (lf 1157536165243994138) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551554600) (lf 127553416003606) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863553039) (lf 7600842263873569800208) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384971431) (lf 9371927874227233570870) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967751) (lf 1044942876494856260) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017710) (lf 8781532975879558823974) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615582834823) (lf 6862945485923151052828) (lf 100615582834823) (lf 100615582834823)) (node (lf 8120639529) (lf 9371927887421373104206) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 115459727065096) (lf 122609976533143) (lf 122609976533143)) (lf 2105599)) (node (node (lf 87421577519247) (lf 9298086841542593069086) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 1157518572252381198) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 111060204470286) (lf 8523604055) (lf 8523604055)) (lf 3424553))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 13745036271621) (lf 13745036271621)) (node (lf 163831125213227) (lf 9372080991117006307372) (lf 163831125213227) (lf 163831125213227)) (node (lf 1663051) (lf 891802896977936420) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 127553684439066) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198828687) (lf 9298077826646756917264) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288702993) (lf 8855364999165921312826) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 13288874054) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856721) (lf 7453376411968333201450) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054252200188107194376) (lf 9371846795140289593372) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107355) (lf 9372063002007264231514) (lf 12685107355) (lf 12685107355)) (node (lf 14564384921) (lf 1062942977795899400) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 1319057) (lf 7822203205952626606120) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 725162013311025172) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 7231862348601457147924) (lf 761945) (lf 761945)) (lf 3506497))) (node (node (node (lf 1400971) (lf 1135043458626453624) (lf 1400971) (lf 1400971)) (node (lf 11068532865974057410602) (lf 7600977388355065577518) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8634058123378647646346) (lf 891803996489564198) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127639757) (lf 8707628904894762926116) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 936845490254913678) (lf 7600770210677578252312) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12550856885) (lf 9298077857433082495048) (lf 12550856885) (lf 12550856885)) (node (lf 14027432081) (lf 2105554) (lf 14027432081) (lf 14027432081)) (node (lf 1693423836756508728) (lf 1062964973934575684) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 102814874558603) (lf 8855193846986918133790) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107357) (lf 88521021014024) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 1071984262045827080) (lf 122610245066907) (lf 122610245066907)) (lf 3440913)) (node (node (lf 1026919682631073957) (lf 9371783751342576058408) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111478853765) (lf 1157555956050935828) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105553) (lf 108861583835156) (lf 2105553) (lf 2105553)) (lf 3244363))) (node (node (node (lf 11611119761) (lf 7379400270195359711248) (lf 11611119761) (lf 11611119761)) (node (lf 15906349229) (lf 9372062977818008420398) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323589) (lf 909820594022334506) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 8781559996377811468324) (lf 1957999) (lf 1957999))) (node (node (lf 810733705035423876) (lf 8855355973274968883224) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1482901) (lf 9372081006510169096264) (lf 1482901) (lf 1482901)) (node (lf 14832804051) (lf 909808493555515400) (lf 14832804051) (lf 14832804051)) (node (lf 745531) (lf 8707908148962381332554) (lf 745531) (lf 745531))) (node (node (lf 10478164998020239958036) (lf 7527109338470707314718) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8523341855) (lf 129753177489416) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 7453223274187839537166) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 100617059360903) (lf 9150566937645734903848) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393167559) (lf 1044923634303172630) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 8707610882799672016918) (lf 15906676901) (lf 15906676901)) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 1035927981531660455) (lf 9298275998224501112872) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127007083520135) (lf 1157555956185153558) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 945863683954212886) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758734469) (lf 6862900443329807499280) (lf 13758734469) (lf 13758734469)) (node (lf 61026049810471) (lf 9372080995515052818484) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523106831) (lf 1157552658992398378) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740367253582) (lf 14094204964) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1237015) (lf 9371927857734559154200) (lf 1237015) (lf 1237015)) (node (lf 12416639143) (lf 9298122895628379537484) (lf 12416639143) (lf 12416639143)) (node (lf 14564368581) (lf 1044917583901540360) (lf 14564368581) (lf 14564368581)) (node (lf 1153060608667254972) (lf 1062977069502005352) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14832345237) (lf 9150422816960100646942) (lf 14832345237) (lf 14832345237)) (node (lf 12819292335) (lf 2105352) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 8781397854696597929998) (lf 14832804045) (lf 14832804045)) (lf 3522847))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (node (lf 828759099802173604) (lf 9298077842039919706156) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 119310502125765) (lf 1157554856941944858) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803273) (lf 90170288537626) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1216014783430770703) (lf 7379517363785671557136) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131404458746023) (lf 7600959380553625829434) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 13154656324) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1044950573411794982) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145159) (lf 7379481341585722294300) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622839) (lf 9372081009808703979598) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962077846) (lf 765703198936973320) (lf 999917878962077846) (lf 999917878962077846)) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 9150566932148176764958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105535) (lf 909815644944941070) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 8707908115977032499214) (lf 14967070927) (lf 14967070927)) (lf 3326251))) (node (node (node (lf 40134925950981) (lf 878304192388087836) (lf 40134925950981) (lf 40134925950981)) (node (lf 129205167038635) (lf 7600896323561772761134) (lf 129205167038635) (lf 129205167038635)) (node (lf 181425459019851) (lf 1044925284308811812) (lf 181425459019851) (lf 181425459019851)) (node (lf 1071986469458493610) (lf 7305658340891777351716) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7600842271574581174406) (lf 9372062961325334003728) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702701) (lf 9150566947541339553850) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 1157552661139882058) (lf 7583965261) (lf 7583965261)) (node (lf 16980582613) (lf 111062083518506) (lf 16980582613) (lf 16980582613))) (node (node (lf 972878685320454292) (lf 9298140883638609985564) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 855787295844155546) (lf 9372081032898448162936) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564270233) (lf 13153894408) (lf 14564270233) (lf 14564270233)) (lf 3383707)) (node (node (lf 1315075283132653572) (lf 7379517376979811090472) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1613893) (lf 747686058761961492) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 8560036929110215540756) (lf 1827033) (lf 1827033)) (lf 3227973))) (node (node (node (lf 11476885643) (lf 6420151563962208682000) (lf 11476885643) (lf 11476885643)) (node (lf 11611234469) (lf 8043708253324154880046) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458500) (lf 1044926383820439590) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104396091597) (lf 945863684893736996) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801155093) (lf 6715371531134182948888) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 9371873840927309676616) (lf 1482805) (lf 1482805)) (node (lf 981902380739748034) (lf 1157555961956515948) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136904835801273) (lf 130855037943876) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 981871590655615114) (lf 7379481342685233922078) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12684992669) (lf 93469293232136) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867162) (lf 7231790287708884205582) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211543)) (node (node (lf 30239724216359) (lf 9298059825442386935848) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 738678859641421846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 8707908119275567382548) (lf 1876163) (lf 1876163)) (lf 3457357)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 8855220876281263800364) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 1157516374034399258) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 945864783465857046) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648376964) (lf 9371657637358869921808) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 97318524510375) (lf 9371846809433940754486) (lf 97318524510375) (lf 97318524510375)) (node (lf 61029271330887) (lf 11409825834) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192058031) (lf 130852890460196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447049751) (lf 6346391615862070296604) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282290327) (lf 9298239989218691383372) (lf 12282290327) (lf 12282290327)) (node (lf 1761367) (lf 738675003700232200) (lf 1761367) (lf 1761367)) (node (lf 140754602934462) (lf 15973630062) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 34636696870927) (lf 7896107270340352737310) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 1157507577135939598) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 93468018163726) (lf 14832738461) (lf 14832738461)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 1044936280432255142) (lf 9371873825534146887724) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035269) (lf 17248239642) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 945863684222648346) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938927759) (lf 7600959357463881646096) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 9298059835337991585850) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491847) (lf 115462009790534) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991730552880) (lf 127554489745446) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963870386017198214) (lf 7527109337371195686940) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416524441) (lf 9372026971011221946454) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 1062940778772611080) (lf 8120901717) (lf 8120901717)) (lf 3252619)) (node (node (lf 270367) (lf 9372026940224896368670) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 1157552657113350158) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 6051207677487115059220) (lf 17114587351) (lf 17114587351)) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 927848737299611694) (lf 40134926082057) (lf 40134926082057)) (node (lf 837765199746654346) (lf 9150422825756193669166) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129207314784459) (lf 1157555957124677668) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 8781397866791225835556) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035244966473436872712) (lf 7379400274593406222360) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11879686313) (lf 9298239979323086733370) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 17248632906) (lf 7583965201) (lf 7583965201)) (node (lf 15369674933) (lf 127554758180906) (lf 15369674933) (lf 15369674933))) (node (node (lf 50031738724379) (lf 9372080982320913285148) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 141303082745889) (lf 4094074909) (lf 4094074909)) (node (lf 6241869851) (lf 1062960569982205960) (lf 6241869851) (lf 6241869851)) (lf 3326217)) (node (node (lf 95119098552453) (lf 9150404808059149271080) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459208065542299652) (lf 891801246838079508) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810649) (lf 93468420816916) (lf 1810649) (lf 1810649)) (lf 3211591))) (node (node (node (lf 11611021451) (lf 7895891089861657165840) (lf 11611021451) (lf 11611021451)) (node (lf 15906218155) (lf 9371873826633658515502) (lf 15906218155) (lf 15906218155)) (node (lf 14027432139) (lf 1157555957258895398) (lf 14027432139) (lf 14027432139)) (node (lf 139104127393965) (lf 7453376408669798318116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339658901) (lf 7527046284777389129752) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622741) (lf 9150566955237920948296) (lf 12416622741) (lf 12416622741)) (node (lf 1744981) (lf 882783596853706760) (lf 1744981) (lf 1744981)) (node (lf 8523849787) (lf 8781695123058330501190) (lf 8523849787) (lf 8523849787))) (node (node (lf 1286173) (lf 9371729702649489375262) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 108862456250376) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 6051207674188580175886) (lf 6241869901) (lf 6241869901)) (lf 3408153)) (node (node (lf 161631833538599) (lf 9371864816135868874792) (lf 161631833538599) (lf 161631833538599)) (node (lf 8412670172895966150788) (lf 1157518572789252118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128658297356482) (lf 6051225692985136201750) (lf 128658297356482) (lf 128658297356482)) (lf 3424597)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 7527109346167288709164) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 891801247240732698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 1062964970847567894) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 8043537100045640073232) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 9371873831031705026614) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 909834887673495620) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407411798191) (lf 945863685027954726) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1252047979033116695) (lf 9150296715071022415900) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825639449) (lf 9372081008709192351820) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 882795691481792520) (lf 122609976631495) (lf 122609976631495)) (lf 1056893)) (node (node (lf 86441664369572614550798358) (lf 9371864810638310735902) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499769) (lf 747686058359308302) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 945864782928986126) (lf 8523604059) (lf 8523604059)) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 1342104577880981547) (lf 9372026947921477763116) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1044953874296258756) (lf 1157518573728776228) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150666052579047833768) (lf 111061009776666) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938911367) (lf 9150485859658302554128) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719405) (lf 9298077849736501100602) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 1157554859894734918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107185) (lf 945863685296390186) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759301641) (lf 9150422815860589019164) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094124075) (lf 9298239996915272777818) (lf 4094124075) (lf 4094124075)) (node (lf 14564384981) (lf 909820588183601160) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 1319071) (lf 6862972514117985091624) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 1157555955648282638) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 84672327663636) (lf 778333) (lf 778333)) (lf 3408193))) (node (node (node (lf 9740205152083657170948) (lf 1080973874818842696) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1053944579064422538) (lf 8855337970971087274030) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634058124478226456770) (lf 1157518573862993958) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639378441399271468) (lf 7453250307880231714852) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 11879456911) (lf 6420178589958019465240) (lf 11879456911) (lf 11879456911)) (node (lf 16174686377) (lf 9372080998813587701818) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 130855977885806) (lf 14027448465) (lf 14027448465)) (node (lf 136354744402100) (lf 108864805060676) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 1270064576834289691) (lf 7379454321087469649950) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107741) (lf 141297176444936) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 130855977467912) (lf 121510733439179) (lf 121510733439179)) (lf 3293455)) (node (node (lf 125905424130181) (lf 8855274917277769089064) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840344261) (lf 1157552657516003348) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 8560172037099036901396) (lf 1777873) (lf 1777873)) (lf 3457353))) (node (node (node (lf 10537279621) (lf 6198808649475800924176) (lf 10537279621) (lf 10537279621)) (node (lf 12684992677) (lf 9150666020136072118318) (lf 12684992677) (lf 12684992677)) (node (lf 130306960629963) (lf 1157532867782803498) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007368015970476) (lf 108862657576996) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136316053) (lf 7379535382582227583000) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548469) (lf 9372026963314640552008) (lf 1548469) (lf 1548469)) (node (lf 14564368595) (lf 738671705165299720) (lf 14564368595) (lf 14564368595)) (node (lf 1040475) (lf 1044950575827714122) (lf 1040475) (lf 1040475))) (node (node (lf 10478164982626875818004) (lf 7379517371482252951582) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4228309023) (lf 14094180360) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 945840593672814606) (lf 6241820701) (lf 6241820701)) (lf 3277083)) (node (node (lf 100616656707719) (lf 9298122875837170237480) (lf 100616656707719) (lf 100616656707719)) (node (lf 179225630408775) (lf 909815645481811990) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638241445) (lf 7231871356900223533078) (lf 15638241445) (lf 15638241445)) (lf 3440993)))) (node (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 9298059827641410191404) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259986953) (lf 115459526705178) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 129752439291926) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43433863667727) (lf 7895990169053459496976) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904783) (lf 9150666024534118629430) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 1157552660737228868) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 107763280150566) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118207768879239) (lf 7379454319987958022172) (lf 118207768879239) (lf 118207768879239)) (node (lf 8120639513) (lf 9150666037728258162766) (lf 8120639513) (lf 8120639513)) (node (lf 999917878962176198) (lf 1044925280483049480) (lf 999917878962176198) (lf 999917878962176198)) (lf 2105597)) (node (node (lf 122606218076303) (lf 9371873817837565493278) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 882794047180668942) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1044950571801182222) (lf 6376054815) (lf 6376054815)) (lf 3162411))) (node (node (node (lf 22541129293829) (lf 3506557) (lf 22541129293829) (lf 22541129293829)) (node (lf 163831125229611) (lf 7379508373079091216430) (lf 163831125229611) (lf 163831125229611)) (node (lf 1486237360290627659) (lf 1157533966891794468) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15906726059) (lf 129752707727386) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 9371864802941729341456) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703085) (lf 9298086856935755857978) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125265038) (lf 17248600134) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 945864784808034346) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 828750302635278484) (lf 8043699236229295472668) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399583387) (lf 9372081016405773746266) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368585) (lf 1071950177184858120) (lf 14564368585) (lf 14564368585)) (lf 3449251)) (node (node (lf 1351717) (lf 8855220874082240544808) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 725164212334313492) (lf 1614019) (lf 1614019)) (node (lf 761937) (lf 7305649324896429572116) (lf 761937) (lf 761937)) (lf 3522881))) (node (node (node (lf 1663115) (lf 1144052856904466556) (lf 1663115) (lf 1663115)) (node (lf 11068532865974057410596) (lf 8043699246124900122670) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8634058124478159274122) (lf 1157533967026012198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639725) (lf 8781415881189735350308) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 7895918115857467949080) (lf 1220629) (lf 1220629)) (node (lf 12483739828) (lf 9371864833728054919240) (lf 12483739828) (lf 12483739828)) (node (lf 16174948553) (lf 1157554862176436328) (lf 16174948553) (lf 16174948553)) (node (lf 1693423836756377656) (lf 14094467140) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 120409073885339) (lf 9297915704756752678942) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091067) (lf 90170758299656) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 15570108424) (lf 122610245001371) (lf 122610245001371)) (lf 3457297)) (node (node (lf 1026915284316102788) (lf 7600959370658021179432) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125907571875973) (lf 10805739540) (lf 125907571875973) (lf 125907571875973)) (node (lf 1712289) (lf 945866982354927636) (lf 1712289) (lf 1712289)) (lf 3260747))) (node (node (node (lf 13758603409) (lf 7600761199080276983824) (lf 13758603409) (lf 13758603409)) (node (lf 8707709976289488486564) (lf 9372080992216517935150) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906513101) (lf 1157536166317735978) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574799) (lf 111061680865316) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954848893111279748) (lf 9298077831044803428376) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12148056213) (lf 8855365009061525962828) (lf 12148056213) (lf 12148056213)) (node (lf 121510330785941) (lf 115458653192200) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 8781695125257353756746) (lf 2072701) (lf 2072701))) (node (node (lf 10537361557) (lf 7822257243650597011486) (lf 10537361557) (lf 10537361557)) (node (lf 12819325111) (lf 141303082745864) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 945846091231035406) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 127005875364007) (lf 9298140890235679752232) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486189767) (lf 1157552657650221078) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876165) (lf 91269531746326) (lf 1876165) (lf 1876165)) (lf 3539297))))) (node (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 1035923583082487942) (lf 9372062974519473537064) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 17248206870) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 8560172038198548529174) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734493) (lf 7379409277394614468624) (lf 13758734493) (lf 13758734493)) (node (lf 61026049810447) (lf 9371783759039157452854) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556295) (lf 1157554858015686698) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648379043718479918) (lf 8707908128071660404772) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 30238650343447) (lf 9372026936926361485336) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639127) (lf 8855419052257054507084) (lf 12416639127) (lf 12416639127)) (node (lf 14832804037) (lf 1062931982679457800) (lf 14832804037) (lf 14832804037)) (node (lf 8523735135) (lf 1071984268756762728) (lf 8523735135) (lf 8523735135))) (node (node (lf 8117414157133615939732) (lf 9297996769550045495326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292319) (lf 725160913396727822) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 91268994875406) (lf 16980353237) (lf 16980353237)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 9371864818334892130348) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 1071945232335880218) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 8781397861293667696666) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 87420906365063) (lf 9371765723749927010320) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 8043681238323460374586) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491851) (lf 17248583748) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 14094221350) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819742003801809030) (lf 6862999529118679597084) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416622761) (lf 9372026969911710318676) (lf 12416622761) (lf 12416622761)) (node (lf 999917328870719638) (lf 882796790993436680) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195139)) (node (node (lf 8191210140627843104910) (lf 9298140884738121613342) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 1157536164438687758) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 127552879132686) (lf 17114587355) (lf 17114587355)) (lf 3391789))) (node (node (node (lf 22541666230281) (lf 878304192522305566) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649227) (lf 7896044228741662457902) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416455883) (lf 1157552658589745188) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 7453232293481722200100) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 9372080975723843518480) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702697) (lf 9298140900131284402234) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 1157554860163170378) (lf 5436448785) (lf 5436448785)) (node (lf 16980582581) (lf 1044950573680230442) (lf 16980582581) (lf 16980582581))) (node (node (lf 1269787) (lf 9371927859933582409756) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 17247248392) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 115462009045000) (lf 16711884953) (lf 16711884953)) (lf 3178761)) (node (node (lf 1315079681179164676) (lf 7600878305864728363048) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 46734412161093) (lf 1157516373631746068) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 8707610881700160389140) (lf 1827025) (lf 1827025)) (lf 3293509))) (node (node (node (lf 13624369291) (lf 6715299469142098378768) (lf 13624369291) (lf 13624369291)) (node (lf 130303739125925) (lf 8855364992568851546158) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802504260) (lf 1157552658723962918) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104396091565) (lf 8707745998485074772004) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 7895963151853741735960) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387141674337476628) (lf 9298122893429356281928) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 117661972979906) (lf 17248911468) (lf 117661972979906) (lf 117661972979906)) (node (lf 1153058409375531192) (lf 111063962566726) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 981886983952629915) (lf 7600842271570151194654) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091053) (lf 141298653020168) (lf 16980091053) (lf 16980091053)) (node (lf 999920078253801626) (lf 945837295137882126) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277079)) (node (node (lf 1324087980348211239) (lf 9371846801737359360040) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7822338331541218279556) (lf 747686058896179222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 127553281785876) (lf 1925351) (lf 1925351)) (lf 3490125)))) (node (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 9371729710346070769708) (lf 22542605918217) (lf 22542605918217)) (node (lf 7896134315035445444742) (lf 1157518573057687578) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071984270166769830) (lf 8560181045397803286550) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 918828892453732490) (lf 6346436645261274316816) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 97318524510351) (lf 9371864823832450269238) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197523471) (lf 17248370730) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 7231889380094826070054) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252030385236410391) (lf 6420178592157042720796) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 105015642742935) (lf 9372026965513663807564) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 10334978056) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061708313116862) (lf 8781713156148537688168) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 52228882915343) (lf 8043681222930297585694) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 725164211931660302) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 945863683417341966) (lf 16980353181) (lf 16980353181)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432255140) (lf 8855419034664868462636) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8560262142083443769540) (lf 747687708901818404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 107762474844186) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124972175) (lf 7822320286348798918672) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715651726) (lf 9371846811632964010042) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439662223) (lf 1044943976006484038) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 129753513033766) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 963870386419851398) (lf 7822257242551085383708) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622825) (lf 9372062999808240975958) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 1071947978161569800) (lf 5973385241) (lf 5973385241)) (lf 3260675)) (node (node (lf 270365) (lf 9372080983420424912926) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 1062938032275816462) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 7231799298206673846292) (lf 14967038111) (lf 14967038111)) (lf 3359031))) (node (node (node (lf 9740061028098951421956) (lf 1144021519950659638) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1053944579064430763) (lf 9297996778346138517550) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410282221707) (lf 11007172644) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792233005) (lf 91270471270436) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090458612408334) (lf 8043483061248158040088) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 11879686289) (lf 9372026955618059157562) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 127557443002472) (lf 14027448525) (lf 14027448525)) (node (lf 138555109966036) (lf 129753781469226) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 50031738740763) (lf 6346436652957855711262) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 88520215609352) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 13556596744) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 125905692598437) (lf 9371765736944066543656) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463588810756) (lf 909815645347594260) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810641) (lf 7305793440084505690132) (lf 1810641) (lf 1810641)) (lf 3227975))) (node (node (node (lf 11611119755) (lf 8043465042451602014224) (lf 11611119755) (lf 11611119755)) (node (lf 11879686309) (lf 8855419035764380090414) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849541) (lf 11141390374) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298240007368016167116) (lf 8560181053094384680996) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525703317) (lf 7379481339386699038744) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515701) (lf 9298140907827865796680) (lf 1515701) (lf 1515701)) (node (lf 1531274456747122708) (lf 115458250489864) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1024091) (lf 127556637229126) (lf 1024091) (lf 1024091))) (node (node (lf 33537051025429) (lf 7379508364282998194206) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341791) (lf 141300532297736) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 7231799294908138962958) (lf 8389369947) (lf 8389369947)) (lf 3424537)) (node (node (lf 100617059377319) (lf 7896134297435675148328) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 882794047717539862) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 84672461881366) (lf 15906709733) (lf 15906709733)) (lf 3359067)))) (node (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 8043618180232095678508) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 1157533966220705818) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 14094090262) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 7527046280379342618640) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105904807) (lf 9371900852629469298742) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967755) (lf 1157536168062566468) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407143362735) (lf 8560172046994641551398) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 87421443301511) (lf 9371657643955939688476) (lf 87421443301511) (lf 87421443301511)) (node (lf 8120639541) (lf 8855419053356566134862) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 891802890870751240) (lf 122609976631447) (lf 122609976631447)) (lf 1056889)) (node (node (lf 86441664369572614550798350) (lf 7896134291938117009438) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 1157516373229092878) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 108861181181966) (lf 6376087583) (lf 6376087583)) (lf 3309863))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 1342104577880981547) (lf 9298276000423524368428) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1044953874766045382) (lf 882795697723179044) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9150666052578913616040) (lf 14094123034) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955783) (lf 9298059812248247402512) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288719377) (lf 9371864826031473524794) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 1071965573770756166) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 8781532978078582079530) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84628054252200188107210772) (lf 9297996768450533867548) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959775259) (lf 9372026973210245202010) (lf 3959775259) (lf 3959775259)) (node (lf 14564384969) (lf 115460129767432) (lf 14564384969) (lf 14564384969)) (lf 3326211)) (node (node (lf 1319069) (lf 7379481348182792060968) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 10805690382) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 6125057704176870785044) (lf 778329) (lf 778329)) (lf 3440961))) (node (node (node (lf 1171595) (lf 1144026468625399884) (lf 1171595) (lf 1171595)) (node (lf 1417261) (lf 9150485876150976970798) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 882796797234806822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057873101) (lf 945849391242362916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026940559) (lf 6862900447727854010392) (lf 14026940559) (lf 14026940559)) (node (lf 16174686353) (lf 7600977402648716738632) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 141303217799278) (lf 14027432137) (lf 14027432137)) (node (lf 138553767657652) (lf 8781560013969997512772) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 102815008792731) (lf 7895963155152276619294) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107381) (lf 88520752545800) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 1720328) (lf 121510733439131) (lf 121510733439131)) (lf 3375377)) (node (node (lf 99517413499013) (lf 9150422822457658785832) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 1157554856539291668) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105561) (lf 107762072190996) (lf 2105561) (lf 2105561)) (lf 3162443))) (node (node (node (lf 11611021445) (lf 6420169578360718196752) (lf 11611021445) (lf 11611021445)) (node (lf 130304812884133) (lf 9298239972726016966702) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738507) (lf 891806195512819754) (lf 14832738507) (lf 14832738507)) (node (lf 9298226494919463764140) (lf 945866983428669476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136348821) (lf 8043618169236979400728) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148056213) (lf 9298276015816687157320) (lf 12148056213) (lf 12148056213)) (node (lf 119311307530389) (lf 765693303332175880) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040443) (lf 1071972173591986250) (lf 1040443) (lf 1040443))) (node (node (lf 85837127663781805736280084) (lf 9371765731446508404766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 127554154201096) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 84671925010446) (lf 8389369933) (lf 8389369933)) (lf 3375389)) (node (node (lf 127005875314855) (lf 9371909852132142661672) (lf 127005875314855) (lf 127005875314855)) (node (lf 179226167279687) (lf 1157536164975558678) (lf 179226167279687) (lf 179226167279687)) (node (lf 1941733) (lf 7305658333195195957270) (lf 1941733) (lf 1941733)) (lf 3473761)))) (node (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 9371846803936382615596) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 141301338292250) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 130851950936086) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1215997190170869775) (lf 8855220860888101011472) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 131404458746027) (lf 9372026953419035902006) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405666967695) (lf 1157554859760517188) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762365821102) (lf 108862791794726) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118209782161559) (lf 6862963500321660567580) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 9298239990318203011150) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 1062939679260966920) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105593)) (node (node (lf 105014031999119) (lf 8043735266125826129950) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564857) (lf 1157532865903755278) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 1062964970310696974) (lf 6375989279) (lf 6375989279)) (lf 3195179))) (node (node (node (lf 40133315338245) (lf 3539325) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816082665643) (lf 7379517380278345973806) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486237360290627659) (lf 909817295487451172) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040943819) (lf 130852219371546) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600770206283894702214) (lf 9371873810140984098832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288670225) (lf 9371873833230728282170) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092016033906830) (lf 115462278225994) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 8707755008982864412714) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972865490711134356) (lf 9371864809538799108124) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819325099) (lf 9298276037806919712880) (lf 12819325099) (lf 12819325099)) (node (lf 16711885013) (lf 11408850952) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 29140078370853) (lf 9150368779262130241576) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 1157509776561881108) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 8781388850795878055956) (lf 729169) (lf 729169)) (lf 3547567))) (node (node (node (lf 10403045515) (lf 5756068777307456864272) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292645) (lf 9298077843139431333934) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 909818394999078950) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 93469494558756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944596496389) (lf 8043492068447412797464) (lf 15944596496389) (lf 15944596496389)) (node (lf 1491124) (lf 8855365006862502707272) (lf 1491124) (lf 1491124)) (node (lf 14027399313) (lf 1157555961688080488) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070709319761976) (lf 8707908145663846449220) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 120409073901723) (lf 9371702681051725103134) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 141298250317832) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1071986461069115400) (lf 120410684874907) (lf 120410684874907)) (lf 3490065)) (node (node (lf 1026919682362613892) (lf 7822320299542938452008) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377247941) (lf 17248190484) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445732885817342951584) (lf 111060607123476) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293515))) (node (node (node (lf 13758734481) (lf 9371648630159615164432) (lf 13758734481) (lf 13758734481)) (node (lf 1433647) (lf 9371765743541136310324) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 115460130742314) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574767) (lf 1044950573277577252) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519273109) (lf 9371864807339775852568) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1499191) (lf 9298086866831360507980) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 9932275720) (lf 14295916741) (lf 14295916741)) (node (lf 14020102025498287898684) (lf 127556905664586) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 103914386186389) (lf 7896044219945569435678) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325103) (lf 130852689133576) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 90169483231246) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 127005338427527) (lf 9371927866530652176424) (lf 127005338427527) (lf 127005338427527)) (node (lf 113812943986823) (lf 1062938032812687382) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876133) (lf 7231889371298733047830) (lf 1876133) (lf 1876133)) (lf 3178857))))) (node (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 1035927981128999046) (lf 9372080988917983051816) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393151111) (lf 738678859909857306) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 8707745990788493377558) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479498884) (lf 7600770206279531741200) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 34637770711055) (lf 8855337975369133785142) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 1071950180607967274) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740299874350) (lf 127554355527716) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 47830836387863) (lf 9372062965723380514840) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292327) (lf 9298140910026889052236) (lf 12819292327) (lf 12819292327)) (node (lf 14295802005) (lf 1071939182068416520) (lf 14295802005) (lf 14295802005)) (node (lf 8523735103) (lf 15570976872) (lf 8523735103) (lf 8523735103))) (node (node (lf 1302559) (lf 9371783745845017919518) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 1157506477624295438) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 7231889366900686536718) (lf 14832803997) (lf 14832803997)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957412) (lf 8855364991469339918380) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035271) (lf 1157555956453589018) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 91269800181786) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96216999387271) (lf 7896044212248988041232) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 8855337977568157040698) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 909835987185123398) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856946257) (lf 8707908129171172032550) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963857191877664902) (lf 9371765730346996776988) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622745) (lf 9372081013107238862932) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 115459861299208) (lf 8120901719) (lf 8120901719)) (lf 3219847)) (node (node (lf 8191210140627843072142) (lf 9371927861033094037534) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548465) (lf 115459526606862) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 129751902421006) (lf 14967070879) (lf 14967070879)) (lf 3457325))) (node (node (node (lf 40133852274697) (lf 900827138461597726) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167055019) (lf 8043618181331607306286) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509478091) (lf 1157554857613033508) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 8560036937906308562980) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 6198808653873847435288) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 9371927876426256826426) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 1071967772794011722) (lf 7583965257) (lf 7583965257)) (node (lf 16711852213) (lf 14094254122) (lf 16711852213) (lf 16711852213))) (node (node (lf 32437673631771) (lf 9372026939125384740892) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 88520619204628) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 13288128520) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 1315079681447600132) (lf 7896026211044618059816) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1459212463857270853) (lf 765700457271476244) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 91269397528596) (lf 2105567) (lf 2105567)) (lf 3342661))) (node (node (node (lf 13624500363) (lf 7379382255796850196496) (lf 13624500363) (lf 13624500363)) (node (lf 12684992683) (lf 9150512897748741242926) (lf 12684992683) (lf 12684992683)) (node (lf 114912724082885) (lf 1157554857747251238) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 8781532974780047196196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10182836931263069331460) (lf 8043537104443686584344) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11363464596172608667668) (lf 9371909869724328706120) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119860996235458) (lf 17248927854) (lf 119860996235458) (lf 119860996235458)) (node (lf 1040509) (lf 14094483526) (lf 1040509) (lf 1040509))) (node (node (lf 981886983818403978) (lf 8043564129339985739806) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091037) (lf 107762944606216) (lf 16980091037) (lf 16980091037)) (node (lf 990912328639266970) (lf 8707529813608332689422) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463)) (node (node (lf 161631296618535) (lf 8855355982071061905448) (lf 161631296618535) (lf 161631296618535)) (node (lf 8412634141899923931268) (lf 1157516373765963798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547)) (lf 3359055)))) (node (node (node (node (lf 106661890015364) (lf 3285391) (lf 106661890015364) (lf 106661890015364)) (node (lf 57727112241189) (lf 9371765739143089799212) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 882794047985975322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 108861718052886) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453683332) (lf 7379454313390888255504) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 131403519221931) (lf 8855364996966898057270) (lf 131403519221931) (lf 131403519221931)) (node (lf 61029271330831) (lf 891820489163980868) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735727) (lf 93469628776486) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252047977422454807) (lf 6862900449926877265948) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 855785096552431766) (lf 9298276018015710412876) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748119) (lf 747687700647411720) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105473) (lf 129757942218856) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431771) (lf 8043699237328807100446) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 738678859104550926) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 8781532962685419290638) (lf 6376087639) (lf 6376087639)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 9298140892434703007788) (lf 1400875) (lf 1400875)) (node (lf 972891882211819716) (lf 1157516374705487908) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8855486620552901755048) (lf 945864783734292506) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198713999) (lf 7896107262643771342864) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 8043699252721969889338) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 1157552660871446598) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 130853024677926) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 8043618171436002656284) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9372081014206750490710) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 11140382728) (lf 8120901705) (lf 8120901705)) (lf 3285391)) (node (node (lf 270361) (lf 6420241649148895789096) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 1157554856136638478) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 82473304375316) (lf 17114587343) (lf 17114587343)) (lf 3522871))) (node (node (node (lf 9740205143287027277828) (lf 981891933633462330) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1053937981860438154) (lf 9371783754641110941742) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129207314800843) (lf 17248321572) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868428) (lf 7231889378995314442276) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82209907429036952849072136) (lf 9371648634557661675544) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686381) (lf 9298276008120105762874) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 141302815146088) (lf 14027448521) (lf 14027448521)) (node (lf 138555109966004) (lf 130853293113386) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 1270046982769180699) (lf 6715371534432717832222) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094009373) (lf 141296773742600) (lf 4094009373) (lf 4094009373)) (node (lf 6107521051) (lf 127557442535432) (lf 6107521051) (lf 6107521051)) (lf 3211535)) (node (node (lf 99517145063557) (lf 7379535391378320605224) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463857246212) (lf 115459526656020) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105565) (lf 7453367392674450538516) (lf 2105565) (lf 2105565)) (lf 3293511))) (node (node (node (lf 13758603403) (lf 9371630615761105649680) (lf 13758603403) (lf 13758603403)) (node (lf 130304007577765) (lf 9298140893534214635566) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 17248337958) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 8707755005684329529380) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516071190661) (lf 7600842268271616311320) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685058213) (lf 9371927884122838220872) (lf 12685058213) (lf 12685058213)) (node (lf 12544200349672429617172) (lf 1062927584632881160) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1024059) (lf 129755660517446) (lf 1024059) (lf 1024059))) (node (node (lf 51129237069845) (lf 8043591150937750011934) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 111061479538696) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 945838394649526286) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 96218610196615) (lf 8855364989270316662824) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 891801246972297238) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 7231862349700968775702) (lf 1908965) (lf 1908965)) (lf 3318163)))) (node (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 8855274919476792344620) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 909815645750247450) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 8707908120375079010326) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789811215) (lf 7379481334988652527632) (lf 43432789811215) (lf 43432789811215)) (node (lf 96218744414351) (lf 9371909859828724056118) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300559) (lf 115461875572804) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 8707745999584586399782) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 100615985504407) (lf 6420223628153316507676) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825541145) (lf 9298140911126400680014) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 909817289648668680) (lf 118211661586583) (lf 118211661586583)) (lf 1056881)) (node (node (lf 86441664369572614550765582) (lf 8043708244528061857822) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056825) (lf 765700456868823054) (lf 1056825) (lf 1056825)) (node (lf 6376054863) (lf 945866981952274446) (lf 6376054863) (lf 6376054863)) (lf 3326247))) (node (node (node (lf 891803995751956615) (lf 3416479) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 163830319906859) (lf 9372062976718496792620) (lf 163830319906859) (lf 163830319906859)) (node (lf 1044953874766045380) (lf 1157532867380150308) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040960235) (lf 8707908122574102265882) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198697607) (lf 8855355968876922372112) (lf 113811198697607) (lf 113811198697607)) (node (lf 7583703087) (lf 8043708259921224646714) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 1157555959406379078) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074417) (lf 107763548586026) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84628054252200188107210760) (lf 9371783744745506291740) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107371) (lf 9298276025712291807322) (lf 12685107371) (lf 12685107371)) (node (lf 16711885015) (lf 1044928579017981960) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 1319065) (lf 7600842277067709333544) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 17248141326) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 6272631656766815633428) (lf 778321) (lf 778321)) (lf 3473729))) (node (node (node (lf 1269899) (lf 1144046259834699888) (lf 1269899) (lf 1269899)) (node (lf 59926403964965) (lf 9371846805035894243374) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 1157532867514368038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873069) (lf 8560054952304818077732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114910844559503) (lf 7379409281792660979736) (lf 114910844559503) (lf 114910844559503)) (node (lf 8855234388183685070992) (lf 8855355999663247949896) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 1720481) (lf 16174948557) (lf 16174948557)) (node (lf 1135043460841767092) (lf 111063828348996) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 120407194837147) (lf 8043537107742221467678) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 141297310679048) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 1062977062656868360) (lf 122610245066955) (lf 122610245066955)) (lf 3408145)) (node (node (lf 125906229502117) (lf 9297996775047603634216) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 1071945231933227028) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777825) (lf 945864783331639316) (lf 1777825) (lf 1777825)) (lf 3195211))) (node (node (node (lf 13758505093) (lf 6862891436130552741904) (lf 13758505093) (lf 13758505093)) (node (lf 15906218149) (lf 9372026949020989390894) (lf 15906218149) (lf 15906218149)) (node (lf 15906480331) (lf 1157533967294447658) (lf 15906480331) (lf 15906480331)) (node (lf 9298240007367613317292) (lf 8560199067492894195748) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136283269) (lf 7600959361861928157208) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482917) (lf 9372062992111659581512) (lf 1482917) (lf 1482917)) (node (lf 121510330785989) (lf 882786895388639240) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523571259) (lf 14094516298) (lf 8523571259) (lf 8523571259))) (node (node (lf 10478164998020239958042) (lf 7379535385880762466334) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228243487) (lf 141302814277640) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 7231862345302922264590) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 127004935774343) (lf 8855419032465845207080) (lf 127004935774343) (lf 127004935774343)) (node (lf 179226167328839) (lf 115459526672406) (lf 179226167328839) (lf 179226167328839)) (node (lf 15906676933) (lf 8560036930209727168534) (lf 15906676933) (lf 15906676933)) (lf 3490145)))) (node (node (node (node (lf 1220741) (lf 3506545) (lf 1220741) (lf 1220741)) (node (lf 128104984289447) (lf 7600977387255553949740) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485861384) (lf 1044923634571608090) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 7231862351899992031258) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1216014782356914191) (lf 9371729694952907980816) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 131403384971407) (lf 9372062982216054931510) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609439695047) (lf 1071964474259128388) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762097385646) (lf 8781559997477323096102) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615985488007) (lf 9297933718055750565916) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639145) (lf 9372026966613175435342) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176150) (lf 1071946878649925640) (lf 999917878962176150) (lf 999917878962176150)) (lf 2105585)) (node (node (lf 7010483411371519295630) (lf 8043744273325080887326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564849) (lf 891801246435426318) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 1071972169565454350) (lf 8523603999) (lf 8523603999)) (lf 3244331))) (node (node (node (lf 22541666164741) (lf 3383707) (lf 22541666164741) (lf 22541666164741)) (node (lf 129204361732267) (lf 7600878309163263246382) (lf 129204361732267) (lf 129204361732267)) (node (lf 181424653697099) (lf 1157536165915082788) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040943787) (lf 6272640672762163413028) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842263877932630150) (lf 9371909838938003128336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703081) (lf 8043735281518988918842) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 141301338685514) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464106941382832) (lf 108863060230186) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7969822190145161576596) (lf 8855419025868775440412) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325083) (lf 9372063014101892137072) (lf 12819325083) (lf 12819325083)) (node (lf 14564368537) (lf 909834881834975240) (lf 14564368537) (lf 14564368537)) (lf 3514795)) (node (node (lf 10773132750418941878276) (lf 9371729708147047514152) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1663171) (lf 738678859507204116) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 90169885884436) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178821))) (node (node (node (lf 11476787339) (lf 5829855753602429288464) (lf 11476787339) (lf 11476787339)) (node (lf 11879686315) (lf 9371864819434403758126) (lf 11879686315) (lf 11879686315)) (node (lf 59928820162635) (lf 1157536166049300518) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057823949) (lf 7305793448880598712356) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004497941) (lf 6346436649659320827928) (lf 29139004497941) (lf 29139004497941)) (node (lf 1523892) (lf 9150512912042392404040) (lf 1523892) (lf 1523892)) (node (lf 16174948497) (lf 17248878696) (lf 16174948497) (lf 16174948497)) (node (lf 16712016089) (lf 127556503011396) (lf 16712016089) (lf 16712016089))) (node (node (lf 120409073868939) (lf 6862963501421172195358) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685058205) (lf 91270269943816) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867210) (lf 15838576648) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522833)) (node (node (lf 1026919682631049348) (lf 8043681228427855724584) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747289221) (lf 725164212468531222) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1062964970713350164) (lf 1892581) (lf 1892581)) (lf 3342667))) (node (node (node (lf 11611119749) (lf 6198817656675055681552) (lf 11611119749) (lf 11611119749)) (node (lf 26941189316623) (lf 8043618184630142189620) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 141301338423338) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 1062964971787092004) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954862087250813060) (lf 7896134288639582126104) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437260579666835849238) (lf 9371873843126332932172) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 117112149942421) (lf 738672804676943880) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980484317) (lf 129755928952906) (lf 16980484317) (lf 16980484317))) (node (node (lf 14832345243) (lf 8043618172535514284062) (lf 14832345243) (lf 14832345243)) (node (lf 12819325087) (lf 141303216979976) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 7231871352502177021966) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 127005875298439) (lf 9298239969427482083368) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023060679) (lf 1157554856673509398) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 8781415873493153955862) (lf 15369543845) (lf 15369543845)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p34985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x290283bc5750e1e0eac1d181ad06a61bf441d873f0efa05dc0a2907586860b822c7c71d0e361b3c3668719153e2a8438785d50b9e171c06d8f6b01e603d42af88f1124e2a640d7853106a640742c78591152e2a4c1fc851aa0e7183c06d87190e3a2a7c38d8aa10e1e283c1a886cd0d9e03cc07a88f1124e06bc18d85310af21b740bc8fcf10491a7e1e886cc8d3b1a7c2f2869c94831c6438f8a9d0bb2171c1da83a30cf20ab425c8a410cfe2a4a838c34105c141be2ea83b70762050a836c063001d41ae2fe8f5aa0af01740b44f958e3e1c6c31b866c8f3f415c7ca879ea0d3181c20950678332058a832c5d90baa008c21b50638002014c390874590621d12830c00520bf01cc0b14f958e3e1c6c7ca85e50cda33927cac71f0e321a5c31b8ce48f2f1e5c7ca83f4a0ab0ed41d18035005e0a9a79fc3c11e7d1e7e82a90570f3e338a82ec5170825416601984128f3f1c7c38d8c890cee095411b879b0e461e143cf90591941416e02e800ea0b31c7438d86cd09fa33523cfc71f0e3619dc12a871d0d9e0b8c7ad879f1895415e38f87190bbe178434b85f519c5415682b85f520a9415e38f8719198a338c31f86970d3a181c14f8cb3090e2eba82ac71f0e3618ec336458f8ade163c80e505385960724819505185960724111491fa0a20d241a2891ea0a324741a8893488270ef4209504789aa411a80ed01d02f1401e803822aa04b171c38c9024a09f133c0079027077610ba826c3a30b8e06920acc159001d412e18f832505b941160da85812089401e165900704514126193832105b9234e04c809711a5411e1e8842ea08b168c2ee50438502079c78d8fb0a0570eec26785a3207640ac2ee84450a760faa360c71f09b61b02820c1ef044540fe30e86210bd540f638f86c0a07715ec2be83ea97832f045df83b8a073111425a48d991b2025447747b38f660e6281bc37d07060b8281ac6a50d091e8e3d18f9507e540ae267902b0bb9258e81a8099012e258a81ac989012a2942819c223045a1814104503187760fa2817c1c9045940b60bf85dca057108c25a5029888a0222813c3bd07fa003a812c4b5097618f434c502380ae021a810c7410ff5407e39d8826a03b16fc3bb88370fe13fe67fc81708f4b20dc3d2501b8bde0faa80cc63d0bd5405e41b87e88fef1cfc3fb85be8fcb153c39747a986a215d4326825b08ca1ea43fc87e48ec720cc3b15015845600d421a50138a821b92808c52b0ae613bc3f487eb0e721cec41287790dba0e4c0bc500f8be20fa2806c29504a5402e30585eaa0130c1c17050078bfa077a802c35705bd400e0db8fe30baa0ee2314c6290d9940061ad86d49fff0d7416583b89ffb17e42ff847e827706dc09d4ffb8a7613541e884369ff31df41cc873f0f712f165e18bc507713fde0d981b711a13fd66288c5307713fce1e084fd09cd3f063938fc09fe30be416f4fef87a617aa7f6c53f1fc53fae22e843e9fd30bd407c4f55887e3d5411c4fe78c1217aa7f2c2f705b9150e0db854302813f8e0db81409fc30df41a1419f83660dfc0cf474f8e9e20cc3eb4fdf8c0e17aa7eec63f0bd53f461a98fd09fb720843a84fd9863a0c3a7ebc3bf0c82116a7eac2fd05c13f4e28084e68fb70f043ed440b877a102a7dec2fd1f793f463898579073205e43d98fcf906e1dda7e6c399103620743db4fcb84ee077a3edc4ff09cd1cbe0a987730e5e1f6c2214fc9877610942054fc780b2098c0434fc58bfa17aa402c83110093f0e1408f611f831e7411b4fbf85f6077a7dec33105c11d9640787649f771c7c38d8719164619f458e4fb985060a245cc49d58e3e1c744ea89cf0c22274a7c5cf8b07e53ede3f787ce9f6b3da42214fb39f4608ea394c72900013ec6140823a9f5f3e1c1f94fad83ce3eae0e28fa99eda1e3a3b8cf670ee13e9e02a8f7296531c7c38e8b288e6f1cdc3d14fa58e6e1f1a7d1c7a11f4300047cfc7330e613e762218f5504753e6e7a383f29f331cdc3cb4f978f2e0fdc7cac7370fa13e4e419874e9f23145c019812c9f1f084c5c14f8d8e3e1c74315862d082a082c1f981e71f171f3c3f787949f1300940074f8788362e0a54dc71f0e3a185430b8a9a9653185430b8b288fb320843ec479f803a071a395c79f03861cac3c44f858e6e1e327c1c3bf004611c41f54f81838e3dfe7b6879a9efb0954798c0011e62071a7bdc0f7001d3de614481ea9eef339c2428cba9eeb105c1f94f738046003a7b8c5df0e3e1c742ec85d50c0610bc31a4f6f89fa1b327b6c8310f093dae38e871b0a021b327b4c0010fb23d9e41087289ecb015405f4f63830a023a7b0cf1903cd3d7e00e81c29ebb01547a74f5b8e3a1c6c17b86ce9eb33d4c2214f5788c200742208f439e860f2a7aac7a11ea71fbc3ee4f51987e083c6614f4f805e003a79dc7270f223cec1704f4d890a3d2e2218f4987ee3d1e79287d69e8b11041e78f438faa3d0641887be9e7f13f41f54f3d84aa08da79dc2fd03d53ce6015800e9e6f083479ac1c51e670004798c78510621c82797c055001d3cb623083ce9e5707ac78d823a9e531c7438d86ce9e4f0b643674f2590661f2a791c8210f3d17a62f48f218a2e13a278fc64b0c9a2cca78ecf1303d63c6e3ce8f1990661e4278bc48507ed2fae601828317d53c5638f871905321a62789c2830475) (ReplayFast.packedGroup 6 0x3f8c06d84ef078611fc217805b010600cc0074c578e321c7454f871f153a1b5c4e6861302ea336c391c5ef0e4d1b5e0ba8719109a1c7438d85d90baa0edc1da83b1210e1c8c3078437086a08b411583d107a60f5401a8a950dae0bec5ea814311e2038462b4723a10e05d466d86210e461c9e38e871b0d991c8e0ba908719b6188430e820b08ba15b420a8719109a17642ea85cf076e0ec427583d1208e327423f80170792016c3df87c10e461c9c3c78747211e42945ea81430a1223c409885eb17fe111c82e50a58e322134851c01f001d423e2b6841502ea1c64017803507fa01445d78c67152602640f2508782ea1c6438f8a9d0e362a842ec85d50b9e19248438a0f00fa2294847847f086e10bc02d8083010a183c4939095213f1c6438e8a9f109a149c54b8401001d425638d871915420d4c2bc871f153a132c16081b10e3a2a7c38783b72129425e38d871915420d4c2bc871f153a132c16081b10e3a2a7c38783b70a56425636e8825104e1ce439d87770eb21fcc0bb80cd0b7e05140c68093209a25d2847c7190e3e2a7438d8aa10c92283c843871d153e1c3c2ea83b707620f0c1e88a950a5615c484a860f0dba209439c87e909de036c0a188f101c2423a84ac71b0e322a841e8871d07a61c7c54e8649141e0ed41d89095045915b60ba87190e3a2a7c38f8a9d0e362a842ec85d5076a0ec42b6860f0c2627345bd8437045a192432385ff141e2a340e483d10dad42560e486d698af249c037800e8adb1c6438e8a9f0e3e2a7438d8aa1213e19243238a0f151a421c851909500fa0214452892703620b042bc83530ada1d5c39c877702ee05e462b8531212e23c2843c7190e3e2a7438d8aa10c8e2a343248a0f0e3a2a7c42685d5076e0ec418c831b062a27344788a7d20a2050c7f180ef0062421a851c71d0e362ddc850c5ef0d9915b603e88a5036215b284fc17516f542761fa909b879a42667a087c8a12f05d438c871f153a1c6c550884d0bb217541db83b102863f8c2178b7b01e200cc3248647001e283c0388a8ca12b05d438c871f153a1c6c55083d1151a191c5bd4c57828a1c6438e8a9f0e3e2a7438d8aa10e1e173c1db83ab01b6061449386dd210a209c32486470e76283c546875900fa2294160856d899603420bac5f502ea1c6438e8a9f0e3e1c6c2ea85cf0cda315c2b6852b0a5e14c454a8a8b11e20f4428480f30d9d42362a78cbe8adb423406d86450e321c6c550870f0ada249c0d6857906a6424637e883b0e7e1df40bc456da11a1c7c38d81750cda19bc2b686450e321c7454f8a9d0e1e424436e88270e76206403e88a521270b0426586aca1230c6c18a88f101d629f2846c71f0e3605d4336866f0e324234847c085124d42362b686450e321c7454f871b15421c3c2ea83b707624214845c31b211542161a985790dba1bf44129083906e20d262bc71f0e3605d4336866f0ada191438c871d153e2a743878c57139a0c6415f908521061b72842d08501b61c6438e8a9f0baa0edc1d885312117050c478508780e2003a842c7190e3a2a7c62b89cd063215b43879085210e1b72844c0f30285421e387871b0e322a8438e8a9f0ada315c4e6831921022a5438f81750cda21342ec85d50a4e14bc54b8a8b07a217ac1ff842ea10b1c6438f8a9d057e1c6c0ba866d0cde15b4322870f2107209c39d88190d5a132c03e88a4a10314ac2b886dd09da405c412507d803a41f41e7507f85c61b3a1e3c3c7003a41f63e38f85038d315e38f871b02ea19b422e866f04aa15b438c884d0e3a0ed41d883ab0746082c36686cf0bd63dac27584fd05c607243c68605189e315c5e281c120f73ea40f44c57803206fc3c2878b0e461ccc3c787c5079e07a462b478d988a326c5e980190f1a06fa83cc78b1f4b1fbc3e2478d8f1a3e941e74a418c3a17aa2b6c1750e321c7454f871f153a213438d85d90baa183c3098611139a2a2c2fa866f0cda1b342b683d10859163e35480930cf20ab22b6c71d0e360ed41d885eb0d9e182c0e4822482eb1c6438e8a9f0e3e2a741da83b120d605d43078613045a27320bad06b02ea178438e871b0c761b342f287190c72191438f85d50b9e2904315856d0a1211f433b858f151915b61d583a309fa0b841a181450e321c7454f871b15421c3c2ec85d5076e0ec40a1842f11e206bc18d85310dba209441387390e761ddc41a88190ada056c4938a998af20d4c0bb456d8e321c7c54e871b154221343878a9909d215b41fc86fd15260e5425f86ac94830ec42f0871d0e361b3438c85d90baa0edc1da8ccf09fa050c116843716ee2904478417582ea41ce2f0871d0e362a1617d86ce82eb1c7438d81750bc21b3a0bac5e10e3a1c6c366801f0c7218ec38d87191542173c2e383ab074603cc07a88f102ea0d0c2b28a850de22a620bac7190e3a2a7c298831b01b606bc38d8aa1124e15e41a9814502ea1ddc39c876b02721fc438f8a9d109a1c3c2ec83b7076a015c00790730cba2a3404484c301b216fc05480a520ef2a4c2ce8974a0e7178438f871b0e3217642ea83b5076219dc839847d086e08b4520ca8b009627322c7c7190e3e2a74261871b154215d438e8a9f0e1e173c1db83ab0b1e41dc4938079030a22940d882c105c2056c0aa906f153225d447885950a6216fc3fa873d0eb6206c06686a90126)) (q (ReplayFast.packedGroup 6 0xb72507ca8d047e1c6442a8f2f141d2a363af8031005a283a3afc52b16f641ac6238719076a0ec43af4a0f814a183c38f8719161a17641da83b701b222ec160870f09961ab440c873b104e1c7458883b107560e8c80188fd0a620c6c36e475f8446319c10689ea847f08fc052860f0a561c7438c8b110e362c4c38f8b0d0e1e17541db83b1003e2dec5a281430c9223f45128531063601d436e88bb105e0b0426580d106d31d043af423f814a183c38e871916221c6c589871f161a1c3c2ea83b70762007c0a188fd0a620c6c11f88bb00ea01cc512893d0c92421211fc71d0e322c441db83b10baa007c0a188fd063614c40d780a5076a41ac1b489eb04461814307871b16261c7c58682c10996011c56d8621141e289403f893d06a60eac29583b520d609ec052860f0e32215438e8b110e1e1b742f58827047e090c39d8a5f156a1ed41b58398941f1c3c32486ad1032264e39d88270db90da638e820b014a1c7c0119086814b1c7438c8b110e3e2c345078a7d13d6184c052906500ea2b6c5bb804911750296052871d0e322c4438f8b0d14fa27ac3098bd320d631142958a0f0c6a2154007906f11fa0da45fd813116ed0da60188368814b41ac38e871916221c7c5868a7d13d6184c622852b141e18d442a801f001e02940a2899306d331941068b76814b41ac2958a0f0c6a1c6442a83ab076a007c00780db0e3a2c4438f8b0d14fa27ac3098b49057e0c6413d871b16261c3c2e383b7074630840bd8341127a022455a816106a63fe41b480a50156047c0d349938e3a1c64588871f161a29f44f586131842171c1db83a3006200b45fd81a3175606244c94a8b808a2dda53ed06b076a0ec41164a0fa0d614ac38c871d16221c6c589871f161a0ed41d88a250c92336c309822d13d527362fe81dc92eb00ac06c49278bb20edc1da8091011e015406c48f18c7e3c52452c5d90baa0ed41d89014909b00d411548398be61c7c38e8605043a18b241ac3cb20f2070a3f4c71d0e3617d4367478d8eee20dc3b5452b8e361c7c339826b04ee1c7438c83b507621e3411689eb0bea19b431c86cf0a56015c3f4478d8e361c7c339826b0c8a1c64586870f0bb2171c1da83a30c1e17b43368f950c721e3449e8079117606c416084cb0d5a207c39f875d019a024c15684b91037297c04c8afe8f1b1c6438d8b130e1e173c2e383ab074606b42bc83530dfa20ec39f877d02ee05141a18565156a052c584452b8e361c7c33986450e3a1c645888b13161a1c3c18c82bf0c2614ac03c893d0af20d4c84286fd0b7a20e435686778e7a206a295c71d0e322c4438f8b0d0c260afc18c86770c8a1c3c2ea83b7076222ec04484cb0d5a206439d88270dba14ac2988b010f1a23f240bc02d01b11fa638c871b1626173c2e383ab07460d0c2b28ab50de22c2233bc71b0e3e19cc322871d0e322c44589870f0baa0edc1d8807f003e24f433b814311fa14c418d90848cef1c7438c8b110e3e2c34307861120ca2b6a339c6770bc219ca31ac3b50756016413d46338c6a177c31947d38e3e1c6c2f2866f19c91d5e5b68b69082e2dda20fc6dd083e20ac40e87d28b1f09dc33742bb805208b20bac3b5076208aa055c58f0e321c7c54e871d153e02ac54586110a5e131c38d8aa10e1e17541db83b102ea17bc3678757141e0aec32483510d5a205c40c87390e7620d441386fd0dba15e418d892711e21e3607a81428eaf05d42f7871d0e361c7c055862b0d9e181431a8315876241420bac58f09d61c6438f8a9d0e3a2a7c0558a8b0c2214bc0ba871b1542336c3248647141e2a343ab807d010a2294493909506320c6c18a89cd11e229f40e480f30f191d5e38c871f153a1c6c55081750e3a2a7c0558a8b0c22336c3238a8d0c92283c2c7852f0baa0edc1d8850700fa02144528927211642522c7c719015621342c780230daf17ec1f4458f8e322a5439181750e321c6c550871f153a02ac545858f151a1c7454f8611076a0ec466d8649141e01f404288a5124e425c18c8315139a40bc53e458f8c8e0f1464e40ab8e3a1c6c2ec85d5015615b485084368adb1c7438d85fb0d9902ae2ec85d5015610d4307856d07861c6438f8a9d0dae2a34261871b1542191c2ba870f08ca1f843f187390e7a205c41c86ad072a1bf2055c56d07b20f0c0ba87190e3e2a7438d8aa10dae2a343238b4b098615d438e8a9f0e1e0ed41d883a3084a1fa466d8613139a08b4115860b041225d4232909f0fc21ce43ab87f1102e16fc05588a501160b0406682630b1d02ae38c85d9076e0ed406c80af015641da2b6c56d0baa17642178975152d15b62b685d50bb210bc3f487190e3e2a7438d8aa10dae2a3432381750b9e0edc1d88bd502861424478813117fe2a4e28b812a92eb1fa438c871f153a1c6c55086d7151a191c0ba85d9076e0ed402b8055209a308c06c8baf12ea22940c4809717fe2a4c1fc812c952f17542ec842f214a1fa638c871f153a1c6c55086d7151a191c0ba85c7076e0ed41d883ab074600bc0198401034e400c5ff8a9712ea041c47846d78e3e1c742ec85d50dae1fa41e88437210f3dc462bc5ef0c591fa638c871f153a1c7454f86d7139a184c18c856d02ea1c6c550884d0e1e17642ea85cf076e0ec454a852b0ae21b7441287390fd2315c3248a0f00fa229402288f10286) (q (ReplayFast.packedGroup 6 0x15e41a98fd1203a03245c15011a02a400c081871f0e32215c2e785c7076e003c02c805500ae016c808904d128e26ac80d80ab023a2cac2cd907720f1421e1428c6aa0f31c6c38c871f16820d4c2bc81ad07560e8c0bb87750e861dfc0c9836d06862b3280dc71b0e321c7c5a083530af206b42e785c706e641e40bb87750e861dfc0c98595203541e638c871f0b9e171c83bc1492037159459a50158baa0edc1d8801f028503ae075906ea0070ed41d883ab0746400a808c5cf076e0eac02b806f01e60612803c77710a93fe64168f158ff21dba648c2b70d592ffe62d8c77050632da5a5c06116952ad630a8ab4975f1c7c38c8609054a1a625b4ccaf1986121466e4b4b805a003a57fc11d1fc521561a981788eaf21543ab8c910836326a573c71d15fd03b638f871901da184457340ed8e3e1c640768af296930ed41d8902e9517184c5454b458b7e1db441487f296231cf43ad41158baa0ec408a8fe295ff1c6c2fa86cc953f1dfc0ca4815902a2a5641f877e950b009c1f54a5f804e406a40dc1390f1a05e2079c81b01e527ae02b904c847f2c0411f49398bde2c32035c06b001d03ce052871f0e3a1c642ec85d5076a0ec4079842f150a2a5442a8af315ee24e42fa87e905f608b47b589e50c26333a49cc5d50bb210bc4f58a850e3a1c6c1da83b114be24e242ac757083a215254ac0f3150a17542ec842f014a1c7c38e8719076a0ec45b48c911936106c5798af713d6184c64e89e515fe1fa2542c5d50bb210bc38f871d0e3617bc3198a85117527ae38f871b0e322be43238af281e703cc54f83bd152908fe38f871b0e3208fc4f58b40952b17bc3af871d0e361b3c3668a9505f603dc0078635124d2c3638e871b05f21b3a399c72709d60f343e287330f162b6e83f81c4953f0be43f44a97803a06fc83c83cc81e70ef43af80db014a1c7438d87190e1e17642ea8437152e2a7c0758adb12722c3417d80ef01e62c243238b4315f2252c5938611035a0f148084b0d8e3a1c6c38c86d101e2273458486470c962c0451c4b098e3e1c6c38c8b41047e2c0631a800e927317642ea84370e3e1c7438c893919b62cfc5798ae78c2e280256dc3b507621c7438d8a5e953f1c7438d83b507622a7c52fca5f04592a7e2ec85d5086e1c7438d87190a5624e43238b4315f2242415fca070c220afa54bc3bd0e3e1c6c2ec85c70bea19b47ca86390bca103c00f8f2f097124e62ec85d5086e1c7438c8cdb193a2dec20e80ed15ed1d7e05287190bb217541da83b1103624e454b8a9f086e03ac573875f006a08ac295864719b632745bd8c67042610744f2475f92722b9c0758a9f10362a5c05283b507622b6c3af8aff85f608b2573c5f515292b6e005881b153e24e40758a97014a0ed41d887e90ebe08b411581f720e63f1247ecca508c2332a3afc5d90baa10dc38c852b0ebe191c47e8cdb01db184c4f240eb8e3a1c6c07680eb0da12ad60248b76953f1c8c49c4a978e361c642ec85d5076e0ed41d88a97005e00cc06c8fe3118a24243918a9d8e361c6438e8b430e3e2d042ec85d5086e2be4308804716ed2a5e38d87190e3a2d0c38f8b410bb21754217872311fa2be254ac71d0e361b3c07a86cc93d7192c51c49399272206c38e871b13d6297e17d8a258bfa1b3a4f5c0090006022440bc71b0e321c745a1871f168217642ea83b7076a205c06c8a07005e029c0548613085e29ec34e8b230c6619fc66e49399036000c05282f9127203e249ec30f05b908fe38f8719047d24e648380030e3a1c6c2ec83b7076a0ec41d583a3200600cc015811b023203640558a8d0baa1764217871d0e320ec4803893915ee281446180490ead24e62ea85d9085e1c7c38c831112721d5c47e8a010092230249cc71f0e321c3c57989e512722b9c32386130a4e4212483c3b507620eac1d18031200523f630887571936215620c8cae8ebf1c7c38e85d50bb210bc319871915ee241c502804b0ead14ae38f871d0c661c6459f890514022bcc30b82bf80962dda11fc6470c9a28ca052c71f0e3a1c6c38c8b0d16262154295906b014a08fc3af8649144a18d42f782bf1036003c47e8f710c5923f640b80890e4717bc38e871b0e4603d436748bb8e3e1c742ec85d5076a0ec4111842f0c0a18aa40dc5070ad90afe54a80a50c1e41ac38e871916221c7c586870f0bb2171c1da83b1152e41bc47e81af0a621b74413873b0eb2206415f881711760b0426580cd0d56024c33c8223006a07bc25d881a857f2a5c05285ef20d614ac38c871f161a1c6c589875f0c92289431a83ab076a09ec38e83b1074618b42f286050c021b3c15f830f05b200ac1b8c2af04a50afe1d5906b0e3a029438d871f0e322c344f582bf1622183c54a870f20de23f429886dd104e1cec3da81af0a560ed4589875f0c92289413d85cf076e02ac170823d0682297c0c28371127a0d4c1cc4a97a0d614ac38c871f161a1c6c589875f0c92289431a823f10aa003a54ad06b0a561c6438f8b0d0e362c4c3af8649144a18d411f8855152a003a40bc5d9076e0ed41d8881704450b961a682e50f571b743d5883710492a5638e8719162217541d8831b062223f405581191fc52a362f786ce941f41e40e2475f951a08fc835852b0e3221542e783b707561d7c507830b001e18d402b8055124e0614826812501d6) (ReplayFast.packedGroup 6 0x3c00f834d00f61c6438f8857001e122c835807b0e321c7438f8b3f0192241418d85310e361c3c2ea85cf0b8e0edc1da83b10746008c188822d0c1e17bc36e86cd1176209441385090e721cec3bb87b506920b840aa8a930345055638c871f019224140d7871b168205140aa8a99128d0d2617287190e3a1c7c59f80c9120a0c6c0d7871b16821c3c16c81ed159a29dc1a4836b07320ad415988c100ea28ca188c02301921c7c38e85d90baa0c42245d06b069a01ec064871f0e32215c38e871b076a0ec436785ef001e4194116852a86ef251c2bc80df10aa1e3409a43518f6a0e621a6c3b700aa27aa172c07b0e3e1c6442b834d05ca003a1a6c71f01921c742ec85d5076a0ec4010802304460c462959065085e180c62b42e58e361c6438f8b410b9e171c1d583a300b2015c02d83430aca086656686f11669065e2f8862a8237183c36e407b8e321c7c42b800900f6032c017802b005a029c0548a77163e1a7408d8bf117ce300c5f5848517ea1904127807d08ad046e38c871f00f6032448280cb005e00b4015875e819717641db83b501b102d62f7862a81671c7c38c85d9204a1a7203dc2190e321c7c46080c9120a17641da83b105ca01ec5798047099202cc05a80cb04561d5c0f781f7204a0c42065c71f0e3a1c641da83b10c0218ac2f085f320821a6205acb4f16da1c7c38c85d90b8e12ec5bf848d163d02ce015802d0ebe2d5a03dc21902361c6438f88c100f61c7459f80c9120a0c6c29881af0e1e173c1db83b107562294307834d012600b405a8b1f0982065c53b80b3135616740658391057228cc8288a8101be1b744a38823030a1d0c0a28a9e81971c6438f80c9120a06bc06541978e321c7c0648905035e0ad4065c351019902d61a680930432229430787190e3e032448288c102361c7459f831b0a6206bc38780b5016e26ac53b8377056a0d4406680cb0b6e04c40cb877f0e86208c36e43518e321c7438f8b3f063614c438789930eb10d3638c871f01922414460821905ca17542ec842f114a187400480030b8e0ed41d883a301d60c4425a902508e207bc153808b04c6088a188c2190e321c7c460871d167e03244828531035e1c6c5a0870f163e0b9c53b869d01320ad45d98ba1019a122c242875b174a1cf423887f5014a15d42df42e78e3e1c641da83a303de0a9c157863f0d2d0b9600480030e3e1c6438e85c7076e0ed41d883a3006600bc01a81a70456088c4d586030be60c443158b2b204e041c58f80971715086638c871f1182002400180c9120a06bc5008045057a14ac10c873b0eb2034406584c101262c7c81380ea84330af402287190e3a1c7c59f831b0a6206bc2ec85d50eda1e6409b810305ca10d4307821903c21d7a172c00900061c7c38c85c7076e0e8c813802f163e2d3c0d380971355046e38c871f118201ec064890502360b9426284c10992029458f8af305ce28040228b5285cf000c00490270e361c742ea88a5208e1884366411b80f61c6438f80c9120a0ae4519811b16a50b9638c871f118201ec38e8b3f0192241418d8531076a0ec439f804514020b94835822282370ec41da87190e3e011450082e5044606ec0238af3114a183c38e8b3f063614c4387811b20a22a043d582e685cb1c7c38c85c7076e0e8c016803103de2e1c0d38a77012a26aa08dc71b0e321c7c5a085cf076e0ec41d58353069a0d244a38a81159a06148288155005a07bc4d58b87012a29da03dc7190e3a1c7c59f80c9120a0c6c298871b1682215c1d880db00f60e541a9834d06a2251c5408a3301ea021403c80a51182131439f8047008a2bcc50088a520a2072452f8621006a22ea03dc0db0e321c7438f8b3f0192241418d85310e362d0438783b7023616ec2bc8575128e02940bd808500f628cc46082b905ca41344d587230dba183c39f8047008a2bcc4528a008e7f06bc09c80d10eda20a43ac4723835e209c416873b0e7e1d643da876f019a0e640c8813485cb00bc01687231fa1046e38c871d0e3e2cfc0648905063614c4387811b005e00b47e8860f0dba036c38c871d0e3e2cfc0648905063614c40d7871b16821c3c41287390eee21544a3908105ca2c9407a8a809fa317642ea83b5076208ac21a852a8ebf1c7c38c85d50b8e0ec41d18523061e2cac08480aa8b3717642e780f31ed617d40c5c5fb08fd046e38c871f0b8e046c1d183b7034e26ac06d871d167e0324482831b0a6206bc38d8b410e1e1d7c2cd8b2b020e2e2c09a876b0eda1ce439d90070f6a251c0bd808500f62f8451988c103160ae41cc459b8e321c7c2e383a3076e069c4d580c9120a175429183118e3e1c642ec83b7076a101c2008b1f01b22bcc4608047012e2d3a08dc0db0e321c7438f8b3f0192241418d8531035e1c6c5a0870f0bb217542e383b7076a0ec40818031005600cc09a80d90ed61db446087390e761ddc3f087b50fe621544a3817b209a26ac07585bf0b2a16742cd8b35163e2cac25a84bb088a048c21c80a50156118c1b983c3073210bc15a8af30a5629dc3ab82230d2a17cc31540eb8e321c7c2ec83b5076e036446085d50b8e130426484c5163e2bcc05284b508e210ba064c71b0e321c7c5a0871d167e1c3c2ec83b7076a400c808906f022a046408d802b01d6036c4d580ab165603644a381ab06220dcc293859b1182)))) (q (q (ReplayFast.packedGroup 6 0xedc2ec85d5076a050457c88a5086a281c0178a8b01b22312035c7190e360214035906f1212000c00483b70bb217541da80f302822be421a8171005e036404441418e321c6c042906f121203cc1e1871d16860c6c034870f076e17641da861102822f4c0238131118a25d45fd40f38e361c641db85d90baa0ed421b8a9d15f223143ab802f01b101ae38c871b01e62a0c042871d1686216c03483b70bb217541da83b100d6050c21b890915f22a7430888c516ee03640258055140e08b40e7800e80d71c6438d808500d62be4034871b0e321c745a1861110b60edc2ec85d5076a0ec40a18b771212011c4628fa701b101ae38c871b01e62a0c042871d1686216c03483b70baa0ec40a18909004605c44938b49140e2a2c03588c482e3036c38e871b0d3d050626386110a5e107a079c0db0e3a1c6c83f40db810a1c6c38c85fb0bfa17d42f780db0d962a0c0b88a390c6a05044a5871b0e321c745a180690bb21754837890901be03cc5e9414182821c6c38c885b00f21eac46241718e321c6c06d86cb150617f42f785fb0e361c6438e8b430bb217541da83b1045a10dc50380ed057d036e2fe85ef0282036c0b842bf837a31120a0c71b0e321c745a18069076a0ec4832901515f2242411682be81b717bc2fe85fb0e361c6406d8141102e231206dc71b0e3217bc2fd85d90baa036a0b8c71b0e32216c00781710e361c6442d84e70b9e171c17dc05b00ae15920b8c5ef0bf61c6c38c871d168601a42ec85d5199e03ce308843715f1021638d871910b617642e780f3010a2c342fd85f508fe007c08ac05b001d0216042871b0e320edc2ec83b50762000c3c18115006a00bc11180d9118a05042f7873a822b1c6c38c85d90baa2c342fd85ef01b710b43ab8af8810b03cc38d871910b6007c038800f01e61d6c23b847100d21c6438d807d118a132c16080851296007c06d871d1686216c1da83ab022a242407d82fb01f1045621c81b10e361c644838115135a05c45918445167615bc2ca814902e61dd441f87ed0aa105c603484cb058206c438d8719076a0e8c0b880970b3a051c0668ad30eaa20fc3f384910cf219fc53d823d05510bee18d853105f61b2c39f827b008a011c3208a9d140e290457c475b8e321c6c079807d118a01c400f881b0f5905c60d880970b3a03343aa875b107e20743bf877b032a0e340b847ad92721eb240dc71d0e3617642e7827705f611fc28386d08f5b1c6c38c885b0f57003c0a080690e361c642ec85d5076a0ec41168435140e2ad457c41418e361c6438e8b4300d20edc2ea83b5076200d401982250282281c54589088f33095c62247838bfa3efa3bec57921211dde02b90a28edf145c093476d8bf61c7438d86cd07be003a245c5fb09151ce638d87190e722cba3afc4eb0d991d0e0d7831b0a6204d47fc86dc8e831fe43be473d8c0610da39dc71f0e3a180c316473982123012391c6410bd51ab638f871b0bbe179430586030c0e19bc6358c650d4a319a1bbc377128a24dc0a6891486ef0ddc4c38149158d16ee61386a5184116de1de8f208b37173c2e385648aeb1d043c145718e3e1c6c2fa863b0cdd14ae7e686ac87d301a438e871915a2184c4ec43778296051c4d342ff9816314c172c33504710866303869682ab1c6c38c8a7b14e21bc452740f78e3a1c6c2ec85d50b9e0f6421b850901ee2a3208dc4a30a4503d6270851e81d7138428440c980ce003a055c05f001d01ee2ff83e880db1c3c1da83b1023608b2034c71b0e321c7c5a0871d167e032448281af0a620c6c0348a8100da0ddc2e783b7075601ec075818480f71c6438f82ff00f6215c05540eb8e321c7c17f807b10ae0dca055c00f00de03ca036c71f0e32032448281551356041c595810300d22a0417f807b10ae17542e785c7076e0eac28f800f00aa015c02d806d128e166c0c2406d82d6037c07c8bbd03122e1a034c2ff0e321c7c0aa89ab00f61c7459f80c9120a0c6c298871b1682215c2ea85cf0b8e0edc1d580eb00d241ac007805500ae15c40c289470af20d4c29580e1164a01b40818107020a2cac055851f09c20b6410c406d8e321c7c1d580690b9e0edc17f807b10ae0b940078057030a251c02d81551356406c055830b05b22f840a38acc80d303ac17f807b0e321c7438f8b3f0192241418d8531035e1c6c5a0885701b60bd407a800f00aa15c409c876b0eda1ce439d87770eb221544a3806d00d201bc51988c1014a0ae426280d08ae31c7c38c85d9076e0ed41d8822d01b2280402288c081d70b9430288390c1e1c6438e871f167e0324482831b0a621c6c38782f90bde1b74366862b104a1ce43f08571084a0f4438d87190e3e2d04052857507860bfc03d88570bb2173c1db83b50756003c7d3805900ae0364075818501221194322827a8ae30b9441c860f05fe01ec38c871d0e3e2cfc0648905063614c438d8b4110ae1c3c2ec85cf076e0eac007805700b606144a390850c8a2c2423f80a48a5706bc40d40f58e361c6438f8b410af215c44a380f51649122e38e871b1edd0dce02b800e869320a43b643118bb20edc1da80af01b10bfe38c871d0e3e2cfc064890500420c6c298870f076a0ec4188822d0c1e1b74413873b0f6a208c3a187ad0bde3ca40aa89ab05ca07841a480ab020a0dcc17f415580f61c7c38c8857069a) (ReplayFast.packedGroup 6 0x3f0217fc5df0c02182417f8c1918be0cd411d879d10661e440f38f5b1ea10bfe2e785c70aca19e41d583a306861c7c38d823104761e843f787dd1856153c5238f9d08822b04562869508ba191c3cf4231866a30aa0ffcc8d04fa0eac1d183430efe179c2f285df0e3e1c6c3a886ad046219b4337845d04aa1d743ee87ef0f4208e43ac828305fe020c00781ff05c11ab62e785c70aca3064664833505061db462f87e70b7508c63a885cf0b8e15941d583a306861c7c2ec87f904622064141876d0b7612cc3f386ad1816207e2a78ac090331c7c38d8ce30eb6285456086491589205e2f385df00460f9a2ddc71b0e322adc55e86e9157508c638f875904620cd41418c231816181430587e70b7630542428a268ff30eac1da8771a0d609ea3a8c5e50bbe1c7c38d86090b3a1d44336866f01060eac1d183430efe179c1d8800f05c200ac18747519996173c1d583a306861c642e385650e361d44615854f158e1d563738ac48ea31804303827d0e3e1c6434e84810b9e17641d583a306861d543b8847f066a1d423b8c5cf0b8e159438d85d90baa205c216877110361fe46618ca9198a325420b8a110c9a2aaa3fcc8190ff1206e38d80a515661ba455748198e3e1c7440c854f15822b0c552864b0c22336a40cc7f318451dc62e785c70aca08c419a8c191846304423087710149205e2f385df0bb21754011843507cd1fe67aa82390f421fbc3ee84430a9e308c3a887f388c230423aac3ab076a1d5413d47ed8cf6227404b89688f6b282c33d8a088eff016c3bf47ad8e361d643d6477f9996015c3bf809300b210e42ce87b5191a0ed404983a3055a10e42e785c707560d0c2b287ed0fe6290c55b82850eb51fce21c85cf0b8e15941db8093209a12243ad897f0136291a3f6c71b0e321d64142848914d61bac53447e78bb2171c304860b09651f862458cbe8f6b016421c80550bb2171c2ce84b88f5b291c3748a4c8f5708ec79d879c8f2f105c1e5477f80aa2eda3b8ca130dee28823aec4390b9e171c2b28441087e1d6c3ae876d8d0219fc034475d8e3e055433d86f714911d6e2a78c268eb30cd461347558bbe3d6a3a8c48b18391d0e04b809912cd1cee5838b050c92288239cc0a50e3e1c6c57d867b143e192457e459d8bca17642e3859d0c0e12d2355ca5115c619f456e463592c622aa30ec189014600047b387508b3b1c7c38c83b507461a7434b8609054d1646342843f1ea620422b6c3c102d213a42d681a68ad70c24170837f024910ce26f82d501b110c621885d3086515461b387028a9b133481c452f89aa15f42ee451d8bee0f9a263c5f707d5130e29a85a9099e177225fc02b017512460d6834f02f1118e0008771029d107e1e08fd286d7016c22a434d99ba0a0c63243458f2e07a215fc29704a5065e38f871d0c0610940cb42b7803e08fe02c800e81ef180431640db88e2016c04440a7903e02163fc875c80d71c6c38c871d168601a4387808500d6183c06d906f121206bc18d85310dba209c41487591032029c06588c50582132c35580d10cf2011c0228af9140e187411f8b2305ce03da11fc5d90b8e0ff425d40a78e361c6438e8b43010a036c8378909063601ac307870f0a621b74413882910321d640d78069012605c446280a7015229ec59182b7097e19fc35541718582132c06640f78cfe29ea06dc06b0c1e036c042871b0e321c745a1870f076e17642ea85cf076a0ec40a1890902e203dc0818743047e10bc39d82bf0042088c18586cd0256145c28442bf8e321c6c484885b076e17542e783ab06e606144a580e1164e142428b800f069a049a11fc71b0e321c745a183b7076202142ea8143121214c418d806b0c1e1c3c36e81af02e2209c41487f3104a20dc3f083c309160afc11f83d1162601a4261871b0e32216c38783b70b9e171c1d58373030a252c2bb85bf08c610e42b08b3b0a9a307211fc71b0e32216c0b882bf0e1e01ac30783b7076202142ea814312121c745a180f702061d0c06d8b2707d603844a5806f0ed903de0b885d90baa08fc07b842f057f0f642b640f7847e05c438d87190e3a2d0c1db83b1010a17540a18909063601ac307870f0a621b7441388290f6a1fcc0d780db00d20ed439d80211e52088c36680f7057e1ce455082d903da2b4c53d82b706d60e641a38345129601fc51c42bf80d21c6c38c870f07f213845918b3b097e16442df856f0ad6252c0408b12847f05c438d87190e3a2d0c1db83b1010a17540a18909063601ac307870f0a621b7441388290fe606bc06d885b00d2173c1d5823f084a0afc1fc8b23097e1b3428484e11676003c2c880570b7e06142b7894a857f01ac11f8171084a1c6438d80850baa036c42d871d0b9e171c3668509001e0bec274423f82e21c6c38c871d16860edc1d880850baa050c484831b00d6183c38785310dba209c414881901b6216c034871f0bb2171c1d1842f091614747ad86cd07a22c4c261873915420c3c302862d03da29ec6488645047d05c638e83b100d6036c38f83b50c6618ac30280f39eb6088a035c0850e361c6438e8b4310b601a41db85d50b9e0ec41d5806b030a015c0798143121205c457c861116ee011c4628073001d05c638d8719076e021407983ab0b9e01ac0c2805710b60506832800e81e71c6438d808520de242438e8b4300d2)) (q (ReplayFast.packedGroup 6 0x171c1da83a30ac6157c1a08253055e128c3cf41ff81e6180c30380ef0efe179c1d883a30f5a336427484090a2e003c18782e105ba27f407985e709d20ffc4fa85e50efe101422d860301de177c5db8cdf1856332c0ff854f047a264c35287d293fb0ed41d881cf044927d6079860719cd1eb63bf85e5076a0e8c1a082530f5a0aba4f9d08d183927c638e871900d22ce430989fc93d7185457549d98e3e1c6c0348b330dd62b02079c0ef01e62eda342c3f70d0a20343e649d38de61b9c58b49cb8e3e1c6435549ab9f1607aa406c821101903ce66c85e70b9e171c4d584e509d227644f589d3068215942ef85e50e3e18343bf85e70e3a17541da83b1139602dc22b904701e618ca4e9c5e7135613a44ec860d07620e8c17089d3061d27be78c87c093d7179c4d584e913b218344e585e7135613a43bf85e5049e276430683b1074600ac18782dd20a2122c7b849d98efe179438f87190b9e171c14f869d04a612a41a0856493a700ac4e549ab8b8e1754291802b135618344e5c5e70efe003c1da83b11f4e00841118f709357179c3bf85c70baa148c015800f0a161c7c38c829f0d3a12044d58cba9387308466189ad8a9e110a4d5c0111271264e38f871d15d22cc430b89f6918b1c7c38e89ac914b07ac42bc0011f3e1e52413c61315511cc60158856878f0c2c09641ff8bce00bc3bf800f0c060edc2ec85d50b8e0e8c06281a30a2e139420683d9086d03be0778c8c83f71c7c38e871b104d03be0ff85d50b8e07ec398860b01de0c2c4d540ef8e62182c0fd81ff0efe179c5db802d001e03bc4c940ed8e3a1c6403480ed078e185457b47ab8f561b9c46240ef8baa171c291819901dd20fe28486cc8e6307ec39881ff076a0e8c15488a5176e1dfc2f385e5094600bc41f845a9377184c30a8a548ebb17942ef871f0e3632bc1fb87cb10661e7411a82550cde1d724d6ca731376185c52948a5876a0e8c39882a903f607fc3bf85e70baa171c1d888a5061e2edc0cc802b097e003c4d6851b1367405409349ad8aba4182452c1fb03fe17542e38bb7114a26ae291899399b225d62f3855d09d122960cc802b1149215e0cc812c8f571c7438c8069165a184c4fa41fb8e620eac1d1834310ae1eac6738c2b066a1c7c38e897505c207ec0fa8a4b1492184c4d949758c16183c38f871d05c207d41f4867d1592274c30b8823154d25a63b6871f0e322ae433e8abc928f1dfc2f385e5094600bc4a3845690af1eac3028cde8f570e8c39883ab0686215c6378c2b066a1eaa4a5c50b1271251e05f894580ee003a49cc3f7126f00043e588330e491cc60ff877f0bce17945db84a908b61cc42ae8cd8922b1c7c38e891515362a1c3098a888e63179c3bf84a90c121c7c38c869d04fa0ec41d583a306860b8417e830f0056003c63781eb0f2a1fbc39880110001249e61083351e55245638f871d1392272c30889c29213181c3008822920f1824300817483ff07fc64649058106003a452c5e70efe003c077c3b70baa0ec416e812501de050a0ffc1ff1995227652486eb14e9207e38d871914d629a43f3c6eb0dd23e722c8c9ef13e218444ed43c78e3a1c640768a0483ff07fc1e38bb7113a1f9c452860b0c0a337c7bb8ce7104624140fd82e10662207c67286a50b21241638f871d14ce29943088a50918b1c6c4f98b2915c92296305877f04fa22942e385d50a4600b406286050bce337c7bb8ce7104623140ae84e919b123167dd871f05c207d4462867d0dd62ae2462c71d0e3203b4590489d83fe0f1c5db85d90b8e0ed41d182a9113a180c259885707620e8c3bf88a5061e171c2ea85230e361c647bb8c05147e29ac5348a610dd2042c3cf8a6302ba2592452c02b0332031244ec3c7076a0e8c15488a50c1a00bc3bf85e7001e004444e87ad11830cc47d9489d913a1f763ee87ef0f420bfc11d480b8fae1a1c419880a914b0f1c42b489d8a8e20fc42dc4810885215e673828318dd21567cb81ea907f1dfc062815d0f3d0f1e1e3827d0c12180417f823b0f3a20cc3c88cdf18de20de7c781e6903333642458ca48f3f1dfc2f383b107460b84187802b0332003c3cf80bc878f0f1c665479f80e605821e3c71f0e321a7424086070b3a18043cf8819103e0f1c66f4827967a27fc30b8af0904717642ea8434878f33942ef871d0e3632ec66c86cd0d9e41ac24584eb05c6313c652825708c2105c1e3481f8bca177c38f871b0cda19bc22e82551ea9206630483310f591fe637b86f100d51eb63bf83b107460b840b48199061d1e7e30386090c0217942ef871f0e36151c22187d70fba05d441987ef0f961e843cf83310472095433787ad0eb91e7e300860902ea17942ef871f0e361e7c336866f08ba095417f8f548f5b3ebc65d479f8c020bfc11c875d07d2182438d86e718de3e3c4eb475d84aa177c66d8257188a1bbe01081da85ff1bd4377806a83ff07fc17f8c8c8ea316ec58c86eb162d0bfe66582ff07560e8c1a185e50bbe1c7c38d83b50ea219b4337845d04aa08dc3d087ef0fba10fc220875d0eb6153c15484850c1630523a8c2ff0b9e171c2b283ab07460d0c38f83b50ea2180c30582a902aa1eb46728cdf18561a9419a881e8ea30bfc2e785c70aca0eac1d183430bb212cc1188f770b751ab667184851965164638f871b0d0a164458e880b0c9a) (q (ReplayFast.packedGroup 6 0x7ec2fa83ef8d4a33921edc5e30bb2175421681f707b60fea18cc1e10f5a1d44033817519b2178c38f84e5063203b43d5879f10460fbc33d8f8f13c1208e27585e30b3a17642e38301097600ac007801107c2329420b87cfa1360fca112ccd90f5a178c0f085d50b8e08923e5c01d07991efe3a880670f5a178c2f0859d0bb217542e38fd708b2139c27484810976117427583dd0a16148c1fb802b0f92003c41880110f7e0f3c652475ba1320f2a3a8ccbb0f5a1d442fa88228ea317642ce85c709661eb42f181e10b9e0d042b2875109ce13a418c850b0f962da445e85cf0b8e159438e8cc90eb605d44e489930c2627aa3e5c1e107ee1f2c3e788330fde1f5c3ca89c30602082c0e881e90f8b0bf416e47518b9e171c2b289f30ea21f1445ec48519951d462e385d90b3a12cc38d871913a62c62391c3bf0e4516ee2dd87f90ea11f162ce8cd48f5f01a438f871b0f891d4638d87190ea11eb63d786410c7632ec3d68341104717642ce85c709661c7c38d8ce719be332c67284850d4a01a43e2cab90dd62c723d7ccd907821e423d6c0ef19b20f042f586410c761e7c2e785c70aca078438f81751856337c7c78ccb19ca153c35289f68f3f1674673411f80c60ed41d883a306820b840b48167061e047c0cc800f055e01fc125479181de17aa3c2c3b50762088a3bfc3bf0ebb17bc2f54753803a187236cc7ef0ea5167607785d90e321c7c31f86970b8e1a6414f84b5077e17ac2f780ef0e321c7c31f86970d3209f424088f118de32ec66f8591194a105c1f987cf0fde1e5441b4591878620621fdc5d90baa10d41f243d78fde1f141e7422587620e8c291830f09ca1b2c16e41d1876a0ec40e88224863317642ea83d7085907de2ec85d507a610b20facc8d19ce0a1430b414183921b3a077c1410efe179c1da83b101de18140fb81f5001e0b740e7822c838331dc641841718e503be0a083b5076203bc301822a81df070466c80ef01261dfc2f385e50bb2171c25d83190b2203cc4ff89bb05c20bf41fd459181de070418c85c70bb2024c25d8cd90efe179c2f286d901de070418c88e90b8e176404984bb0e360e8c1da82af14d21c6453583ab068616421bac99b012a22f218cc1c10efe1794077809307460ed415782530bbe1c7438d8f2701de024c3bf85e503820e8c1da82af049e05041d8905105b907064838141863205040e0860319bd07060e08cd901de024c3bf85e70bca17642e383750976167436cc9ff0b8e1764077809309760ed41d182a711d203cc30bcccb103e32322cec0ef03820dd447485c70bb2024c25d83b507460a9c38d871907560d0c17082fd07f629ac53485918dd6290a1fdc0ef11d226f40f5879110661e742c883ab07460d0c1fd8759066a123460a459198ee123464443fb91d20ed41d18093054e1c7c38c8a49149e19ec11d8c8886eb33640a081c1076a0e8c0778093054e1c7c38c86010d3a16746328c830f3e12041ba89750a161eb47de875c86eb320c4dd8fd5124d050630783b5074607040778093054e1dfc2f383750c0e23a40a043758c1e0ed41d181c101de024c1538c8d18de0a044ea41c183820c6630585c70bb203bc04986090976181418c8cdf1976339c24683008633182c3028822838331bc077809307460ed40e082af0c0e32ec3008cdf121203b438d8f8f0dce206420b89e286031c7c2c883010c2e184c56e43018e3e1c7458d861515bd070666c80ef01261dfc2f385e50e3e1c7438c83b7049e0704303860318de337c6738289118a0fec4fa84891996115c4ff807d209a1fb44df41c198de179407781c10efe094c049871f0e3a1c6438783b70bb2171c1a0904d13fa12ec306860f0c661e1465d8c2b082a12345358a67136e25944d583750632062418087af0f7a20bc36c49fd8c0227f466f41c198de03bc14481c10f0b180467341c18efe179412985df0e3a1c6c79381c083c7084c0f441c18c1a0b7417185e50efe093c12a871f0e321a7466f8cbb0902280428583f710461f2448a883103c61e1483581c1189d280665d848119b2179c27284eb1f0e0fcc3e488310f7e2064280906b079a2f7400c8c4e93ff157422d49fd921223124fcc01d079d03c600780f1024d05064628403028127d638f871d136e299c3098a64937f01a453c8613137d275641188c4913f227c04b896a918b1c7446245918e3e1c742c848278e3a209c4ea49c98e3a27224decc5b091a31aa4ddc3ab07460d0a079c1ff01e632da462c8c5137626f430889b49393264c4acc9f90c22277a4a3c71f0e3629943248a6891d323a41408289191123a68438c528fa7084c4da47ad81de32bc63288550f3f320c1408c6488130fdc1b8cf250f3907fe244848d195103ce2438cc881df2edc07980ef0efe17942ef871d0e360a5c016824f04a63c9c1d882dd20a60802079c1ff0b9e171c07780f306e215944fa84090c061dfc2f383b107462edc637802f02ea128c4a3800f0f3e0c3c28b906508191e7e2f3877f005e003c3018cdf0bca177c38f871b076e171c1d182e105ba08f43378f8f19ca1eb435281a3180a27244ac8105202a23a21b8c6070efe17941da83a306821e7c1b847ad8bce0edc2ea83b10a2e04ac84484e48f3f179c3bf802f001e17941d883a30682094c170879f061e101405c89b28813181c3bf85e50b9e) (ReplayFast.packedGroup 6 0x2cae0108f2e9653142c2084a8b95161f7a593c0171a1d2c962ef840e96471cdc4094b218c06103a58fc0170e512c763948ab50fb2262258dcb1b002e004c6dc4b1b9a26006c6794091812200140464b1984fa187258bc49915112c4e79981c2961310541fa4afb802a07b44e44af98932109c20748d9890e23641f94af78be210941f34ae589d62b7e53083ce89f713ec2734add8bf63cfa4c4c41513112b4e2a3850b09d12b3600c8dc0959317ec1f34abd9eda2a1255dc4fd09c92ae60698086956b29841e54ab380261cb2554c4d70d792a8626886bc953f1a9430c4a9d8c0a0a4c54dc21f04092a660b181b520591b6636c87a0952700d453b4a8d9e8610fa545c737046d2a26210840e950f180c212840e950b08344ff4a83850a08da53bc60314ed2a0600a8fa094f7151c2214a79850207aa53bc425082129ce7bf823694e3095c4fb4a67877617c42f54a63803a00546924a619e82000252fc281046d295620d83f494a3121c7a4843e949704c40098a4182221d943964a3f80261cd251cc4d901b128ce1988238943f0e140d34a1380263e82508c461002e0f2a505c2571401282617186d2940f33fc00b8dee940b134450249899312103a502c2d32079280610b89ff802a070a4fec50b0902104a4fbc72900023c8c7b689f58472071c4f5c3311051275602b8f7293a70a9410249c98412081c13e820b0e5608da4e1c30b05c126fe11b89bd841609f410249ab80ae008c1dd800e932717fc01483ea906300cc1de88309313120421f49758052077a4b2c05d1e71236621f88d3882a11741f348338e4a3c941fa4823877a208a418c02106e520a617182de904700cc1b94821890e0fda3f6c6770f711df634087ec835b06b43be481d8e264212407c67910451b5e1dd86d6900f234c46c47ff81de40923fec0ef1f19070608f81c08fdf01944ff47b1823e323236ec11f17fd0b9e07782e68db70c947ff41b18e2a1b720bbc1ad02ed05ce0d6817282f306b40bc41af8e2a1b6a068c1b101a103360d880cc827306bc09c4135835e04d209bc1af026d1bf638986fc8d531c5c35447358f621cd23b4c7b10ed11d2e3d8874a8ecf1fbc3b347498fde1d223f1c81d0fc51e9e40e87a68fd720a43f54773901e1dca3b0c80f0ec11fee41088068feb20cc3ff474790661d1a3f8c8310ff916fe3fd85be8f731fd42df47b78fe216fa1ccc7b907311c863db839880031c8400047358e6a0002392c7250001249e38f80ef0e321a5a05ac71d0e3e03bc05a490987763e9a0c9c1ab032506560d58194819f06c4067454d8b461532483c71d2025154638d855081b7008c06d407b805201ea28ec3bb0a390dae1df836a898f0eec2634783804a1e0a0b8c1b102e123c638b9092918b0eec54248bd80664172059c0ef016522ee1dd903a8f7f14ec82347bd864a41423ddc0211f8d1eb61dd900e8f3f1db47dd40d9837203620c2c1b503090f9e1dd83e688af0efc22b41a78366069a0d1c1b303451afe38f86be8d7b1c7c35e46bb8e3e1aea1f2c3bb07c90fae1dd83ea89cb0f0427244e38782138a1f1c3bb07c510461de8410881b0ef4206440f877a103a273c3c109cd13a61e084e888a70efc229445b877e116a0a1c1b7028504f60db813c827f06dc09f4455877e115222cc3bf08b11b9638e86e4834306cc0d041a583660692386c7190e191c2e38c870a8e131c6438447038e361c0a2cec059117910ce0dc8432897b019c7eb44b7823e31da1fdc60911e10fbe1cc85bf20421eea1ecc3990f7a1eea18ac19901790afe30384af056300bc20942ab897a171425b424985560e7c15841d3907203bc38f871d117618b208fc1d3023e20e466c80ef0e3e1c7415f85e10c5a122c45d411f9976047c32082be823f03bc38e81d30e3e0afc2f0862d0b3a173c2e383b507460f64157811f0aca018c1a082df062a092a08fc2bf19b203bc38e81d30e3e1784316820b0c5610541e084e90a16047c17e834518dd047e15f83b70b3a33641e0811f0baa139c1da80ef0e3a074c38f85e10c5a18ac2e783b107560b8416e82490486088c82382f5039e3d8a1ecccd901de1c740e9871f0bc218b41e085cf0b8e0ed41d883a300be0f642b2834105be0b84187802b001e073c11143d980be03bc38e81d30e3e17843158cd9078217642ea85c709d2139c291802b001e0f6421742bf99b20f0415f43199e4a1e1a15fc1d301de1d720e9c1d319750916013800e844b0b8c36841f780be0afa0e9c79f044a0c64320806719b20f042ce80ef0bb217542e383b5076217ac12284bb08ae27fc0fb852300620c2c007820703a608b20fbc5c707460edc0d281f7078213941ee83ef078f00c41e343ef99be0fec2e383a3076e06945db8c2b180a32940c48417131109160778297005a1efc1024225844a33643cf85d90b3a171c2598c6f078217542e7824505c20c2c29184e90aca018c3d688230f5e22f41f78cde917b18ec1358250904703cc2428ba48f7f0ed41d88297049e073411647ad852e00b405f824b00ea003a122c3c101de0edc2ea85cf0b8e0ec41d183410aca139c274852300620c2c1ed820905ba06941228f7b028604923a8cf4708851cb6396800087f712345db43db852e00b4104431998de089665d822519be07843d6817519b21efc2ce831909c20f6c67380ed0dce))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3436689d50a1122763fc871b0e32227245fc5f501de227e31d85ea913b2ab43748aaa90fb047c790806d04fa332c646887d05fe1bb47ce487d9e42332c077871f0e32120466a8f7690df03bc38f8719076a0e8c15482a709521a5a415c18901451e463c88bb68f6f03bc38f871909421a5a3d7c3b5074600bc01a82ae8f2330ac30e8c0480db17d403641f5841e07a2036c06d0c7207d41de87908f070a240f3406d83ea0ef4077806d0c2f18ec199459b8c7609ac02c824e86eb0ef407783338bea17aa118c7c71f0a2b6a036c06d19e6339a036c1f519e61c7c2ec85c7074601b4118802f006600d425c80cb034e317c3db861684630dd403681f5077a33cc2ec85c7066612e42cd876d04621e0a2cdc06d0bb233cc2e38375066612e42cd80cb0e3e1c6c3d7867b14ea1ba4536815d0f6f1df45db47af8bb233cc2e38375066612e430b459b8b3616ec33d86168b771c7c38d889c8b371db433e87ae86eb01b438f871b07560e8c1a1859b06ea1fe43748acb0cfa29321bac71b13b219f45248a4683ab075416f433383ea0ef402e800f046300442c881f501de1c7c38d8c8d194a332c0108c4f13ee2c7405ac255137501b60fa8cf307560e8c036834319b208c40178b43016a1c7c38d8332816b0e8c1d5806d068607d46798cd9046200bc02e80bb017e057427483f90fd20b6483580b518f603b466f423181de17642e384b9117a08c20aac155176d08c62e383a3034e17641da8bb701b2055638c8155113e29aa0aac7190eda0dd2039d0830f6d01b61708c8d03ea0ef467980ef0e3e1c6c2ec85d50b9e171c4d98035061601b42af851f082612e40aa805d001e01cc0b341558b9e171c2af871913e608c4563406d93660c2c0fa8035191a0ef4679871f0e3617642e383a305be01b42cd81a302aa1db42dd84b900aa02ec007833380ea01fe03b867280db07d401a871f0e362d24036807380fe0204339406d80ae171c1d1816702c2069c2e785c70aca051407781f5006a081403486450e3a1c6c38c83b50762024c5a181cf202a08b42fa86cd0c1e13842098073015a055c199806d117e23c40538170866701ac034871d0e322b444a488c3066620aa036c3b1076a08b4307806b00d21c64293806d07260c6c467886f105715e40bb88f10cee1dea036c3b1076a08b4307806b00d21c6440e806d10fa20ac33b88f080e701740b08073017526ce64681f519e603bc2ec85cf0b8e0ec41d1830f006631bc14181550aca157c45e8517097206644d98b42949319f45244a6f9eb21e82527c055175529263758a6e9487290c38f87191492293a63dc3b5076240ca62fc3b507620eac1d18fb90dba3fd25ecc34104a5292633d8a48974b0f0c00e8b1a962b00d41114a0d90ae07a240fc11f01e6207a0faccf303ea339a399c489090a2e820ffc11f076a0ec41d583a303fe1ccc5cc8ff5103f23a43fe4733903e1b761428283172907fe25b86dd103d07d638e871f01de1ccc2f6862d0c5607d438f871b0bb217541da83b1085e088c23e8a0c83eb2c5439985ed0bb233cc2e38f210966074c65b81f5096e2e840ff8285103d07d62ec85c70966047c24281f5176d2c5638e871f01de1ccc2f6862d041618ac20a85d919e6171c79084b3023e32a463d8b15187e2f643b6828505062e9462f802d1eca2dc4063801500a231ae1f9874b0fa12f6608f8f210e662c545ec825518f632a438e871f01de17b4315841518d6317c0e98cb7101e0fcc1b88236996f00b44844c6b8e3a1c7c077862d076a0ec40f0822297b31ccc38e871f01de17b431585d90e361754339847d085d1ed638f87190f692c5608f8c7b0e3a1c7c07785ed0c5a082c315871b0bb2175441c8c5f085e0a0c0f387931e463cf423e867295cf0f4457349bb88ba19ca413ccdd191203bc38f820518d626ec4f08759104d1cce39985f70bb21754011847d086a0f9a3c1c79f0e3e0eac1d1867d0dd21ebc58a834302be003a399c5d50bb210b467985c71e4212cc399875713951cce7908cf31942332465b8cdd082e1ccc6258f2b1e7e0f2c00d8bd904ee1e0a79fc7c30fb21104376c6ed0de601aa795c71f0e361174506c2770ce51cce6798ca1196e105c38e871b003a17d4506873295b71c7438d8ada941b085c5bf47b59e4e1ed45064f278eda1c7c38c8a270cfa28aa52bc63900b611dc22b49cb8e3e1c644e5876d14a619ec52b4f218bea0efc31c879082eb00b40ba4f1da1320fca6dcc5f90bd531ae5bf8cdd042631aa687c0ef015208145b08b5d185e084c6224b619a1e2ddc1078b609a1f083410b8c6499e703bc38f87190c6e1a6266ac6370d2d333e31c8456998b20ec37e4cbf86461b92648c57b0ac931de030800e98cf00a41f34c5b806a082262bc249055a00d4162820698a70e240d24c218a7614cc2054b9d97362e742ee4937926e0fca60ec4150c5d305616f82dd06620bf478e4c11890a10fa605cbfb17f20ee25ffc53902852fd623083cf17e31104275854709cd2fae7d1823897cf0bd416f4be18a162ef627584e4971717cc5c3c6010bd52d5e27584e296a70bdc16f4b4987820dca5a1c3c120b50546396877302a12d061ae82c307712cfe303840e967b307460d83b896773e8c11b4b3989ae40f259ac2cf0d792cce20d83f2966313442074b2f883a2842596c7d90881) (ReplayFast.packedGroup 6 0x1c7c38e8727128e0a1464181970c5612dc20a85708e4f17642e7806d08fe11741da83a3055a171c25c83b107561ed413d8727119e320c0cb8839096e207c7fa472791d20a1441c8c8287a717642e7806d08fe1174077871f0e3a32245d988cf087e23a43ea8f6d07a633742f888390c5a312c5bf820b13fd0f4e2ec85cf00da11fc2e384b907a617ec11243d383f60f441e987268d3f17642e384b9044a07ec036871d0e36173c39c869f08fd1ce61da83a3055a17642e384b9128e09543de8c890e7219343cf47bd850a095c8358c4a8ae3121c245cf9b087d089611287bd091615c23dec06d044a02d438e871b193a1ef47b586cd17aa13ac00d83cd0f8e3e14835871d0e361b3c171806d188e071410b8b7a8f7b1c7438d85d50b9e1b3458685088ee3047c3b84225844a1ec23b8c48b18fd1bbe38f871b15ae192456c4225844a095c8358c4e844b183c2ec85d5086a02d408f871d0e361b3c377871f0ee208943738af0844b02d408f871d0e361b3c377806d076a0eac30986e7143608944f147718e3a1c6c3738af48ddf01b438c83b5075603b41128a1c8b1f00d4208430184c61bba0fdc60f03f60c022bac8e9176515c60368cd083f703bc1da83b1109a103a05ac0b500d21b9c0fd43758fe63062118c5750b7d07ee05a860f082a29f40fd41c18dce01a205ac06d0c2202d40e08ce50c221924036871d0e320ed41d586e70ee228da0e0c0ef0e3a1c6408f83bd0576192417f86e70bd62b441218a36816b070430884150b1e02d415d864b0bb2173c036871b0e3a08c215dc06d19c902d60368ce50e3a1c6c307806d0bb2173c35280b504632c3c2c8847e816b11742308231016a0f9a118cca10e361c7451a885900da03bc1da83ab0bd61b3c31f8225839209ea0e0c7e1192a10745b840b5876a0ec415d406d9e42332c0e0806d0c6e0dd2036c0b5082a19bc2b8806c8163083c0f3406d838201b43d782310bb23c842e384b901620ef400781c100da1ebc11289490462176479085c7097202e480a861586160492112c06d038203bc05a84150f5e104428582310bb23c842e384b901620ef411283b50762003c835801f045a22fc17e861516ee2fec5258bd28c2b07041188481016a1054036827d01da163c3f38c73083a2d922c7c4150e3a1c6c0fd86150c22280a118c0b5082a01b407789d90f5e103a0e0c225016a07042fb8756838332ec118858f13b2089405a8f2103823e1c5b441c180da09f438f871b038229ac11280b5082a1ef432e889d0ead1ef638f871b0ce6089405a847d0ead070611280b5082a0704337c47d1139163e79085d90b8e12cc25a8637175d08c608f8225016a01b413e871f0e360ed41d182a90c6e27647ca866f0902117412a88cf08fa0702112c0b5082a03bc38f871d0bda18aa05ac0b5044a065c08f85f70e3e03bc38e862b0c5a01b41da83a311861fa43de81ef08fa3e5448482ac844b21f466f40b580da03bc2b8823114920ef482a80b5090227642079065001e01b41da83a3136502d62b8806d10fa08c41da83a3044a0ab40498a4f1e4221f41188cc30ae2320c05a87c300da292482a83bd19361c7438d85f50d9e1b342758f7b17a6006c1e642259e4221f41188cc30ae2320c05a87c30f12326c38f871d0e3618dc2c78c45003a0f2c1e6845d09d619cc12a8225038d02d6036827d0e3e1c6c79187d9046e02d421f4a4990fa08c453685f5149129b6790848113b22da2524c87d0ae208c46418f21198601b413e871f0e362924535c66f0cda095422e88ce949317542ec8231085a21f42b88c831e42330c036827d0e361c642e3863709662b8c3f38ae0846303bc38f871d0bb217542f6862b085e292422e857110321c7438f80ef0bda18b44a488390416313c00e8231079520d600e8834949b2d946198017106929262b8806d076a0e8c2f68f95055a015438d871f0ce6095438e80ef0c5a25240f6883920aa0ef410587e90d9a0b8c27582e1001e0cc4008857100da09f40778a4918e6272461b4a49952e0f3461987c31e4608d22b8c26b0ae1291e240885493f7173c2e384e10abd27ce25c840e93e33e6440149d981de1c7c38c8cd493af0f0419949d585fa26ee17182dc90fb164443e49598c6e17aa467ca8b087d230e38f871b15ce19ca43ec8cf12b221f21f4c8c307d1256611785d50bb2183c216806d20ca41541de83b50746003c4ac86371367015415649598baa1764307842d077a08bc036905520ca003c79080ef0e3e1c642e785c7076a0e8c02a8057055a159434b83f909d233624a4c06d01de1c7c38c83b507460aa41538637095e1a5a467c87d0c1e3234467859c87d30fa43fc89f0919f18ec036871f0e3617642ea823d0ce619bc1e9843691871c7c38e871b11861fe43748acb159e184c4eb48c38e362764461861313f61bac4e848c38e3a1c6c59b86eb158522fe07783b507460ab4154802d040d163e38f871b0bf2163a44ec0230a3921f643e83bd0c1e01b4077871d0e360ed41d883a30bea22fc82a86cf0bd618dc15488c3113a0b64835822d040d230e43e83bd118617d4077806d117e4154208871d0e361b34270871915de1b9c57648c390fa01b41de88bf20aa183c790871f0e3a173c2e383b50762157c4618aeb15d2184c4ac906b0459230e2fa8f210e3a1c6c2ea85cf13e6)) (q (ReplayFast.packedGroup 6 0x1f842084373816e01643f94311838202dc1fd811f00d6173c2e383b107460fa42b28823061e0b820c5c0b70bc21c7c38c80ef03821a6434b823d06221fa2076c06b00da17642e7818a816f18842f0871901de1c7c0e0869709021a6413e80b70fba10fa05bc3ab076a01b42fe827b0c4202dc2f0871f0e3203bc0e0869904fa1a5c240806b0e3a1c6c37785fb0bde03b4230806906ea326c61b87e706e6095c8328a31146a184450d40ed8bde17ec38c85e101de1c7c0e0869709021a6413e86210dde02dc036871b076a0ec464e8cdb188e308c1b9906501da2dec11687e7042e10744f143738bc60dca076c3b50762419411680ec8ddf153c19a8f9c8c4317f42fd8c730bb201ac2e7806d08fe1ffc64285e10e3e1c6407781c10d321a5c2ea881b202a0c445b2881f104e192447c88b7008e0114377862113cd209e38c85e101de1c7c0e086970d320c442ec806b0b9e01b423f871b0baa23ec45c8047008a1bbc4f486218c4210da40fcb6507560ed4036827b112a23ac02380451499206e40d80570fe602de2f0871f0e3203bc0e086990d2e01ac2ec85c720aa02dc25a481b8ffe01b403585d90b9e171c1d583a3181a15941a1854f0316201638d80a5160e1bac40d47ff80da321423085fb18e51cee38f871b0e751fce2f1800e8fd3016404547b78bb2171c1da83a309720ab43da47af887e3d4c3c547998fb210fa0e0cce703820aec35285ef19bd07062ec806b0e361c7c0e082bb00da173c2fd847f11fa2c2a0e0c2bb0382339a3c8c06b19951df600e83ca8eb330fc2428c3a8c9b015c0bd808e8b770ed41d88b148adb1174048445180da1e6466d41d199ca095c62741599e4a0fca0aac01f02f6040208dc7fb0ca101ae08d8cd880d301a4323806a82370aec0aa81d10baa171c08d8158876f08341a24159876e056422882ff0b7619f435285fd0bf617bc6418c9b188a15b411d45bb88a2056417f83a307560d0c0368719076a01ac324877d14310566228815507560e8c0ac83430b76111417f806d0e3e1c6c1da83ab15962ac4326877d142d16ee3ac83a308a20eac0ac834300d20edc33c8155076a128c64682ad176e0a142dd475989d207442ea85c70a4505660aa81d10baa171c08dc55d02b2046c274456d803a3e8a228c2bb076e047c0aa84a3176e07446028159185606242e383a3034e1c7c38d85ef08a2337c35289a882b317840ac83dc88a30edc0e0c5ef19be1a940e043b782aa17843c8875902aa15b422885e1076e0f7403683b5075617f413d87e90f5e1eda3f4c4a919cd1e460aa856d08a217841db83dd00da0ed41d583a301261e441a187af0f6e09ec0eb82de8f6f17641da80d901151ebe03685cf076a0eac00f80210196061413d80908f23178408f87b719cd1d6608f87b709462eca2b6c5e1076e112602d845887bb01942ae8458876f05540e885d50b8e11141ee84e9023605660aa844509d211240e885e3076e17542e383a3034e15b40b1808102b2101c29143dd87ba07442e38155088a175429184e88e9b095c41a472792fa25c408488d487bb07442e383a303460554224844508ba12042f085e307561edc2518c03184e2ecc0c487270eb20d0c127827d0f5e139c00780a309d60f74008874d19423d041e747598e361c6439c8c890eb225fc4c287538dd2261a393c5e10f6e05542518bb3184e07446018445090201b41da83ab0e4e1d4c3bec5fd04f51d4e2f087bd04c609f462584710ea63282393c5e300da0eac1d1834304c613a40418407160105560e885e10bc60eac1d189270fde1c9c1a1811f00ce115c3f4823d04c6339c2e383a3034601b4238807d01060304580803502aa171c1d181a30e3e32946278bb718de00743be82890f211fa608f85e1124e178c077824f0f5e003c20787e18bde4192393c5fb0e4d1ce603382508e4f0bfc0e885c7074617842f187ef0346249c1da87e10e721c9c11782a9055a00b403080bd128a115a393c7e10e3e1c642ec85d50fd2047c25b8c73085e2d9420c8727154d1fa62f089270fc21ce43d78c8d0bc617840338251120a115a3f0c5e1124e339a3dec06704a51ce64b48a428e4f2a8c33d8aac83a317841d185e303a21fbc1d580ef117a047c1a1805b08ae1ce4170802b0616003c43780771ec90f8602d847108ad07461f0872703a10f862f184e909ca1144393800f07c203bc39385d90baa17bc3de843708211ef627286cb09d215741d583a3023e0d0c16f47278bc21c7c2ec80330e4e00c408f886f0ffd07462fd87bd0a2e047c2f080ef0e3e1c642ec83ab074617bc36585fd09ce11442ae834305c20c2c090886f03a21a643ff84bf0e3e17643ff85d5085a047c38c8d0f0eae209c4f089e50cfa26d23dec517023e17842f183ab07460b7c16e8343024201942ae8163001e020422c47398bc2178c07783ab07461fbc45e873906860b7c170830b0bf617bc1da83a30bc2249c15685d90baa10b40e887571396209a39cc5e107460eac2f187ef06860b8416f81230d961392393c11f0baa171c1d883ab074600b4015830f0a4613a42ae90748d3f17642e7806d08fe117421f87d5100a1c9c35286510bf61a7a393c5d90b9e01b423f83b507460ab42e384b907561c9c2f885ff1906311413d82570f691c9e2ec85cf00da11fc22e83b507460ab42e384b901de) (q (ReplayFast.packedGroup 6 0x18ac2ec85d5085e02d448440cb8a9e1d42059c0b303c2047c665806b0e3e1c642ec85c7076a0e8c25a82a70d3a032c079814103fe32220bac4611031050608f81e1076a0e8c153806b00da1c7c38d83730ffa29945348cb30c920f4a079cccb0e6603cc5d940cb823e02cc0f083b507460a9c2ec85c7096a01ac1128ccb00da320c66d8b69069a251c0e040b380d61c7c077871d019618ac2ec85c7016612d405a85d502ea05040108055209d05d6035890903a5032e035822519bd02ce03582250196319415980b302e9070666e806d19b6320c1da83a317560ab414283e882eb01b4035822519b6332c2ec85d50b9e11fc2168c9b08c21d5c56a40b3856605d4036806b044a336c08f8c83016a332c38f871b076a0eac0e0827b1452289c32388cf04fa3c9c48480b319b90ace0358225195e332c38f871916d2121c34e82a5175507060ba802900d60894657811f190602d466585d90baa10d41f3845d12122eac0e0848704fa233a0bac06b044a047c641906b08a1032e065906b028301ac38f80ef0e3a1e1431640cb80d61c7c077871d0c5a1c6441c81d301961a7413e82a503da1dc40e8811f07560ed4036827b199605d40a08b4f090e2db20bac71b0e3228ac3f38a288283332c05a80ef028230ec2438b90828300544e440cb823e0eac1da806d107209ec03581d30e3e03bc38e862d016a332c3b880cb0d5a05043ac848504ae2db457d87b48283032c0368ccb0d5a01ac38f80ef0e3a20e40e987710c5a082c5bf8c4b04ae005458940cb80d61c7c077871d1072074c3b88ccb023e0eac1da806d04f618b4105871b01962dfc6718c4b04ae00545138a290386191c3d740cb999601ac38f80ef0e3a18ac20a883903a61dc403680cb188e2dec6598015126d032e03581d3078620e438e871f01de18b410580cb0f9a1e240a08b6d1876095c4ff414180d61c7c077871d0ae9032e79187d9087e110c22f87f9047608e4159879f04ae1ea205acccb00d601b4077871f0e3a0ed41d883ab074600240018141016a05d408f8225096e32147fa8c83005a18b441c80cb173207bc13d84870166322434f808a82eb02d401a8c6e816b332c035806d01de1c7c38e87190bb2173c05a862d0c5605d4017819707fa0b9c23f869d176e339467388fd0512122452c417582821ec205ac14100d602d408f8225190502d60f08141199617642e383b507620e8c019802f034e036411580b507fa100466f8175176d07ee4a789c7020e238a0bac1751f1e25544f68097112105d61d883a303c20c3c2ea8fe302ea301408581091706084c46841758e3e1c740ba8a8f138a184c548417589123234673863f124d02d601781410016332c03580ef016a101c66f81fb0bd632345db863f0912339a05ac3b507620784115802f0b8e0e8c01981a70282002c03580ef0bb2102c25c80b51fba320a05ac3b107460784187806b016a1eac48a8c051706042c109895282830dd40a0802f02ea31bc1408bb682eb0dd4637806b001603bc2f5817504aa08dc3ce8f19045e0eac1da806d04f6164441b87a116ee284c8398bd28b2305d412a82370f3a3c6403580ef0e3e1c742c8414182ea01ac11281408b2318b410581e68283337c11783ab076a01b413d806b01de1c7c38e871b028218b22bac62b082a0fca1f4c71f0e3629a41e9c8cf0c8e29921bac22f07560ed4036817504f60954665806b0bb2175401a802d1072089465784351756336c24381c104fa233c22e846118ce326a0e0c06b044a32bc6658bab090e01b466d85d90baa10d42e384b5016633744e5869f18ce1d5a0bac00300d601b42ec85c702ea07041ba8035044a12d41e981db107207bc5d58cdb016603cc66e8285128d0f4e0e8817486eb05d41ba81d180da07421bac1c1076a000c004806b00da17642e783b103b60dd4035800303b608bc0e083b507460a9c0ba806d0bb2171c1d884b501660dcc11583d319662e84079894687a701ac0e0822f076a0e8c15380b306e631bc673880f0ff90dce11786dd0ae907060ba806b005a00bc112906b00d603bc38f871d076a0ec422882230c5905d62ec81c1005e1754035871f01de1c74001837303b605d43158591085d0706035800306e6076c004806d0bb2173c1da83b1038200d41bac0d90456065c23f808a86e708bc03580ef0e3e1c741b9837503822e4401a90550b7630bc5ae862d0502311410989ae86eb01ac077871f0e3a0ed41d8802d005e0894111862d18890dce001806b01de1c7c38e85d90baa0ed41d883ab07460dcc016802f005608947f182230c5a10d45b08c0b16ee26c446f81310eae2f4c28386d686e708bc03580ef0e3e1c742ec85c7076a0e8c0e08035006641542dd81a701b218b45b0894d111a26bc04a8b95169e0c565428311802a3cca0e0c22f00d603bc38f871d076a0e8c11281c101660a9c0f7862d19bd0706001800919961edc5d980f301960f4c045418b80ba0c52076cac5028e250a05bc06302d101ae3c880b700b201ac2f085d90b9e03b47fe802104c6062c12840ed8bc21c7c38c80ef038202dc08f86970e3a03b41b9800307fa16ec0c586330622337a1b9c0b7023e0dd41b980ef0bde4194208851719b10dd605b837503820fec03585d50b9e171c1d883a3061e147c16e82e10d960d042b284e686eb0dcc05b811f01de) (ReplayFast.packedGroup 6 0xebc0dc83b301be237c4e0896d044607b405d8a3b11c702545c748df836e06cc09283af036a0ecc30a82d9044605844e78953028e301a46dcf411eda0f3407181c4832f038406f819681d7175c2e880ea91871d1c39248bf883a105c5b548b98642081a45bc325063a081a061c0211f95030606080090185227619c8230912b17b45c34891890e24e2292c48d1ee9148629285c30a41223618f82c503da08aa0d7c31b035d21f644682e1033f067c1bf81a50a2a21f2446c3850dae069443ec5a709d1205e238881690df1794435c209040e0b74170837d058a0c94179823090b314ec2998410909b182c01a85670aca168c289841284eb17042e684b884e716042b1426f84ea09bc118426d84da09cc11848399f4a200241bc0610946115a413c41308761a7240fc6c1166240f240dc02d0c12274a40cc6050c5d203e31e84a908ad0c36018830d0411201622c87ff89a61ff62d184ba8ff3008423b827701151fce2bf8702839f000c0e782048fd3093c00280090fd208122a4c6090a911fa62ef81da8fcf1c0c36a47e184c6093c12883b90f490fee2c483fa8fbb169438547b78c820e0c1bd87bc87f70fec381835b04a10e1e2d7838685931a5c35082c920791ed6320876d097a103c209871d8b421c723d4c5ad18a51e96010826306021e943d481de8f6309f412747a986aa1ea23d7c63f049d1eae32086ad049e0df43d4c2c504611e96131802106020c940ef479f8a66148a2e3c0350b8d1e6626d86be8f2300b430482a504111e362c182348f0b087430281db0006081a3b8c03508251db603384568ed3133425c47598e961f1a3abc4190795013604a804c8ea3182c62d474f8262014a3a6c5a30e7716a4274470580be0a5c016863f0c121c140fb473984a60d5c127473385160b4c16782050012093a38fc63f0c121a8238ec53505fd1c6e24484428e33182c01a82050dda094a046c26b0b3a02343f4835902b6007c0c2470f88da108c11a470780ce190430580350f7a1c1610286ed849e0dec36ec31f0d4d1b6e12986a7049d1b5e1c281210b5a069a35dc48908861d3c05146ad8c821ce2353c2cb06ae08c234fc6050c6119f610282010bca0dec129467b805a184a30ac1b3036e1852324c1b3036a0d040b04647837206cc309462d804a18860da81b71fd1184e14b80ba8c2308340f38abd0f1d177601380fa8bb306e40d981b711fe21ac04b88da8bab173c26886bf09660aac16a85b10175173e268869105921afa2e3c60b081d16ee3b487d08b2314cc2bac5a90469152634c86a1140a0812297c00300223c943a38f1907ea014c0f4850b025e0bf4095452786fe169c0ae81a289870d8c0c244b78a6e1b9207ac53301e9117e300875c88a30d7480242598af23f3c3d28177066a096221dc5ab070d100606180bf0b5a04841c2805d03450e1e1c3870a87fb11bc66743fb86ca19ac38143e9803e03e21e9c78d02690d861b0870287730164127837d04a10ed630086af0d350ec62be858309cd0eae047808907470b3406c43758d5e19c21b9cf930ec6028c4fe811280d301a45a0434d80d22a6217fc0690a5d0b9e03484c2857701a481542b380d24112130c0690db508d603485dc846301a41dc42258d7e1aec16481ff84c2093a0e9ca610799074628583f0838311740a0c48108ad03b607689a481df052449a406d9eda070a035c44b0bd501a617f86ed00d20efc035806d01de1c7438d83b50756339440c8cd91ed60504366906b0bd62f7417184eb189e18f4320801919ce323413d8257038e1e2c3c48fa51e460f3c11a845d1e4e113c0e841ab803a065e50783cc82eb128c22d411f804611fa05ac765021902ce49d898f028e2aba052c90b12c2052c4af4069857602cc08f819711fa02940e080b3023e065c035871f01de1c7431584150c5a082c6658069194a31bc0ba87c10f863c643ec81e70eda10ea034c0a5038217642e7806d0166047c0cb847f00d21c1c382867900d61c7c077871d0c56332c38d870f076a0e8c2a4854f0dd22c2c587867d0d4e19ec52e8afd055e02e41fc809313222c0c0d581950a4e08c2052c11f107202d4627406980d2029205ac11f0166065c035871f01de1c7431584150c5a082c05a88fd194a1d3464641d18e3e1c6c0e88a21145e191c51640b58dda047c0e085d90b9e01b4059819708fe02d447e871f014a1cec4028b05047a19f452d40b58b9e02cc08f819700d61c7c077871d0c561054316820b077a02d42e3856500c6003c47e8ca500221df43e38f85038a0b8c0a041d184aa1c7c38d8f1f0e75070608f806b0e3e03bc38e862d076a0ec4835822303820fec67341c199960aec0e9846120d617642e7806d0166047c0cb847f0e360ed41d5827b0382288c0e88c8c83a7047c05981971949070608f906b0e3a1c7c077806b076a18ac0598ccb057611842ec85cf00da065c23f80a50dd2105405a871b0b8e0eac13d873b0abe3dac3668ba509d627ec1e484130f8612043cc414180d63ca208fc2bb023e02cc66f806d00d6332c1de80ef0e3e1c6c2ec85cf191a20641e184610bd611fc052863f19ce1a943738b0a823f1bb408f8ccb08821f7c39b814082eb01b46728ccb14222e0a0a0c2ff047241ac0e8411f999605d415d40b380d608940598cde81e70cd411d40b3816601ac38f80ef0e3a)))) (q (q (ReplayFast.packedGroup 6 0x23d43aa8645072e0c6c189890b14fe1b1436380ed157e03840d641c9926a1d541c98395069e0d2c0b68353142a29fc5628665158207240dc88a9099606dc47a873f0a5a14c455f86c71215072650a87550cb629fc0dc88a9036e23d442783af0766011402389d1154a072481f822c80e71bf426280728a570b04265852a924b198c37447ed89961fb447840fd836606d449a8755130a038c0a488c9036e1b0c36280fd12f603844c340e3926a26144648755036606d40db891506ee1ba436186c501fa24b449280e3130f153c4a38bcc930b24d40d981b5122a1bdc1bb493f836606d449f8147134125c62eb83af0dca06e445481b711ea18944e88045170125b631b8332921724d44858ac281db24d40d981b501d9242e0d981b5121525a60d981b70006049a4b0c60114cd257e31b86af0c021a6244ac6371129253e2548740929b0ecc1d082a70c120ab2345c5db07660e8434586bf0c0a0aa24a4c2c10d51251e31c894580b611dc22c49438bb617441df83bb08fd250621780e492771eec60347558eaa24d60d981b502ca30a2493c05b0e811ee624387538502233a378c489050a233a0c7c18f0de21bac4d3418f8ea625fa0b8c9230f7104d63fb882d035d02160c784cb05820fbc1cc816f010a3c540b881890269063e160818f031a0e64042817086df06cc4bf81b506f224ca18bc085124d0af60d981b506dd034618b82bd008a0e6404280d086df0dbc499c91506ed249e02384c901a1248e58880d0922b17241d0870a8eab17241d0870b0ea924460dc81b311060b044c048d5836606d44c18149126503be0d981b501dd23260d981b5036e23240a488d4921725040a389a291bb051c2bc89a4919b06cc0da81b711ba051c4664755836606d41bb85d107521c0c48286e90ea924160d981b50dee1bac07646e9836606d437480ef81de261247fc1b9036a0ea41d9827b00b2008c04448fd8fa20fca47dc5810309130e2c084c291f30ce416f48f3866e0b7a476c297040923a631f869a8edb00742324121824216b40d145058c821db2281c5030a0a08d2471c46f08b1237e31f829f04a5235e834871d167d232e20884cf082522d67c0823891671164266845a823f0244043857d023d22c620e821714021864456c7f50f0d1a2634484d10d7d1d5e00b8756914312247da4879800a419a433c3410d591fae2ae84e88ef70a6c14682308ef3178436683290da91dd616f831d05c11dbe23884548e7b170c2e284130e7a103236ec37b03be1b744e640cb890a032c78b4591899a0ec4274859109cd1d0631e845a80f70eec03d469f87fa168c22c4613837206d41d485db0ba20ecc23f809104f618460dc81b5004202222dec2f7139916d62e885db0b92175c5ce8437169a107407244ed837206cc1d983a1018202f401682a887a7049409480330a350e4601580bc86930d24655438f96e6106c666438d837206cc1b6c02f094602f21a8c5ef0c5d0d262ae8c12842b2d9c61a861118a906567d481c28323083441a4179982610645ac4177883203920b9c1b3036e1dba099cc7508322d8a075c1b9036606d405d80c1000640a2072c1b9036606d40db8011000a000c0118021003e039443c8867110a04cc07080df115a228436386c90d9622cc45a831b0a620d4c2bc817301d6058c458814902ee303c5ac8c070ef2065c80f8217036105ce0dc81b3110a06dc43381b510f20ebc1d483b30742049c457810717c62d545f681970416085c1068c0b0d3e2f92099c1b901ca06dc43381b510f2007c01080230006001400883af07520ecc1d08b51168e2f245e08173032203ac09988ad0ae614b40bc81b9036e219c0da8879035206544748317042a0d2c09a834906a105e61c6838f07a605e20c8c1b9036622140da887902c622c40a48bba8267000c1d7801f07520e841d9802117822d44008800501ca008c5e48391041a2f14105821717a21814102827d042a06e40d98885036e219c0998173168e06d443c81a901d622b42b9872911d23c8c1a581bd02f21d041cc819106da2e141198613178d05ce0dc81b3110a06dc4338127115e041c5dc40e5803e03945a88173008a0ea41d7802107660e845e08023179200440ca439187520ebc1d983a1178206560dc81b500022ad47b6845d11c6070a0b9c01f01ca008c5e481b7036a232c0d988d702e605140a388f3000a000c0ca83a9074200440dc8343047a024422e8ab4832b06dc0d988d7037202ec4768095170905ce0db81b51196007c0728023002206542b98172832b074c5e4417381ca06dc0da88cb02e61dec58887790fd61dd454a88df003e2eec0d988d7000a004427685b50b7a23e40ca8391019923e60d981b502c615745e68547036e235c04b8fb491d7111404848df81ca007c5e740e58046237c0088021194606dc0da88cb11d603940e948eb989a23a60008f6d037206d455a81c708ba238e12a809091bf007c0108023000606cc0db88df16ce04c40228bed024e049417e86150a162d9c0988bed0bae0ebc0da85d10766315411183451236323c07085170a12277246fc011000a000c01088df037206d439a8001156a1f1c7b6845d079a02440718255038d237e1d781b9036606d41d981b716b604c40228be3024a237c488891b044607b405d88e31245237e0db81b316b604c45f18125008a) (ReplayFast.packedGroup 6 0x195624c86b1073119360db81b501f1192616380d88c8f143421481ae8c3f0a6439c45bf8e9a12d213cc27904e208c22dcc299040916d6250845b11ae115a2d9c30b05b9166614180b08b2b0cc416f4593806610a428884108b2315ec2c184588af317842ef85788b1f155c29145798852187c11a85a50d2d15de20b83f48ae7007c07f456f80b6125423584568ad31f241fa45678a1e13922a8c2550f61152e2c8845a8a630f3c84c83f68a5b15ec11a452b8fbe1102277c34105bd132613e80b08357106410681aa88eb11d411a44c58e3a116a260cfe30a8614e4205449181f23fb4080448f882a2ad2232c25f051e093a216c28318290f661bd889c869b015c1a6414d8bf205321dac0230b690e663038826872f007446d43958bfa1b721c9c0670f55023602c808c871b0df43d2438188421c3a1bbc7190ea103b626680ec814f0b04053436f88de1a7a075c05b01d50db614a867c86d31c1c3a84365805a23b21a9c63911c508a62fd80270a0e40c2113c229075a089a1a7c06106d90d2e00f864c868f016c3b7431b80b61fe218bc63707690c4e382879081eb168407a42c38be61e1215ec05f0c8d0ae602f867a856b0a6438f40b7868202da132c06317b1096e3038af884b30f043f741398c8204e2052c5f9014904861c2812083e3017c46f4173806605ca0e4c061071906c63058770818717e406141af8c16163a0d6c0630c91065e1c087dc831f19043de418d8b1a15420b8c45d08ad053631d826503b2077c002824f111a0b720a5c017083a0f3209cc06708b104de1b281358b0a1c0a07ec3bd201503be20b877c81db133c56440e3891a0a2442a40cd866e1dea053c4cb019a029c4a440d18ad217042b340cf8c1200c4149820881670b0c15340a5804209dc0ed40858bca177c23383e7099e115a039c1b3036a24d449980850dee034438a8085126a1d5432281b9036606a40da88c90a6201cc0a4856f110624541bb85930166011c26480ed01c61fdc1ca82b910761bf4052866501dd02ce04281b3036a24d40398149122a0ddc2c981b9110615bc06888c90a621c540d480b3098a04d2059c085126a01cc0a481b312ee06d43aa85f5108a24541bb85930ade0344464831b0a621c5432285d70bb60ecc4bc80b3019e0f0c07186550cc603bc40e860f085a3f7c35f40e3836606e444181a9130224442658170819f06cc0da89350eaa02140398149122a0ddc2b780d111920c6c29880cf12f60f442a786e9192619644a240cf81c204e427790170ed502ce0d9897912ee06e444185310e2a175c2ed80450072254455a80e3016610dc41283d1202e25ec07084ee80e724d4042854b010a24d40d981b5121e06e443b88c90eaa24541bb83790b2a034418d85310e2a06a403980b3105a20bc3fb83d9098a132c49589310cce198c48f40b38a6206ba039c1b5037221dc49a8085119201cc0238929008a24640d9890f0eaa0b0415c82b51262247449086270cae033a039c1b3036a24d43aa891506ee02144878595037221dc06888c9063614c438a8645035203f409b893101660e5415c891d0cce1994495807301dd02ce0da81a9119206e443b81b3121e165409b893101661314492892a826f0b0426580b281fb24d42a58084819f06d404289350292210c3aa83af076608b411585f903e217aa059c0b30b7e0da406740e3836606e444181a90c1e189c07140ed808e13240b840e38fda2602068c085126a03440a481b30296260c0da891501fa1ba41bb40d1810a24d407181b3036a23540a68912816706240c68b45026d02160da8085125e24d40d989150dea0dda042c935010a034407682bd016503b60dc81b3126a02140a38755036a1c5c389893f134a198c332809081a306e40d98935010a051c44482c1127e1d540da82b9014a198432b82b512ce21242ce868b0bd502ce0d98935010a051c46681b5016614b4298899d121624541bb86c3120902ce0d98935010a051c46681b501660c6c189890b12de24541bb86c5120902ce0dc81b3126a02140a38889068e23343aa86450bae06a40da85db0e421ecc1cc87a70fc619dc7e78317131a06b406881b101da0fbc46e85770ae602cc4ce866307a224fc21b860f0a5503b649a8085028e06cc4ab898d037222243aa86450bb60ecc2d981c90d5224fc31386bf032e03b40c7868d0d1e1d0c4cb4197836624d40428147068e23343aa8645036a199433180a5131e096c24884650eda065a0e4c093036624d404281470b9206d42ed83a10cf2123c4cb84bb07f2267c2cc870d06ed06c60d48085068e1ecc0d681b9036624d40a3834f111106b60dc81b3126a02140a38889068e1d5432281b5098a132c059893f0cc6199c07682590149021649a8755037206cc0d481b50bb60ecc0db884f12fe23d445481c9035a0d2c48587150a6217d448a837706f2021456081b10c1e1afc31b8353156e1a242f54353835224d40d9897f037222a40db88f50696242c38a8531035a07240da8755122a0ddc1bc80851582167c32284c1012e0d3c15c8a150cca03b42bc87f719890d3e3908b11019906c638a8645103a06c4562882f0cca0f6415c8a14869724d41b781ad039206e445481b711ea06cc4bf87550c8a06a40da891506ee1c444b88ac1058202141ec85b90a5a20f455f86fd0d862b120d6c1c9036e)) (q (ReplayFast.packedGroup 6 0x68251cc321061d28de163869c946b177c2f2866c94630dec1874a2f86be0b7a1cac2f7072928b628584e4945713e42734a298232003a479c32115fd060e02d869f046a11d40c1486b8bce002c435430d8506079a151c5e100b21ba4479412f85460c32029c7491f4a014c1e6812f09d603fa513c6030bd5288e5258ab305fa1d8416e82e301d10a7600a820d1f590a3e14e828e94430c1c18581a2943b1904033833d2019286e018812494330c1c1004a179c4a153c74f49e38b22278a50ac57d088a1592508c0670c82093a507c57d0ac9076617b81d893fb27f406849ff860600c44ff82dc940b199c59a41d98bfa07620e7c28b039d280e1708fd905bd0d8e031836302c127fe182832702491486290851f0a6a103a4fec5630afa14124fdc6a10d3a180481e484382c21fa61c282e085df0bbc16f41cf8436073a35fc0bb108602fa26fc4df0d7d09762c38184839f09743f485e50bc2073a4f6c031061608024f4c34100c6092a3f4c25d05161fa21cac39505bd0e5e00d8745041a0e5c02949e789ca000c2fd89d28757022426980a9075503a6098801301d127960a181248a9717942a5845893c714cc2ba49e18af614cc2d082348a571cd4230852a93a7274c81849dd863a0c8c36749d982f6058a4e9c3eb0e3a139a3c6d03107ce14cc3c649d1884e2cc431549cd9d6a0a2474649518c061d722a8c20d150a15440f343b788320eda357c6070d5d237600988dc8e9f004c3a743b58c1e0ed238ac02d12a1187e30487148b2718fc30f446580b211921b7c63906dd09a603182688adf180c2c943138c7a15ba15ec313005a0af230ac0310c29272e00d8fa0938f0efc0178c7685ff10a417f49c582f605824e0c0a30a8e0cc40c3816881930efc06449bf877a3d724dac05b0b6926ce14c860904090a3e14782308cab00d43058951103619544d8c2d3103d26be2fa80fc8a9310ec2a449a9841e25e24d3c4a120d1073e0ec81cf03b51bb601682bd0dd91f8602c87e0934b3ccc54249a380be0942376c05f0dd9131603084a3005e13124d0c3bf16950ac625182b0933f0b8c79849879e4a3c641f9898703cd1a2e171868a933b0bf408947bd8f161e543de48f58c7623d2134c63b04d20cec12849919ec21c924c7c4d305a203624c6c5ab0e11195625782bf0f220a9420785350caa10da061c2f70185262626e8436930f082c60e4919803624624c2c2811b3d260e00b8d20927f13ac49f48f584d611dc33846af91ea1abc4a8498190ae3de24bfc85714f10dce0c4837292f704c408848a5850622924bcd07b038525de65f86d28f7b083c3de41138312044c396497185fa04a2262c40f098a104a0a9c18902a61cb2089c765022513160e484a3098a20da3acc01b083a084c0a587590e9d25be2a78440826f1b4c09b86ce92cf082c2de4957916e01a24a8c4af054a0e643c849498daa1b344a2c329096d16d631e85b4927f0b8c36a4935847224ce7918b1e9263122430e492f9f463c4a496c48108ba1412495c20f121d24a67d18fb0924b005c20e8ab49243105427583cc8fe324143f8491f84ae08da48ec41d0262085c831461d850a187248cc41d0e9d22762fa889c922717d42f78da2915b22b454f490588c22412488c285047520e62fa8838921f215c3c1490b895a126c11a49059f4a3d4c4c4877c907317bc77447ab90721eaa47ec257050a2cea47ac2bf095e0a943c8881b0f6610020a9c77302a523b61c182a691c7116c22b88df888a171c38e81b091bb106c098821300a5236e10981e691af121c7da48d586fe068a466c20f162523262438f4a8fbb17ec3ee48558bea2152458c5f5116122a62fa88a890ab17f442a48b18bde385a454c5ef1d4d22762f78ec8911b17d42f78f02911317d42f78de290ef17bc2fa8ef890ab17bc74248498bfa17ec73148458bfa17bc73e48438b62068a41ec5ef0bea38da0cac20f032a02c241dc45d15bd074e00d81d286c70d8c128482f859e40f2416c0191ba1209e70f80191b61209622e8ae4903b09f4240861c8ff30a2430e47f7803a006c6da47a788321e9a3aac0150ea91fc612b878b0f4226fc7af414188ba05041f947ef882e1f443e383f3038203ba3f6cfa10f42297a342c285091a1a123f1c48d12711f762f785f51db91ef60e1855101611ece16887848f6317842ef82c88f57083c54f46ed8bc2177c14b83db06ca1bb40fb47a79e3a1d5a3d2c4171a351e161028209063e08b23b8c41907e51dbe20d8c6b0e411db639a841911f9046e08d87c28ed7105c78e80ee8eab3ccc50547438d4a095c458473f802a006467b47218032106c10b874e8e3f29840a543898712068a38ccb2d0f85192e20b8f6d1e821fc47af80ef0c96186238bc30304111c5614c82088b17021c045858b03091c4e2d18c908e1f105428581ae8e0f016c23a82350926115a382c46116391bf62f0833d05c20e0c12946e9866e0d7412846dd88b6115c2d0857d0ac5023e0438a39011d1ac61ae827a8d530c9c29c8fe28d3f06d40dc80868d1f0c0c101468d88ae168c2b1468b841607120c1c183011d1a2620c8ab48cfb174c291466582b6199223ac46b08e919ee20c83f48cef0dec33b46638bbe198a33bc37d0ea119961ac81848cc7143442c84e48aeb116c45985748cc3169c0d04659890a1f3a32bc389034d) (q (ReplayFast.packedGroup 6 0x1f7c3d0893e82b312341fb409d837206cc1c84083880e0904222800b0c82019c1df826304aa1174041800f02b200d40178033013a07f403383bf001e00d400b81911e662a140d68c08832306b4603409d87660ebc11185470322005c0f78b8f17c6054c0c48331156a1ca41298fdb04fa027402380491fed07be00b81b9036606dc55a80011eda2a147af8b9317ca0124025818910bd06462a38b5b169a2d5400e8153066207ba0acc26b04aa06e40d98159057203ac11e819116b600740f7c8291e61064600b81ef0cd105660c8815883fb06b45ac419184aa06445c041ef83de005c4d241ef8d1230e20acc067077e003c2a3864102b22d6c5a68b6b16be00740188b55035a2d6432e815316fa0cc42468b1904a505660d681ef1812304c5c681790cba1d5c61287c1091a05620f7c0170bb6019c1df800f0a8e0ecc33480310cba1af40f7818f06621a245cf815317dd07be00b85db0786175c21781ef03fa2ad41a886aa8cbb0a6432e4669802e1a2462c465d8c82176c1d9818f032e27ea203c00b0786176c2e8826b08fd09060d981b5001601cc1208163048608f42ed826304aa11742e483bf097a1204041826b001e1c342038b5b169a2d6400e86690976117c32e4669890200d401984a116be2d543fc8b7c880f11740d981b502c60efc007870d097a120433480350066128420384e918c2306c5fb8017174e1fe466946698b92176c1d984bb08be40f43348609122a1a62386c4bd090206e40d981c905722e0438681918322106465c419183223132386c7a718b119a61d983af0446176c1e185d7085e06cc0da86ab0cd2199c41a89531236277c0a48c068cd3310c0c88c628ccf085c1098c2c8cbb2d6c5ba876b16d518862e485db0c06180425d41d7837206cc33341cd8a461392038c4a90551002e00581cd00e20f0c13b86130cd2250c041825503ae188422d84e9001e0bdc20382dd0246293231ac0730bae17240d983a90bb60e8432e4621878609dc30983a9074215741a18b5283af075c310866b18fa31843f68ba683af0f0c30981b90366075c25480c104fa18843358fa10f4208dc63e41d78786184c1d983a1055203ac03983310c5a19ac6308c7d125e334a0e6c0710786002c13b8613010626840e6800b04ee250c04180710786184c4a6800f03f218d40eb82dc8c6b19a42f541cd801601c41e182770c2619a431a860b006a08140e680fc8c6b002c03883c304ee184c33485fd0c691aae45f8b75083232b2335c01700362d42334c5d70b9206cc1d485db0742112c039865d869a0d0a31ac5db001609dc4a186351fce281231ac5db0786175c21789430b920e847f384bb0cd217ac302870d0cba19ac5d48b75195a123420c86348cd7176c1e185d7085e22fc35286ab14a61a0457946698bb6172425d83c30bae10bc0dc81b3196a2df45d884190ccf258c31a88970136221231ac1b9036618d232ec5db0b9212ec1e185d7085e2eb45bc8cb119c2106424686aa8017002c22e83a9076609ec23b865d0cd2199c52c400b8786095422e85c90bb6174421c847f0c8a09dc135865d0cd219ac33380710ea603f40058c3118721d7c53f8b8f096a121c467827d0c121a6a3afc5c9037206cc2ed802d017602f415284b2801703f40dc81b30ebe179c00589b710820a9405d48418cf2176c1e185d7085e002c2f384390b9206e40d984b50d3609f44e4862f1412211c420885310a2025c0534a09826622fc4678ba9090e32b24e4c01d041607b441a89c9026526de21c85c90bb60ecc1d084b309da0ab4102820b1ebe20d43c5878902663d4c791893f888224ce11c87b98a8e0cc4039475f803a175c1d785eb0c0a1b943af8ade8ea717442ed83c3087201c423f86670cd619a432e826b04ee095422e83a1136e24cc05987b9090224fc6168c310ea62e3a49fc255003a10fc3ea8f6d1e82071c49f83ce8f73175c1d783170d36181c37287b9003a29f45048239066201cc2a3875f1e89282600e87a10f363e947b683cf038e13ac50447b9985a30c45c787b9187124ce2e885db078610e4038847f04d609dc12a845d037206cc54780c1017a09f40178a9118622d6c49982369523007459d8a7c951f11742ed85d1078610e423f827704d601c44db84af090211745478b5b187210642454a8f8902117400e8a8b9ed210fa4dbc4390b9206e40d985db07660e8415489b70176030401784b2936f09541d783b314fe088c4db4a7f986231243788b8e936f17242ed843909720ecc1d082a9075e0ea453f8c8716c63fd45cb8489051208344db4a7f94fe1bc45be8c69150a3dfc52f4a7f97622d345c98a73850629cc5424a7d875e0ea41d983a116c63fd4099819094eb29b45d88b93050612144674a6d890e1bc4467828118d1296612a8c3d14b203f45b783c30bae176c2178ca7083220d410582171032330252ccb6f187a0ebc1d9822318ba064420a841d0832330452c8ca694d72ffc50d4a6985d20b72532c5a90a3d298628385fb0da529761708031073e0df481989ec94b70bdc2fe86d28fd30dfc3f4413f8a7204fa52cc6030c5d293e2d284e8949b13a427385330b52148a25bc6e5096e292629e84e4840f081c1628208873300d4149820505a60e62521c7f314561c0a51dc69909561c2a29cc5390a7e13922c2c5330b0a08d20d0c3850256) (ReplayFast.packedGroup 6 0x6d40db809108ba11043ea87df1e821bc45c2862d003e03ec5c784eb13f11bc600d8734880f151c0dc81b50bba2e14048845d0882101c3ef46bd98b208ce1198fb08d5700740e241778bae176c1f68176801706e40da869f001602220bbc42f02ed1a560dc81b3111e025c4a9435186a23172022c1b9036e22ac47b804513b51a4e3358bc88d2300dc0484669836606d403181628bbb06d40db84ff0bb9197624388211e8e10f228ec46f0a39196e1ef84e68c271814533438f974e2dcc63083ed0bae17241d781b9036606d42ed83b3199a0e3c21a822b0426223c4a9809713b6036c25a4561802a3cda276c4250f5911f603281608323142c41940dd837206cc0da8875013621c201fc5c9036606d42e8800d0782157c0b1403996de00fc6534037806e037401a83bd0322008401c800e81bb335c2eb80370c2a1724291819109d2008406e41f396de04c45e640dd878200dc0c885bd05ee0b7c16e81f301ba003a13dc27b0d56323a21bcb89169a292c5c2403f807e33021c8c21d0c0a080a01fc5d70b92176c1f6841b096a10d40eb403b837206dc01f803b10c90d462438b92806f00e401b427b8d56326420d8b6684830ebc1d9822a84673c6c53c40dd82be07f201cc5c90ba20bec31a40378482175c2e481b9036606dc01c803701ba00ac25f809d0d261a5409384370a35037606e83a107520ecc1d781910c5a2f14628825504660cc411c87a114262d7a119c3a114050376120819104aa0e8406e8c750c5a2f2c11987a104720cc4501423394262daa06ec03701ba0644119800306a2151c0fe839116c618b45e38a3f0fbe09ec2204391836606d40b083310a8e064412a81b904721e743d08f191ea6110c24080c104fa259c0f34351836606d40b181fc846700dc01c8255037206cc05d80bd04fa1a5434884810d260d4403983310722178c1e08c7d04661e747928987071e0fca1a8c351086f0f041c8410784fa291a06ec037048206440dc81b3194e037413e80c109022dbc083862d1799041e0098937127210642858cbd1576324a06ecc7903223cf43d0862d179a284c5b740b3836606dc7928f1907ee07ac2858970806f03745d1810718ba0a0412a823701ba2e8c0838c5d0502090465385c90bb612d41d080b3007206440dc81b3036e1e743d08f251e3229e40f382fd16de084c66083170c260eec01b81290a160fd4025804910c500de5b780371f12284c5e640dd832209ec06e41479576158206ec19104820e8405985c90bb612d408380dd028e151c22087df0c5a2e14203ca3f1699051e12a8073066208e43d081910c5a101c5c240dd84aa06e40d981b5028e121c62c8a5f05021e847a980dd110221d413d84410a8e05240b18c1281bb0a0424381b3036a06dc4038097121a1fb406e862d1795051e12a814704f6233c21f82810fae316479281b3036e201c1f9804716bd051e12a81b9036606d444c888710f60a040a3827b88ba18420a3c1b3036a3d54198814702c23022083c2410b92176c25a83a1016606441d781b9036606d41d483b3036e31e47fa8c75172e121c13d888710d20084044845d0ae2294421f850b020e1f5c5f48f1902520bf40f4804b16c509ee0d981b7100e06e40da80210112117421b8570807317242ed8241096613b41d983a10552064412a81b9036a0084044845d00720ecc1d082a90b92176c25983af03720ea40db8c79190e3fd463a8b9704f60a242b888ef113210de0238b62807300e465a8cc714da2ec201cc5c90bb612cc01c86f114ea2e7a01cc1b9036e329c62e8ba3091a0a243f688ef113200e45b7424183fa06444188240880f284c5a64391832236e42f585ff0c250d462e485d10abd09061d08191075e0c3c7f24191837206d40c881ef004609020f7c191037206d40f782418482022213dc48509122e7a0f7c3b3075209ec12a8011000a000c003801f06a2101c0f78bcd18f206cc0da81fd02c20cc411c8a130f4107be1c8800707660ea400283510c6a151c12a827b03de00440018407112a17240d981b50bb6174421b86030bd6196c0fe8161066211f425c84130abe151c27086d505c6322c11c87a10f363d4c7b684430cba071c624465d89122ed223ec1b9036602f405d848104fa3e746454437800600142eb85c9037206cc2ed842f0966039405e841902662e7c65a8285091229bc11b4407912a2d6c5b78b6316fa101c21b81c70f161e247a98f231266110a21bcb6305c60b7c19882390f423d4c22185470c69101e0dc81b30902122405e8b4c86a3007c008839103de09542eb85db0ba210dc07286ab06a211f420e8b5b0cba0b8c203850902e623345af81af01ea18d232ec0111e6111f612a8c4316ea2f4423e825505c60b7c198893488fb071c4e5878a880f175c1d786e50da50e461d983a90bea09ea1a8cc81083a2d8a0f7c19107660ea413d825503de090602b81fc83df324c63881b9036606d404480110006001c2fa81ef0c6e18d40fe8c9f0a8e058419882390f423d4c2218481091202f45cd41ef98e207bc039833117d507be6498547037206cc0f78c8f11ae1ca45cd87d910b602f20fec5c90ba2159431a41ef98e206e40d983b3074203f42f58c550c0e1fb415480bb1735064604183b3075209ec23e8c3516ce0054041825508ba0ea41d9827b08fa324c63887351f42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176c1d983a1085e075c13e82af03d618fc78c8171020e004c3924107979e2ef408341718902185401c83af076618b4326822305b21a54128820d187a30d40418456820f1a4c5e48bcd02e20f22071c1b7036604a44b48039035a17242e88f99147e07ac0f4827d0416083428d84e90aca063c16c864d0b7a2efa01dc43d07da175c2ed83f5068a1f44109820d1f3207ac01d810701c628fc1db842f0cf6146e620862d179d0ede0dc81b3115e02544c54107820e0edc5d3403b887a0fd43e8810707da175c2e4851b00760ede1db8a3f170900ee2eb83ed0b92146c1fa87d11f3207ac13e843d068a084c08380390bb6038c01d8123147e19ec21781d70b7e032400887348cf700e42ee8bd70bb22f4201dc43d00761cd22ecc63f12c110f61f686150072175c0d985db036e2dcc1e0867b0bb204a42858b5f07ea038c3e88b7d1f3218fc0f5827d087a10d44b0842e8cf718540d981b7169a1dac5af45d9836606dc2ec850b12d213a40938009007206b42e481b9036a1744044869f01062d9c333c0db0ac9176630a8039035a17240dc81b50ba20fd43e88f990bb20024001812316be13a407181eb16fa09f431f82530aca0b643268b510de2036c5b345d9807220cc008823e83a32d9c2ee8b50835700e40d68b59007206b460d83c1036606dc0d581d10a1604a409384e505fa00ac2758b8d0bb21e547db8fa507e612042438c170a0a11741e484fd181d176630a8039035a30240f181e91ef217620e8c1b3036e199c17e81d100120492333c039035a18546048107171a0fd43e88f9918360f041a281e301c617661068c1f184a301c31f8b8a83a300e40d6861518120fd43e48f6d036606dc17e82dd024a0b8c00181d0820f00e40d981b70056017c08382fd024907460d58039035a06e40da87bb0d3e301c12a85d8835700e40d681b9036a005449d40e5800640c2059c48103a100e633d81ab007201cc0d981b70c2a03940028009024a0bf416c864d00aa02cc63c8c3d18ba2f345d1801912fd02ce30a8c6d01ca001401c8073036606dc004812505b2193433d80b30cce30c400c8bc68ccf19ec0728005007201cc0d981b70012049416c864d00aa02cc33386bd85fa0cc41194667971e00645c240b381ca015401c81b300e606dc004812505fa049c28586150cf60cc43c481730cce1e740598b8f0d7a2d323f6c79503d11e764488b968f13322c4948ba68d7b0834506467b8c2a06ac01b83af07660bdc33d822b03b119ee0d580370be600840ef466798ea1af45cf40b3890e0a047d880b30f390d261d783b3006208aa038c0710cce318a0d5c05b01cb00e403981b3074206d41d48163068501c61068213188500e60dc81b307660e8430a803901ca00ac03084bf00e202f2072c0390c2a0ea41d080e502e615741a182e105fa0d243c4867b0012000c09181aa8cf7185401c80e502e615741d083a906860b8417e83490f1219ec3f68b4d037206d41db8b85002620cc20c80db17350ede31685dd171e0edc5cd47ed81ca1e2433d8615007205cc2ae83a107520d0c17082fd06920efc08a855d07420ea41a182e105fa00440dc81b3036e3e8441989390f2a07ac0f48a79013602645b1804b10bd1e2633d80e50c2a00e40b9855d07420ea41a182e105fa0d241d982a71726314460483350f12048c1df8115066a00443f687f99f4603ca3f6c011037206cc3f68883013624e23f6c011013224e23c4c1b9036629144be8095114d19ee30a803901ca06cc0b9855d07420ea41a182e105fa0d240db850b12d2049c00481ab0cf50d2663a8349173e0cd435e41ab8aba0e841d4834305be06e40da878916c6036c27284eb05c631c40d582f718611e262ae83a107520d0c17082fd037206d43c480db00162e6a3d6c62d0bba2e3c0d58b9a8f130a0453c87931e461e2233dc1b9036a036c0058c5481cb06dc0d980e50a16049c00489690cf600e23c4cf3d0d3d19ee0dc81b501b6002c64b40e581ca175c01c8615037206d42e880db003e00842848c6107660ebc11183a1054e2dcc6458bcf1882083433d8281174d19ee0da81b71372238407089168bb308340df443d837206cc4518a3d012a25ca072c3b3074218541538039077e175c2e481b9036606d42ed81b707a6016c06d8089001e002c2228033024631c462a8b9b16ce10bc2ec828103ae011c44d40398b9217442af8615036606dc0b980e5194e31743b581b30c2a05cc0728ca718ba31e401b83b3074206dc1538ba3087a142c2708789024a0bf453c87951f6e0fd420a8ba3194e2dbc01c867b1926008c3d64789806e002432ec0030d3d10f60d981b70f1103960b980370c2a151c1d781b903660ea42ed83b3074206dc0728c751fea1fb42df8b97090e15b421e865d0fae142c7928f1902520fcc17e81e916c6012402588688adb06e40da856c8fdb0e841d783a90c2a0ecc7fa817318ea101e0d981b70ed503960b983c1006e18542eb81b9036606d42ed85d107660e84203802b01220154484847f0d3e12fc21782a901ca225413d476b8056049417e81270a160154083c02b037206cc25f81070179101e0b981b3006e18542a381b7080e1dac62c88c90a161e264b4812700121a7a3b5c547037206d43af856d08811d7e3eb87df1e321d4e39b870d94f23ef47d84407806e151c2038b9b0372) (ReplayFast.packedGroup 6 0x5be2e485d1066201cc0d981b5035605842b28039074205bc2828a0303a31ab412a818f036606d40b0803905c20bf416f82e3078201cc00585c90372176c15c81f90532003c25d801103aa07bc285843702263cc4603416f8b9217441988073036606d40d581610aca0b7c1e081b9076607440eb80910246022435886390bea03f42f5816f0c0a09ea0f7c0350c16139420986cb089e03f20a8c18902a1075e62883351811074619880390742078450141ab80e617240d981b50ba2158c23e855e82e318e433a400b8356002a022c2f712e9002e01c804517e6002c22e81b9036a2fb42308bfd012209dc0b841ab808a002c22e81b9036a06ac0e881d70f7623fa0ebc045035609ac0e8c56d001506ae005845d02db06e40da8690829304e41a140458016117401c81b9036a016c04486110122036c5f18b5504aa05245f78a810f161e845008bf90bde180c3918be9007206cc0da823905ca0cc40b08bde807f0a643d7400b807200fc5f981b9036a036c02d8bed02462f8c00e800b02be05245f78ab5008a17bc301872282bf06e40da816c801700e401f8bf3036a06e406d8bed00b6048c5f1801d0016000c0a48bef02be12842478b3e82bf00e45f4803f17e606d40dc80db00b6002c0a48bef03922e2400f8bb917da300414281ab04aa057a0d5c039036a06e406d805b001605245f781c917122fa46008285003e2ee45f6812317c6024423b8bfd04ae057e11b89cb0f41037600680070d3d00fe06e863501ba10e40fe85c9036606d42e8854708821f7c39b803f05f6058201fc03903fa00fc01b8be9037206cc198815f047609f40d58b890cba02ea0d5c039037206d42ed8fb1050a2f94600860912da047a0d4c0190e6906461de863f1fbd037601c80dd08821f7c0d684390b9217442b28bf709ce107c27e8bb90de22fb206ec0390a8e153c3348bde801700e40dc81b500161a7c06e8bec82f30cc445a41738bda227a06fc1b3036a037a0b8c26b03dd05b604480830d3d052601c8bed02ee2d52091c1b9036a00843dd800a81c71eec01b40df8aba01940b140dd81b600da025c039181e2e6c0a98bec808b00e41d783a907660e845aa8c0b083a2fb2021c3bd12a101067d087bc807b13fc272403980722e0201dc2f90c9900e601e803b0c2a00e40d685c9037206cc0da85d1036e011460480410092012c091885d10be05cc0a48c5910da10643338c54808300f402286150086318401d861502e61774020404380760ecc30a83af01c6088c0b6803d008a30b45e1804301be3cd2021c03b02da185401c81ad181217240dc81b3036a17440db88d10292239c2b1856502e6036c020cc590832315201ec03b0c2a00e41d781b9076606dc00a8041002600f4021886101ba18b41114045808a05c401d8615007206b42e481b90bb60ecc1d081b702e6304c0bc841b080e303c60f8b8d0bb2309425d82af091a0a244778047113105c60228039035a306a0b6c1b9036a06dc4398047118d048e01d8039035a17240dc81b3036a17440db80490096217442f81490ac621b2022c045189a038e01c81b9036a1eea022c03b041a0ecc30a83af0376088c01c81ad0b9206e40d981b50ba2038c023887310fe3e840a480451125038e01c81ad0b9206cc0da85d1036e231c4688fa10292239c022c5650c82019c01c878b0f2a07a40f382fd04fa093c12a89bb037d00ee01c81b9036a00ec5c080450c5a016400f864d01121a7c171825504d6250c15b8033187200547984045970200ec30a8039037206d43dd805901c6316461c820d002a05b41e0816f001e00ac5cf8123008905be2eb85db00462502091c3c1007206e40da87bb18720164007869f024609544cf82dc808b024c5c08039037206d43dd803b1872185462c820d07660ebc111805912d213a427280890a9a1efc34a804482db185462c85d70b9206cc0db83d3020f0bf450640e3807201640dc81b50f762e0430a83bd0066003c008802318da2f6c6518c4d01330e5c000403b8072175c2e481b9036606d40db803b05fa0f4c0718099020e1eec5ad4107803200740e840e3836606dc01d82fd0252142c1fa87d10bae17241e9873500720054009801701ba18b42ee8c3481bb06e40da87bb177d02660d981b700760bf40c881288077185421e803b01322f0c3168c2d002a064401d861518c202645e1809d8a02139204cc6150076318421e8039036606dc00980990e6a20cc3e887c70a160fcc09384e509020d4400484eb0c82115c22e83c91576315204cc43d002600e40d981b70056017c04e81270902252a01dc43d007206b42e481b30ba206dc01d850b12d204a4093802b01322e9c27484e509d603745c280130e4a3c640f181eb03d22ea413e820b041a2e3c2b285f303ba0b640c740dd8c9a0b8c3d64099836e06cc01d850b024e00ac004843d035618541f685d70bb60ecc1d080e30fa20fcc2408487091a041c04c80dd055e05b41c78349086a19ec109869482db176401c40dd87da00e40d685d70b92176c2e881d7086a183c33d856319a61d0465e40998906165c0db81b30b9206e40d483a100263e843ca81eb03d209f413f82870136026410880dd10be1c2c0b7816d0a52222c38883ee820f10f430a803b0a16038c3e883f3090e12043e381b70366049c0158009025225a41f680390bae)) (q (ReplayFast.packedGroup 6 0x986005828e8483002c3c6423d8016161211bc00b13c508d600585748463002c4f342118016152a0fec00b05fd07ee00587e083f3002c46f41f38016238a0edc00b1215075e0058474839b002c38341c9801615e20dcc00b136906de00585b4836b002c13c41b38016140a066c00b019906b6005826c8357002c1ec4183801609ba0bbc00b0ef505be005871c82db002c437414f80161b6a0a4c00b0725051e00586a68267002c1c6412380160e02086c00b0f69042e00583688213002c1bb4069801601a2082c00b05cd03d600582ba81c7002c13040e1801608d206fc00b0461037600585df0826168c46584e50cc614b206dc46701ba020e002845680d7002c04180dd150e01ac00480da81bb1084233845707ce002459240db93c2116a043c00b08de17dc26383e3000a000c212842308420dbc2da8353046a15fc3368675059e1e62041c00507be115a039c061129d00ee030836e806f0c840a1400b807606d40dc80db0016015c0118087035a00da038c7350fa20fc2026c04d021901ae3018fc8807317dc4ac400b80e2002c2e485d10aca175c01c852309d2335a022c487087d002e01d83bb0b92174400585ff010617ac022807300d6264c225856480d700ec005804500e60ebc1d080390bfe020c170830f077617ac2e485d101ea06c42278146808b00ec1dd800b0bfe020c2f5806b0089020e01d800b0bfe00a41d781b90c160ecc301822b03b606d40718071807606d40dc80da80d70ea41d082430685002e01d80390bae17241d783b3074201ac28f8083061e088c06f807101ba002a041c0830b9200e42eb806b0a3e00ec0dc83bb0366176c1d982b90c1600d40d781b115261e1414c84b90c823fbc0a440df8b9200e42eb851f00760ebc1d983a1061e088c06f807180e217c4301842514ee18c400184ed0d8e0b72038c07116ea2d6c1078b5e810701ac04140df801606cc0db81fa81bb037408581091fed037600581b3036e2394082895481070ea41d08343035501ae01d803907520ecc1d0806b0bca020c1a181fd00e6280c0e4863d089e00d41568a870f09020e035803b0b92174432085651fe501ae01d83bb0072175c2e483af075217441d0804b0dca17ec55d84fd0bd603f450184e70d9a10141a185650fe6019c1fe404b8c06299a023c485135900ee023806b075e05bc2eb86030dca00ec2ef80df0096328c04185c90752176c2e8847701ba1c0c41f406b8076011c03280df0096328c041845d0bae17240d981b50bb606b40d581630662111423b80dd0d3e048c3358003156a1054207816d026610645f58b7904ae2d6a023c03b02de0efc0258ca3010611742eb85c90bb603743358adf09d6011c5ac89251836307c2f784e70c0601aa023cca30076176c025805b0bae020c2e480dd0cd605bc0e4845d156a105439287630e523f6c56f869f0006002c0708925029e2f445c286030312103c0bb8481008e027a0a7c415001604c40bb8189029d05de20a800b037206cc0db810f10be142c0248411035e3fdc3018240829f13ac01d81c900962e9c5d484e70c06111420740e18096117401d85d71946020c2e485db01ba19ac0b781c915be13ac392876300162d445a68189029e2dcc0708a2d021d05be01d804b1946020c22e80390bae17242ed805b01ba1a7c335816d02ee2b7c27581cd16e505b6651866b0096117401c85d70b922b7c27581cd1955039e0988ab30ec2039a06ec01f030500ee0b785d10bb6012c02b847f03e606cc0da8161066206e465180832046000c01d866b01ba11742e4816d16de31e40bb8925156a3ecc6538cc1082a09f40eb416d82de05b42a3804b08ba1104651803b0cd63da20ebc0bb03ad07ce0d6816f8ba217242b281f309ce13ac0b741f3997a0ebc1d483b307422cf4651803b0cd6012c22e87350fbe25ba0b7c03b194619ac41d804a82db175c2e481b30bb60d320afc50105f21b5201dc01f0075053e005872d0ee6053a0a8c92f05061c941988f3a829f06240a787b902a103ae1e08fc4809717240dc81b3036a17440b7804b04fe0514075816d0aca01cc048805904d6057c11e80110006007c05d85c90ba205142b2800b03f208440c482e50e4a13a43b1850b021e153c0f942118a9e2e8a0fcc00b02a62e8c2958bac81d707e4025827f028a002c10881390a8e1414033816f037206d404887bb02be00440a982370006004412a8f3100020b8c7b682df038608f410580eb169a0ed45428ba91726188410242118b9206e40da83a90ba20e841a18211012218d417d812305be09544cf8c3084ff07e413f8c2885cb002c65e82878a9e054a13fc1ad191505262e483a90ba20e840d58563029109ee030880e842b151c0a9404b83f231c40d68c0f02de17240dc81b3036a17440488059011200440018215192615942a78073009608f405d4215837206d402c80890022024412a87bb036604e42a3804b057203ac13e821483f305bc117821103f108de5c78b5b039205dc61c42118b9206e40da85d1002218d417d808883f306e40da809104aa2faa0f7c2851f65075e301889513e505be2e485d1066201cc17d816e83ab18dc7ef416f86620b7c17c816e83a33e0452f416f8b9217441988073036606d40d581610aca0b8417e816f181e2f2419a8c710a0a063c0e8827d18aa07ac3ca8a1316cd) (q (ReplayFast.packedGroup 6 0x1b64050484385a21afa420c32b11711d8600a8d008e07095c3814311862220c2074cab30ec203a21b9c3730e4920fe79189108f4b20fc3d28d7e907f273414082851d31120e2418100876b037428985df00ce04341da84931077154c070453d8d9e1b5429e8cbe906b005410685448f7f1adc07b43c9875e0f443df802f079106c62bd8859036120c610b801503890f262e283c886130c2452e47638c7e1d8a333c4a10ccd0dbe0dd836e84370c7c10d4689802e1a222d6c4890b5902ae01780aa875700241d5422b873a08aa0d8c0350361203e19f8842873318241cc46af805a1aba3cec3250f3914ce00f853285ff016417f40878c72021a405c607162d201e17c8a608fef168c50a42ef866e0bba1f7c31f07dd1cf6257873c8fcb0d6c3f945858afa16121d7c53b075d04be304812e88cb18fc232471f802e1c7a0e4c42703911f8614581fe809f006c098804e848b0eec12247bb8536094a3dcc53701c11ede32083e0858f092416383b987720aba3dac5a90b561a8223dc5a90b561a5a045c47b01151e963d28d8e8f6314d426e80e08f4b0a0c6c344df817a12c43d242d585aa137a3d6c487126d0ace24e82b28f4b127407047a386fa01a23cec2cb205d1e662be85a101c11cde33586e98ab203822b7c7df0e6e1f547b6825713e90c762d085230b961592130c63f063a0b64374826104a510f6031834104ca10f4128417d861600c402e819913fe05f4170833f01be15bc14882d1017505f60be833902c11e3617682f301bd1e2617c85010ae51dee030802f036d167620c8485126d04ce2fc859d0266166a3b9c7f7159a39023b5c3410a951d8e14f805f049e01f405f473d805e2cfa35ec5c50c7a1af2396c34105b51cae3e38f850f823c6438ec1e90e27275435542a9882e2a7a0f6c2c5070607b415440e78026039a2c3c0350c160812299c17b2045127e2ae806508aa127c24984e709d2058c299858701c11c463798686871302f41c480be8e0f0014172c5fb05c91c0e1428a83164640d236dc45308ae01942b146bd894a0b221c2c38501bd1ac6106820f1a6d0dbe358836f1a591ac6106820f1ab11aa601886a7861606ca2bbc797213215da34fc10507cd1a5623380e08aeb15d45f34693841e15121d0c003000a168c2d380c483670e8416e40db8926036a01dc03b00c206cc24b83fc8d233f9465f8a5a8413081c10488b7072919ee2f8826e87d305ec1f446778a2e00cc336c03709c919ae27484e70cd3144c27b80e08aeb0bd42ba82dc89870224261808a8ccf18f44d386070012102c1d784568cbb1b5c0b4465b8bbe1b4a32bc4170a5615da326c49708ad16c62088a65081d02e62d880b90cad192e2fd84fd07c6196c81843f18832005c1f884430a16151c5ab83cc821f1d9408746358a6a1392316cf8308e2016c310c5e108ad013e461804e895700ac484436389560d8a057c4d3015d185617c82dc8c230be42ffc2df0d7a0b72119c2fd0465120e241809c8bbb06243f245db802e00742df8d208bb30bd42d945d78b4215920b8c47702e117461bd838502c109de31b82768867015455c42778bf2295c23b8277063612a421986708b932e942dfc0110015086e187821b01bd08ae1cf8307045516f6246861c8b6b0c0c53445ad90161c6a0bac06102e9165e274858d89ca104c46585a30af6216407041ff8c7607fa2c2c5a3099a03822bcc3bd144d15d61bd81df03ba0c7c0a34571882a1d3a2b7c2910401152e16f854b05c115b62cd88f50b9e295a2b4c5ad0fd51476541848d0f4502be0578648898f251c52b85a308ee008c28e85f701da131c29d88bb01c115361628223073a0a9a2a5c31d031e1ab43db80688a9311bc7014545a0f607121dac5e109f608d20b1c163076a059a296c69b07160862295c50b177a0f32294c033081d146e23085708a07083c35544ed9f6e3e9425ac3f303820f2a11bc55d046e13a2256c0d5011111d628b847481bb037427444999c22145c772448f8532152430f44838d5203ea11bc5e10aba019411b447d883a085c325856888eb13a401980dc88b7168c001854d07ca133c25a844f89ca154c082444b89d208de11b84e6888b0c2c3a8443d85be1dd403442d385a60c7c06f438b87161c2a21bc4f709cd10be1cf870a880f114c22a85e1000a0faa202c53501c10fbe1bd814687bf0f041df85a50abd002e0058fe487b3188c48343d385aa28da1e4c42f095a1cf21dbc5e10d990cbe19785451fc50ed61bf81a6876721e44b243af8b060ea626a80e08743082410388b705c20e561aa837d01bd0e4e3028031061617bc0b682790bd50e3e1f584c70f610d4e1fe85f706a603d428e438d89e203821c0c217115a282a1bbc48505063e72118c4fd04610dbe75482171c950da668a87a51a250d9e21380e086c7126407041a5803a006475b84ff1b95029e1408283014d06860d081a486a30074796426f804e13fc137434d8b461cf20d8c60b0362232c2d180e0806f049c096853f006d0d263018033117a16dc28b856f0b460b9c465855501c10d162d385ad09d10cee19d836285ff097c145824a85f716341b3818485cf139438984e885cb13f413742bb8e5608e2137c26f09c90a3e7cb81e6800f001c2f5427f85c20b7433b835501bd002e005839484f3002c435426f8016274a136c00b12ad) (ReplayFast.packedGroup 6 0x752072c4a10c0e18f434d821901ca0e2a035c06b010f021c25086071842072400487410aae138433340878942181c31e80870b8a05bc59f80090602115a0b7c5c50942181c31e81fc810f021c27341238aae20ea043c5570aa61132035c4a10c7a048c22b84530012269c2d086db0af601ac0438eda80d7128431e812308a6115c00489a70b421b6c2bd85cd1db6128431e845308ae00244d385a10c0e103c0db806b071e0e2c385869b073e1b02091c16f0942181c31e83a90372269c205905900121354701874100d6048c2d282c883730ea40b781b70942181c31e81b91c06036c03582a7059216ac2fd8240837300cc0dc43a982de1284303864508e6152482c8511075105be2508a5702dd1136070850d09c9072625086070c7a103c4d3851309c20ebc229416f8392128431e816f107107f626d852c82df1284303863d02de269c205800909aa1d042ab81fd03f105be25086070c7a144c286816f167e00243a087990603135c296416f8a2605bc1d784e6839312840e48926854f181c03581230b561af20e4c83d0942181c31e81c90ab63b6c06d806b03f30b241c5870b0d360e7c59c41c9894220f42be81f9089a151c08186070c7a1dec36e86610ac6102c2e185a50d42086435e86b700d607243138e2b1b1a3a4c6a08189054e0fec1808e63002a08344ad895d0dd6054a153cd8d0312040c15388ed1d660e741be83351fc61c9a41ec4a10c7a20e602d84568d57085c15d45498a92384a294c01d002e346228cc2130c31130619384c088f7083435543a98a52416428c83a8836f001400181b6885310a407040e5894218f423d85a5134e00243a0406b894210942f8806b01ca2a1a035c63d094201aa088c74f026210545948110807711bc01d83ea8ca7118432948298bde00d40b68a9d06060c1c06f878d20020b7a3eec3cf20fa1f0c1718f2314660b7a3a6c33d01bd113e4378562872b17843a684b3072a113c27343958b2214ec070429b851a0a6c034839513451d961a288d48ea317842ef869911d216bc385471d82262b4c0a9471385160cdc06f41b1806a06c2387c20f0e2607d21c6c5570aa60e34272431990620c6452a41ff866e017c0ff80de8ddb019c225468984163cd232bc513087713e4070440989ce17d42f782df0fca21b21b9c20f003a1c7439587d10cad06f621d81bc83cb17842ef80df07320a4c10282d3147506f61c3841282830bc447c4109891a102448840e795763fcc06ec50b0a8e2322059c33502a50136059887701ce244c0268839090e21543ee801d1f6a151c0738913009a20e40598877090e21543ee801d1272142c274888c809b039c48988550fba0074026803510ea22a410680dd113a0a040f240dd828201362f085df10e622a4026889d00b2042414a828b0546214c103404d809a21d443988a901ce244c42a87dd003a178c2ef820710ca0bf445880dd11121ddc1b9883c81bb06f442a87dd003a013c4f58fb2809b21d443988a901ce244c42a87dd003a178c13e87510b0e0bf410588651162037441e8777111204c455980010eca1d1402640dd90e622a443288b104fa1d4417e80e7122621543ee801d0226142c06e888c83cb3e847d9878b066220a40e241bd90aa17840f2889d00b221d4540878b0f2a06f443841e581ce244c42a87dd003a06f445484b510e906f6059887710aa1f7400e85df006a2c720a0c00910aa1f7400e803510ea22a47d0878b03c9039e0738873115200b443a80b310ee21543ee801d0bbe1a2458e883881cf21d407388390fba106443988a9005a178c02a800f003e2224376889d10aa007443288b1009e00044fb8745037a1d3a073c873115200b42f18055001e007c44488750dda227442a87dd003a177c0a088b100021d14027820713ee0bf40de8a4b0e1e1d3a027c45d003a3cc407480e704aa0f140b5804f018e02420a0c14110e721cc43a41e590aa08343ee801d0bc22a140e2825505c6093c13e82dd05fa215c0f2487390aa1f742a8c20d003a0f3600087251eda3c641dac87b0389050643288a8821f151c0a983310a9502ce43a8551115222340a0889d0dda244c43987c70fa221543ee801d016620e401a810f0cc60ed444440b388321a241e6845d09d6141405984e48aa321d442a8141113a019c3ee801d0bc200043928f6d1e32154243fc78b0f2a154223ac2811f421e540f582fd11820b820a0c87500b6050448988550fba007423a88a9096b083442d44758282244c2f184b5107200d4007810f003e2222087c035111a08dc23a80dd107a22c4285810e896b21cc3e387d110aa1f7400e85e1083212d20a0c8730f8e1f4442a87dd0bc2177c2628061107210640a0877c8e3b3e647c2871c90f727540f448758bde17d46ab487390aa1f7400e873490cb00c4185886490e31544454486f8bc2018c37e843c841300b4104486d85ba1b4419184b690d70074394c7290e6a1f64434c7c717e921962ef81b290c70c847f14375862e0dd42408fea90870e7c42143758c6e17b41ba486188ee09ea42fc06700e609ec25481f1053e149c3d7807d0181217602b89c4822b0efc08a485b8502264242cc79d05b909fe24482851f39081e01a820704fe22dc16e48538606037a428c5910a76129e25380e0908f108c2868410821f0624098810f156504ee420813a8db3)))) (q (q (ReplayFast.packedGroup 6 0x16e2077c0ef0f861f6460842bd890a0aa649c8ad31f6908ae5698442808b38d4022803d1c66388c7168e39045638c43278e3b08c215bc28d80ef1c5235d43e082bd06ca1fd471e820b0551193e7188417003a38c41e08e330846123c71e84eb0cb1123e3548634845738cc71c8e2d1c4600f401a822b1c76199c2478e3d0d4a16e46ba82b907b604840d845b988c2122448288091022193c3738682845700f435481b11bda142c28985f50d2a08ac6d984eb14463432247c035091e18fc2dc861f053206bc08d81bd0d310ae615c82970f660d9234ac4010d29123e31f848e8d6f17d427285150455100617c85010811035e289850d01c200d426e829101ae100234fc0d50711011671a8e2d0d3e388c01e8e331c621adc71d84610ade38a435e8d75008a1f547a087571a191af623082bd1c7a12143d38d0c8d6f00f400e8e331c620f0435488950c6a38f427584850d571f3c20c8d0c8d3f1a7c71a46a1806a1fc234fc03d0bde0d246f68043006a06c40b686950a160bf46d98a4b1a19195e03a83370495096e01a825b0086191c0d8865710511a5620f815f0afe2132334c4190eb61dc2333c0351c5a38ec3f88e288cc70384213841087e70fcc3e787cd09d61f6453d84e68cc31d7c221465f95a6208232dc023137d0a8e02c846505461bf406f459988320e5a2c6c8570b3110d600f89be862b095c18a403d886a1632013c03d004d10d627b8e3487cb0e7c8194027804e13fc3ed84e5063a143c28a85650b9a0ec421a83e4807b00f427f87db0762139428985648c9713f43258abb07c616845074241884a17c411884fd04822a1c3fb83e280730eec01c464d89fa2aec7f983550bad192627384e50a8e142c7a645af8b5e2aea2c6c58d1c590c5e18b838712bd16367118e351c661924714858d10d638ea324c3c1003a38cc71386491c72083c2b78e3b12da38f442b830c8c9338cc71383c1003a15bc71d88950c9238f417e88a48c930f041708331112a24bc71e463589ce0c74272458d8782185a1bac27d04aa0dd22b7c25708c200742b78bf10fb91046017858d082118a6107872b01dd05e612b82dd05c20b8c0bc41d9824a1ea409541838b6a060c0ec46278f1a0b7a0ffc29b04a503fe066833d03fd01be01383bb0bf6201c30a82f90a0e03fc08088c5065e01bc514462185c6140a2bac0250ae916ee2dd897a872310643e5422b929208ac27342c387221e8c16145e989d642722e7c021001516be289850d0bf613f41aa82a701c116ae0a589ef11b5163626e840e8ac7145c019858d0b6d15262fd84fd1fe62aec36a85a1045715fc2b2421b85ee17f47f2853d04560c2c10d835b05bd14b62fe81fa8a37105c28d44f787821c1c1188f72822307a43ca87490ece044210fc0df043e0c3a278c5a10f7110162d0840489bb14340ed44a78b5e1c220d0c1a1024d125e20d8f8b11b5108e304896c80e3121c038413d8a7204f2210c91f1efe282a06dc4210926036c296842287d7349c6a7820f1a310d1e33a83470ce50f9e02d84c2826b0d6c09a43478bda173a082c5fb09fa2aec08283e2846b016c27b83eb09fe08d423684c309ba134c31083e6846b13c427b84e9046a0d1c08284238bc20f9a1f5c55d046e13a434f8346872b0f941f584cf072903ee24b84a6807b00f4013842309fe144c28b83e508420fe41ff866b01c2160407d452d8006001422b85e5081d0f2e032855d07ba11542f483ca89c714ec31a43538046016c1a944378aa610da26bcf851061135631e845708b212540914037806600dc2d385b6884713c421183e307ca000c331445388a620da1e8c4d709aa0f4421186e909c5144601580368653136c37283a506521f9a26dc65b06c21b320c5c02b0315135e2be858309c513060708537149112863f481a2893f00bc206447389b21922236c4f10245114e2f282b0880f0a64101438b8c52252210cc50d0a26086420384530bc20e2a203c50d092619a409184e68717144c286821908a61794203842107162a22203c5130a1a08643348123080d114e06d812308a511a60118114889b109c030812301c20ec422a4429804204520a3c1470a950f2e251849e8293018401783890f62103a0a3d04b066e0cf40a381488753287406f438f8afe1b321c5c00307cd0d562fd89490afe3fca180c2571f850aee12b82ba8593095c35542a7884240c41f18003099a2a22120c4250c950866236869483fb18e423984690f3208d20f9c0610c99020e1f183eb099e020a0eac8370afa05d20e4c7df10d106c630584e5036213a20dcc603119610a420841b79f321d4a0b7c0650aba084207dc101098203ea035c4a100d6249a08dc62713610396170835505b901ae02d806b0c7a181c3bf408782360f2a035c16f094218f422b857d03e6021c303877b077e06dc7518d9b1e0601ac3d080e51d8a06e43b585628373169435e40e58502247c42285ea80d701ac0438d4f002e18f4250860708ae11747d283cb082a102c2d084a10c0e18f407284d703f106de31e8607094201ac04381f308ae11740b7857d0ef60efc0db8ced1aa2349c0e481b90f2a1e4c7d28f230bd63f142948d190796247c20a8d350816168422741c984fa0a0434d8d3509ae20bc12741b981623f1468c41b780d618f4250845708ba24920b7c4a10c7a115c1df80e50cbe) (ReplayFast.packedGroup 6 0x16043324053802e014a228c0170b3910f63fb8597081f143433140ab8c7e02aa153c5f10c0608c415341638a9e3ed2034c06902c6103c755442fa0e210f41c18264881f182c01a81b305fa06c436b86a90872142c765832d0db638640898da4865b0f041a0806310de02dc0b0889f09c206344a441638c06058c196868287f3153c45043d9935a25bc240845d0efd0cb611889aa82c701a40b186031d360f04747817304eb1ca4756416388720d243018035036206cc28582fd04b61fc413a81630db635f40898df082c7096c72e8603006a06cc0d885130c8e0d240318163030109d621c832d0db609d430183c11b22362c1c5c1730e52369a13ac603006a06cc17e81b10a1610e41a483c102260f642e3848104ea213427384eb135a1f547a08e091e5a0e2a1ecc1b10a16180c01a81b305fa044c21c8349078210542a78e091eae0e2e70d81731c010606070842703010cb63018035036606c42898439069206040d885130c8e10ba0c0c5c7030212e20b2c0fd10de3802045c60712d901a60348eab00d2393421c806901161b6c21c83490c060f041c5889502ca15bc341832c871710e41a483679bf61a744988d84865b37cc3fa8d7e82cb15346fc408b80d2022c240816509d2151c7da416580d2022c21c83490a1a2024034808b07f2144c21c83490c0608bc25c876909a20f042f7875d0c5618bc32186e104460e7c165830f0ce61b1416e408b845e059404583670a261434301832c86cf144c28684390692109c3f380e081170594289850d0872180c11783c10bde1d743fb864301c21ae4213862b164218bc37080090006088c16582d10115059630184e509d2102c29d85590aaa0d9a034c1b10a1a182c01a81b302ca01a439b423d8afe08f4273406984b6182c01a81b3060e0c0c0d885130d5208bc21c83c100d20fe425c82750ed2134442684e70bde1d744e8862f0c861b0c10f84510ce501a621c860b006a06cc18383030362144c286822f0782103c21380e1076217bc3ae8a2b09f2190c2bf86d5076e0e2c1ec820500d219ca40bccf1149635a2408cd6d1ac6292c675418189a20c1c1818180900f37c46908a4b1b7d05960b2880690131f9c1b1480783621434305803503661cde35482fd0a1623cc3c48e191bca292c6ad466b8e6e155433541658c1600d40d885130a1a0594207842f884e10ba0b2c60b006a06cc183830303621b5c289850d0d5210e41fc816509a206062f78819043e0bcc47c41658972038454e85550356037c0c081648d3b1fd46c1454d8fea3602196c5ef065a1ad4217c7f701c10cb6315862f065a1534111842f0d391fde2aa8a2a8feb0cd414342a794ee2a1c27e8513054e12e23f8c03515262a1c28982750ed204123f3c0570b82058e0bf855502c5029e109841d165e029c46d40ab877a02ac257805f053e00bc05f8075049d1f2e3c682dc8937126c544430d861a27c454f47c589fe120a3e0c4e31312144c1c4452f8a5e1c923dcc019002a33e2331c6030a26198a147c283090a0a3a3d9c3bd1e9d1ec669d88951a711af602a86bc8f5b1e3406f89dd05b91eae00a801d1a7d1ea63858d3e8f4f29c470344c98992166a21fc489087d1e8e20c80150e6a20cc3e3850b177a0e421f9c48507e51e6600c80fe81bb107c06e809c8f07357c3948d428eff2bdc0018a868ef7121c1544229890e08a23b3c015003201bc67d476380b201022bcc5ed0af10ece6dd801b1cbd02064b2808107651d7e42f802b09521d8c13d475b9ca201ac72d4757883213b23a9c4971a310b5e069825f05ad1cfe00c801519f51cce00c8dc88e4f251c23b83e68c33007439f40a78c32029c028447b90f611ea38ac8951dc11c363ca87a10e191c2e00a820d1f421e540f486ff85fa0b74374c2e30ac11b9e20c84ed10fd0b1e163824e8dcb007c08a45958c023bc207ac5950ac1021604280f48d97083c42d40f58bbe205c011847107c203d4224408580b6177c40b8f8307c202144284197832e1a7235bc01d0c5300546a045d7803a24aa2cac2e308590e5e00a820d121d0e3e365859483eb017c14f87ae83c703bc71a40ff841e1c9479a8f1905c61f140fa40ef9c6600f407f86db1c460e3c2ef8e270c1618247188e3d090a19342158e2d1b66007420b80ef08c238ec686876f0f9e078c6f640ff871e193471680ff0db6388c107838f1c6638c420b86290e5611843e58e3b09d61adc31a41e389d61ada07fc38f0c9a38b4719803d0c0e1b6c71185df1c7a10ac6d98d0d041e107430d85d7072e38a471d878f03c61e0c17e8d7505c20b7417680fe8db70e3c71c46c18a162aea35ec01f1e71186e00a858c8baf10743d58b2e871f0e3c71a440580be3ce21c7c03d0c0a389c711803d071e180471985df0d7a38f47168405085636ca202c485080a3432215c15f083e3fc421587e483ff017c07f81ff05bd10ae0af841f013a1bfc2eb440588321dc41cb87c8871f177c27e864b1fe62aec215861b071e1012324c4fd0c911af63018e3086ff0dfc1a1469588320fca2d8c4150f5916a62e385b10b52174c25c448f8e661d42245cfb71ea62362114c5fb0a0e08a4462841508ba122a022c5fb04dd00f634a8045007a38d427e848e8d2b011471a8683848216ba333c0552145196601682911535046e01a873d0e2a046c40d464f8d4a)) (q (ReplayFast.packedGroup 6 0xd240148ea11dae175c77e4181805239ec0148f01088e00a43d5818102a23b0c83884ef05fa0b8c41a8d4c830300a475080291b3206c428980350c1606cc50f8447030200a4780860b03621eac1968efd1d8607bc19882df05c60c446a641818362144c28680350c1606cc3f38180888f00a473d80ef0052111c6cc8f011d420e5c6a6444780520fb430581b11b32126476b801d0b390ebe14087f8834300142b185e5034107363058003002216fc08641a18422155c2a980030a2e068429c81cc81fb08dc1e5855d036203f42738513088e0ebc2e345bf903a042a014c02900220b9431585bf005118ae31580288c5f0d34648462b8806188600e85f1802a350a264c4c90be1185e16e8a3105bd17f673380171a3d17e62fc801d003636aa2fccdef003236b22f8c7331c9d17666a18a4b1ba916e63b08a068b1b172469280131b81159630c8b1a8993007400d8db6890734c400a8e4e8717298c1c54441888233a400e8cea8883005400b8d768807260c7344399806a0e2e5938e4086cf00d453140298b9e00a2143cfe505ee17f416f837b061e0e94130ca4313b901ee31d842e807b181c03d85ae805300f46be803d050e36941308da9005210e42c68d8b0732193439a8d910e4a072478c84c91b4d0a1e21c8261054e00a401e8da91b220a1c0a88d8a850f180c1de838a84c300f46be860704c216bc01e83bd12da369c4358d9084c300f41de860712da17bc03d81911afa369c6c8856f1b1501ee3018366807b00a401e8261050e01ea1f1cf9908150a1e014803d08720a1c28b80330ac616dc2728abb0bca13e4217834d0ac90a1e130828707c63a2a143c26108720e6407784790c9a3e843c5854f050e22841988f111dc6188416f439989de41c417182fd106a1a4c6ad4261877a181c4b685af04c217641cc8e690b723a221ccc6cb08810986303856304c20e0e70487291c3500f601484390c0617c41cc803d00f711d41f18ece807b10e40f083490b82180c1de8617007a382470d84831b5d00f630185f10872078403d803d20e20e0c17e89811d1501ee39a87df0f8e153c20189ad1142142c240807b1dc50e0e21c8349070517c61de86030eba25b431f836708ea176675b87291d9917062158ff10c2a1e2419f8a388b7306dc0e445758856107e20f815f02821fca241c6f103910e0e277834120e20b8c50183831efa27a223cce1d12563862130c439029603bc13082fd05c20cc414344419e1e3b2c2b78ede84c3181c0a580ef02261c7428583310b2e0b7c170800904c1100e2a781531f7a044a1f1c28908810d9e1208231108e0d9a1ccc2a70b5d087628081548373118454640698b96170c28681b880531704014860b006a06c40d9850d060e32fc03482f70d220b7c512821b030604d2034c0290c1608742b183bd00d2185c1cc8d711c3a100c7004399805201a41de860b0c2e1704061821d006a06cc17e81b10a16205c01a860b03660bf40d8850b0732100c1f144418e6a102e24487df10261c4438d4403850a228437c8fb287c734f45258dca82cb0a1421040698052182c2e085af043a06c401a81b30dae158c21c83e301de0cb4321806902ca38246f8856f1c3501a6014860b0ac606c4285803503660bf410e85c1018616bc03486d708720f8c077832d080620443948d67149633ba201c0350c16201c1cc848908061a9438185b91d6d100e6af8a4b1bcd0f8e014860b0b8216bc034821d006a158c1f18d711c1237c470e864f1c350f8e014860b0b82030c01a81b305fa06c4285859d102d0f461658204873335845258de886c7073c17780de843b00a42e081e5877a182c4b68035036606c42868cbf06060c1c0de81e5074e0bcc40f82df06b614f436885e109f208720f2c0351486037c0f286cd073213e41b14367901619aa13ac47907c507ee14286ba8187140404e850d0185052e31f842e8187100430a82f912ed01ee2728921081500de28b84e50b6e32440138036805300a428b84e509d616dc2a385630b823aac03d84fd1d3501ee30387351f6a36143e38489029634b2014c029018601ec3038e2706ce3a3a03dc5c1005210e403d80c300520ef413a8e271d1e25b41b340c3818617942ef80290b8210e400087450c9a10ac74d81fb07a1030e01485c108720ef430b827500f7193474d402981861794217807b1b0a3a6c39a87df005239347478a711d5a26ac201866e805300a474d43d1888201a2061c07b0b8216bc74d407b80f600043a283d104ea030c220cdc71bf634bc726843f842e24621e8c5c11d5501ee03d817b1d36008c3e2407b80f60ef43bb80030e6a1f1c0bd848309d6052c697407b8b8201a42ba85f90bb100a63038439005213f456e807b08ba0ffc1e8843f142e11022ecc7291d4d17062e7860f00d1167601a81b10366142c4ce459584ae1e2c3d081c3137a247a10ec3630d2d086e10e821a8857100421544db8c161a8218fc5fb0c95087e18f821e846b008c11a44678bbe136a01bc517006d0d5627e8354858b0b1442143098bb20c2211ec5c1047900ee2fb803a83ff18ec0ff408388ce020a29dc2950e25081e3058206879314ec1e4434d8b420d321d5c0030755046e305811a810b008c04245818c061652211c3c1084515561e0800e8a9b190437641198232218a0afc40102bd036e23380da8973) (q (ReplayFast.packedGroup 6 0x22e0ed8565009e0ef401e808b01320ef472e81510e523a2c44a8e8881330ef401e81db009e022c2b28029005e180c2cb840f0b9a08f41d883bd0eba17bc51584f9076e1b542a382e30e6a3ed479881c90ac2120412a8d5f1642188c339408b8aca3adc734815114e21c54771404f805200bc01e86030342165c28581db0116159404c8dc71c9a3a846978dfb14962c7417e89bb009d0266014802f035600f2045ce9b04ea0bf40d9403d8052036c045805f0156085401e81fd044e08640ea85cd09f208f44a4886d0bc21bf4176878d044a0a6c16b403d8116036c01e814c811700a401783bd1656022a01ec2f705be3f941bd80290c16195401e408b81b6030c1de80d704820a1c04c8e011be238646848e110c3615bc70e808b1c35026606180db01ae0904143856501d637746a68e7b1dfa107404c40eb8052015406180d704820a1c2b2802f034e1fdc075850d0a26137407080d51eca02f413e87e914060cc429384e709d63ecc7658dcb0eb234f20d3c02900aa030c06b8241050e159439a87c710063e8400087950e8a0a9c0d382b902a20c4215cc2b91cb9069e01484af0e7a069c15f43119e22029c6b042b99d9610fc69e42a79b9637940538cfc850f15941de8eb71cd2350c76f81510eaa3b8c0458ee084eb176470442418aca3a6c7558e4d1b8e37ec48e8d2e846700a41de802f1655053617b814d050d087e2da830706c503f630180fc840f180c014802f00be155414b820706ca288405d83070cae087a10ac029005e085210cc341085e280c2f287e90659085627484e50b2e0d3464885e5085d07f6014802f0c160a5c103836505721e1409082cb13d1076e21a80288357180c2cb840f0b9a08f40d98307035606c62f784f905e61b520d5c603005e06cc181821f01be0a442c340eb805200bc27484e5069a13cc07081db01aa02f43f485271405035e0758029005e182c0d98307060606c43fb80d7022b06ac31340eb805200bc30581b3060e06c402a81d5022a03aa0eac02900aa00bc286851309ba1a7c07041a7805200bc3e04115805e0a44162858681d7173411e878d09f221b206dc11501b501a6014802f00d2180c075866b04810686014802f00d2180c25182b11642144c2264149931a129c20941158fee00a40b7855d079610447fd84e681b7036c2f28029005e0184251817503aa115c2ab838909b2048c28684f3081a150452b846681b700a403084a3098a0ac42f085130292154c27c80db08a903f6014802f087903ae017849a81b716244a440298b9e00a201ec5b506c603ac321821b030500a601480db005200f401480f58bf616bc27e8abb06aa143428983ff01c209d419440db81b608641c684e8807b00f41534033866a2442014c0fd1afa00a407e8441077a045407a8641006636446b889510c82019c6d2820f0f7a1d240618d69123233c207ac115005203f40358da91b1603d4678411581fa00a46c2860b006a06c435481b30a1614342898d7105fa06840fe80e1024604520d0c0fd1b2236940d084e709d61c7c67841a181fa369430586a91ae200d40d9830305fa06c4286850b0052138409184930b8e150c678881706220b8c2b9411589f6205a07ec029034203f40d381150aba0f2c273854d08ba13ac72e8e69079e3e9438641158052068407e81a7042a04546f8823300663972119cdf10466388a10ac06b07da08540f28e21075e1d6a10ac54b0a9a0cc410a8e2283cb054472e41a78342100a08ac87d0fd215a42ae85b7034d03f60d08e4d0052068408a80fd0c161aa46f8859d1c45045600883990229068601483bd0342180c0f286410eb9079601481a106ce16ac43e806b0692180c2b181e503c2092431084271c3a37b47008e1b066a10b412b82e31169109e035842705021fe40a88e3c884f38a47678189051225ac37a86f302a50d9e31c857883cb00a40d085ab03ca01ac22381b10c8e144c0fe80e1024628aa0fec493084e171a0f2c01106ce04520d0c02900d607940d0801d03fa19042a5842f0a9a00cc198833d0a8e1264281815308f1140e320842f003a38f471c8289016206543c782551eda284428182af05c60eb449e44999c4e054c6fd42339f220cd411941fd805206840fe84990b5715741e584e90a1a144c0eb4499803a126414086cb0ff238e224cc01d00d63b3c4958eca83fb068400e81e50052126400e855d0796019427384e908ba13ac28681fd1d1e3ab412b87dc893301ac223ce8f1c4e10847574349931a293c38443338aba019422541a183ca00a42f881a100663824320854b085e153419882151c5906862f88eb71d361b2c76f4033805219042178033034203220f2c02900d6182c35481e5003a0d24199859d1c3a3804210c2850ff10cce07e860b00d60ef471e8e2906660a1471c8e3b08423432199c63906650d2601a860b03660c0c2a5853b0215079607e860b0d5200d47168e090b3a06060088114805300a473d8181005236620c0c02903020ef40f28349112a3b5c00e84470932052c12d8ec289330ef430380ef093218fc3ae4499803a0ebc761444780523a821a4ced7003a3a8477e80011f423db43ca870e84b729c477f41e58302096c0f24181805206042238e791cc200a428b81b11c8a0d2473b84e509d635e414485ab1a2d111e0148f01005236640c085170362) (ReplayFast.packedGroup 6 0x3b1c7838f091aaa3b6c20b8380855f3c1c3908d54800f268431c8605000d0a9e016860505120a6e0d98287860e0a1a144c6050cb10a1e181811484bb018425482a504ba09ea003c5ed000d09d620d838084bb00b403b80be84b3097427341278cf2049c74181cd805239ca086c0131141042e0e680c88173091c01a860b0216190450e8867021a0a2c13680b90e5a0cec42942478682270a120c60b0616111481b8c56824300d430589c70562128c03085c7036614d418581210a3e0d3c2d0807708a900de01a805d077a416c30582b10946171c01b81b30a6a0c2c28f855b0336417a113c0630052089a0bac05f005e19042518175106e1b744fe849f069a0f544e340ed80461edc07684ba8343049c74540e9826229045f080e8824f049c0d084028197142c06540479ed2011a10cc39d0431049e74181271cd2035c690422d852e017c2d986a9072627b42f2879d049d038e14b842f20e213bc4f485e5060e038c1b2419f90ca09bc18582e120e2067c1e389ff1436143c0a14127824e0af47414127824e39ea09cc3e70271089e320822c83e711ac0f940838c82025c0418226847f1564259423d8aba112a11ac06709fe09143ed845b0f6d08ce011823e844f0fb42fd8226845b157412c88b30e7612ea113c4fd1fe62aec21b87230aae148c29b8466810717ec27e8ff3157610dc04185570a1e0382112c28907c63de210cc3ad060a1f2a0d5c64100ce0e6c1d382af0e7100ce0d58e830066399c2fe80d71a3d06de0db86610fa2197a10ac7d10fbe1f1c1f8411d8c2a027408e8788806700cc72e41fd89e6159a019c0331d0606ac73485db0579079620c83f282ff08b450c408180223cba019ce7b02fe176c04081e502fe3a0c0fe8033042a123430e876d1a15085606b8ce8806733fc6f58d6b091a00cc1b8877083fb01942ae84e709d213ac28581fd02120cc432e82e083fb07f4674420789ce1e7c27441e59d0605fc040821503c9035e20c80d683cb081c0f28e231a4239343fc8419134224dc13e848103a908562ae820789d2142c27384eb1a4207f620c909c83b71064092c4e9024a139a040c17f130602020d3c30b078e0b8428581a6810305fc0408d170832035c74141258a1617a2040ce83010207f4056c6a900620c2c0b7887d078e27fc092850f03b6050a040c3c100c200ac79c86bd010202b40fe80610d520c2c2d9860504220b8407282ed096e154c1a184670fd2138428841fd82a239320edc30b0b660b8407282eb06120d0a040c3c10aba020443c417f835639a2040c08102fe1fac1b5850f01f5075600280030742128406241ab83423a2a0d3c3310211068674181270c9239ea095c48508861f5c78c83771f7a04aa0cbc0311355062e79187d9013105f60be830b03321cc44ff8a6a829b2a2c4698936812b17ec04a412b850607aa093c3ed010a3a0a04bc46f0e0e10dc04b408580b60212088c53909ea0bac2b9410594ae166c23b826b068d00ee01d8e72812b141c7c1403b8076025473d40eb866a388a04ace87012a393204bc10507f902560958127044e3a0c04a80971cba1d7c6be40978862025c03984a91a42084c20d8e23066a273c0758fb707ea142c04e85651f4103ae3ca880111b6146413e809b8d46065a04bcd77088203d204ac4310c7a024c43e814d01d6019c690841b0426254c04b849713b609f404a84950f5e0e8c44740978426106c04984810136025c282811108e6223a0a6ce230e1a062c02d814c8317084c0b9c335208505361b48d1309da18442b240eb9c9e344420b80ea825703c474141278c7a0ccc741411b802214ba088c41b0fa503f62ae8ff2807700ec73a8e6b1cee13dc73084171a2e03ae00b80d6807700ec73940db80220b92042c471004608d41ca862c807739340758e810076398c73e8d190a52036a01dce811cfa00ec6bd848d05121d4a01dce811cfa34641e1841b0426008c01d8e7f061a39544248641010a1c8a075c0eb1c9903c6238802315b903ae0788e8b01d63a1a056c0610c72112c2a983bf2146295c23b80fb0a1e14e42b5812b024e0c1405681b50122061425c8a2e81eb105c06b40eb877e03ac030800f0022036c69040eb846203aa078cd211d0e3a2c6be848d0512125a075ce8701d6347c73385fd0836035a075cd2101b6005c73440db8426106c39a89371322200c33f851881af00044198f410a55030e24489ac81331c6c244828513822442045c0151e120b2478340698d5e046a027c285081500f60148e34806f0174014818b082602f40cd8520805300a4017803d0a2e139401b84a308a60f242064037807a145c2728029005e0ef4027803d0ac6180c28b84e509d200a401780370c5d013e0cc805d01e219da01ec03d00d203d401ec233011600a402783bd007a180c0d0802f00be165c20785cd047a144c07e8207013235347508e7b1c223774106811105fa0394170875d09f21de419e824701be02ae06986be813300f4014802f0c06165c289804f01fa081c1de81730116017c2aa80110a1602640558383005200bc2cb850b00021ca43c18b1d0e8a3a246f3820d0e9e0f1451140ab8e0a3ab204cce691d36350c37f8274811700f43018029005e165c20785cd047a057a027c5cf005200bc01e86030b2e103c2e6823d0342013c0458d4d1cf617bc27c86e90da9))))) (q (q (q (ReplayFast.packedGroup 6 0x152c2a3855d0662054c71840b98aba01942738a4d104a115204cc45d0fb901ee03d8029015a383a03dc0290216383a036c03500523b9401a8029010a3b4a024c0291d7d00d601a8da0807f00745384035807e012403680351dee121c00e816303c60264784860900f609e44b6407b8c6e18241838303022a0a4c359869b070e1a62024c03f00da007401a8ef7061a078c243801d1e1601240768ec68093007403d80491e11026600e80498372355201acee7007e01b401a8ef7077a04bc0ad8ec709b6012201ac0991c2a04bc01a86a6813300fc03680991dee00747638f0b0fea078c02b818b163e355204cc06d007e3bdc097801d020600d4785848907f2078c1288f0908c22a3420a85a9035d00fe6d0806d013200fc30483bf003a29c4024c96d1e1100fe036809900923b1c31e8609003a019c50e8299007e095404f82030416053c0e182210f163e143ab87ef1a9d027e14c80670b26287431e86090606037c24782be809318f4035801d1d76019c14c824d012a00fc0c78e0b1c5e09541988d450312054c5408b1f0a8e1e2c7ed874108b23d7c240845d013e012455a40999b4201b404c80b9029a38541858f0b0d520b9417087cd066220fa0a6c0991c2a3b1c085c6410ed6053205cc0991dce02e411782411c2902e670a810b1d8d0266036801d013202e47858165891a03b6142873503de204c16a40b9803a3b1c03386410e6a07046aa409980da02647738f0b017203b478440b9803a23f204ccee71d8e02e404c8e34825f182c77340cf861604bc06787ca829b00c4185854b0b660b4c0a6832504010536123830b0062019c50e82d3029e0802085c30b088a00d4305824705c20764420853a81db18e44d74099806a042a04ac2990c7e0992036cedb037a01b400a873f19da02541148d48812b025439f406d80da02d40de806d05620fb414c863f01da09940f1830d1b4101b60de82fb00da36840b28ec71e1612342fb830d03c63bdc0a680050131059632181651b3e33b46c48d9d04ea184c6cd41658c86184c0b2406d9b420d4c0de82fb1e163b1c6aa806d1e1105960b28ec685f706f417d8da106220c5e1a090710eea0c1c17f81148623078c186c7350fbe094c77b42d3861600c416942fb837a0fb407642d38a760c9c0ec4269850a1a1405080a30d0e23c42cf8379102a064a0dec2690c5206f20adc03502b50ade15b861884d31d9c0decda1037a3b9a126c0310616187a0dec269037a3b6c01a86090d4e0934763806b006a38543fa830c849b01ac77b41bd84d200d430482990c7e26cc30f820b060e06f434c82d3066e093412a8b1284d33b9c17d82691db6090401a8ef71d8e38547858931061909a61348eda84db09544f4426985f600d41de8ef71e16008c83683f903c5094631d80350c160d04031826904ca09443f0829504da037c181872c861b26ac0f142fb85f63b6a184c53b05c10bee01a846882cb3c1c7848f0b02ca355216bc7c705ad062e7ed818a85cb181478585251e0d0b5e20b852b10650b5637a8686847b019431c823c846f08dc15f42c98bf60afa04cc7251f263e843d087350fbe02620dcc487083206e2036c25715061474164879b009201b2164c48d050a1b6454141c188321f443e3877103821df215fc3bf0c12406215cc5e104dd0abe1298ef484e70f0415b4253890e26b211ac7350fa220843f18f0082b701640ad4233877608ca0adc63f053226cc30f803f07de094a076c64100b6008c23887b708d203b422483dd08b608d423684d3098503b632084710f6e11a413984490756168c0ad80ed0532063a139c64108e21edc23484490756168c13942a78bea15b214dc0191f410a5e00e80191b9909760938dbc845b18140c341f78032005467e418787821d720bfc1271ce10526069858a81570a44055413b9d820c6469941218b661a2c4f640e385f60b5404840d1824e3a0205ac6090071001e01b80b501c6078c0038ec7005a034433385e70d5206cc18183071dee00b4333801f066a153c42782d906860d6424840e3800e007c4d040b5807a001a034c25d134100f602e802d0eee007c0bd85e7101e06cc0a0830301be0a441e88432800f001c01bc05f052e00b4071822d006e179430281f7049e1ce419e86bf059a037c1818859040100de11680e300be0a5c01683db06ca1c5c18382c501be0cdc16f835d0495001e6f08ec7000e01a47858007005a182c0348149006e049c00c80b5007a034477b81b3061638542a7813b1aaa04c43fc8fb50d02240a05ac02d0c1601740be829b1c2a06cc14882fd0b0e0b4405d81871aaa04c405a8ab2806f00dc09040079dce3b1c003817f03c63a0c77b82af0f2235546f0801506160a9c70a42af8a9e3c2c6aa8485002a3ed20bfcec7005a0174045817f1d0605f470a8de1054f1e4430482a5005a3e8439285950e8e3c2418b82ae850f0074416417f800e3bdc65b8f0b1aaa114476d416d82da0a1c13c408b8022003c1dd8564800f3b9c4d0825d000e0684153802d1c6a3b1c19a808b05720c2c2d982e101ca0bb41a1839f054205fa045c08b1aa9001e77389a104ba068400389a100220ac67638a711e110a9e1538ee682db18143ae828702d90a9e0be89a104ba068415382b1057338547838a57090237843b78d5485630a9c4d0825d196e3c2c4d0825d0342) (ReplayFast.packedGroup 6 0x247c34384cb0582167c1bc819304d21e0418c892280cb00a42ae806509d2081c285834502d20cc40848e1c806300d4013807b048e021428580311d9d021618582e109d205741e34031808a05643e6880d0f923db42468035004e01c4018807b048e021475b801d024209f43438ec30de62322042c045004e00d42d982e3048e0e4c03880310c9204ea03dc071004e0c5c7004031866605bc32086a91c01009e01a887d00e2011403d803103c6009c0d38085003a02b204ccff3063a2aea018c07b045e00d4038804501323874018830b0b660b8407282e3068606041be86891431026643e81a7013200742108dec813337b404c850b1576382204cc335021101ee01a887d00e2011403d81e30132009e70e83c70a16009c05c801d078e142c18580e505c20e4c06587871f0a3c9416b88211df5026601a804500e221f403d8099003a02b418583c705c2039428581590f923db4065c10d1fc20482056c7e30a1613a42a388d71c21026601a804500e221f403d81e30132380401383c701963ac204cc035008a01c443e83c1010a00c40cf830b0b660f1c170850b05a605643e482b71eda0482042ce0901b61b043f1407b806a21f4038807b0a160f1c04280991bfd02160388045006a21f403d850b078e1394275848d010a00743e784191a1102160388045006a21f403d850b078e38040418e0880f700d4022807100f60214767809982163872042c01d02b21f247b68f41010a3804185812105c203947f04085891a042c684854d0aae0074014839101da19a203dc071008a01ec75b810b1c1101ee01a8083015a3802038c07b008a00d40428099003a01c428584e90a8e04bc46b8f00825f00d428584e509d6011400e848d0f9e106415e8d4c80e300740988f011ac210640384099810a01ec02280350132142c27284e90a8e04bc14286c11dae04fe13f86f50b59026603d8085008a0264098c48d050a056408487cd101a0b52097cf011dc6235c27f80191bd1032624383350bb902e676a80b78a9e232204cc235002a3582042c07b0206011401a8029010a007405c801d0132142c274854702ca02cc71e4099803a08bc3f18e3d012f044c17e82dd05c20394171833106863cd40a9837d0416151c50c820300120842042c07b0206011401a8029010a01942ae84e9040e293422a850b068a11c40b4833102123b8a042c07b008a00d404b850b016e021404c40b7957638b2042c0850b79025e04b809981323b8a04bc48d050a05643e68fdb1e4620ac48f809680f7040c0228035019204bc098801d00f63b3c761848d013f1a5469e407b868241c427780630eea0c1c03d84ef05c641c4183801d016e0d04780848d07ee1f247b68627013e071a098c1311d86039c75b413182060d0483884ef00c61dd4183813100f7142c2748559143e01ec0b04131816e41c417e886f1e023b5c246826f07ee35342dd8ddc825f00d401480c90556011443e81e303120d24097850b09ca13a42a38131002a3534243872f13360cc437582df0d922662098c34903121cd40a987df06620b7c36482531e0212344cd86eb133104be0c48103005208d400a8d4d090e153c4ca831d132d03260818045006a00a4064833300ca157432084e909ce2934767850b09d61154246845d08e23adc00e85308193011401a812f0a16139427484eb0a8e032400e8131027b1e8c69e41318a960cc40a98e3d091a1aaa042c029002a02146a1412f806a0114064801d025e1f8c767412f820600a42a6854b0c82151c2ab833102a638f4246822d1c72105c2bb87cf01db1174275850509ca19f425d40c9806a00a406480851d6d025e71680971c75032601a854b066215342a3804501da054c0088015019208c46a140ed810638b205bd071016e232204fc28b04d902660148084808b00d402286090d5200a47078035008a026404f801d005203b42b784231ddd03b60148ee5046e38c419a815314e2151c4a38eee813f026401a8045013e00a475f886b0532166c7774099806a011407680291da602d404c802914e23bba076c0290c120f0475f82990c7e01b4074c2a30bd5027e04f80291dc9027e027804880db412c347404f8c12051c04f8406808b00d40148ef1006a03a4022804900da00a470783930b663bb41718d4709ae013a022c0e9008a01b421c8035005203b40778ef100523afc02b8d4703162c7a086c01d061627fc184812081d3011400e806d087200d401480e901de0fe477840e9803a00a4217863b0e523bba05bc54709d21b5c05b404580da00d40148045025e03a40248ef10872122414286ef01de00a40cb8e0e81d300a40cf8e0e804f21f41c9830b078e27fc50d850f004e050a022c03500523bc4036803501d20124097810d003200540228cfc825f00a4769410d80da00d41428489020600a421c82ab0692351c0228dd9027a0434098839d075a0ab4477410d8912040c0148dd9027e04c408681ef0dee2402076c0291de20624014854f03f63afa074c02901da41c421784ef05fa0b8c76982b91a8e07dc0748dd881db10e401480ef1de200a41fc8099802a351a03dc35f05fe037a036c035005201b403d8ee480db00d40148ee5020601b400e8035005203b4097855d06660194273863909d63afc5268eef08aa095c04c412f805203b40248ef1084238c2076c0290a9a)) (q (ReplayFast.packedGroup 6 0xbe4075801f1aaa083420c80530fd9035e009803501ae3784009803501ae007400085991aa9035e06b801d057a1cd43d182d701d335841e088951ab5035e2b787a31abd02ce09d8d06806b004c01a80d70b9e07840598e8281af173c74185cf03420f042e4889501ea3a1a01ac0350255023e2e78528806b173c00980350b9e15d42e487291cf500d61e1808f01ae3472009c013006a03a46c8810b1db618e41df85cf008a0ccc3088113112a173c2b2815282271c34089829b1ba5044e2e786cb041e05cc413410b8b9e011477082810bfe0b8c14e825703a200643088cf681e30efc08540e9806a004c07484f70b9e01143868113098e01bc07841138b9e01142ff82e300de095c39f81d081e30a6c6ef40e981e2368201ac01301d200d42e787a9008900d62e780451b22184401a81131b9900d623a80350c220a1a074c01301d213dc6c9806f1bae173c0228113803211d2074c01309ee173c02280231b421c3414d806f1bb617ec089401381d2004c76d412d80560394170812d0e6206741a1401381d204c42558012827f095c0a2401380de3b9c6f0806f0e7e0eec70a815114e23554009813e828b35545398f0a827f3c2478588951e0d04c6074812b8b9e3a0a074c5cf09ee03a4075856502a601ce1e0863d00e612a413d810b10c20c4c2ab855303ae07e427984e509e2119a075c50105f210043c4811d026103a676985cf03c202cc1e08145027e03bc09585cf0aca350c76b8dd5029e0cd41068a3f020603ac15d8fb317d61f7c07483751dc104fe0a2813f0257350c76b8ee3041a04aa09fc3c103c202cc0a2813f029f173c2b28a710e2a053a0a9c1511dc5053e6ea8d431dbe004c704414d8c7a02120a2c5cf1cd104fe01580550fee066433685150a1e038406a84de827722546814131865e1b4a097c4390b9e078401d8099021717bc085412b82562b4c1474121890e1f443ef822b1041046e1df810a80f7155c03d40138026230c46e402f9c1635bc1de802e81530d0483887750709018e1a0806302cd029601080a90636029452b89bf131d00be017905a8227122c386410f85ee13ba086c63f170d042e31e8b868213373c5098d3e820b23ec12c40ed8fd20cfc2ac905681d7015479c40e99dbe382476982130836046a073caa11552141206dc48709123b42012c2f505ba178c012817b00ae0fa45149049092102a606d842914ae02a418d40a79d62121475a4017802e029a06dc27714ae0c6c3ff89468197005c3ab40c98506261205cc7b50a4502de02f87b2816b00a40ba40b3823a1702056c00707d5028e014820681431c040d8409f8052293204cc1a102fd025e31c8104800f001c004405980b20b1a022c0451af902562fd8190811f399400b8d1c808b0114741408588be00ea022c4f7008901ee25284bc808b01140e64071925a2ad2032ce57112a3962022c0090342011401480650076180472e863f030d01960d0843901ba39740a580ef04a615947b44045808a0684014817e808b00240148e7300ca18040228e7b00db18f40c34065805200ec022ce4d006b121c0db4009806a13dc0048d7d00120114741404f821e1532022c04500120732022c0091cd2002402281a10c121aa46f840458012068401a804500da0194038804f1cb901c603d8e5280db068404a8e5c808b011403285db020606843048e7b0c7a388c07587f902a609f42a3807080cb176c03240458bb60114032c4870e6a08546904045834208dc73d403580123a0a013c8951b49002601a806d0012009c6c887a319e1009e0148d94801301b401a8027001201940228423010a107c30c4085846e096c2438a711dc21a546af406d89ee00d2004c065006a009c004806d0c121aa404784230109023e00e85b8810b29c470d406d806a009c30486a9059200a404c4009806a0194013804500da02140f180090a1613a42a3808f01650026004808f803a032476b4009831208bc304811305fa0b8407281b306620d0c004800317d6118c1cf825502d6023a042c0850a1613a431084230a8e02cc04f40858846021415f85ef012d027e5388e3a812f38b471d8e3908fa3432042c22f0c42025a036c065004e011401a80b500da078c042850b09ca13a427f8547013e00640648ddc813f235c12d40858c9a19ec0428833082a0c7a042c0b70f7101b6164802680cb009c0328095006a08dc022806d010a121c75b801d013d02160138065012a00d411b8ec280db039c7614065806a009c30486a900ca01b4700807b8c121aa401482990c7e01c418e84e505ce32442d282b480e300a427487b5040d01b603280270c121aa40278e0080cb009c022803500e2078c036850b09ca13a417385471922169415a80651d8501b603680b71d8501b6304829900da0f0431f80e880e3009c01a82bf009e01c403d850b09ca13a47148547071e054a03dc027006a013c03880971c5101c615f801d0bf6120a032c487034a3ed2018c7a31a65009e022803500e2009c0a2803100ca1aa4042816f0a1601ec18582e106621aa42f285b310ca3c04464882114a2151c3e487cd08ba139c7b68f230d9208ec11c827d04aa095c0908675002a3572032c031006a009c0388045028a019470e807b0a1613a42a38285027e384203dc285091a1a14084815906621f3416f8fdb1e46203417180a10146) (q (ReplayFast.packedGroup 6 0x340f081470a9a152c091808f09c60eb4073807d0c1a1c8c27982ed081101f6371863280b3019c320800d03c2016403e88050a09023e19b833d027100d627b8034810f3784031ccfd0052376427b8dd50b9e1e8c12e4037841e3eac058400d806e002c0018005001a00dc0e785b505de037c14a833d06da072c1254037806e0036752800d003700a474e400d89ee3a6c00680630215003600d800d0c7e040200dc3c30b1a0334240808f1a52003400d8d8503ea095414f81f100c63a8420c812504d63a9c230809b010d023e1e1801b1b0a163400681f504aa018c7508417011e0b5c0928f850a8e280406e87190f2d023e0318ea100363614006829f03ea09541e1858d03e20d5c04787970f861fec232826b1a56194c32886fb0d4623a419e85df0f59023e0fa8063011e3a8206ec0631d421184131826b1c9103361e1858d00c60aa4750408f84d6023a00dc3c300c63a8424380cd01ba0aa41e180631d42006c3b98dc30266146c6e240dd801a0f040318ea1021a17cc3b982a8819b018c06e8ea0801b0034757408f88c234aa046c4f71d35003627b808f1d3613dc046800d00c63a84065c1e51a5d023e087808d8b9e00a4097808d09ee3a643d18d2c811b018c07784f71d42042c3b9804680e3019c320844b0236048a031c6410a5a03340a0802f0c82018c6c281f30a9a152c09187e5067a13cc27285370da21e34176808e80c703340a080291d3a023406680710282024c11381ab01961dcc07e80cd00c634ba07ec0cd028201c4049822703563a6c065c641086e0f842388233030a0eaa046c08d00e20334033814100521904065877301fa17bc39a8e9b1d3a1fbc75540fd828201ec017811a819703f4065411b8b9613cc09f8723023613944a28466811b03340464071805e050400f8070828b0ee4127407b80ce01ec0eb84d4813b00a4225858f013905060668ea4806b019c320876b0bf600d209fc4f30da614dc27240cd819a00da013c3ed004d049e02b8784822f0a5c1d941018c02061a01acf8308e2164401a40db8b9e0112054c6410dcd00060008fdc801b00343b940899d26095c32281bb13ee00443b980718a02057c17c818d0201018e20c807080af00b4004405393ca148a01ecea100263ae2010c82f167212b2006c00d0042042a006c00d007a008408b8ea0804300f40bd8057003e0efc30a82f9101e014a006c00d05f20fa40bd80570282203c16e832101bd003617c83e902f6015c00f83ad001a0f0416e8a290921003621c806305f20554044858308ba0eb41cf83e90a7e13ac093803d004205ec02b801f027e0914851838b015200342a385850abe0f7c2e2847f036a14cc21983d31e8a036a09fc2f905ba05541f4853f0231049e21c813f022d02260bd8057003e0224166834a822f018c09340a985ba0fa419081550a7e045c7f1406382f60d04031885d0b4e157c2bd857d02aa0d2c178825f015104fe21c810a807b008401e800882770824004413981be023e12f808e826315640cd9056815f152c19b833d0c82019c2258333062611943af812301be21f429c80ae804b17bc08640218042015c0bd82f5004a07741f481df065606b419f85d105b5003600689d881b709241de83bf055636141dd8e910f4a036c425412f8342390a093c0131d8d044e7f2821b060e060a041c1271b0a00a408985cf008a3654678820d0f46364400a8abb0106142c09782e30a8a071417e878720e23c94584831e825f13bc2a441278012044c10f8fe4822703a46c280131b1503ce00d872881d3173c004408d808a1d7c04640d98832074a066c1cf05de16d41d440cb8ebe0c4c23284710046036409c40c98902252c17340b587822252057c50f060a04a204bc76b0169023e50880cd0d5902360938e4a806f00dc004404b80ba02fa013c5cf004e36da000c04b000201bc2e786011e0e3a0c3cc8de080033b6c3008f07009604ac2f2860700023b1c047876280e301c449b404b8c123a9201cc4590ffa115a01ac68d08b100be2cd809708ee251c52b857f015e023200bc46503ea07c4133874c802700040098017077a007401485cf02a20f34538820d015a354444a8d52802f00040098017005200e401786b71a8212d46c6402f80520324117806f00461cfc01780e9041a079c3c78f991eda070c12b803508e2131c57b8f02806b00a401a84250cde190c02540359b363c142058ef2805f00a4037873f00460fb410780b1032a1e543c982570e923c8c3658ced006a35946ce88230cde15c40174039800200a476d865b0001005e3038029077a032c01c8d411b1a08341808016807303a4303802900720c5478440e9805201bc39f847519d9032e32d80291db5005e4b68ed8802700042e780291d0500060138ee7004e00043858d4680030f0401380130b9e03ac68a8099025e172473583c10b9e3e8439a872900021e5440087c71cde1d1444a80171cd9014e1f4832114520c3a01ac0f31ae5009e009803500a6009c065878b0f2a3554106847a8197009c02d80e9019618e431e813f1e1103a66aa8027803a03a47d0870d06e600741df8a7102a2369c0138da881d301cc3d18373003a29c40a880e91ab9014e2e7803508720efc0f0814d034100d6029803500263bdc06bc7a31a99014e009803500a6035a085c2f9043a10aa029c61505fa) (ReplayFast.packedGroup 6 0x2e00584f7019e004474d84f70022005c0098eb68023002c06780290022007c0098e9c803f005c0244011802e0044761801f0022005c27b810b0016033c01583c10042009c37881c905ae0192010c01f06e61e8c008801709ee042c00580cf005619e41e08d370f6233d40d481c8803f004400b800b019e38fc3d18d228023042c00580cf00263a84009801709ee033c015801f0022018a00fc013002e13dc067802b078222540108013019e13dc1e08895002e00ac07a87a31a5100462b780131d59002e027801f0216002c00885cf007a012c0098dc700260f04079873505ae3ab444a8eaa8097004c00d40118b9e007c00984f7007a3a6a005c10b09ee005c008800b007a00aa00fc5cf002e39742e7804b003e017400b84f7021600ac02780291d7e019c038c0171d1d019e00b83731d96005c3fb85ef016a180403a836100e21b3427580790416019c31885b1010501e639583511d9901d647c82dd04c2185a033c0b50bde1fdc1b080710d9a03dc3df84f30d6a019a038c0290dbe1b1c27284e70ab2148a033c0e101da1e3202ec4f700b3005c75b404f802e3b0c02580131d41012e2e7803d8c12002415280570e2e206c3c8801f00ba108c183811505960b4402580bb093a027c0ab811e806f0f04018c02d1655007e2e784f7003e0024018803700263614750877b02161dca01bc031003e078c00484f7002e042c041802b0e6a1f7c00b82531d8500c600b80291d7e00a400f8009002e078c27b8013007a020c0858df500561fd200fc4f7002e007c05a80370062013c75b801301123a5a027ce410026393a018c01f016a013c27580370216005c2e4803100b2018c00987291cb1018e3948e4880b3172402c80130ade34ac00d80d91b89016600b80290e6a1ca43e38ebd072234e2018c01700523a8401e80130062394a027c0290c690136014831d013d010e1a281a2806f007c05a85ef0052015c3c88289054a0c1c31a878d0c4e13e409a87650d9e015435f80c501aa12c4260401f80aa00dc00f80418036009600b802900263afa00fc01709ee042c01b802b003e0092015c4c900261dca012c01700523a8401d80131d620dcc760401f806e13dc00f802500561c943a380410f4634ba020ce951b821c84692403780ae182440d82a5058a049a015c4f7002e00ac6f98dfd08461e9a015c7350e520b5c6fb84231c2d009627b8e6900431cd439482d71c8e108c742401f802e004c72e80130d620f3200bc3c1001a173c01b8439003e008400b80430106017c27b810b009a18fc012802b0bf20104702402b8086020c02681f1067a0a7c02f863f0e720f0401281f5029600dc21c84050056086425b81ff01be01d452182cf097e02fc3a88345093a0b9c366850f0875013601b8439021613dc00b801f00c600640264043809e00dc0218059003d013e00b8037087213dc0858dd4802f0034021801f0f46019c1b9801d004200dc1e086f1057a1ca40908083009e08640ff80171ab9019e0068043003e0dcc01b84390782042c04380251bc901660d48120809f02cc682404d80523b4c15e8ee28043007c006802109ee01341e6820d1a850136010800d0206007c01b843900860dcc027863f02961cd43948fa1019204843c5808300be0a7c0f881f50e720cf43b282550182071c16682e301be0b74191804d0b3604da027c0430042007c01b87a3057a3582021c021001a007c1e6800d003e00a402c402189ee007c00c801d0086375200fc5cf005202642e7804503e20cf431f805f053e1ce40a581f5006e10e40148465002e166c521801f020a08643d686350bbe17bc3a884f30172008427482e703a9007e1e0801f0d7a0444175876505ba0c8407c807901820acc04f4037806e019c320804f005e03c42a5833d054e0c4c03d846500e213cc3c68408809f1e2408e8539013900de01b800d0b9e078401483c1009e068431f808480fb1e2c3ca83b4809f13dc01b80d71dad00de0148ee5006e010e3c4861504e614e408c40378c8210bc0148e31005200342e784f7022e00bc3af8083009e1904033803701e201040578e0c806f173c0148045006e03ac01740378b9e1d7c735402f805e173c01b8097008a021c01b807d001a0784320804306de00641e6800c80fb021c0068019006e00a404b807d121e08346aa407d8052368201bc0371dce01f4043800d0b9e026400c803700ce19041df808f00823bac2c0875c811f00dc04780831b25023e043800d0b9e026400c8037121e01661068d46806f1dac01a80870b9e068400c80371aaa003403380a91db500de047800d03c206ac521854d0aae154c00681e10356041443e854b067a0fb402c80870b9e068400c80670c82026c0568a11028a024413e83ad08d6075c30b84f305c6139414e803709e242846ad40ad801a095412f87cb0f5a0bf42f789a912f208346ad409b8a9a155c082854b067a019c10c809b01be075c12f8090813714e428781290cda0c1400180df04be162a047c54b067a0cdc04783ad05da1f2c191809b0bde1eb409a86d28137152c047833d075a1f2c19182fd05da0fb401a807d010e00342e781a10032019c32081e10c1a1c8c04d845908ba0fec36884eb016209f4508825512f2083405640b183d61e541eb8eda8137152c03386410fca1b442c885090b86113a03ec64103e6)))) (q (q (ReplayFast.packedGroup 5 0x105c0078057001201843728011042e012416b81db04aa1d2c7c2855700a220c406382e305be16cc25c88eb071100460018d5e801f15740924005834200740018011000a3c340f28d56800b0014007401180061e8c6a5400f80061e8c6ae4005882e00741f94003800a005c0758003022608f401d806700a60c1c0da40058036009c0758003022603a400883c1005a01540078423034213dc01280290042013431a805309d60c1c021800504fa0a44313833104761e847d2810907223532013c0eb0006044c0748011078200b402a800f0116009421c8021009a014c1838043000a09f414888c10c4d00860758003022603a4008802d084600f402780268007000c005802500263abc27b802500263a6c00d80250026000c750801709ee173c01580ca800718e42fa84f70036005c2e7894708ee295c0158481000619c4268812309e6252c2724003928e005c27b85cf0056006c01085f504aa000c091899f027d000e00b823d007606d41388a5708ee173c31c89d70052174c18981f3099e13443068039146a000c11181430c6615ac3628616809b0134173403b873a0e941a18774804302940104025804a005c7478423004a005c747801b0226068427b80171d6e00ec69e4011801205f4008403b8f46006a012c0250c1e173c0f0801b002e00a427b806300760dcc75b406389ee009400d85cf03c2005c21c800b021600cc0158373041e029c03e8fb7166634c202dc0171a7a13dc3d18eb6804b13dc00b80251d6e02d42e7801b002e04f40194039805218e402d847714ae08f401c84d30e4d009600b8eca803700940148063003608f4772401b80c6006c01483c100ca002402b866700a60c0c18381b51dca019e2fa84230c7211dc0b8822d01c619c2008c05700220022032c1130035018e00d81130872006c211800900ae019c027817d007a009e19c806300ea0a44032802680eb015401480bb018a035411f809e807b05f40278055084600a416f87750262189c0da80d305120a447b284b30baa00f2033c01b00ae0f04004866700aa0044029830700ce02ac3134067803600240298303060e06d402b83c10cce004400b85f508460154007808106620b641a1835b0a7a1b3c3028067040a09f400b80291f663afa033c05503da189403f86be80a7015c004801705ba039417082ed004e0d0c1f282008023005c01485b30616004409681fd04320bcc170837f00a5019618187ca80c70d1429380a2807b00a401e84cd09ca1b24339404f867e4022024c01d14023e1416b4005800a000c062403d8b8a19f2013c2910542037a010c04510c200ca005c5cf001500461a285150cd9) (ReplayFast.packedGroup 4 0xc002805b0011001600f80038026000c0058005000618040364005801e0014046400f8012007400780f5000a3aaa007c029000a3a72004c0db0012002c001400980e6000a002c0030042020c034800a8007001400482e105ba000c302800e8007006c00482dd0022000c00b807109ee185417b802b034205e475640098b9e13dc00b8009002600440d0813d1d6d002600480171d1e00442e781a10012000c01282571d590096004801109ee173c0d08a6313ed006e27b80110b9e068400980590026004400b813c8023006c00280410c0a004200dc04100130c1c18180050b9e002414480df00ae0e4c00180170bde08b40b6878d0142010c09f86431342018407d80bd01aa01dc091845480230b8416e800f82760ba4161400589ee00140148ef1000a006c00880e9004a00a4008800f000a0f0401880991a8e1d0c7764025805200147694021812603a200dc00300523bba008c00f000a012a007c01f000b004407484f70022003c002801b034200b400183c1010229c4770401b806e004600b80110036003c0028003004213dc74a8e9704ea3492010c013001d006e27b80051dc5003e02e8005801e005c0028eca8023173c0194005800a173c01f81a0801f173c0d0801d01e900162e78003000a3c3c0d0800f06e6000c756400f803a)) (q (ReplayFast.packedGroup 3 0x401a801d000641c417e800d00363bda00ac00f000e007c1dd80090bf600040108025001200342e781a1041a005402f8027051a097c1274027820e1f2a012c05f067a1eea010c00d0b9e0eec2fd80010342083400a802100de017c01280e505ba0b84176833d0486037c0118148804b00341dd85fb0002173c0d0820d002a041a010c00d068213bc838877505c60bcc17e817703d227a43c782551eda06fa000c0030001007e00180119db60044003401d8006368200dc2251e15005e035802e8023003c008855100190046001812a801f000c763400b80063a92004c0031dcd001e0018d54800b000c2e780068007) (q (ReplayFast.packedGroup 2 0x2401180b68013000c00685cf00de03440438019003a000c2e780d10e6a1f7c0048ef507b203fc782400980061cd43ef839701863522000c00f001a173c0048015008a007c1dd806f006a17ec00080870032006c0f181a90fbe00840018d97008e367a010c00300420e5c6aa402180060aba00dc3bb0bf6) (ReplayFast.packedGroup 1 0x2001400540018026000c008800f000201bc00b85cf0012078c04a8003001a173c06884ef20e20b8c17e8835000d00260078001012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34985 : (runProg 6 (evenMask 217) (s34985,get4 s34985 0) p34985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h68 h70 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u41 := (R u61 (R u57 (R u49 Z2910 49) 57) 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34985 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3799,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z983 u81 81),Z5414,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1800,Z6278,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z7341 u59 59) u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 Z291 70),Z4770,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1160,Z5649,Z1160,Z1160⟩,⟨Z1977,Z6470,Z1977,Z1977⟩,⟨Z2807,(R Z7548 u41 41),Z2807,Z2807⟩⟩,⟨⟨(R Z510 u73 73),Z5035,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5801,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u122 Z2172 122),(R Z6769 u68 68),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3203 122),(R (R Z7813 u59 59) u123 123),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z707,Z5264,Z707,Z707⟩,⟨(R u96 Z1602 96),(R (R (R Z6022 u59 59) u68 68) u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),Z7102,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3464⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1024,Z5476,Z1024,Z1024⟩,⟨Z1845,Z6328,Z1845,Z1845⟩,⟨Z2670,Z7407,Z2670,Z2670⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4828,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1191,Z5707,Z1191,Z1191⟩,⟨Z2015,Z6556,Z2015,Z2015⟩,⟨Z2839,(R (R Z7610 u59 59) u123 123),Z2839,Z2839⟩⟩,⟨⟨Z557,Z5104,Z557,Z557⟩,⟨(R u96 Z1445 96),Z5836,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2239 u123 123),(R (R (R Z6804 u59 59) u68 68) u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3317⟩,⟨⟨Z772,Z5303,Z772,Z772⟩,⟨(R u96 Z1646 96),Z6136,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7156 u41 41) u59 59) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3524⟩⟩,⟨⟨⟨Z156,Z4012,Z156,Z156⟩,⟨Z1076,Z5531,Z1076,Z1076⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6374 u41 41),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2726 113),Z7491,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z350,Z4900,Z350,Z350⟩,⟨(R u32 Z1221 32),Z5743,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z6606,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2892,Z7661,Z2892,Z2892⟩⟩,⟨⟨(R Z616 u68 68),Z5184,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u89 Z1509 89),Z5871,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2285 112),(R (R Z6841 u41 41) u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3339⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5342,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6180,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z7217,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1125,Z5560,Z1125,Z1125⟩,⟨Z1930,(R Z6422 u41 41),Z1930,Z1930⟩,⟨Z2773,Z7523,Z2773,Z2773⟩⟩,⟨⟨Z472,Z4938,Z472,Z472⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5766,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z6674,Z2110,Z2110⟩,⟨(R u122 Z3093 122),(R (R Z7761 u59 59) u123 123),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R Z665 u73 73),Z5217,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1558 96),(R Z5980 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,(R (R (R Z6879 u59 59) u68 68) u123 123),Z2343,Z2343⟩,Z3417⟩,⟨⟨Z936,Z5378,Z936,Z936⟩,⟨Z1758,Z6236,Z1758,Z1758⟩,⟨(R u113 Z2507 113),(R (R (R Z7276 u41 41) u59 59) u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z988 u81 81),Z5423,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1811,Z6298,Z1811,Z1811⟩,⟨(R u113 Z2614 113),(R (R Z7360 u59 59) u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 Z295 70),Z4779,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1167,Z5669,Z1167,Z1167⟩,⟨Z1993,Z6480,Z1993,Z1993⟩,⟨Z2819,(R (R Z7559 u59 59) u123 123),Z2819,Z2819⟩⟩,⟨⟨Z522,Z5056,Z522,Z522⟩,⟨(R u89 Z1398 89),Z5810,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2184,(R (R (R Z6777 u59 59) u68 68) u123 123),Z2184,Z2184⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R (R Z7825 u41 41) u59 59) u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z735,Z5269,Z735,Z735⟩,⟨(R u96 Z1606 96),Z6106,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R Z7111 u41 41),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u68 68),Z5486,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1852,(R (R Z6342 u59 59) u123 123),Z1852,Z1852⟩,⟨Z2674,(R (R Z7432 u59 59) u123 123),Z2674,Z2674⟩⟩,⟨⟨Z333,Z4854,Z333,Z333⟩,⟨Z1196,Z5714,Z1196,Z1196⟩,⟨Z2019,Z6572,Z2019,Z2019⟩,⟨Z2864,Z7619,Z2864,Z2864⟩⟩,⟨⟨(R Z561 u73 73),Z5138,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5857,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R Z6812 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3321⟩,⟨⟨Z777,Z5308,Z777,Z777⟩,⟨(R u96 Z1650 96),Z6146,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R (R Z7168 u59 59) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3533⟩⟩,⟨⟨⟨Z160,Z4236,Z160,Z160⟩,⟨Z1088,Z5538,Z1088,Z1088⟩,⟨Z1901,Z6386,Z1901,Z1901⟩,⟨Z2749,Z7496,Z2749,Z2749⟩⟩,⟨⟨Z372,Z4910,Z372,Z372⟩,⟨(R u96 Z1236 96),Z5747,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z6616,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2991 122),Z7673,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z622,Z5191,Z622,Z622⟩,⟨(R u32 Z1523 32),Z5930,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u61 Z2303 61),(R (R Z6856 u41 41) u68 68),(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3357⟩,⟨⟨Z920,Z5359,Z920,Z920⟩,⟨(R Z1734 u33 33),Z6194,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2476 112),Z7228,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4743,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1130,Z5564,Z1130,Z1130⟩,⟨Z1953,Z6434,Z1953,Z1953⟩,⟨Z2779,(R (R Z7529 u59 59) u123 123),Z2779,Z2779⟩⟩,⟨⟨(R Z483 u9 9),Z4948,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 Z1335 89),Z5779,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6734 u68 68),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u61 Z3108 61),Z7782,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R Z670 u73 73),Z5231,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1573 32),(R Z5992 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2347 u125 125),(R (R Z7051 u59 59) u123 123),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3430⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5388,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1762,Z6246,Z1762,Z1762⟩,⟨(R u113 Z2516 113),(R (R Z7288 u59 59) u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨Z997,Z5454,Z997,Z997⟩,⟨Z1815,Z6312,Z1815,Z1815⟩,⟨Z2645,(R (R Z7375 u59 59) u123 123),Z2645,Z2645⟩⟩,⟨⟨(R u70 Z299 70),Z4793,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨Z1180,Z5684,Z1180,Z1180⟩,⟨Z2001,Z6536,Z2001,Z2001⟩,⟨Z2823,Z7589,Z2823,Z2823⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5063,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5815,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2224,(R Z6794 u68 68),Z2224,Z2224⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7838 u59 59) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z741,Z5283,Z741,Z741⟩,⟨(R u32 Z1629 32),Z6116,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),(R (R Z7135 u59 59) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1044,Z5504,Z1044,Z1044⟩,⟨(R Z1867 u68 68),Z6354,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2678,(R (R Z7459 u59 59) u123 123),Z2678,Z2678⟩⟩,⟨⟨Z342,Z4863,Z342,Z342⟩,⟨Z1200,Z5721,Z1200,Z1200⟩,⟨Z2023,Z6582,Z2023,Z2023⟩,⟨Z2869,Z7644,Z2869,Z2869⟩⟩,⟨⟨Z567,Z5144,Z567,Z567⟩,⟨Z1466,Z5863,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z6819 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3325⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5317,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z6154,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z7192,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3613⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4560,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1093 u81 81),Z5543,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1912,Z6402,Z1912,Z1912⟩,⟨(R (R Z2757 u50 50) u53 53),Z7503,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z379 u6 6),Z4921,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1244 96),Z5751,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),(R Z6636 u41 41),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7737,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5197,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),(R Z5962 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2317 u41 41),(R (R Z6864 u41 41) u68 68),(R Z2317 u41 41),(R Z2317 u41 41)⟩,Z3385⟩,⟨⟨Z924,Z5368,Z924,Z924⟩,⟨Z1749,Z6210,Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R Z7250 u41 41),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4751,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u70 Z1137 70),Z5580,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1957 70),Z6454,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2783,Z7535,Z2783,Z2783⟩⟩,⟨⟨Z500,Z5001,Z500,Z500⟩,⟨(R u89 Z1339 89),Z5784,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2164,(R (R (R Z6746 u59 59) u68 68) u123 123),Z2164,Z2164⟩,⟨(R u61 Z3115 61),(R (R Z7792 u59 59) u123 123),(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨(R Z692 u6 6),Z5247,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 Z1577 32),(R Z6000 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R (R Z7066 u59 59) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3445⟩,⟨⟨Z969,Z5394,Z969,Z969⟩,⟨(R (R Z1787 u3 3) u33 33),Z6260,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2551 113),(R (R Z7318 u59 59) u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1014,Z5463,Z1014,Z1014⟩,⟨Z1822,Z6320,Z1822,Z1822⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7386 u59 59) u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z310,Z4818,Z310,Z310⟩,⟨Z1187,Z5701,Z1187,Z1187⟩,⟨Z2009,Z6546,Z2009,Z2009⟩,⟨Z2835,Z7593,Z2835,Z2835⟩⟩,⟨⟨Z546,Z5077,Z546,Z546⟩,⟨(R u32 Z1431 32),Z5831,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,(R (R Z6799 u41 41) u68 68),Z2233,Z2233⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z761,Z5290,Z761,Z761⟩,⟨(R u32 Z1642 32),Z6124,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R (R Z7150 u59 59) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3510⟩⟩,⟨⟨⟨Z152,Z3877,Z152,Z152⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5508,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1871,Z6366,Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R (R Z7477 u59 59) u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z346,Z4874,Z346,Z346⟩,⟨(R u32 Z1215 32),Z5728,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2027,(R (R Z6594 u59 59) u123 123),Z2027,Z2027⟩,⟨Z2878,Z7652,Z2878,Z2878⟩⟩,⟨⟨Z591,Z5156,Z591,Z591⟩,⟨(R u89 Z1498 89),Z5867,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2275 112),(R Z6824 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5333,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z6170,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),Z7205,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4724,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1119 u6 6),Z5551,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1922,Z6414,Z1922,Z1922⟩,⟨Z2768,Z7507,Z2768,Z2768⟩⟩,⟨⟨(R Z404 u68 68),Z4929,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u89 Z1281 89),Z5759,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2071 112),(R (R (R Z6648 u41 41) u59 59) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3074 u58 58) u59 59),(R Z7749 u41 41),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z652,Z5204,Z652,Z652⟩,⟨(R u96 Z1548 96),(R Z5970 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,(R Z6870 u68 68),Z2334,Z2334⟩,Z3394⟩,⟨⟨(R Z931 u81 81),Z5372,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1753,Z6220,Z1753,Z1753⟩,⟨(R u112 Z2484 112),(R (R Z7263 u59 59) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3665⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4758,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u70 Z1141 70),Z5585,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1962,Z6462,Z1962,Z1962⟩,⟨Z2787,Z7542,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u73 73),Z5025,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5788,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u122 Z2168 122),(R Z6756 u68 68),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u61 (R u57 Z3124 57) 61),Z7803,(R u61 (R u57 Z3124 57) 61),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨(R Z697 u6 6),Z5259,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1582 32),(R Z6010 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z7087,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨Z979,Z5409,Z979,Z979⟩,⟨Z1796,Z6270,Z1796,Z1796⟩,⟨(R u113 Z2555 113),Z7327,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u81 81),Z5415,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1801,Z6280,Z1801,Z1801⟩,⟨(R u113 Z2604 113),(R Z7355 u41 41),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 Z292 70),Z4773,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1161,Z5652,Z1161,Z1161⟩,⟨Z1984,Z6472,Z1984,Z1984⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R (R Z7550 u41 41) u59 59) u123 123),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z512,Z5050,Z512,Z512⟩,⟨(R u89 Z1388 89),Z5805,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u122 Z2176 122),(R Z6773 u68 68),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3208 u125 125),(R Z7818 u41 41),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u70 Z715 70),Z5265,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u96 Z1603 96),(R (R (R Z6024 u59 59) u68 68) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z7103,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3467⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1036 u68 68),Z5479,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1846,Z6332,Z1846,Z1846⟩,⟨Z2671,(R (R Z7409 u59 59) u123 123),Z2671,Z2671⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4839,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1192,Z5709,Z1192,Z1192⟩,⟨Z2016,(R (R Z6562 u59 59) u123 123),Z2016,Z2016⟩,⟨Z2840,(R Z7612 u41 41),Z2840,Z2840⟩⟩,⟨⟨Z558,Z5105,Z558,Z558⟩,⟨(R u96 Z1446 96),Z5837,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2240 u123 123),(R Z6806 u68 68),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3318⟩,⟨⟨Z773,Z5304,Z773,Z773⟩,⟨(R u96 Z1647 96),Z6138,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z7158,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3525⟩⟩,⟨⟨⟨Z157,Z4148,Z157,Z157⟩,⟨Z1077,Z5534,Z1077,Z1077⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6378,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2731 u125 125),Z7492,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z351,Z4902,Z351,Z351⟩,⟨(R u96 Z1229 96),Z5744,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z6608,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2984 122),(R (R Z7665 u59 59) u123 123),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z617 u68 68),Z5185,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R Z1516 u125 125),Z5872,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2286 112),(R (R (R Z6846 u59 59) u68 68) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3341⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5353,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1712,Z6182,Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7221,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4737,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u70 Z1127 70),Z5561,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1946 u6 6),Z6426,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2774,(R Z7524 u41 41),Z2774,Z2774⟩⟩,⟨⟨Z475,Z4940,Z475,Z475⟩,⟨Z1307,Z5767,Z1307,Z1307⟩,⟨(R Z2130 u121 121),Z6676,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3098,(R (R Z7764 u59 59) u123 123),Z3098,Z3098⟩⟩,⟨⟨(R Z666 u73 73),Z5225,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1559 96),(R Z5982 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2344 u125 125),Z7043,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3424⟩,⟨⟨Z941,Z5380,Z941,Z941⟩,⟨Z1759,Z6238,Z1759,Z1759⟩,⟨(R u113 Z2509 113),Z7278,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z5427,Z989,Z989⟩,⟨Z1812,Z6300,Z1812,Z1812⟩,⟨(R u113 Z2617 113),(R Z7363 u41 41),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z296 70),Z4783,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1175,Z5671,Z1175,Z1175⟩,⟨Z1994,(R (R Z6486 u59 59) u123 123),Z1994,Z1994⟩,⟨Z2820,(R (R Z7562 u59 59) u123 123),Z2820,Z2820⟩⟩,⟨⟨Z531,Z5058,Z531,Z531⟩,⟨(R u89 Z1400 89),Z5812,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2189,(R Z6779 u68 68),Z2189,Z2189⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R (R Z7828 u41 41) u59 59) u123 123),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z738,Z5271,Z738,Z738⟩,⟨(R u96 Z1607 96),Z6108,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),(R (R Z7116 u59 59) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u68 68),Z5487,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1856,(R (R Z6344 u59 59) u123 123),Z1856,Z1856⟩,⟨Z2675,(R Z7446 u41 41),Z2675,Z2675⟩⟩,⟨⟨Z334,Z4860,Z334,Z334⟩,⟨Z1197,Z5715,Z1197,Z1197⟩,⟨Z2020,(R Z6574 u41 41),Z2020,Z2020⟩,⟨Z2865,(R (R Z7621 u59 59) u123 123),Z2865,Z2865⟩⟩,⟨⟨(R Z562 u73 73),Z5139,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1456 96),Z5859,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R Z6813 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3322⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5309,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z6148,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z7174,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3564⟩⟩,⟨⟨⟨Z161,Z4392,Z161,Z161⟩,⟨(R Z1089 u81 81),Z5539,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1905,Z6388,Z1905,Z1905⟩,⟨Z2750,Z7497,Z2750,Z2750⟩⟩,⟨⟨(R Z374 u6 6),Z4911,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u96 Z1238 96),Z5748,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R (R Z6624 u59 59) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2992 122),(R (R Z7676 u59 59) u123 123),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z628,Z5192,Z628,Z628⟩,⟨(R u32 Z1531 32),Z5934,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u61 Z2305 61),(R Z6858 u68 68),(R u61 Z2305 61),(R u61 Z2305 61)⟩,Z3359⟩,⟨⟨Z921,Z5360,Z921,Z921⟩,⟨(R (R Z1735 u33 33) u50 50),Z6198,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z7236 u59 59) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4745,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1131 70),Z5565,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1954 70),Z6436,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2780,Z7531,Z2780,Z2780⟩⟩,⟨⟨Z497,Z4957,Z497,Z497⟩,⟨(R u89 Z1336 89),Z5780,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2136,(R Z6738 u68 68),Z2136,Z2136⟩,⟨(R u61 Z3109 61),Z7783,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z671,Z5234,Z671,Z671⟩,⟨(R u32 Z1574 32),(R Z5994 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z7054,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3433⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5389,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1763,Z6248,Z1763,Z1763⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7293,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5455,Z999,Z999⟩,⟨Z1817,Z6314,Z1817,Z1817⟩,⟨Z2646,(R Z7378 u41 41),Z2646,Z2646⟩⟩,⟨⟨Z300,Z4794,Z300,Z300⟩,⟨Z1181,Z5686,Z1181,Z1181⟩,⟨Z2004,Z6538,Z2004,Z2004⟩,⟨Z2829,(R Z7590 u41 41),Z2829,Z2829⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5070,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5816,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,(R Z6796 u68 68),Z2226,Z2226⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z747,Z5284,Z747,Z747⟩,⟨(R u32 Z1632 32),Z6118,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),(R Z7138 u41 41),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5505,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1868 u68 68),Z6356,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2679,(R (R Z7466 u59 59) u123 123),Z2679,Z2679⟩⟩,⟨⟨Z343,Z4865,Z343,Z343⟩,⟨(R u32 Z1203 32),Z5723,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2024,Z6584,Z2024,Z2024⟩,⟨Z2870,(R Z7645 u41 41),Z2870,Z2870⟩⟩,⟨⟨Z573,Z5145,Z573,Z573⟩,⟨(R u61 Z1475 61),Z5864,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨(R u112 Z2269 112),(R Z6821 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5329,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z6156,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),(R (R Z7200 u59 59) u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3615⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4576,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1094 u81 81),Z5547,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1918,Z6404,Z1918,Z1918⟩,⟨(R (R Z2759 u50 50) u53 53),Z7504,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u70 Z382 70),Z4923,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u96 Z1245 96),Z5752,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R Z6638 u41 41),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R (R Z7739 u59 59) u123 123),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5198,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),(R Z5964 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,(R (R Z6865 u41 41) u68 68),Z2326,Z2326⟩,Z3388⟩,⟨⟨Z925,Z5369,Z925,Z925⟩,⟨Z1750,Z6212,Z1750,Z1750⟩,⟨(R u112 Z2481 112),Z7251,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩⟩,⟨⟨⟨(R u70 Z284 70),Z4752,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u70 Z1138 70),Z5581,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1958,Z6456,Z1958,Z1958⟩,⟨Z2784,(R (R Z7537 u59 59) u123 123),Z2784,Z2784⟩⟩,⟨⟨Z501,Z5002,Z501,Z501⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5785,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u122 Z2165 122),(R Z6750 u68 68),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u61 (R u57 Z3117 57) 61),(R Z7797 u41 41),(R u61 (R u57 Z3117 57) 61),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨(R Z693 u6 6),Z5248,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u32 Z1578 32),(R (R Z6002 u41 41) u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R Z7075 u41 41),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3446⟩,⟨⟨Z970,Z5406,Z970,Z970⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6262,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),Z7322,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,Z5471,Z1016,Z1016⟩,⟨Z1828,(R Z6322 u41 41),Z1828,Z1828⟩,⟨Z2662,(R (R Z7390 u59 59) u123 123),Z2662,Z2662⟩⟩,⟨⟨Z320,Z4820,Z320,Z320⟩,⟨Z1188,Z5702,Z1188,Z1188⟩,⟨Z2010,Z6548,Z2010,Z2010⟩,⟨Z2836,(R (R Z7595 u59 59) u123 123),Z2836,Z2836⟩⟩,⟨⟨Z547,Z5078,Z547,Z547⟩,⟨(R u32 Z1432 32),Z5832,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2236 u123 123),(R Z6800 u68 68),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z765,Z5291,Z765,Z765⟩,⟨(R u96 Z1643 96),Z6130,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R Z7152 u41 41),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3517⟩⟩,⟨⟨⟨Z153,Z3878,Z153,Z153⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5511,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6368,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2714 113),(R (R Z7481 u59 59) u123 123),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,Z4875,Z347,Z347⟩,⟨(R u32 Z1216 32),Z5730,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2028,(R (R Z6596 u59 59) u123 123),Z2028,Z2028⟩,⟨Z2887,(R Z7653 u41 41),Z2887,Z2887⟩⟩,⟨⟨(R Z612 u68 68),Z5160,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1500,Z5868,Z1500,Z1500⟩,⟨(R u112 Z2279 112),(R Z6825 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3333⟩,⟨⟨Z883,Z5336,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6174,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2462 48),Z7206,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4732,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1121 u6 6),Z5554,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1923,Z6416,Z1923,Z1923⟩,⟨Z2769,Z7508,Z2769,Z2769⟩⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5760,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),Z6656,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R (R Z7752 u41 41) u59 59) u123 123),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z654,Z5206,Z654,Z654⟩,⟨(R u96 Z1549 96),(R Z5974 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,(R (R (R Z6872 u59 59) u68 68) u123 123),Z2336,Z2336⟩,Z3395⟩,⟨⟨(R Z932 u81 81),Z5374,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1754,(R (R Z6226 u59 59) u123 123),Z1754,Z1754⟩,⟨(R u112 Z2485 112),(R Z7265 u41 41),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3666⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4760,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1143,Z5586,Z1143,Z1143⟩,⟨(R u70 Z1966 70),Z6464,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2795,(R (R Z7544 u59 59) u123 123),Z2795,Z2795⟩⟩,⟨⟨(R Z507 u73 73),Z5027,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u122 Z1353 122),Z5792,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2169,(R (R Z6757 u41 41) u68 68),Z2169,Z2169⟩,⟨Z3158,Z7804,Z3158,Z3158⟩⟩,⟨⟨(R u70 Z702 70),Z5261,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u96 Z1599 96),(R Z6012 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R Z7088 u41 41),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3455⟩,⟨⟨Z980,Z5410,Z980,Z980⟩,⟨Z1797,Z6272,Z1797,Z1797⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z7330 u59 59) u123 123),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u81 81),Z5416,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1808,(R (R Z6288 u59 59) u123 123),Z1808,Z1808⟩,⟨(R u113 Z2605 113),Z7356,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z293 70),Z4774,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1164,Z5662,Z1164,Z1164⟩,⟨Z1989,Z6476,Z1989,Z1989⟩,⟨(R (R Z2810 u51 51) u53 53),Z7552,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z518,Z5053,Z518,Z518⟩,⟨(R u89 Z1389 89),Z5807,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u122 Z2179 122),(R Z6774 u68 68),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u61 Z3225 61),(R Z7819 u41 41),(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩,⟨⟨Z720,Z5266,Z720,Z720⟩,⟨(R u96 Z1604 96),Z6102,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R (R Z7105 u59 59) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1037,Z5480,Z1037,Z1037⟩,⟨Z1847,Z6334,Z1847,Z1847⟩,⟨Z2672,Z7419,Z2672,Z2672⟩⟩,⟨⟨Z331,Z4848,Z331,Z331⟩,⟨Z1193,Z5712,Z1193,Z1193⟩,⟨Z2017,(R (R Z6564 u59 59) u123 123),Z2017,Z2017⟩,⟨Z2841,(R (R (R Z7616 u41 41) u59 59) u123 123),Z2841,Z2841⟩⟩,⟨⟨(R Z559 u73 73),Z5116,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1450 96),Z5849,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2241 u123 123),(R Z6808 u68 68),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3319⟩,⟨⟨Z774,Z5305,Z774,Z774⟩,⟨(R u96 Z1648 96),Z6140,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R (R Z7161 u59 59) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3528⟩⟩,⟨⟨⟨Z158,Z4212,Z158,Z158⟩,⟨Z1082,Z5536,Z1082,Z1082⟩,⟨Z1899,Z6380,Z1899,Z1899⟩,⟨Z2734,Z7493,Z2734,Z2734⟩⟩,⟨⟨Z352,Z4903,Z352,Z352⟩,⟨(R u96 Z1232 96),Z5745,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6612,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2985 122),(R Z7667 u41 41),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z618,Z5186,Z618,Z618⟩,⟨(R u32 Z1521 32),(R Z5874 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R (R Z6849 u41 41) u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3351⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5355,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1723,Z6184,Z1723,Z1723⟩,⟨(R u112 Z2474 112),Z7222,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4739,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1128,Z5562,Z1128,Z1128⟩,⟨(R Z1950 u6 6),Z6428,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2775,Z7526,Z2775,Z2775⟩⟩,⟨⟨Z478,Z4946,Z478,Z478⟩,⟨(R (R Z1330 u25 25) u58 58),Z5777,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z6684 u59 59) u123 123),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3103 u123 123),(R (R Z7774 u59 59) u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z667 u73 73),Z5227,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1560 96),(R Z5984 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2345 u125 125),(R Z7046 u41 41),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3427⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5381,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1760,Z6242,Z1760,Z1760⟩,⟨(R u113 Z2511 113),(R (R Z7281 u59 59) u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z5430,Z992,Z992⟩,⟨Z1813,Z6304,Z1813,Z1813⟩,⟨(R Z2626 u123 123),Z7364,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R u70 Z297 70),Z4784,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨Z1177,Z5679,Z1177,Z1177⟩,⟨Z1996,(R (R Z6488 u59 59) u123 123),Z1996,Z1996⟩,⟨Z2821,Z7568,Z2821,Z2821⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5059,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1403,Z5813,Z1403,Z1403⟩,⟨Z2217,(R (R (R Z6791 u59 59) u68 68) u123 123),Z2217,Z2217⟩,⟨(R Z3261 u125 125),Z7833,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z739,Z5272,Z739,Z739⟩,⟨(R u32 Z1627 32),Z6110,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),(R Z7130 u41 41),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u68 68),Z5499,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1865,Z6350,Z1865,Z1865⟩,⟨Z2676,(R (R Z7451 u59 59) u123 123),Z2676,Z2676⟩⟩,⟨⟨Z335,Z4861,Z335,Z335⟩,⟨Z1198,Z5716,Z1198,Z1198⟩,⟨Z2021,Z6578,Z2021,Z2021⟩,⟨Z2866,(R (R Z7625 u59 59) u123 123),Z2866,Z2866⟩⟩,⟨⟨(R Z564 u73 73),Z5141,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1457 96),Z5861,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),(R Z6814 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3323⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5312,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z6150,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z7178,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3572⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4512,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1090 u81 81),Z5540,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1906,(R (R Z6394 u59 59) u123 123),Z1906,Z1906⟩,⟨Z2754,(R (R Z7499 u59 59) u123 123),Z2754,Z2754⟩⟩,⟨⟨(R Z377 u6 6),Z4916,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1241 96),Z5749,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R Z6630 u41 41),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R Z7680 u59 59) u123 123),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z634,Z5193,Z634,Z634⟩,⟨(R u32 Z1532 32),(R Z5958 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,(R (R (R Z6861 u59 59) u68 68) u123 123),Z2310,Z2310⟩,Z3382⟩,⟨⟨Z922,Z5362,Z922,Z922⟩,⟨(R (R Z1736 u33 33) u50 50),Z6202,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z7248,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3645⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4746,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u70 Z1133 70),Z5577,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1955,(R (R Z6442 u59 59) u123 123),Z1955,Z1955⟩,⟨Z2781,Z7533,Z2781,Z2781⟩⟩,⟨⟨Z498,Z4969,Z498,Z498⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5781,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R Z6741 u41 41) u68 68),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u61 (R u57 Z3111 57) 61),(R (R Z7785 u59 59) u123 123),(R u61 (R u57 Z3111 57) 61),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨Z677,Z5237,Z677,Z677⟩,⟨(R u32 Z1575 32),(R Z5996 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z7058,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3434⟩,⟨⟨Z967,Z5391,Z967,Z967⟩,⟨Z1765,Z6254,Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R Z7305 u59 59) u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,Z5459,Z1001,Z1001⟩,⟨Z1818,Z6316,Z1818,Z1818⟩,⟨Z2647,(R (R (R Z7381 u41 41) u59 59) u123 123),Z2647,Z2647⟩⟩,⟨⟨Z308,Z4804,Z308,Z308⟩,⟨Z1185,Z5692,Z1185,Z1185⟩,⟨Z2006,Z6540,Z2006,Z2006⟩,⟨Z2832,Z7591,Z2832,Z2832⟩⟩,⟨⟨Z543,Z5072,Z543,Z543⟩,⟨(R u32 Z1426 32),Z5828,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2228,(R Z6797 u68 68),Z2228,Z2228⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z748,Z5286,Z748,Z748⟩,⟨(R u32 Z1633 32),Z6120,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R (R Z7143 u59 59) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5506,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1869 u68 68),Z6362,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2680,(R (R (R Z7472 u41 41) u59 59) u123 123),Z2680,Z2680⟩⟩,⟨⟨Z344,Z4866,Z344,Z344⟩,⟨(R u32 Z1209 32),Z5724,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,Z6586,Z2025,Z2025⟩,⟨Z2872,Z7648,Z2872,Z2872⟩⟩,⟨⟨Z588,Z5146,Z588,Z588⟩,⟨(R u61 Z1486 61),Z5865,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u112 Z2273 112),(R (R Z6822 u41 41) u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3327⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5330,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),(R (R Z6162 u59 59) u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),Z7202,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4620,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1095,Z5548,Z1095,Z1095⟩,⟨Z1919,Z6410,Z1919,Z1919⟩,⟨Z2763,(R Z7505 u41 41),Z2763,Z2763⟩⟩,⟨⟨(R u70 Z383 70),Z4926,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u96 Z1247 96),Z5753,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z6640 u41 41),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7744,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z647,Z5202,Z647,Z647⟩,⟨(R u96 Z1546 96),(R Z5966 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,(R (R (R (R Z6867 u41 41) u59 59) u68 68) u123 123),Z2328,Z2328⟩,Z3392⟩,⟨⟨Z926,Z5370,Z926,Z926⟩,⟨Z1751,Z6216,Z1751,Z1751⟩,⟨(R u112 Z2482 112),(R (R Z7255 u59 59) u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3661⟩⟩,⟨⟨⟨(R u70 Z285 70),Z4754,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1139,Z5582,Z1139,Z1139⟩,⟨(R u70 Z1959 70),Z6458,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2785,(R Z7539 u41 41),Z2785,Z2785⟩⟩,⟨⟨Z504,Z5007,Z504,Z504⟩,⟨(R u89 Z1341 89),Z5786,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2166,(R Z6752 u68 68),Z2166,Z2166⟩,⟨(R u61 (R u57 Z3118 57) 61),(R Z7799 u41 41),(R u61 (R u57 Z3118 57) 61),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨Z694,Z5257,Z694,Z694⟩,⟨(R u32 Z1579 32),(R Z6006 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R (R Z7080 u59 59) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3451⟩,⟨⟨Z971,Z5407,Z971,Z971⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6264,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z7323,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,Z5472,Z1019,Z1019⟩,⟨Z1834,(R Z6324 u41 41),Z1834,Z1834⟩,⟨Z2664,(R (R Z7393 u59 59) u123 123),Z2664,Z2664⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4822,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1189,Z5704,Z1189,Z1189⟩,⟨Z2013,Z6552,Z2013,Z2013⟩,⟨Z2837,(R (R Z7603 u59 59) u123 123),Z2837,Z2837⟩⟩,⟨⟨Z548,Z5091,Z548,Z548⟩,⟨(R u96 Z1440 96),Z5833,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,(R Z6801 u68 68),Z2237,Z2237⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z767,Z5293,Z767,Z767⟩,⟨(R u96 Z1644 96),Z6132,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R Z7153 u41 41),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3519⟩⟩,⟨⟨⟨Z154,Z3879,Z154,Z154⟩,⟨Z1070,Z5522,Z1070,Z1070⟩,⟨(R (R Z1893 u5 5) u33 33),Z6370,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2719 113),(R (R Z7484 u59 59) u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z348,Z4882,Z348,Z348⟩,⟨(R u32 Z1218 32),Z5731,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2029,(R Z6602 u41 41),Z2029,Z2029⟩,⟨Z2890,Z7655,Z2890,Z2890⟩⟩,⟨⟨(R Z613 u68 68),Z5164,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u89 Z1503 89),Z5869,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2280 112),(R (R (R Z6827 u59 59) u68 68) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3335⟩,⟨⟨Z894,Z5337,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6176,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),Z7211,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4733,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1122,Z5557,Z1122,Z1122⟩,⟨Z1924,Z6418,Z1924,Z1924⟩,⟨Z2770,(R (R Z7510 u59 59) u123 123),Z2770,Z2770⟩⟩,⟨⟨Z470,Z4932,Z470,Z470⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5764,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),Z6660,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3078 u58 58),Z7754,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z660,Z5207,Z660,Z660⟩,⟨(R u96 Z1556 96),(R Z5976 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,(R Z6874 u68 68),Z2339,Z2339⟩,Z3397⟩,⟨⟨(R Z933 u81 81),Z5375,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1755,(R (R Z6228 u59 59) u123 123),Z1755,Z1755⟩,⟨(R u112 Z2487 112),(R (R Z7270 u59 59) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3668⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4767,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1148,Z5597,Z1148,Z1148⟩,⟨(R u70 Z1969 70),(R Z6466 u41 41),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2796,(R Z7546 u41 41),Z2796,Z2796⟩⟩,⟨⟨(R Z508 u73 73),Z5028,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1360,Z5794,Z1360,Z1360⟩,⟨(R u122 Z2170 122),(R (R (R Z6762 u59 59) u68 68) u123 123),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3184 u58 58),(R (R Z7806 u59 59) u123 123),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z703,Z5262,Z703,Z703⟩,⟨(R u96 Z1600 96),(R Z6014 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),(R (R Z7093 u59 59) u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3456⟩,⟨⟨Z981,Z5411,Z981,Z981⟩,⟨Z1798,Z6274,Z1798,Z1798⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7333,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u81 81),Z5417,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1809,Z6294,Z1809,Z1809⟩,⟨(R u113 Z2613 113),Z7357,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u70 Z294 70),Z4776,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1165,Z5668,Z1165,Z1165⟩,⟨Z1990,Z6478,Z1990,Z1990⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7555 u59 59) u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z5055,Z519,Z519⟩,⟨(R u89 Z1397 89),Z5809,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u122 Z2182 122),(R Z6775 u68 68),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u61 Z3226 61),(R (R (R Z7821 u41 41) u59 59) u123 123),(R u61 Z3226 61),(R u61 Z3226 61)⟩⟩,⟨⟨Z724,Z5267,Z724,Z724⟩,⟨(R u96 Z1605 96),Z6104,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z7108,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u68 68),Z5484,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1850,Z6336,Z1850,Z1850⟩,⟨Z2673,(R (R Z7421 u59 59) u123 123),Z2673,Z2673⟩⟩,⟨⟨Z332,Z4853,Z332,Z332⟩,⟨Z1195,Z5713,Z1195,Z1195⟩,⟨Z2018,Z6570,Z2018,Z2018⟩,⟨Z2843,Z7618,Z2843,Z2843⟩⟩,⟨⟨(R Z560 u73 73),Z5137,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1451 96),Z5852,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R (R Z6811 u41 41) u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3320⟩,⟨⟨Z775,Z5306,Z775,Z775⟩,⟨(R u96 Z1649 96),(R Z6142 u41 41),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R (R Z7165 u59 59) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩⟩,⟨⟨⟨Z159,Z4216,Z159,Z159⟩,⟨Z1083,Z5537,Z1083,Z1083⟩,⟨Z1900,Z6384,Z1900,Z1900⟩,⟨Z2748,Z7495,Z2748,Z2748⟩⟩,⟨⟨Z353,Z4905,Z353,Z353⟩,⟨(R u96 Z1235 96),Z5746,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6614,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2988 122),(R (R (R Z7671 u41 41) u59 59) u123 123),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z621,Z5189,Z621,Z621⟩,⟨(R u32 Z1522 32),Z5887,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R (R Z6854 u59 59) u68 68) u123 123),Z2295,Z2295⟩,Z3352⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5357,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6186,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R (R Z7225 u59 59) u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u70 Z1129 70),Z5563,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1951,Z6432,Z1951,Z1951⟩,⟨Z2776,Z7527,Z2776,Z2776⟩⟩,⟨⟨(R Z480 u9 9),Z4947,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1333 u58 58),Z5778,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6696 u59 59) u123 123),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u61 (R u57 Z3106 57) 61),(R (R (R Z7780 u41 41) u59 59) u123 123),(R u61 (R u57 Z3106 57) 61),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨(R Z669 u73 73),Z5230,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1561 96),(R Z5990 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2346 u125 125),Z7048,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5386,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1761,Z6244,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R (R Z7285 u59 59) u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3823,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z993,Z5453,Z993,Z993⟩,⟨Z1814,Z6310,Z1814,Z1814⟩,⟨Z2628,(R (R Z7368 u59 59) u123 123),Z2628,Z2628⟩⟩,⟨⟨(R u70 Z298 70),Z4789,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨Z1178,Z5683,Z1178,Z1178⟩,⟨Z1997,Z6534,Z1997,Z1997⟩,⟨Z2822,(R (R Z7576 u59 59) u123 123),Z2822,Z2822⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5062,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1411 u123 123),Z5814,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2219,(R Z6793 u68 68),Z2219,Z2219⟩,⟨Z3264,(R (R Z7835 u59 59) u123 123),Z3264,Z3264⟩⟩,⟨⟨Z740,Z5280,Z740,Z740⟩,⟨(R u32 Z1628 32),Z6114,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z7133,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z5501,Z1042,Z1042⟩,⟨(R Z1866 u68 68),Z6352,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2677,(R Z7454 u41 41),Z2677,Z2677⟩⟩,⟨⟨Z336,Z4862,Z336,Z336⟩,⟨Z1199,Z5720,Z1199,Z1199⟩,⟨Z2022,Z6580,Z2022,Z2022⟩,⟨Z2867,(R (R Z7628 u59 59) u123 123),Z2867,Z2867⟩⟩,⟨⟨Z565,Z5143,Z565,Z565⟩,⟨(R u96 Z1458 96),Z5862,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z6816 u59 59) u68 68) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3324⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5313,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z6152,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R (R Z7186 u59 59) u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3579⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4536,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1091 u81 81),Z5541,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1911,(R (R Z6396 u59 59) u123 123),Z1911,Z1911⟩,⟨(R (R Z2755 u50 50) u53 53),Z7502,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z378,Z4920,Z378,Z378⟩,⟨(R u96 Z1242 96),Z5750,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R Z6632 u41 41),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R (R Z7683 u59 59) u123 123),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5196,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),(R Z5960 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u61 Z2315 61),(R (R Z6863 u41 41) u68 68),(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3384⟩,⟨⟨Z923,Z5363,Z923,Z923⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6206 u41 41),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z7249,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4750,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1134,Z5579,Z1134,Z1134⟩,⟨Z1956,(R (R Z6444 u59 59) u123 123),Z1956,Z1956⟩,⟨Z2782,Z7534,Z2782,Z2782⟩⟩,⟨⟨Z499,Z4971,Z499,Z499⟩,⟨(R u89 Z1338 89),Z5782,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2162 u58 58),(R Z6743 u68 68),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u61 (R u57 Z3112 57) 61),(R (R Z7789 u59 59) u123 123),(R u61 (R u57 Z3112 57) 61),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨Z678,Z5242,Z678,Z678⟩,⟨(R u32 Z1576 32),(R Z5998 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),(R Z7061 u41 41),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3437⟩,⟨⟨Z968,Z5393,Z968,Z968⟩,⟨Z1770,Z6258,Z1770,Z1770⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7310,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z5460,Z1005,Z1005⟩,⟨Z1821,Z6318,Z1821,Z1821⟩,⟨Z2648,Z7383,Z2648,Z2648⟩⟩,⟨⟨Z309,Z4816,Z309,Z309⟩,⟨Z1186,Z5697,Z1186,Z1186⟩,⟨Z2007,(R Z6542 u41 41),Z2007,Z2007⟩,⟨Z2834,Z7592,Z2834,Z2834⟩⟩,⟨⟨Z544,Z5074,Z544,Z544⟩,⟨(R u32 Z1430 32),Z5830,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,(R Z6798 u68 68),Z2230,Z2230⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z749,Z5287,Z749,Z749⟩,⟨(R u32 Z1638 32),Z6122,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2406 48),(R Z7145 u41 41),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3506⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3875,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5507,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1870 u68 68),Z6364,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2708 113),Z7474,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z345,Z4872,Z345,Z345⟩,⟨(R u32 Z1210 32),Z5727,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2026,Z6588,Z2026,Z2026⟩,⟨Z2873,(R (R Z7650 u59 59) u123 123),Z2873,Z2873⟩⟩,⟨⟨Z590,Z5147,Z590,Z590⟩,⟨(R u89 Z1497 89),Z5866,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2274 112),(R Z6823 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5332,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),(R (R Z6164 u59 59) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),Z7203,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4720,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1102,Z5550,Z1102,Z1102⟩,⟨Z1920,Z6412,Z1920,Z1920⟩,⟨Z2764,Z7506,Z2764,Z2764⟩⟩,⟨⟨Z389,Z4927,Z389,Z389⟩,⟨Z1250,Z5757,Z1250,Z1250⟩,⟨(R u112 Z2070 112),(R (R (R Z6646 u41 41) u59 59) u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z2998 122),(R (R Z7746 u59 59) u123 123),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z648,Z5203,Z648,Z648⟩,⟨(R u96 Z1547 96),(R Z5968 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R Z6869 u68 68),Z2332,Z2332⟩,Z3393⟩,⟨⟨Z927,Z5371,Z927,Z927⟩,⟨Z1752,Z6218,Z1752,Z1752⟩,⟨(R u112 Z2483 112),(R Z7258 u41 41),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3663⟩⟩,⟨⟨⟨(R u70 Z286 70),Z4757,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u70 Z1140 70),Z5583,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1960 70),Z6460,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2786,Z7540,Z2786,Z2786⟩⟩,⟨⟨Z505,Z5013,Z505,Z505⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5787,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2167,(R Z6754 u68 68),Z2167,Z2167⟩,⟨(R u61 Z3121 61),(R (R (R Z7801 u41 41) u59 59) u123 123),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨(R Z695 u6 6),Z5258,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1580 32),(R Z6008 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z7085,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨Z972,Z5408,Z972,Z972⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6266 u41 41),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2554 113),Z7326,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3831,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1022,Z5473,Z1022,Z1022⟩,⟨Z1844,Z6326,Z1844,Z1844⟩,⟨Z2666,Z7401,Z2666,Z2666⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4825,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1190,Z5706,Z1190,Z1190⟩,⟨Z2014,Z6554,Z2014,Z2014⟩,⟨Z2838,Z7608,Z2838,Z2838⟩⟩,⟨⟨Z555,Z5100,Z555,Z555⟩,⟨(R u96 Z1444 96),Z5834,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2238 u123 123),(R Z6802 u68 68),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z771,Z5298,Z771,Z771⟩,⟨(R u96 Z1645 96),Z6134,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),(R Z7154 u41 41),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3521⟩⟩,⟨⟨⟨Z155,Z3881,Z155,Z155⟩,⟨Z1072,Z5524,Z1072,Z1072⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6372,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2720 113),Z7489,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z349,Z4893,Z349,Z349⟩,⟨(R u32 Z1219 32),Z5733,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6604 u41 41),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2891,(R (R Z7658 u59 59) u123 123),Z2891,Z2891⟩⟩,⟨⟨Z614,Z5183,Z614,Z614⟩,⟨(R u89 Z1504 89),Z5870,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2281 112),(R Z6840 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3337⟩,⟨⟨(R Z904 u17 17),Z5339,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6178,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),(R (R Z7213 u59 59) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4734,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u70 Z1124 70),Z5558,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1927,Z6420,Z1927,Z1927⟩,⟨Z2772,Z7522,Z2772,Z2772⟩⟩,⟨⟨Z471,Z4937,Z471,Z471⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5765,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),(R (R Z6668 u59 59) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z3092 122),(R (R Z7757 u59 59) u123 123),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z664,Z5211,Z664,Z664⟩,⟨(R u96 Z1557 96),(R Z5978 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2342 u125 125),(R (R (R Z6876 u59 59) u68 68) u123 123),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3399⟩,⟨⟨(R Z934 u81 81),Z5377,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1756,Z6234,Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7273 u41 41),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4768,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1154,Z5603,Z1154,Z1154⟩,⟨Z1971,(R Z6468 u41 41),Z1971,Z1971⟩,⟨Z2797,(R Z7547 u41 41),Z2797,Z2797⟩⟩,⟨⟨(R Z509 u73 73),Z5030,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R Z1381 u25 25),Z5795,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2171,(R Z6765 u68 68),Z2171,Z2171⟩,⟨(R u122 Z3201 122),(R (R Z7810 u59 59) u123 123),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R u70 Z706 70),Z5263,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1601 96),(R Z6016 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),Z7097,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨Z982,Z5413,Z982,Z982⟩,⟨Z1799,Z6276,Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z7339,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34985 ok34985)
