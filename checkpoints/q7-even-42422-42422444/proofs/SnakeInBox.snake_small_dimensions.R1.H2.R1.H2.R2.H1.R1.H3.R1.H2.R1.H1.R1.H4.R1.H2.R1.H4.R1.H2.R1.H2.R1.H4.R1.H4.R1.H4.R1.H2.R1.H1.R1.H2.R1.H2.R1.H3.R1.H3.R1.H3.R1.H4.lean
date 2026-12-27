import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s34274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6198817661073102192664) (lf 57349) (lf 57349)) (node (lf 31339772698647) (lf 7896107279136445759534) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 6051207670890045292552) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 6567788577942053109796) (lf 2072701) (lf 2072701))) (node (node (lf 936845490254913672) (lf 8043618169236979400728) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 137451705688242) (lf 7896161338824648720460) (lf 137451705688242) (lf 137451705688242)) (node (lf 8389369947) (lf 9002956938666584981512) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 1062940778772906022) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550765582) (lf 8043681221830785957916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 738672804677034006) (lf 2105529) (lf 2105529)) (node (lf 974887) (lf 945864778902454286) (lf 974887) (lf 974887)) (node (lf 3473729) (lf 1098987168514785350) (lf 3473729) (lf 3473729))) (node (node (lf 1417261) (lf 8043708244528061857822) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 1062947377252237362) (lf 15906480325) (lf 15906480325)) (node (lf 68727329169461) (lf 945838390623420438) (lf 68727329169461) (lf 68727329169461)) (lf 3211639))) (node (node (node (lf 13745036271623) (lf 6346436649659320827928) (lf 13745036271623) (lf 13745036271623)) (node (lf 135802505322663) (lf 9372062981116543303732) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 74771756957704) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513900345131196) (lf 9224173767756588924964) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 47832447049751) (lf 7896161310237346398232) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 9298140914424935563348) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1107967979624251406) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 7748515314347014651954) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 6715371534432717832222) (lf 1351717) (lf 1351717)) (node (lf 14228717765) (lf 108862456250394) (lf 14228717765) (lf 14228717765)) (node (lf 68726792233005) (lf 1108019656671526926) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260747) (lf 1126015363751493706) (lf 3260747) (lf 3260747))) (node (node (lf 11879702695) (lf 6641611585233067819048) (lf 11879702695) (lf 11879702695)) (node (lf 7583965261) (lf 945864778902454305) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 1098968476816801818) (lf 69827109511255) (lf 69827109511255)) (lf 3375485))) (node (node (node (lf 109962438312073) (lf 7600833261072361553944) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825541145) (lf 9298140897932261146678) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 747672309900558344) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 1125990074983989284) (lf 1056895) (lf 1056895))) (node (node (lf 10268893321) (lf 7600770212876601507868) (lf 10268893321) (lf 10268893321)) (node (lf 8523341855) (lf 10805583898) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 891802890870751246) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 8707809056576439468082) (lf 3211559) (lf 3211559))) (node (node (lf 3154436103) (lf 8043564129339985739806) (lf 3154436103) (lf 3154436103)) (node (lf 40136939708425) (lf 882795697723179044) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174932143) (lf 7231862349700968775702) (lf 16174932143) (lf 16174932143)) (lf 3424597)) (node (node (lf 11879653521) (lf 7896107275837910876200) (lf 11879653521) (lf 11879653521)) (node (lf 185823505596499) (lf 137449758998602) (lf 185823505596499) (lf 185823505596499)) (node (lf 17114783959) (lf 1062947375842476058) (lf 17114783959) (lf 17114783959)) (lf 8043483056850111528976))) (node (node (node (lf 43433863553039) (lf 7379508360984463310872) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254890043) (lf 8043744288718243676218) (lf 8254890043) (lf 8254890043)) (node (lf 52232909905995) (lf 7748515291257270468616) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293443) (lf 9076599816266155704358) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020239958042) (lf 6862972507520915324956) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1056829) (lf 1125988426656464904) (lf 1056829) (lf 1056829)) (node (lf 106390194915959185433296928) (lf 882803388063301646) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506477) (lf 945863679390859332) (lf 3506477) (lf 3506477))) (node (node (lf 11342766245) (lf 8043618172535514284062) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 891803990382395425) (lf 13490495625) (lf 13490495625)) (node (lf 16175177937) (lf 7305712376390724501526) (lf 16175177937) (lf 16175177937)) (lf 3178861)) (node (node (lf 64324987412517) (lf 8043618180232095678508) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 1126035155430883446) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056315) (lf 1126008766681628698) (lf 2056315) (lf 2056315)) (lf 9297996761853464100880)))) (node (node (node (node (lf 4630814725) (lf 6715326495137909162008) (lf 4630814725) (lf 4630814725)) (node (lf 30239992635415) (lf 9372080992216517935150) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 7305586267904576503816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329366077) (lf 7748380198661611896868) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295670941) (lf 8043681219631762702360) (lf 14295670941) (lf 14295670941)) (node (lf 4094124061) (lf 9371927886321861476428) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 9076897037348888281096) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 8707809049979369701414) (lf 3522833) (lf 3522833))) (node (node (lf 999903581619609750) (lf 7896161312436369653788) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9445588753034933305504) (lf 1157560354231730198) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712081577) (lf 1126008766681628686) (lf 16712081577) (lf 16712081577)) (node (lf 3178821) (lf 9002956972751445442630) (lf 3178821) (lf 3178821))) (node (node (lf 11879686309) (lf 7896161313535881281566) (lf 11879686309) (lf 11879686309)) (node (lf 44535523139599) (lf 1157560356110778418) (lf 44535523139599) (lf 44535523139599)) (node (lf 1675407238955171892) (lf 9076743922658138800150) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3408249))) (node (node (node (lf 40133315338245) (lf 6862945483724127797272) (lf 40133315338245) (lf 40133315338245)) (node (lf 9076653869361651925158) (lf 9297996782744185028662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1125974681820807176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 9002893903664964468772) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044239291965446) (lf 9298140881439586730008) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 9372026971011221946454) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 97859890528270) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 9224254840246463135794) (lf 3375389) (lf 3375389))) (node (node (lf 1315079681179164676) (lf 7822176178857304195102) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 4899528711) (lf 129749620105242) (lf 4899528711) (lf 4899528711)) (node (lf 1639378441399271468) (lf 747680004065935382) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3490125) (lf 1108019656671526986) (lf 3490125) (lf 3490125))) (node (node (lf 3288719401) (lf 7600869298665473605672) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 1157554859894734918) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 882796790993436698) (lf 66528440148023) (lf 66528440148023)) (lf 3473789))) (node (node (node (lf 1679505) (lf 6715398552731947221016) (lf 1679505) (lf 1679505)) (node (lf 12416639145) (lf 9372080996614564446262) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 9076545756577952743432) (lf 16711885015) (lf 16711885015)) (node (lf 2105599) (lf 9224317882944665042980) (lf 2105599) (lf 2105599))) (node (node (lf 50029859676187) (lf 8855148809891132719132) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 1157507576733286408) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 1098968476816801806) (lf 14966972575) (lf 14966972575)) (node (lf 3424553) (lf 9003074055346641010738) (lf 3424553) (lf 3424553))) (node (node (lf 100067236446375) (lf 6862999530218191224862) (lf 100067236446375) (lf 100067236446375)) (node (lf 12101460473106039095304) (lf 1157533966891794468) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16107815086) (lf 9076536757075279380502) (lf 16107815086) (lf 16107815086)) (lf 3539287)) (node (node (lf 32439284441139) (lf 9150512894450206359592) (lf 32439284441139) (lf 32439284441139)) (node (lf 119861130461395) (lf 1157559258746617938) (lf 119861130461395) (lf 119861130461395)) (node (lf 2039929) (lf 891820483057057818) (lf 2039929) (lf 2039929)) (lf 7526983229984559317008))) (node (node (node (lf 9961448981879765196806) (lf 7379517368183718068248) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8254906427) (lf 9298140900131284402234) (lf 8254906427) (lf 8254906427)) (node (lf 50033349713947) (lf 891787497976676360) (lf 50033349713947) (lf 50033349713947)) (node (lf 3416479) (lf 7748515307749944885286) (lf 3416479) (lf 3416479))) (node (node (lf 14832607389) (lf 8043600157037493141532) (lf 14832607389) (lf 14832607389)) (node (lf 96718788214909369626001440) (lf 141298250317838) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 1062947375842476046) (lf 2105567) (lf 2105567)) (node (lf 3195187) (lf 1126007667170033732) (lf 3195187) (lf 3195187))) (node (node (lf 12416524455) (lf 9371783745845017919518) (lf 12416524455) (lf 12416524455)) (node (lf 181425459003467) (lf 1157540564095877158) (lf 181425459003467) (lf 181425459003467)) (node (lf 2007219) (lf 7305793441184017317910) (lf 2007219) (lf 2007219)) (lf 3375473)) (node (node (lf 11363716799950966136868) (lf 9371900847131911159852) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14295916741) (lf 738665108095483912) (lf 14295916741) (lf 14295916741)) (node (lf 69827243499579) (lf 135247849668634) (lf 69827243499579) (lf 69827243499579)) (lf 7896161305839299887120)))) (node (node (node (node (lf 4764803079) (lf 7600770210677578252312) (lf 4764803079) (lf 4764803079)) (node (lf 65425170161687) (lf 8043618184630142189620) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804250415303) (lf 9002686722688942260232) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672121417788) (lf 9224119724561060380708) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14228553880) (lf 7600977376260437671960) (lf 14228553880) (lf 14228553880)) (node (lf 8389107765) (lf 9372062994310682837068) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 738672804676943886) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 9003074048749571244070) (lf 3277079) (lf 3277079))) (node (node (lf 270367) (lf 9150566931048665137180) (lf 270367) (lf 270367)) (node (lf 46734412128261) (lf 141298250317850) (lf 46734412128261) (lf 46734412128261)) (node (lf 16644964520) (lf 135247849668622) (lf 16644964520) (lf 16644964520)) (node (lf 3293509) (lf 9076861042636729712710) (lf 3293509) (lf 3293509))) (node (node (lf 15906349229) (lf 9150566932148176764958) (lf 15906349229) (lf 15906349229)) (node (lf 12322848423588720590862) (lf 945863684692525124) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16443416757) (lf 9224480004834669281302) (lf 16443416757) (lf 16443416757)) (lf 3506553))) (node (node (node (lf 79791760605869319544422404) (lf 7822176175558769311768) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076653868811560468630) (lf 9150485880549023481910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 738665110645800968) (lf 5973401673) (lf 5973401673)) (node (lf 14093889002893577273406) (lf 7748524313849688014884) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 117659959230615) (lf 9372080980121890029592) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341807) (lf 9298276025712291807322) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 115454224056334) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 9002902918560800620594) (lf 3490077) (lf 3490077))) (node (node (lf 98967590600869) (lf 7379472335485979164702) (lf 98967590600869) (lf 98967590600869)) (node (lf 12027664488512367419398) (lf 141303619682330) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139104127393965) (lf 82468338352150) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539279) (lf 9224435001823744327762) (lf 3539279) (lf 3539279))) (node (node (lf 3288702993) (lf 7822239234749645635624) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 1107994368642302022) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 1062940778772611098) (lf 7986667575) (lf 7986667575)) (lf 3383707))) (node (node (node (lf 13758603409) (lf 7600842268271616311320) (lf 13758603409) (lf 13758603409)) (node (lf 12416622745) (lf 8043699252721969889338) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 801715505429102600) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 9224471005331995918372) (lf 3162371) (lf 3162371))) (node (node (lf 1270064574955225115) (lf 6420223628153316507676) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819226783) (lf 141296371580936) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 882796790993436686) (lf 778321) (lf 778321)) (node (lf 3195179) (lf 9224471013028577312818) (lf 3195179) (lf 3195179))) (node (node (lf 1384489) (lf 8043600158137004769310) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1157554857613033508) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657395039200706640) (lf 7305658333195195957270) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3375457)) (node (node (lf 168229171806259) (lf 9372026945722454507560) (lf 168229171806259) (lf 168229171806259)) (node (lf 51132995625029) (lf 1157560360003092588) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515480) (lf 1098986069003108378) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 9150296708473952649232))) (node (node (node (lf 26939175854089) (lf 7896026202248525037592) (lf 26939175854089) (lf 26939175854089)) (node (lf 67623924949019) (lf 9298276008120105762874) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126021967399051474) (lf 9076689871766028861448) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3547567) (lf 9224254833649393369126) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915351) (lf 7600896313666168111132) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 129753177489422) (lf 1564833) (lf 1564833)) (node (lf 1810593) (lf 891820483057057806) (lf 1810593) (lf 1810593)) (node (lf 3326259) (lf 9224317900536851087428) (lf 3326259) (lf 3326259))) (node (node (lf 11342749833) (lf 7896107270340352737310) (lf 11342749833) (lf 11342749833)) (node (lf 51132458688581) (lf 1125991177113255974) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056403) (lf 9076680872263355498518) (lf 2056403) (lf 2056403)) (lf 3482023)) (node (node (lf 12416622757) (lf 9372062976718496792620) (lf 12416622757) (lf 12416622757)) (node (lf 16443416773) (lf 891787497707782152) (lf 16443416773) (lf 16443416773)) (node (lf 17114833147) (lf 1108000964973576218) (lf 17114833147) (lf 17114833147)) (lf 9372080975723843518480)))) (node (node (node (node (lf 2617434119) (lf 8855148807692109463576) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669479) (lf 9371864822732938641460) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 747672307484540936) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180221) (lf 7748434241857140441124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 47830836387863) (lf 8043708241229526974488) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107381) (lf 8043744303011894837332) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 891795194289242126) (lf 14832804045) (lf 14832804045)) (node (lf 3473689) (lf 9224471006431507546150) (lf 3473689) (lf 3473689))) (node (node (lf 1319071) (lf 9372080982320913285148) (lf 1319071) (lf 1319071)) (node (lf 1459212463857246212) (lf 107756703195162) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1941613) (lf 1108000964973576206) (lf 1941613) (lf 1941613)) (node (lf 3408201) (lf 9224480031222948347974) (lf 3408201) (lf 3408201))) (node (node (lf 3288719375) (lf 9298239963929923944478) (lf 3288719375) (lf 3288719375)) (node (lf 5436465229) (lf 1157560357318737988) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 891802890870751258) (lf 139104664330421) (lf 139104664330421)) (lf 3244411))) (node (node (node (lf 110512261243017) (lf 9297915701458217795608) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639543) (lf 9371873831031705026614) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 9224110701968642834440) (lf 8120901717) (lf 8120901717)) (node (lf 17114816703) (lf 9224263839749136498724) (lf 17114816703) (lf 17114816703))) (node (node (lf 10330428900450345598984) (lf 6641539521041959993372) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4228309023) (lf 9372081028500401651824) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 137447140966414) (lf 8523603999) (lf 8523603999)) (node (lf 3227941) (lf 1062947375842672690) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 9297933719155262193694) (lf 1368103) (lf 1368103)) (node (lf 13826064583) (lf 141304022384666) (lf 13826064583) (lf 13826064583)) (node (lf 138554371571884) (lf 1107967979624284182) (lf 138554371571884) (lf 138554371571884)) (node (lf 3277139) (lf 9224480052113669275756) (lf 3277139) (lf 3277139))) (node (node (lf 11879702701) (lf 7379535391378320605224) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 134151224066122) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 882803388063301658) (lf 16712130743) (lf 16712130743)) (lf 3539327))) (node (node (node (lf 17043571204103) (lf 9150368770466037219352) (lf 17043571204103) (lf 17043571204103)) (node (lf 16711622809) (lf 7896134307331279798330) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 9076599799773481287688) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 801731998103519270) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569883) (lf 6862963500321660567580) (lf 51131384569883) (lf 51131384569883)) (node (lf 516153) (lf 1098966828892192776) (lf 516153) (lf 516153)) (node (lf 1056861) (lf 1062940778772611086) (lf 1056861) (lf 1056861)) (node (lf 3326251) (lf 8707755023276515573828) (lf 3326251) (lf 3326251))) (node (node (lf 10920724719606218129416) (lf 7527109338470707314718) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119310502125705) (lf 1125990077601628196) (lf 119310502125705) (lf 119310502125705)) (node (lf 13577380161132188794928) (lf 9002758787979561713686) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3490145)) (node (node (lf 102266796671155) (lf 8855256905078282829868) (lf 102266796671155) (lf 102266796671155)) (node (lf 64327672045637) (lf 1126034055449444385) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130805) (lf 945864778902454298) (lf 16712130805) (lf 16712130805)) (lf 7527055287578597376016))) (node (node (node (lf 10035389090458612408334) (lf 9371765728147973521432) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1126004373065261234) (lf 9150539933640156676168) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 137453853434066) (lf 1098953083654324232) (lf 137453853434066) (lf 137453853434066)) (node (lf 3211535) (lf 9002902911963730853926) (lf 3211535) (lf 3211535))) (node (node (lf 34636696838159) (lf 8855274910680699322396) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548449) (lf 135250735710222) (lf 1548449) (lf 1548449)) (node (lf 2105553) (lf 1098986069003108366) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 9224471022924181962820) (lf 3350935) (lf 3350935))) (node (node (lf 163831125229612) (lf 8043699237328807100446) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027432133) (lf 891810593559330866) (lf 14027432133) (lf 14027432133)) (node (lf 2007157) (lf 8707754997987748134934) (lf 2007157) (lf 2007157)) (lf 3228021)) (node (node (lf 9002857885867424759972) (lf 9297996778346138517550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 1098953083653832712) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067032763) (lf 1126029657402867738) (lf 139105067032763) (lf 139105067032763)) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 17314136068) (lf 6346391613663047041048) (lf 17314136068) (lf 17314136068)) (node (lf 65424767508503) (lf 8043681231726390607918) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 6124994647185017716744) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732084845) (lf 7231871364596804927524) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147990681) (lf 9297996766251510611992) (lf 12147990681) (lf 12147990681)) (node (lf 1548349) (lf 9371900864724097204300) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 9076743914961557405704) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 1098969576328740902) (lf 3440913) (lf 3440913))) (node (node (lf 122608365592727) (lf 8043699236229295472668) (lf 122608365592727) (lf 122608365592727)) (node (lf 1450145) (lf 1062938032812687382) (lf 1450145) (lf 1450145)) (node (lf 581671) (lf 1062958370958917646) (lf 581671) (lf 581671)) (node (lf 3506497) (lf 1107994367903744070) (lf 3506497) (lf 3506497))) (node (node (lf 7315234853) (lf 8855364983772758523934) (lf 7315234853) (lf 7315234853)) (node (lf 15906611405) (lf 1157554858552557618) (lf 15906611405) (lf 15906611405)) (node (lf 1675407239156768852) (lf 1098960780235718678) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 6420223625954293252120) (lf 40134925950983) (lf 40134925950983)) (node (lf 135802505322647) (lf 9372080995515052818484) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 945830694041632776) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 7305793448880598712356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10256632915856673923078) (lf 8043744270026546003992) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685058205) (lf 9371927890719907987540) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 1125982378402168846) (lf 16980353181) (lf 16980353181)) (node (lf 3277083) (lf 8707746006181656166450) (lf 3277083) (lf 3277083))) (node (node (lf 29140078370853) (lf 6862945487022662680606) (lf 29140078370853) (lf 29140078370853)) (node (lf 14228750533) (lf 10805133338) (lf 14228750533) (lf 14228750533)) (node (lf 1639378441600868428) (lf 1126034055449444366) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3293515) (lf 1099008059235991626) (lf 3293515) (lf 3293515))) (node (node (lf 12819226791) (lf 9150368779262130241576) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 945864784204152902) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 1107975676205760538) (lf 69827109511223) (lf 69827109511223)) (lf 3391869))) (node (node (node (lf 900812294652559497) (lf 7895981166252251250712) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639529) (lf 9371927874227233570870) (lf 8120639529) (lf 8120639529)) (node (lf 103972048106303450790821912) (lf 7748380183268449107976) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1056893) (lf 8707809048879858073636) (lf 1056893) (lf 1056893))) (node (node (lf 12416393367) (lf 7822131141761518780444) (lf 12416393367) (lf 12416393367)) (node (lf 12819325111) (lf 141303082745889) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 90164919828494) (lf 17114587351) (lf 17114587351)) (node (lf 3260711) (lf 9002956961756329164850) (lf 3260711) (lf 3260711))) (node (node (lf 3691307015) (lf 8855220868584682405918) (lf 3691307015) (lf 3691307015)) (node (lf 44535120437257) (lf 1157532867380150308) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114456239) (lf 7305649325995941199894) (lf 17114456239) (lf 17114456239)) (lf 3539285)) (node (node (lf 16174686377) (lf 8043681228427855724584) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 141304022384714) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114783927) (lf 1098976173398310938) (lf 17114783927) (lf 17114783927)) (lf 9371648630159615164432))) (node (node (node (lf 25840603750407) (lf 7600869289869380583448) (lf 25840603750407) (lf 25840603750407)) (node (lf 67624059232283) (lf 9371909862027747311674) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626341195859) (lf 9002893888271801679880) (lf 67626341195859) (lf 67626341195859)) (node (lf 3318163) (lf 9224173768856100552742) (lf 3318163) (lf 3318163))) (node (node (lf 1279072875734892573) (lf 8043564128240474112028) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 466993) (lf 1157562552315494408) (lf 466993) (lf 466993)) (node (lf 1827037) (lf 891810587452260366) (lf 1827037) (lf 1827037)) (node (lf 3359023) (lf 1062957271447322692) (lf 3359023) (lf 3359023))) (node (node (lf 97318121824393) (lf 8855274911780210950174) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 891803994342080550) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2023669) (lf 801723202010497046) (lf 2023669) (lf 2023669)) (lf 3244397)) (node (node (lf 64325524299813) (lf 8043699245025388494892) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330785989) (lf 1157562559697469558) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979483) (lf 115454224449562) (lf 69827377979483) (lf 69827377979483)) (lf 9371783738148436525072)))) (node (node (node (node (lf 1006706695) (lf 6862900447727854010392) (lf 1006706695) (lf 1006706695)) (node (lf 65424633258023) (lf 6863008549512073887796) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 675614715862499336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419804) (lf 8707610890496253411364) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12080873624) (lf 9150485864056349065240) (lf 12080873624) (lf 12080873624)) (node (lf 8389107771) (lf 9298239989218691383372) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 9224470989938833129480) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 9002956955159259398182) (lf 3162391) (lf 3162391))) (node (node (lf 122058542678175) (lf 8043735265026314502172) (lf 122058542678175) (lf 122058542678175)) (node (lf 1613893) (lf 1125988427595989014) (lf 1613893) (lf 1613893)) (node (lf 16174882985) (lf 115454224449550) (lf 16174882985) (lf 16174882985)) (node (lf 3195205) (lf 9076743949046417866822) (lf 3195205) (lf 3195205))) (node (node (lf 15906250925) (lf 8043735266125826129950) (lf 15906250925) (lf 15906250925)) (node (lf 43435743043599) (lf 1157562555134066738) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582645) (lf 9224317875248083648534) (lf 16980582645) (lf 16980582645)) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 7379454317788934766616) (lf 22541666230281) (lf 22541666230281)) (node (lf 9076653869361651925142) (lf 9371783759039157452854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 6125057697579801018376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243728991) (lf 9076680879959936892964) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 118209782161559) (lf 9371927857734559154200) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 9372081014206750490710) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 107756703137806) (lf 8523604059) (lf 8523604059)) (node (lf 3391773) (lf 891810587720859698) (lf 3391773) (lf 3391773))) (node (node (lf 1315079681447600132) (lf 8043537107742221467678) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5839118407) (lf 129753177489434) (lf 5839118407) (lf 5839118407)) (node (lf 139104396091597) (lf 801723200399687702) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359055) (lf 1126034055449444426) (lf 3359055) (lf 3359055))) (node (node (lf 3288719377) (lf 7896017203845363302440) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 1098987168514752545) (lf 14027448525) (lf 14027448525)) (node (lf 8523800663) (lf 891803990382395418) (lf 8523800663) (lf 8523800663)) (lf 3506557))) (node (node (node (lf 1417373) (lf 6862972505321892069400) (lf 1417373) (lf 1417373)) (node (lf 12416639129) (lf 7896107285733515526202) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 9224119709167897591816) (lf 14564384921) (lf 14564384921)) (node (lf 2105597) (lf 9076861023945032040484) (lf 2105597) (lf 2105597))) (node (node (lf 50031738724379) (lf 9150296715071022415900) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 1157515273314795528) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 1107975676205760526) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 9076861031641613434930) (lf 3457321) (lf 3457321))) (node (node (lf 11678318759) (lf 7379508364282998194206) (lf 11678318759) (lf 11678318759)) (node (lf 114912455614661) (lf 141298250629156) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654084542638) (lf 9224110709665224228886) (lf 139654084542638) (lf 139654084542638)) (lf 3178841)) (node (node (lf 1378133375436881971) (lf 7896161319033439420456) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1744981) (lf 1157560358258262098) (lf 1744981) (lf 1744981)) (node (lf 66528440393817) (lf 107757106135066) (lf 66528440393817) (lf 66528440393817)) (lf 7600770206279531741200))) (node (node (node (lf 9961593105864873607183) (lf 7527091320773662916632) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 67624193450011) (lf 9371927876426256826426) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072694811) (lf 7748524298456525225992) (lf 67626072694811) (lf 67626072694811)) (node (lf 3449251) (lf 8707745999584586399782) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 9371765730346996776988) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 141298384551950) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 1098976173398310926) (lf 1826977) (lf 1826977)) (node (lf 3227955) (lf 8707809066472044118084) (lf 3227955) (lf 3227955))) (node (node (lf 11342766217) (lf 7527172388865490616350) (lf 11342766217) (lf 11342766217)) (node (lf 181425459019851) (lf 1157554857747251238) (lf 181425459019851) (lf 181425459019851)) (node (lf 2056439) (lf 882787995303313430) (lf 2056439) (lf 2056439)) (lf 3408241)) (node (node (lf 12685058227) (lf 9298140892434703007788) (lf 12685058227) (lf 12685058227)) (node (lf 16443416787) (lf 747672307484442632) (lf 16443416787) (lf 16443416787)) (node (lf 1702429936701104186) (lf 137447141359642) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 9298140877041540218896)))) (node (node (node (node (lf 1543626759) (lf 7822131139562495524888) (lf 1543626759) (lf 1543626759)) (node (lf 65424633159703) (lf 9371783757939645825076) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 9076473698983914684424) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792886373586534460) (lf 7231925407792333471780) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14228553884) (lf 9371864807339775852568) (lf 14228553884) (lf 14228553884)) (node (lf 4094009373) (lf 9372081008709192351820) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 747680004065902606) (lf 14832853197) (lf 14832853197)) (node (lf 3375385) (lf 9076861025044543668262) (lf 3375385) (lf 3375385))) (node (node (lf 270365) (lf 9298140883638609985564) (lf 270365) (lf 270365)) (node (lf 1459212463857270853) (lf 91270269943834) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16107765928) (lf 137447141359630) (lf 16107765928) (lf 16107765928)) (node (lf 3342661) (lf 9224434995226674561094) (lf 3342661) (lf 3342661))) (node (node (lf 1062952877965025444) (lf 9298140884738121613342) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448519) (lf 1157540566109143108) (lf 14027448519) (lf 14027448519)) (node (lf 139104933028053) (lf 747687700647411738) (lf 139104933028053) (lf 139104933028053)) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 7895963151853741735960) (lf 92919001391241) (lf 92919001391241)) (node (lf 1515577) (lf 9371846809433940754486) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 7748371176069194350600) (lf 8120901719) (lf 8120901719)) (node (lf 14093889002893308837950) (lf 8707755005684329529380) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 963870386419859607) (lf 6198817663272125448220) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341791) (lf 9372063002007264231514) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 129749620047886) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 9076689894855773044786) (lf 3359007) (lf 3359007))) (node (node (lf 11544101029) (lf 7527046288075924013086) (lf 11544101029) (lf 11544101029)) (node (lf 118211393167559) (lf 135250735710234) (lf 118211393167559) (lf 118211393167559)) (node (lf 138554573168844) (lf 945838390623027222) (lf 138554573168844) (lf 138554573168844)) (node (lf 3162451) (lf 9076897078030818508882) (lf 3162451) (lf 3162451))) (node (node (lf 3288670225) (lf 8043600163634562908200) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 1126008766681628705) (lf 14027399313) (lf 14027399313)) (node (lf 13798732086666477617206) (lf 1098969576328445978) (lf 13798732086666477617206) (lf 13798732086666477617206)) (lf 3441023))) (node (node (node (lf 13758734481) (lf 7822203197156533583896) (lf 13758734481) (lf 13758734481)) (node (lf 16711622837) (lf 9150503897146556252218) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 7748434226463977652232) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 9224480012531250675748) (lf 3187075) (lf 3187075))) (node (node (lf 1270064576834273307) (lf 6862945485923151052828) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325167) (lf 945844441561317384) (lf 17114325167) (lf 17114325167)) (node (lf 1056863) (lf 891803990382395406) (lf 1056863) (lf 1056863)) (node (lf 3244331) (lf 9224480020227832070194) (lf 3244331) (lf 3244331))) (node (node (lf 22542605918217) (lf 9297978755151535980574) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 1098968479837356068) (lf 14027399367) (lf 14027399367)) (node (lf 1657395039200706608) (lf 747680006481952790) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3408225)) (node (node (lf 102816619602099) (lf 9372080988917983051816) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045651) (lf 1126029660020228204) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950812216) (lf 1107993268392067098) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9297870661063897497616))) (node (node (node (lf 44531361898505) (lf 8043600154838469885976) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254873627) (lf 9372062984415078187066) (lf 8254873627) (lf 8254873627)) (node (lf 122060556427474) (lf 9224263824355973709832) (lf 122060556427474) (lf 122060556427474)) (node (lf 3383707) (lf 891803990651093030) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870927) (lf 7822257242551085383708) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 141303082745870) (lf 2105535) (lf 2105535)) (node (lf 1777873) (lf 107757106135054) (lf 1777873) (lf 1777873)) (node (lf 3391797) (lf 9076861041537218084932) (lf 3391797) (lf 3391797))) (node (node (lf 12416524425) (lf 8043681222930297585694) (lf 12416524425) (lf 12416524425)) (node (lf 59928551710789) (lf 1157562554328760358) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056371) (lf 9224254824853300346902) (lf 2056371) (lf 2056371)) (lf 3506545)) (node (node (lf 12685058213) (lf 9372080991117006307372) (lf 12685058213) (lf 12685058213)) (node (lf 9003002018649834406084) (lf 74771756859400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204713140411) (lf 1126015363751493658) (lf 140204713140411) (lf 140204713140411)) (lf 5829873772398985314328)))) (node (node (node (node (lf 4764917767) (lf 9150296712871999160344) (lf 4764917767) (lf 4764917767)) (node (lf 100617327796375) (lf 7896161325630509187124) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 801715503818293256) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 8707664933691781955620) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 47832447000599) (lf 9150512885654113337368) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 9150548947436481200212) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 82468338319374) (lf 16980353237) (lf 16980353237)) (node (lf 3490073) (lf 9224480013630762303526) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 6346436652957855711262) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 107762944606234) (lf 117111747322053) (lf 117111747322053)) (node (lf 68727060930637) (lf 1126015363751493646) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162443) (lf 1062964968028782666) (lf 3162443) (lf 3162443))) (node (node (lf 3154436111) (lf 9372026940224896368670) (lf 3154436111) (lf 3154436111)) (node (lf 5436465225) (lf 1126007669787672644) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982617780) (lf 90164919828506) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3277179))) (node (node (node (lf 92369178460297) (lf 9371702677753190219800) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825639465) (lf 9371900852629469298742) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 6567788562548890320904) (lf 5973385241) (lf 5973385241)) (node (lf 140204578693311) (lf 945846087204814884) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10330573028833030774806) (lf 6862900449926877265948) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341879) (lf 9372081032898448162936) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 747687700647411726) (lf 14967070935) (lf 14967070935)) (node (lf 3260709) (lf 1098976173398507570) (lf 3260709) (lf 3260709))) (node (node (lf 3691323431) (lf 6862972508620426952734) (lf 3691323431) (lf 3691323431)) (node (lf 14362935495) (lf 747687700647411745) (lf 14362935495) (lf 14362935495)) (node (lf 1135039063399170220) (lf 1125982378402201622) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3293523) (lf 9224480056511715786868) (lf 3293523) (lf 3293523))) (node (node (lf 11879702697) (lf 7600896320263237877800) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 134149076582474) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672215) (lf 891810587452260378) (lf 140204444672215) (lf 140204444672215)) (lf 5829855753602429288464))) (node (node (node (lf 25839664226311) (lf 9297942723055982067736) (lf 25839664226311) (lf 25839664226311)) (node (lf 1531963) (lf 8043708259921224646714) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 9224173752363426136072) (lf 51133398278219) (lf 51133398278219)) (node (lf 3252619) (lf 7748434242956652068902) (lf 3252619) (lf 3252619))) (node (node (lf 1279055281669775386) (lf 8043555121041219354652) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 516145) (lf 1157559253780561928) (lf 516145) (lf 516145)) (node (lf 729169) (lf 1098969576328445966) (lf 729169) (lf 729169)) (node (lf 3391789) (lf 9002902928456405270596) (lf 3391789) (lf 3391789))) (node (node (lf 97318121824421) (lf 7600896314765679738910) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512009) (lf 1157562554194542628) (lf 13490512009) (lf 13490512009)) (node (lf 1974509) (lf 9076545764274534137878) (lf 1974509) (lf 1974509)) (lf 3514795)) (node (node (lf 1482805) (lf 9150404810258172526636) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 1126034055919255668) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712114393) (lf 1062958370958917658) (lf 16712114393) (lf 16712114393)) (lf 9371765723749927010320))) (node (node (node (lf 82209907429036952849072136) (lf 7379535382582227583000) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1126004373065261234) (lf 9150548940839411433544) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1810525) (lf 1107960283043282952) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 9076689888258703278118) (lf 3244303) (lf 3244303))) (node (node (lf 52228882882575) (lf 9150422815860589019164) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105533) (lf 137449758998542) (lf 2105533) (lf 2105533)) (node (lf 1712289) (lf 1107993268392067086) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 9224480030123436720196) (lf 3375425) (lf 3375425))) (node (node (lf 19998818348) (lf 8855355976573503766558) (lf 19998818348) (lf 19998818348)) (node (lf 15906513101) (lf 891810591411847218) (lf 15906513101) (lf 15906513101)) (node (lf 68727597867093) (lf 9002902903167637831702) (lf 68727597867093) (lf 68727597867093)) (lf 3277173)) (node (node (lf 1499191) (lf 9371783754641110941742) (lf 1499191) (lf 1499191)) (node (lf 65427317907539) (lf 1107960283042791432) (lf 65427317907539) (lf 65427317907539)) (node (lf 17114816731) (lf 1108019656671526938) (lf 17114816731) (lf 17114816731)) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 2483101701) (lf 6420178589958019465240) (lf 2483101701) (lf 2483101701)) (node (lf 34638307680295) (lf 9150485876150976970798) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907479) (lf 6567716504954852261896) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732019261) (lf 7305658340891777351716) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14295474329) (lf 7600959361861928157208) (lf 14295474329) (lf 14295474329)) (node (lf 4094124085) (lf 8855419052257054507084) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 9224317867551502254088) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 1107976775717699622) (lf 3457297) (lf 3457297))) (node (node (lf 104464343359638) (lf 9371864809538799108124) (lf 104464343359638) (lf 104464343359638)) (node (lf 2105521) (lf 1157554856673509398) (lf 2105521) (lf 2105521)) (node (lf 196820500791334) (lf 1098987168514752526) (lf 196820500791334) (lf 196820500791334)) (node (lf 3522881) (lf 1126008766681661510) (lf 3522881) (lf 3522881))) (node (node (lf 7315365933) (lf 9150512888952648220702) (lf 7315365933) (lf 7315365933)) (node (lf 1062970472298815684) (lf 1098976174271266866) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1675407239156768820) (lf 1107967979624677398) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3277175))) (node (node (node (lf 13745036271621) (lf 6641584554839210524696) (lf 13745036271621) (lf 13745036271621)) (node (lf 135801968320663) (lf 7379535399074901999670) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 1098953083653931016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 882795691884707876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10256777031044749778950) (lf 9150548914451132366872) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091061) (lf 9372026969911710318676) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 90162369609742) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 9002893911361545863218) (lf 3293467) (lf 3293467))) (node (node (lf 1315079681447624741) (lf 7379454321087469649950) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 115459526115354) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868396) (lf 1126035154961088526) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3342667) (lf 1108015258624950346) (lf 3342667) (lf 3342667))) (node (node (lf 104465417232550) (lf 6715425583125804515368) (lf 104465417232550) (lf 104465417232550)) (node (lf 7583965257) (lf 945864782056669254) (lf 7583965257) (lf 7583965257)) (node (lf 8121147479) (lf 1125990074983677978) (lf 8121147479) (lf 8121147479)) (lf 3416479))) (node (node (node (lf 1286289) (lf 9150359763266782461976) (lf 1286289) (lf 1286289)) (node (lf 8120639513) (lf 9372026953419035902006) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 8707610875103090622472) (lf 14564384981) (lf 14564384981)) (node (lf 1056889) (lf 9002956954059747770404) (lf 1056889) (lf 1056889))) (node (node (lf 7969822190145161576584) (lf 7895918118056491204636) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 134151224172660) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 945846087204503566) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 9076743938051301589042) (lf 3309863) (lf 3309863))) (node (node (lf 10846928735012546469894) (lf 9150368773764572102686) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 48933166948361) (lf 891802890870751265) (lf 48933166948361) (lf 48933166948361)) (node (lf 17047617742) (lf 738672807227195414) (lf 17047617742) (lf 17047617742)) (lf 3359063)) (node (node (lf 16174686353) (lf 9150485872852442087464) (lf 16174686353) (lf 16174686353)) (node (lf 14430150867) (lf 1157554860700041298) (lf 14430150867) (lf 14430150867)) (node (lf 140204310192311) (lf 1107983372787269658) (lf 140204310192311) (lf 140204310192311)) (lf 6420178585559972954128))) (node (node (node (lf 43432789794823) (lf 7896017195049270280216) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638576115739) (lf 8855419042361449857082) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626341195803) (lf 9076680864566774104072) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326211) (lf 7305793449980110340134) (lf 3326211) (lf 3326211))) (node (node (lf 1548445) (lf 8043591149838238384156) (lf 1548445) (lf 1548445)) (node (lf 1056825) (lf 141297310679054) (lf 1056825) (lf 1056825)) (node (lf 1827033) (lf 97861501337614) (lf 1827033) (lf 1827033)) (node (lf 3457327) (lf 1098986069003157572) (lf 3457327) (lf 3457327))) (node (node (lf 11879653543) (lf 9150422816960100646942) (lf 11879653543) (lf 11879653543)) (node (lf 50033081294923) (lf 945847186716147745) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056437) (lf 9002812831175090257942) (lf 2056437) (lf 2056437)) (lf 3309933)) (node (node (lf 11363464596172608782372) (lf 9298077842039919706156) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14832804051) (lf 675614712372772872) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979451) (lf 129749620441114) (lf 69827377979451) (lf 69827377979451)) (lf 7600977371862391160848)))) (node (node (node (node (lf 1543577607) (lf 7379409281792660979736) (lf 1543577607) (lf 1543577607)) (node (lf 65424633258007) (lf 7379517383576880857140) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 7748308125674411048968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419772) (lf 9002758795676143108132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14228357272) (lf 9298059816646293913624) (lf 14228357272) (lf 14228357272)) (node (lf 4094074925) (lf 9372026965513663807564) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 9224479997138087886856) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 9076743931454231822374) (lf 3211543) (lf 3211543))) (node (node (lf 999903581619609750) (lf 8043744272225569259548) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 46734412161093) (lf 1157562553255018518) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711753897) (lf 129749620441102) (lf 16711753897) (lf 16711753897)) (node (lf 3227973) (lf 9224317901636362715206) (lf 3227973) (lf 3227973))) (node (node (lf 12684992677) (lf 8043744273325080887326) (lf 12684992677) (lf 12684992677)) (node (lf 52232104534031) (lf 1157533969039278148) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980549845) (lf 9076897045045469675542) (lf 16980549845) (lf 16980549845)) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 7527028270378879615000) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076626847213796245654) (lf 7822320307239519846454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 6567779555349635563528) (lf 1777753) (lf 1777753)) (node (lf 14093889002893577470014) (lf 9224254832549881741348) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 100066162573463) (lf 9372026936926361485336) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564735) (lf 9298239996915272777818) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 108856348983310) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 7748524321546269409330) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 9150341752166807830558) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302181895) (lf 141303082745882) (lf 5302181895) (lf 5302181895)) (node (lf 139104396091565) (lf 882787994900316182) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408207) (lf 1126035154961088586) (lf 3408207) (lf 3408207))) (node (node (lf 7583703087) (lf 7379517376979811090472) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 1098987169387544646) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 91264431472666) (lf 8523800631) (lf 8523800631)) (lf 3539325))) (node (node (node (lf 1679517) (lf 7379481339386699038744) (lf 1679517) (lf 1679517)) (node (lf 16711622839) (lf 8043681238323460374586) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 7231925392399170682888) (lf 14564368585) (lf 14564368585)) (node (lf 2105593) (lf 9224434976534976888868) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 9297870667660967264284) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 1157516372826439688) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 1125990074983677966) (lf 778333) (lf 778333)) (node (lf 3522857) (lf 9224434984231558283314) (lf 3522857) (lf 3522857))) (node (node (lf 12215189671) (lf 8043591150937750011934) (lf 12215189671) (lf 12215189671)) (node (lf 119310502125765) (lf 945846092506480676) (lf 119310502125765) (lf 119310502125765)) (node (lf 17047339182) (lf 6567788570245471715350) (lf 17047339182) (lf 17047339182)) (lf 3359067)) (node (node (lf 168228903354419) (lf 8043744278822639026216) (lf 168228903354419) (lf 168228903354419)) (node (lf 48933972369477) (lf 1126015366369067090) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440393785) (lf 945863679390810138) (lf 66528440393785) (lf 66528440393785)) (lf 8043492064049366286352))) (node (node (node (lf 9961593105864873598982) (lf 7600878297068635340824) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3959840795) (lf 9298239979323086733370) (lf 3959840795) (lf 3959840795)) (node (lf 67626072629275) (lf 8707754990291166740488) (lf 67626072629275) (lf 67626072629275)) (node (lf 3482023) (lf 9002893904764476096550) (lf 3482023) (lf 3482023))) (node (node (lf 17044242358287) (lf 7379535384781250838556) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 141300398063630) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 1107983372787269646) (lf 1810649) (lf 1810649)) (node (lf 3277107) (lf 9002956971651933814852) (lf 3277107) (lf 3277107))) (node (node (lf 11879653541) (lf 7600959365160463040542) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1157559255793827878) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 7748515298953851863062) (lf 2023635) (lf 2023635)) (lf 3441009)) (node (node (lf 12148170917) (lf 9150666019036560490540) (lf 12148170917) (lf 12148170917)) (node (lf 14564368581) (lf 801715503818194952) (lf 14564368581) (lf 14564368581)) (node (lf 1702428837122097210) (lf 1062964968028782618) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 9371927853336512643088)))) (node (node (node (node (lf 2617368583) (lf 7895918115857467949080) (lf 2617368583) (lf 2617368583)) (node (lf 101717107957927) (lf 7822320306140008218676) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 9224047651573859532808) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067245805) (lf 7305712384087305895972) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237015) (lf 7822347312344609701912) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 9372026966613175435342) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 801723200399654926) (lf 16980353243) (lf 16980353243)) (node (lf 3408153) (lf 9224434977634488516646) (lf 3408153) (lf 3408153))) (node (node (lf 270361) (lf 9371927859933582409756) (lf 270361) (lf 270361)) (node (lf 1459208065542299652) (lf 97867339808794) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16644636840) (lf 1062964968028782606) (lf 16644636840) (lf 16644636840)) (node (lf 3211591) (lf 9076897071433748742214) (lf 3211591) (lf 3211591))) (node (node (lf 1433647) (lf 9371927861033094037534) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1157554859760517188) (lf 14966972615) (lf 14966972615)) (node (lf 139104933028021) (lf 801730896981164058) (lf 139104933028021) (lf 139104933028021)) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 8043537104443686584344) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825655861) (lf 9298077847537477845046) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 9002749773083725561864) (lf 5973401625) (lf 5973401625)) (node (lf 17114816759) (lf 9002902910864219226148) (lf 17114816759) (lf 17114816759))) (node (node (lf 117659959279767) (lf 6346391615862070296604) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341883) (lf 9372081016405773746266) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 134148203429902) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 9224263847445717893170) (lf 3490079) (lf 3490079))) (node (node (lf 12080971941) (lf 8043555122140730982430) (lf 12080971941) (lf 12080971941)) (node (lf 117661570236615) (lf 141303753916442) (lf 117661570236615) (lf 117661570236615)) (node (lf 138554573168812) (lf 1062931982679490582) (lf 138554573168812) (lf 138554573168812)) (node (lf 3195219) (lf 9224480037820018114642) (lf 3195219) (lf 3195219))) (node (node (lf 7583703081) (lf 9150404808059149271080) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 141301337702474) (lf 16174948497) (lf 16174948497)) (node (lf 17114800375) (lf 1107976775717404698) (lf 17114800375) (lf 17114800375)) (lf 3473791))) (node (node (node (lf 13758734493) (lf 7895990173451506008088) (lf 13758734493) (lf 13758734493)) (node (lf 12416524441) (lf 9298077849736501100602) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 8707664918298619166728) (lf 14564270233) (lf 14564270233)) (node (lf 3195139) (lf 7231925408891845099558) (lf 3195139) (lf 3195139))) (node (node (lf 1270064576834289691) (lf 7379454319987958022172) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325151) (lf 1157540562082611208) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 91264431472654) (lf 761945) (lf 761945)) (node (lf 3260715) (lf 891820483325509700) (lf 3260715) (lf 3260715))) (node (node (lf 89462576903014139050622984) (lf 9371765731446508404766) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912455614601) (lf 1157559255659610148) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577380161132188794928) (lf 7748380190965030502422) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3440993)) (node (node (lf 12282405043) (lf 9150395803058917769260) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 1157562559026380908) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259286072) (lf 1126007667169984538) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 6715389541134645952528))) (node (node (node (lf 44533509398537) (lf 9150404799263056248856) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178124558541550665754) (lf 9372080998813587701818) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 137453853442267) (lf 945830694042025992) (lf 137453853442267) (lf 137453853442267)) (node (lf 3211529) (lf 7748524314949199642662) (lf 3211529) (lf 3211529))) (node (node (lf 52228882915343) (lf 7896044218846057807900) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 134151224066062) (lf 1548473) (lf 1548473)) (node (lf 2105561) (lf 945863679390810126) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 9224434994127162933316) (lf 3424565) (lf 3424565))) (node (node (lf 6789194545579406164104) (lf 9150485867354883948574) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59929625469003) (lf 1157532868319674418) (lf 59929625469003) (lf 59929625469003)) (node (lf 1728691) (lf 891795194558070806) (lf 1728691) (lf 1728691)) (lf 3539313)) (node (node (lf 16443220149) (lf 9150404811357684154414) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 945830694041534472) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1099008059235991578) (lf 16980599003) (lf 16980599003)) (lf 6198808653873847435288)))) (node (node (node (node (lf 4765048839) (lf 9297870665461944008728) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418983) (lf 9298140896832749518900) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 882780298318921736) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664527037) (lf 9002812838871671652388) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 30238650327047) (lf 9298086838244058185752) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685107357) (lf 8855419056655101018196) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 945838390622994446) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 7305793456577180106802) (lf 3522841) (lf 3522841))) (node (node (lf 1319065) (lf 6420223629252828135454) (lf 1319065) (lf 1319065)) (node (lf 116561924391109) (lf 107760797122586) (lf 116561924391109) (lf 116561924391109)) (node (lf 68727060930605) (lf 1099008059235991566) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195211) (lf 1098993765584617546) (lf 3195211) (lf 3195211))) (node (node (lf 4228243471) (lf 9298275992726942973982) (lf 4228243471) (lf 4228243471)) (node (lf 7583965263) (lf 1157562556342026308) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 945846087204503578) (lf 2023543) (lf 2023543)) (lf 3309947))) (node (node (node (lf 109961364504713) (lf 6420241640352802766872) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825639449) (lf 9371909859828724056118) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 7231871349203642138632) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 1098968476817113124) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84628054252200188107210760) (lf 7379409283991684235292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 17247248398) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 801730896981164046) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 1107983372787466290) (lf 3309861) (lf 3309861))) (node (node (lf 2751782919) (lf 7379481342685233922078) (lf 2751782919) (lf 2751782919)) (node (lf 14362984647) (lf 1157516374705487908) (lf 14362984647) (lf 14362984647)) (node (lf 17114734799) (lf 6125057705276382412822) (lf 17114734799) (lf 17114734799)) (lf 3342675)) (node (node (lf 11879702673) (lf 8043618178033072422952) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 141303619682378) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672183) (lf 97861501337626) (lf 140204444672183) (lf 140204444672183)) (lf 5829873768000938803216))) (node (node (node (lf 25840603766799) (lf 9371729699350954491928) (lf 25840603766799) (lf 25840603766799)) (node (lf 33539064487963) (lf 7896161328929044070458) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398278171) (lf 7305793433487435923464) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 8707664934791293583398) (lf 3260675) (lf 3260675))) (node (node (lf 1279072873855819802) (lf 9297933718055750565916) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 499769) (lf 1107974028146950152) (lf 499769) (lf 499769)) (node (lf 1056857) (lf 1107976775717404686) (lf 1056857) (lf 1056857)) (node (lf 3440941) (lf 9076689904751377694788) (lf 3440941) (lf 3440941))) (node (node (lf 101716168335525) (lf 7822257243650597011486) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399365) (lf 882796795087323174) (lf 14027399365) (lf 14027399365)) (node (lf 1974481) (lf 9224119716864478986262) (lf 1974481) (lf 1974481)) (lf 3539297)) (node (node (lf 31339638579237) (lf 9297978762848117375020) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711230546) (lf 1157562559563251828) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16712114361) (lf 1098987168514752538) (lf 16712114361) (lf 16712114361)) (lf 7896044212248988041232))) (node (node (node (lf 10035389090458612408328) (lf 7600896311467144855576) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 137451705696443) (lf 9372026963314640552008) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869909) (lf 1125974681821200392) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 9224263840848648126502) (lf 3293455) (lf 3293455))) (node (node (lf 52231030431759) (lf 9297996768450533867548) (lf 52231030431759) (lf 52231030431759)) (node (lf 1515697) (lf 141304022384654) (lf 1515697) (lf 1515697)) (node (lf 9445732885817342951584) (lf 1126007667169984526) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408193) (lf 945864778902487110) (lf 3408193) (lf 3408193))) (node (node (lf 19998916652) (lf 9298077834343338311710) (lf 19998916652) (lf 19998916652)) (node (lf 130306960629957) (lf 141299190153266) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727597867061) (lf 9076689879462610255894) (lf 68727597867061) (lf 68727597867061)) (lf 3309941)) (node (node (lf 31339772796967) (lf 7600959373956556062766) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641470487) (lf 1125974681820708872) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114816699) (lf 1126034055449444378) (lf 17114816699) (lf 17114816699)) (lf 7600761203478323494936))))) (node (node (node (node (node (lf 4630585349) (lf 6641539518842936737816) (lf 4630585349) (lf 4630585349)) (node (lf 65425170161715) (lf 9372026949020989390894) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426780905495) (lf 7231799291609604079624) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366109) (lf 747687703063347236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295670937) (lf 7822320290746845429784) (lf 14295670937) (lf 14295670937)) (node (lf 4094124077) (lf 9298140910026889052236) (lf 4094124077) (lf 4094124077)) (node (lf 8389369941) (lf 9076861008551869251592) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 1125991174495617062) (lf 3490065) (lf 3490065))) (node (node (lf 122056529404054) (lf 8043708243428550230044) (lf 122056529404054) (lf 122056529404054)) (node (lf 2105505) (lf 1098966829831716886) (lf 2105505) (lf 2105505)) (node (lf 16712081609) (lf 1107994367903711246) (lf 16712081609) (lf 16712081609)) (node (lf 3547567) (lf 8707809067571555745862) (lf 3547567) (lf 3547567))) (node (node (lf 11068532865974057410596) (lf 9298086841542593069086) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695823) (lf 1157559256599134258) (lf 1695823) (lf 1695823)) (node (lf 1675405039931916340) (lf 8707809041183276679190) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3375481))) (node (node (node (lf 22541129293829) (lf 6715371531134182948888) (lf 22541129293829) (lf 22541129293829)) (node (lf 7010591510958326464662) (lf 8043618185729653817398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1107960283042889736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872510601273245884) (lf 7748515306650433257508) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10256777044238889312262) (lf 9371909843336049639448) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12684992669) (lf 9372081013107238862932) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 91262015455246) (lf 6376087639) (lf 6376087639)) (node (lf 3326235) (lf 9076680887656518287410) (lf 3326235) (lf 3326235))) (node (node (lf 1315075283132653572) (lf 7527028273677414498334) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5839069255) (lf 141301337702426) (lf 5839069255) (lf 5839069255)) (node (lf 1639371844329504812) (lf 738672804676976662) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3391821) (lf 1126029657402867786) (lf 3391821) (lf 3391821))) (node (node (lf 3288719405) (lf 7379508369780556333096) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1157540566243360838) (lf 5436416017) (lf 5436416017)) (node (lf 8121147447) (lf 801731996492808218) (lf 8121147447) (lf 8121147447)) (lf 3441021))) (node (node (node (lf 1417361) (lf 6641611576436974796824) (lf 1417361) (lf 1417361)) (node (lf 12416639157) (lf 9372062982216054931510) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 9002758780282980319240) (lf 14564384969) (lf 14564384969)) (node (lf 1056881) (lf 9076743930354720194596) (lf 1056881) (lf 1056881))) (node (node (lf 32437673631771) (lf 8043492070646436053020) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 137449759055994) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 1062939679260966926) (lf 17114587343) (lf 17114587343)) (node (lf 3408169) (lf 9224317890641246437426) (lf 3408169) (lf 3408169))) (node (node (lf 100617059377319) (lf 9297942726354516951070) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039095364) (lf 891802894830452772) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17047617710) (lf 7748371183765775745046) (lf 17047617710) (lf 17047617710)) (lf 3424599)) (node (node (lf 1466419) (lf 9298059825442386935848) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1098993768604794962) (lf 14698602707) (lf 14698602707)) (node (lf 1144050661371592886) (lf 1125997771565187098) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6862900443329807499280))) (node (node (node (lf 43433863667727) (lf 6863008534118911098904) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341787) (lf 9150566947541339553850) (lf 4228341787) (lf 4228341787)) (node (lf 67626072694859) (lf 9224254817156718952456) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 882796791396335654) (lf 3350935) (lf 3350935))) (node (node (lf 1810589) (lf 6863008536317934354460) (lf 1810589) (lf 1810589)) (node (lf 1056817) (lf 10804740110) (lf 1056817) (lf 1056817)) (node (lf 1827025) (lf 945853783786012686) (lf 1827025) (lf 1827025)) (node (lf 3162419) (lf 1107993268392116292) (lf 3162419) (lf 3162419))) (node (node (lf 101716168335497) (lf 9297996769550045495326) (lf 101716168335497) (lf 101716168335497)) (node (lf 181424653697099) (lf 945847192018108454) (lf 181424653697099) (lf 181424653697099)) (node (lf 2007251) (lf 9076599807470062682134) (lf 2007251) (lf 2007251)) (lf 3285391)) (node (node (lf 11363716799950966136882) (lf 9371864818334892130348) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134704470319301) (lf 74768535633928) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727731871803) (lf 134148203823130) (lf 68727731871803) (lf 68727731871803)) (lf 9371864802941729341456)))) (node (node (node (node (lf 2617319431) (lf 7526983234382605828120) (lf 2617319431) (lf 2617319431)) (node (lf 34638307581975) (lf 9371765743541136310324) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 8707538817509052563464) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 9076545771971115532324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 116560313417880) (lf 9371846792941266337816) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094074909) (lf 9298276018015710412876) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 82465117093902) (lf 8389369885) (lf 8389369885)) (node (lf 3227927) (lf 9224317884044176670758) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 8855419025868775440412) (lf 1318945) (lf 1318945)) (node (lf 42336097181701) (lf 90170758299674) (lf 42336097181701) (lf 42336097181701)) (node (lf 16644964552) (lf 134148203823118) (lf 16644964552) (lf 16644964552)) (node (lf 3260741) (lf 9003074066341757288518) (lf 3260741) (lf 3260741))) (node (node (lf 15906218149) (lf 8855419026968287068190) (lf 15906218149) (lf 15906218149)) (node (lf 12322848423588720623686) (lf 141300398112836) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16980549813) (lf 9224470997635414523926) (lf 16980549813) (lf 16980549813)) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 7600815246673852039192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653869361651826838) (lf 7896107283534492270646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 7305649318299359805448) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 891802891139465252) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 117658348617879) (lf 9372062965723380514840) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341815) (lf 9372026973210245202010) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 4966268942) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 8707755013380910923826) (lf 3473693) (lf 3473693))) (node (node (lf 98967590600869) (lf 6862963501421172195358) (lf 98967590600869) (lf 98967590600869)) (node (lf 5839052807) (lf 134151224066074) (lf 5839052807) (lf 5839052807)) (node (lf 132507057627309) (lf 891795194289274902) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457359) (lf 9076861049233799479378) (lf 3457359) (lf 3457359))) (node (node (lf 3288703017) (lf 7600878305864728363048) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 1107994367903711265) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 945847186716147738) (lf 69826975031351) (lf 69826975031351)) (lf 3359103))) (node (node (node (lf 1679533) (lf 7527055291976643887128) (lf 1679533) (lf 1679533)) (node (lf 12416622761) (lf 7896125300132025040954) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 7305712368694143107080) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 9076897052742051069988) (lf 2105585) (lf 2105585))) (node (node (lf 1270046982769180699) (lf 9371657643955939688476) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325175) (lf 1157532865501102088) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 801731996492808206) (lf 778329) (lf 778329)) (node (lf 3162411) (lf 9076897060438632464434) (lf 3162411) (lf 3162411))) (node (node (lf 12215238823) (lf 6863008537417445982238) (lf 12215238823) (lf 12215238823)) (node (lf 13490512069) (lf 1157540563961659428) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 7231871356900223533078) (lf 1974385) (lf 1974385)) (lf 3318163)) (node (node (lf 168229171789875) (lf 9150548923247225389096) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327403610195) (lf 1157559260491448428) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 1062957271447273498) (lf 66528305946681) (lf 66528305946681)) (lf 8855148803294062952464))) (node (node (node (lf 1187857) (lf 7822239225953552613400) (lf 1187857) (lf 1187857)) (node (lf 8254873651) (lf 9372026955618059157562) (lf 8254873651) (lf 8254873651)) (node (lf 104576584825608357357961242) (lf 9002902895471056437256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 9076680881059448520742) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870935) (lf 7527109337371195686940) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 141301337702414) (lf 1564849) (lf 1564849)) (node (lf 2105565) (lf 1125997771565187086) (lf 2105565) (lf 2105565)) (node (lf 3309875) (lf 9076743947946906239044) (lf 3309875) (lf 3309875))) (node (node (lf 12416524453) (lf 7822320294045380313118) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 1157560355305472038) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 9002893895968383074326) (lf 2023603) (lf 2023603)) (lf 3457393)) (node (node (lf 16443154611) (lf 9372026947921477763116) (lf 16443154611) (lf 16443154611)) (node (lf 14832804037) (lf 882780298318823432) (lf 14832804037) (lf 14832804037)) (node (lf 1702429936633724986) (lf 1098993765584617498) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 9372026932528314974224)))) (node (node (node (node (lf 4764852231) (lf 8043492068447412797464) (lf 4764852231) (lf 4764852231)) (node (lf 101717107859607) (lf 7896107282434980642868) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 738665108095582216) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067180253) (lf 801730898591891492) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 30238650343447) (lf 7896134288639582126104) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107741) (lf 9372081009808703979598) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 882787994900283406) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 9076897053841562697766) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 9372026939125384740892) (lf 270353) (lf 270353)) (node (lf 1459212463588810756) (lf 141299189956634) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 136355549610152) (lf 1098993765584617486) (lf 136355549610152) (lf 136355549610152)) (node (lf 3342663) (lf 9224471024023693590598) (lf 3342663) (lf 3342663))) (node (node (lf 3288719399) (lf 9150666011339979096094) (lf 3288719399) (lf 3288719399)) (node (lf 122059751022790) (lf 1157559257807093828) (lf 122059751022790) (lf 122059751022790)) (node (lf 136905641074869) (lf 882795691481792538) (lf 136905641074869) (lf 136905641074869)) (lf 3219847))) (node (node (node (lf 110512261177481) (lf 9150341748868272947224) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655833) (lf 9371864823832450269238) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 9076536749378697986056) (lf 5973385289) (lf 5973385289)) (node (lf 17114816735) (lf 9076689887159191650340) (lf 17114816735) (lf 17114816735))) (node (node (lf 1253401) (lf 6420178592157042720796) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 9372063014101892137072) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 135247849275406) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 945853783786209330) (lf 3178789) (lf 3178789))) (node (node (lf 12081004709) (lf 8855211861385427648542) (lf 12081004709) (lf 12081004709)) (node (lf 117661570236615) (lf 137449758998554) (lf 117661570236615) (lf 117661570236615)) (node (lf 131957301805228) (lf 1098960780235325462) (lf 131957301805228) (lf 131957301805228)) (node (lf 3227987) (lf 9076897092324469669996) (lf 3227987) (lf 3227987))) (node (node (lf 7583703057) (lf 9371765736944066543656) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 141303082745930) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1125991174495322138) (lf 16712130775) (lf 16712130775)) (lf 3506559))) (node (node (node (lf 112161730035856) (lf 8043564126041450856472) (lf 112161730035856) (lf 112161730035856)) (node (lf 16711622825) (lf 9371864826031473524794) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 9002812823478508863496) (lf 16711884953) (lf 16711884953)) (node (lf 3219847) (lf 7305712385186817523750) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 8043537106642709839900) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 1157554855733985288) (lf 516157) (lf 516157)) (node (lf 761937) (lf 945847186716147726) (lf 761937) (lf 761937)) (node (lf 3309867) (lf 7748524331441874059332) (lf 3309867) (lf 3309867))) (node (node (lf 10920724719606218145800) (lf 7379535385880762466334) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 1157560355171254308) (lf 14564270279) (lf 14564270279)) (node (lf 1657395039200477232) (lf 8707610882799672016918) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3473761)) (node (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 64327403610181) (lf 1108019657409740916) (lf 64327403610181) (lf 64327403610181)) (node (lf 13872528070710125068344) (lf 108856617779226) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9150359758868735950864))) (node (node (node (lf 10035389081661512728584) (lf 9297978751853001097240) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 104466222637234) (lf 7896134315027861192776) (lf 104466222637234) (lf 104466222637234)) (node (lf 137453719216338) (lf 1062924286098489352) (lf 137453719216338) (lf 137453719216338)) (node (lf 3326217) (lf 8707755006783841157158) (lf 3326217) (lf 3326217))) (node (node (lf 52231030431771) (lf 8043618171436002656284) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 141303619682318) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 1062957271447273486) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 9076897070334237114436) (lf 3359035) (lf 3359035))) (node (node (lf 3959808045) (lf 9298059819944828796958) (lf 3959808045) (lf 3959808045)) (node (lf 12249124504285802504260) (lf 891810587452260385) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1126035163149123762) (lf 7748524306153106620438) (lf 1126035163149123762) (lf 1126035163149123762)) (lf 3178869)) (node (node (lf 16443154597) (lf 8043618181331607306286) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254355) (lf 1062924286097997832) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980598971) (lf 1108015258624950298) (lf 16980598971) (lf 16980598971)) (lf 6420169582758764707864)))) (node (node (node (node (lf 1122313) (lf 9371657641756916432920) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 9372026952319524274228) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 891787497707880456) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104127525053) (lf 9076599815166644076580) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 47830836371463) (lf 9371873814539030609944) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980091067) (lf 9150566961834990714964) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 1098960780235292686) (lf 16980353229) (lf 16980353229)) (node (lf 3195163) (lf 882803388466102322) (lf 3195163) (lf 3195163))) (node (node (lf 1319057) (lf 6641584558137745408030) (lf 1319057) (lf 1319057)) (node (lf 13691846853) (lf 141300398063642) (lf 13691846853) (lf 13691846853)) (node (lf 62129722466349) (lf 1108015258624950286) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244363) (lf 1108000964973576266) (lf 3244363) (lf 3244363))) (node (node (lf 11142112670088899641358) (lf 9372080983420424912926) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465169) (lf 141300532330566) (lf 5436465169) (lf 5436465169)) (node (lf 8523817079) (lf 1062939679260966938) (lf 8523817079) (lf 8523817079)) (lf 3342715))) (node (node (node (lf 109962438246537) (lf 7379472332187444281368) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639541) (lf 9150566945342316298294) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 7305658325498614562824) (lf 5973286937) (lf 5973286937)) (node (lf 2105473) (lf 1107975676206071844) (lf 2105473) (lf 2105473))) (node (node (lf 10330573028833030774792) (lf 7526983236581629083676) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341871) (lf 10805583886) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 882795691481792526) (lf 14967070879) (lf 14967070879)) (node (lf 3326245) (lf 1125997771565383730) (lf 3326245) (lf 3326245))) (node (node (lf 3691372583) (lf 7600842271570151194654) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 801730902282879012) (lf 1646665) (lf 1646665)) (node (lf 17114734767) (lf 6567779563046216957974) (lf 17114734767) (lf 17114734767)) (lf 3391829)) (node (node (lf 11879686313) (lf 7822320299542938452008) (lf 11879686313) (lf 11879686313)) (node (lf 185823505580115) (lf 141303753916490) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775308983) (lf 945853783786012698) (lf 136905775308983) (lf 136905775308983)) (lf 6862891436130552741904))) (node (node (node (lf 43432789811215) (lf 6715425574329711493144) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124059) (lf 8043735281518988918842) (lf 4094124059) (lf 4094124059)) (node (lf 67626206978075) (lf 882780298721918984) (lf 67626206978075) (lf 67626206978075)) (node (lf 3285391) (lf 9002812839971183280166) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020239958042) (lf 9371720694350722990108) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499761) (lf 1157560353292206088) (lf 499761) (lf 499761)) (node (lf 1056849) (lf 1125991174495322126) (lf 1056849) (lf 1056849)) (node (lf 3457325) (lf 9224263857341322543172) (lf 3457325) (lf 3457325))) (node (node (lf 92919941079177) (lf 7896044219945569435678) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270277) (lf 1157532867514368038) (lf 14564270277) (lf 14564270277)) (node (lf 1974449) (lf 7231925400095752077334) (lf 1974449) (lf 1974449)) (lf 3424615)) (node (node (lf 33538661834789) (lf 9371765739143089799212) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230532) (lf 1126035154961088545) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302812229816) (lf 1107994367903711258) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043618164838932889616))) (node (node (node (lf 11879456905) (lf 7896044216647034552344) (lf 11879456905) (lf 11879456905)) (node (lf 137451571470514) (lf 9372081006510169096264) (lf 137451571470514) (lf 137451571470514)) (node (lf 6241869901) (lf 8707809033486695284744) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 945847186716442662) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550798358) (lf 9371783744745506291740) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 88520752578582) (lf 1515681) (lf 1515681)) (node (lf 974919) (lf 108856617779214) (lf 974919) (lf 974919)) (node (lf 3440961) (lf 1062958370958950470) (lf 3440961) (lf 3440961))) (node (node (lf 19998916654) (lf 9371864810638310735902) (lf 19998916654) (lf 19998916654)) (node (lf 14832738501) (lf 1157540564901183538) (lf 14832738501) (lf 14832738501)) (node (lf 66528305913909) (lf 9224263832052555104278) (lf 66528305913909) (lf 66528305913909)) (lf 3342709)) (node (node (lf 31339772796951) (lf 7822320302841473335342) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003847) (lf 675614712641273864) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663316666) (lf 1126035154961088538) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 8043483061248158040088))))))
set_option maxRecDepth 524288 in
private def p34274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e402b849906360fcc0b085711ce13f067de80cb1f813f2e06b8fa309ca13b4279845108aa041c049892512de0c842448fcd00ae24c41498fca9f9b04b47e885651c590f1606b80951f7e3f34400880d011a022c2c8844d1fa2015c24c831b07e615b42b883c50a1a08ac77d8815103616a44044fd1825a3f3e15081f89f9b035c7d18fc509da13cc228845500ae24c44b78321052612247e5c38501c6146435881870cde1b827e4c24f01153f1e144823304a20954125891f12423e460e482af1f2207927e2c11d1f4613d42288455012624947e1c2a1037e0c227e0c2f1020e0b4427284bf09923e8c42b806111313efe08c81049f7b0bc408382c705a213942648fa31f7721f4030884a9f6b09dc7da810510163e944ab4fb9924609544054fb78d620ba433787029f6b046408e880a938f20e47d289c69f6718e42a34fb184da39527d7c2c304ed3ea60458fa901253dee49e8fa510091d863b080d701da02540128005003e00042b785730aea3ebc7298e49080602941e08f7b0d193ebe0f6808b012604d412a8fa89f5b1a8c7d5c7670da91d8606c80d7012a001400f876108d215cc2ba8e491d1e07b409a808b012605747d4c4511f453e9e1b683669f3b07b40454bc186ce1e667a7817c8ec31e640ca80d901ae0254002801f0ae63a1c5e08e411f3a3a1c5e0814903da05743b04f9d83da3e723b0c08b0ec2024a7d0c18102f91e6606b8095000a007c7d084690ae615d45e687991c913e9608e845501893e8e08e80c49f43032c06c80ed000a3e842b98e871c82053c0f6813703b20634162827c9f43009400081fb01461a3432b86d102fd3e7e1c58ed69f3b024c04582150ec13e6e1df8f9786d22f5e38f8736970b1d3c3ce479983da024c045813508a2095406246c3852e1b0a3b0c45101890fe61fe83f909c11d363d886f68c67190425a86328e57190431946c38c86123c17480e30dfa1a2e3d286aa8cf3191c2ab865f85d21dbc3b887008b0b190c3238524895f0354351865f08131c841b543658e6e08063c1879882f313843a687b10ea1036606b80ed004a009c0388073022e00040cd86c30412084c345820105c2097c147829701b205e436786d10daa194c32b865f0ec21ddc33c868d0d4601b405280d5070e0cac25783f506ca10240378007000a1cac2c2804f067a2cfc5c28e3503de0fc40494b85831e3c3c39dc3f10645161602b833d0e7510262c2858908660ee427084090ea22e063d887448e772cfc1c0873b1c652cfe2b78edc8e770e0478781ef026d1cae0378007000a2cfc39d4365970a14941b28557071e1da43d8872a967f0cf4757818f1c291cee02b836d170a0cf475783811d39080634580ed17ae096c13980cb0401134e1df820f8e761624331877c8403009c012819b0d86084c0fd8005040207642b7857303da394a100c027004a066c361820f040208240388117000a134c7cb80e30d5619a437e82e90c86191c59f818f170205ec29286cf09b31e543b044d3804e00940cd86c3041e080406b807100e6045c037805706da136407186a90d5619cc334872b0dfa0ba42698f9a89b30db40cd86c3041e080426684d905d21bec339872b1f37066c000817b0da21b5c32b86630cf21a34391806d014a0da4195838e9f2f0014246848f170a3e5c7ccc17b1e9e0da27cbceb9031e385a5ebc68b004e0094076819b0d86083c100821300e201cc08b800102f21b4436a86570ece19e434686a300da029406a832b095e120c07186a90d5619cc334872b0e8a1bf41c782e908d213742044b8582f61de636786530ec214a2345c027004a03b40cd86c3041e0804109820901ae01c408b806f000a06041498f9103ca1a2c07186ab0d5e19a433686fd0dbe0ba40c386430c8a191c02b8b8506da148c3b1865b0ef216125c2c005170a15a42b78bd6970b2cfc5c28f9383ee04da345c0ed004a0004013819b0d86084c100820f0d1602941498005022e01c403984cd09aa13642418489091a123c17486fb0dfa1c0433986690cda1d1436d876f030e140c2ab84090a460efc3b087950e651a2e1498005022e01c40c0819b01ae01cc03780010d161a3434786530cae196c3b086d10e3a19ec036850302fe032c7c980e30d561abc334866d0dfa1b7c17481870c86191c2918f9586da015a7c9c4cd09b2123417483690e0a0e3c33887309f231bcc37a86690cd61bf435682e909b2038a361c001028a028c36186918ece1a427bfc5731efd3d5e7ab836a9f1f3e240bf46598cb2000a7c6c19b02fd3e2e7aa86a08ccf199c36c4f898dae198600186630cc13e1e1b58f859e9e05fa7c1c7970cf13e0620d80b49eff0bcc325864905f63dfc13b85fe9eff13bc2748f7d8ae211ca7bdc7970e691c7e3c1871e9ef3002409546d38da6049c32d86b88d7f199c35f4f779ec21b3a7bacf470e653d060018f4102553dce0e78f69077d3dc63a7873a9edf1d9c39c4f6d869e143a7b5c3c103a23da639d874f0ddd3d9e1048b089ecb082c0e84f638dce3d863ca86b69ebf07840e74f5d87d2024a7adc7670dd93d661b48f5780061c7c7aac7830cb13d4e00481269ea33d2418a4f4f8dae3d363a787229e970dcc1b44f498e363d1e3ca87089e8b04a47a1c0031e831adc3ca86508e2b1e5c38a4f3f8f061b4a360c7970d813cf61d281b50aad) (ReplayFast.packedGroup 6 0x1fde16a82d1059a0b1c15687f690f71fec447887b10d2190414480db0d521aac33986690dee1bf4174823903fe222c13a85e10bd21794444888d0b2a12543114fd7892202323fbc117126238a44a58fbb0fee190414480db0d5619a437e82e90472143444d806110b124a6494888e9f6f02547df4a798ade08ba457c6410c8a22ba516c26f03a12856338875c9253190448d4927828e089a48dc86910c20b2443d43db812a007c1ed82ed1f7d1b860a681a48d3f0aec7f1468d8cd61e2a32bc0dd0bf3138435587a50ea50f6e08c80951f46139408342e194f2285451686450391041623e810484233edc06d41c388f6125c24e88171026041625383da81b3045c0398071004e009407680d9020a02541768fbf0386200412b881b0002001412788070492202432282c9019e1a7c32b868d014a10cc7dc87f306020bd4119821102ee15e42bf857d1026207424e85f70c450b2615781c88423045c0398071004e009407680d9020a02541768fbf0386200412788070fe60a340258802838708cc00380050002094412a824b04b222cc490891f125a0214494857f087205dc14682851236033c02a869f124e195c242868d080a02920bbc64503d21bcc33486fd0f120ba410885d2820b05dc0768025003e0014003811700e601c4013802901b2075c08287f3101a200404488130096200c7ed880f03861b847eb41c39fb6007c0028007004a00a408b807300e2009c07680d903ae04143f981c302ee012c07380891026203c2428803012a00041708287052a202c067881d05920b1434f881f1ef6195c030868d1022029425883db102e12f42fc84749fb703b4012801f000a001c08b807300e2009c01480d903ae041402687f282ef007c0028007022e01cc0388027004a00a407680d903ae041440680950386201c7e38f7b00c2204417987f310023f6c401850b02ee20621edc42f077213841ed8fe58ea61cfe3d2873e8eb319bc3ac84e09f8f0b147e3880a9fb703b4012801f000a001c08b807300e2009c01480d903ae041402587f29f8f0ab416582d31012207c7dac641039117ce14a8728838703b4012801f000a001c08b807300e2009c01480d903ae04143f98fc70546046c400808910262d0440186dd0612070c40c85f30dc2013440746e1890a147c37045f3803e00940148095004e20043f982a302360c240dd81c3000a001c0448b4110060a1c14a880b103a128c7da81ef0c4617cc2a346dd8c961934327881d1036206424382950af610e428e83df030e1d043c686dc96830a8c0df812d00aa0c8c5a04fc781da009400f8005000e045c0398071004e00a406c81d7020a1fcc0728fc68e53122c29086e1830e0ddc370875b0e513f1e08b8071004a03b406c801f000a001c03980270052075c08288071f8e1fcc08d880d1002025418481bf038606ec40188191ef60184408817782ee046c0738fda82ef191c1468001094a131c260881f102a0afc7f180a30d1a195c34f8177019d3f8e11a85af1fc30ba43958fdf8df63f763d887ae9fb70eb427e8fcd889a02427e3c005000218fc324864b0c9a207c40e881b052215f411f81e90de619a437e82e9056a0aec06780a30d3e3f163cb868c9f7b18fc324864b0c9a207c40e881b057e25be148823f09cf15f47c84105803e0014003811700e601c40138025005203b406c81d7012a04640828107059a0b4416a8fbd055a139427384c509921fdc498894b0c8207243fe896f1c532134030888492ef053c0ba49758b4616bc45249719c9211a4720496f8112007c0f2833d06c50796026832283930a1411a81c905d238a40f2496b8f4a1bca4a5c85d00c2227a498c84900c221b23fec84700c2218a3fbc7f700c21ff20ebc095023a3e8c21684e509ea114422a84570896041c492897112de25d445e86450106252c2bf823f03ae1014242848712d625dc1558309055a0154498828d1f2307a41748e298de61e9437e44058c8a0f7c39f86690ea61e2427084050ba5075e0df81bb12623dec14681e90de619a437e819d05d103660768095004a009c0388117000a03642f081d704660bb417a8fbf1c5220041278249100e20247c8827d1f7138a617a82ed04aa3f1c13e89228d430efc2e8c0d50e6e0f163c186a083af007c0128095078a03b40148005000e045c039802701b217447148fcd05d61784139880b03ae09fa714c01f004a0f1406b808b1f8a0a647144fc58bc23f125a0cb4316820c227e2c27d1c5309cc40545d18bc2035c04a8fa3085a13b427a845108aa115c2258fc5012625c44b7897505d612243228fdb064238a42bc83df0e7e19a43a9878909c210142e84e298c4638a42bd89769fb717840f6827f04e6255a7ecc43907bd3f5e28588189fab0fc40fc4fcd81ae022a7e5c50d10353f1606b80951f463f14216845108aa115c225893112e225bc4ba82930912191407186ab0d5a19a433587530e820fe41ed4f91851e3e425accb5916b60c227e0c11d1f4613d4184476181c607a4356878d0de90f1608c8fc1020903663b080ed012a00940138071022e001406c823305da0bd47df82771f720a247e38801049e09244038f91101103663b080d901ae03b404a8029004a009c038811700de001c002801f078a0bac1788fcb1f8220047e6880c9fa717ec23a4fcd811a022c2c8844d1fa2)) (q (ReplayFast.packedGroup 6 0x1a3e43280a110be196e16587f4884f130419984270ada10aa161c05d012a045c43d8847058610b42238453089a215442c8853047e15fc2028485009a213a161c3ad00ba03ec07c81170a1a2164322823f07f2215405088490cb60b0c325885b09cf0a4427342c382360b0c27e465b892e127442b810510a50b0e11f8645097a131c42b885d0b42129442582c3037e1b8441e44a5847e19143fe43f9875a0fe20e1c01f000a001c0398071004e009401481ff01b6072406c8117100e070c0ca81bb1f8e1fd44048fcb01b6046c0ff802500e2045c00280010c8a08fc16484a5101601b414e867b0612196c325868f103a0294148857d086605da3fac1bb0c67051c0d244a5847e191408d82c910160a7418486490c96207c40e82bb0b460a441ed86328387025408b887b1ef63f340e1447b80aa203a0e1c11b100e3ef4286881b0c8a0eb42e7881508f612940e184fc894b08fc32284a5097a131c40b881f0b420afc3fa82c310161ff614285e90ff90b0e08d829d05860c223fac2bf047e19140df88030dc30a347f045cf875a046c260833309fa0d8c24e84a189420c8a23dc80702363ef4286881b0c8a08fc1d688150866173c409857f080a041423d894b102d173e40d8809102a16a41d6811b093a13f426385c705c3368c0ebc04b026d072604a81171f463e94041808509ca13b422b844b03ae017407c85cf03760b843fa86e1039208d411f8a308feb0b2c0a38a79124d072637087f50392191453d80a114610b8614e82c51f8107260e482e1050a28c42bf8f908feb28940508a4a8dc328340508a168b9f045c4ff8a01140a19140828a03066f24f423941d781ae075a06dc0db05fa0bb411981ff01b200940138071022e0cdc2e788010fea017407c805f104620bc36f8211051e209412386e08dbf19042a1883a8b9f08cc128824b04b2173c17e82ed0dc1195e17a82ed04ee15cc13e45cf822e195c02e80f9134223442e789a28caf22cc48f892d124224741478645056e08422e7c28f0c8a0842228c06100be201219bc0db04aa3f2206dc1ff01b202540148025004e01cc08b801f066e036c415892511aa3e8c07d842d08a2115c4df89c50912191432b40db866e07fc06c8095004a009c0388073022e01bc0038005003e3e94400805d01f203ec02f882301b620ba279c2c50611036e04a8fa5100202547d280db075a0b2c41380a110660fe62608333072d036e04a8fa50fea022c4fe88290512036c35586af0cd219b437e87530dbe02547d287f5011627f44148289075a023444781b909e6013c1fc83f1105a18fc3268b31091a0ba441b85cf09c1223e4108057030e0c6c24c851907090fe61d681b909e60a84027888f06120fa44168397164a2b04246833307f220ca4fec299011a09dc0f68b0f1622365c184831b0372015a4b6c31b06c5252e25e84fc90f721ec41f4929897613f2447c4e909d60c22442c4bd075a0bcc178849309fa0d5c1cb487b80c2017c7bd485185a60b141658928907f204402e88508f5f1bf417444f3963e365c58d84f2866f0cdc0ff80d9005200940388117000a1ebc15682eb05e620fc406805d109a0b4c16282cb10f624a241fc83f0f5e0cdc06c806f000e001400f888f075a023422682f305e222146cb8363025a015c24c839509f9223e19b883f0f5e03640038005003e023422682f305e201bc4428d97025a07dc02b83b1093213f41b183f31113105419e488585de0bcc17583ef07e20c6c02b812d1fa2064c2b9850b0c4614ca41fc33701151fee050886c8f5f0cdc0ff80d9005200940388117000a252c40687fb00ba03e407d805f109a221404587af107e04b458888888f5f06ec14980db0d521aac33986690f5e1bf40d281470a8621a444786410e56080c174494b866e03640038005011601bc4a5808c9093202402e88489297252c4b68b10929722244a5805692db2c7c096831b00ad252e18d8d97163607cc0b68308911304b45878fc289e70634184433783fe036404a8029000e001400f8fa309ca13b4279845108aa115c2258889129624c404981ed064236e449e8dcd12da0cda49ec3c90ae211d219bc93d066e0b2c6e485c70802374c1068a2e9297007c04a81ff01b200a400380051f46115422889fd0126252c49e4889812a22244fecfa30896115427984e512db0cec1cb4889812a3e8c22a893d05a6222249ec96d00c2017c49e496d92da01744fe4889812a3e8c22880931112252e0dd894a911302547d1844b08aa114427684e501260cdc4a588891fa60f224a5cfa308aa11447e081f312630c846cb48899112366c6cc8d9d0716100453b488982b60c846e68dc91b5210040cd8a008ffb18bc1edcfdf05d107fe1ed8119012a00940138fb705a207fc4118061111220ba0ffc119012a22240ff46f78f5e19cc3b4855683ff07fc7db82d505a20b3416383db01b200a40128071022e001c00289311c52252c7dd864105921ff437b84c50a1a25d47edc5c701121fde0f28dd28def046404a810683ff3edc16a82d1059a0b1c17982ad07b6046406c8029004a009c03881170fee20ac3fa883b1052209c41186410512018406d882f0d521aac26483ad0ce619a437b86fd05d208e40ff883704ea114c2f485e509fa20d424a88388fef3edc1ed811901b20254014802500e21fdc444c4c9020d) (ReplayFast.packedGroup 6 0x57441882a7085a111c2298833106e02844138247104a15fc2028485009a20b20aec3ad0602046c24e844d09fa0b0c26384c1106a20ec41980a1104e09341238837104a1684252882905fa0bd417681a5042a3eba082c227022e093c1248257020a072407c80fb00be057444586450cae246a0aec2570492093c119809505060a7415682bb0dc221c443288a5087215fc0bb828d1086095c452824910e20bf417681a502ba150c2e388a700aa168c1918e2a8577111c21342ad84ae0924127823310c621b444d8895087215fc0bb828d0096210214ec3f501421b8442f8875087215fc2028485009a21aa141c2570492093c04a844d05060a74213887110ca229432282c90cae21fa14ec2570492093c431886d11361914164865710f90a0e226849d04ae0924127830102360284436885f10ea0eb416184fd10e6131c43c85a1094a195c43341c984ae09241278117100e20240e4881a820b09241138451109220fc082805d014221341fc8854820b089c228883f0492212412b824f060208cc08b880d100e206c3228283102610e42bf8177051a200c0828447102a1014242847a820b0eb42e782c3102a041440b428388a220fc1d682491092095c180811b093a113427e85cf098e205440f85c70b5e093c1704227822e094412a824b04b2089c07d805f0506269c4d689c50c8a0b2432b89b885070964125825504a20c041198455010a0a0c1d682c3055a0a744d589cf1396273432284390afe11f427342ad814226cc4d289b1136a11f421c857f08090a0e4e489a9135e191416486571375089e12c824b04aa094448f8921125a072632282c90cae3ee20e1c0db03fe036404a8029004a009c0388073022e001c002801f03860724400882b00ba03e407d805f104620bc11382830c7e192c32689c7106e0224279883085071b7c0448831054e139427684471066041419b8834844f025441282270c7e192c32689c712de20da113c8251056046c04a86df050620c4153842d088e114c4198837014208fc2bf8827080a0b2c243883905560c240d0822f0ade089a153c831075a0b0c14e8835020a20ca141c82b089a0a0a14ec3ad0236130419984fd09420d8a141c82b075a046c04a849d09fa130441980a1104e0b2c1418309037204bc6cb83e91b3a10041a78d98850720ac14182a7055604bc41089c70e5220b418d8d968393025408b8fa31f4a021427284ed08ae112c4df89c51382191408283371385070e06d81ff01b200a4012802700e201cc08b8007000a007c0e481c3101a017407c80fb109a0a74156863f0c961934446888b011213cc44342ad854606ec08d8309059621a40448931064207b46dc8161041236a214ec1bb02362184428829d061218fc325864d111a25bc445429d90a206ec14e82ab111a190c319891a8387007c002800700e601c40138025005207fc06d81c90236036404a811703860a8c15680f901f60aec21684e509da13d42238453089a1b740dd830905a60b1416586e10d1e21c4453887f12ea211c19b88a28d1f0b4c16588af066e1a3a36ec05d022e215442c88530c8a041419b88568577017c07d80f9012a045c15d86dd0c7e192c32680890dee109c44d889d112a13ce21c84f28def196c32686490b8e1bdc43888a712ea2cd237bc64d0c92028443c88750b421fda370c86f0142228236ec1bb0546046c04a830905a60b14165850d115e1b74213889f10fa21b444d85a30112225421c88471132125c25d84fd07621ff444846dd8546046c0dd830905a60b14165850d115e1b841d682c301121a3c43888a5114e21fc45088a3087225d4423468f814221bc0828872857703ec02e8095022e21ec1fc88550112214c21782bb0c7e192c326885b10b213ce2bd848709cf13847f283de85770eb41618857020a19142868858855b045c34786dd0cb620241568811084e2054286881b0b5213cc2738814855b196c40482ad0c7e1924326864f103e206c40c84b50576168c37b872a855b196c40481bb0546046c18482ad05a60b1440f880b096a20f4286881b0b4602244098439101e211c40b84971251211e320847d0bd21fd627087f50c5d20f6151811b03760c24169881f0cb6202440a85af0a1a3f6a407c4b50c820ec440787fd890a1fee270872b0feb3f743a8468f822e21ec34786dd89ca13b42238453089a205440d88130c8a041419b88168d1f0eb41fc88150a1a206c32280891026041440b82c305e61b745a0880289e719242e38b3489cf206c32283ad0586205c082808910250b0e08d87fc8387007c002800700e601c40138025005207fc06d81c901b2045c0e180f901f6017c16184e7085a13d42238453089a1a3c370865b0376046c3fa8871114a228411a86450afe0b240bb887f050613ca3fac1bb0236028443a886f0c8a08fc3fa857f020a0c242028873090a221443546e1912e196c3fd44e78376025437084e7075a1434213865b023620f443888a50c8a0b2443f829d058a0c2432485c7114e168c59a483d814221d43fa883d0c9221e42e385a1166920f608d830905a60b1443c88670b42129443987fd892e252a3fac23f0c8a0a0c15582e910ee1bf42be86690de607a2273c1bb0236196c43682350fea143444d8645059221f414e83090c96139c44e47f585a60b1444f8fb510f91b8604a8863084e))) (q (q (ReplayFast.packedGroup 6 0x22c0eb8b4a8e7315a407c8b830e722dd23b0c51f0a422ae239cc37316f90a76233829c8e5311ac14e472785860c5a37bc2830c9a193c28880f90dee020c2b185690aa6058421586568aa72e0c5e8830105e6154a37bc0830af2193c326864b0c921ce455c8ab7122e122c34e82970e4e287c11f87290ded1ce604185790c9a192c324851b0a3e2aec48c89f3091a1c9c511823f051e10ac394c12105591c9e0fb842a8def193c3258649157210ac34e46f597320dcc5df40838c9a192c04280830b351bce36f851b156e1b862d48aa88dbf19343258649157616a455546dd8a3e27ca34ec64f0c921a7236dcb891ece2dba34ec51b0a4227ba344c64f0c9a13e427a83630a1d07a62be829103ce175c37987a50f1103e6324864b152603e4141864f151a07a428e842b13cd07a60f48151059107a614180f916a219243268a910c962a4c0f48a830af62f3c2cd832306ee076c5ca833f001219c418a41e9850607a45c180f916a219243268a910c962a4c1e5869d172a002418c86890e1215f43298bcf0dce1ccc1f585630aca2f145e88bd5077a0efc2d485e703a11a7614181e901f219343248a910c962a4c34e8a190afa0fc45e7469d86020bec7ea468f86c20c7a344c3190ce30b0c09444398c9e19340b5851083d30a0c21c857317a9061e338868881f30b24326864f0a1e0484324864b1526193c54681e9003e00dc3f38117036e0ea403e86810cd21b6c07c8a19025a279c28e8295030d03e632481e90072224c01b87e70c9a2a443258a930afa03e20f4c6490c9a2a443258a9303d215f42bd8a19150604b4044865789f20c1c182808100ad07a632484f9060e0c140f480810fcd0ab6089876083d30a0c324864b1526193c54681e9025a279c28e81f7179d07a63278649151a0ea40db811702421934548864b152618fc50c8291047e03e444981e90de61bd4334866b0d021bf4356807905d2195c15689048caf19343258649060e0214014859b12fe03cc59840f98c9a19245488441047e192c54982910c9e2a341d481b7022e048431f84e9060e0bcc0f486f30cd21a0434a86fd00f202ec174809501f204344bf45cf888202fa2d1c64f0c9a0584288455396d608a4279c20b054d139618a84a58586049a250c6ab0f4a1a5223dc66d0edd10e62f086490c962a4c27784e905f60bcc13e847514ae179c544442b860a0bec0c943f98ce21b32153c64f0c9a0a9c28743778c9e193428742a789f20fe400f82a7061619243278a45085628dc1d0864b1492146c245863f060e0c141bb87270cd21dac2ac81b701021f6a153c3f9003e13d427c83630c92193c522864b149210ac51b851b07f2007c15384f9060e0c140148b2d01022bcc4aa87db01da017c5828a39066602d2215c42b054e10e45e7836d08f60fe419f82a70c92193432584f509d2166c0ed85630ace15a45e88bc51706073437386530e1212745ca834f175210941ff8a3c893b001c18a447b854e13e4277840688730a9c324864d148e192c52484f909de15ec51d840786360e121fcc6490c9e29143258a4907f2147428d89df146e014c02a87db11d6045c0db848f052e101c34086690d56038a215c6490c9e29143258a490a3628dc28e804f13bd101e02987db068f045c1a343f9854e19243268a470c9e29143258a490c7e2b5c203842b0eda19ac3c5847b07f228ec2bd84390bad0fe6324864d148e0a9c56b847b06b6193c522840708561db433586c917520fe42208879007226dc281815688f7090c12289b7007221e21fcc2a715ae19243278a45080e10ac3b6866b0f161a5c561864d148e192c524863f0bae17542be83f9141e02f40438878885719243278a450c7e154a203c1b5036e26dc01b87da87f302542ce82a70c9213d4274835b175210ac2038a3c868f0ea403e42a78a3219243268a470c9e29143258a490c7e13d427785350a660a9c1a384d509b610e421e8441147628cc43c831b07e615e404288eb052e184c3d1866900a61dac3ed81b70ab10d1e153864f0c9614cc28c86490c9a291c524863f09ea13bc27483f90af215ec2be8a3b141e0fcc043808906160c6c43c88eb146604542478297068e19a435587a301be18442398a4308d611b45da43478c92193c52283a50c9a291c12281150c7e13d427486950e321e2405d83470baa0254203859d085228f21fcc5190c92192c524863f07f223ac228c113091e0a5c216c6130f5619bc35880e287f3193c32585330a6a1464324864d148e291431f83f90bae1e2c335876d00a61f6c213c1b707521562202c2910c250fe6122823f10f2020c50743dd8f4a1e8a170c57b0872121c2eb83dd0e7e1e22153c2a705931934327851085871af415bc74f0e210a9e327864b0a6a19243268a4714920c0417d82f30ace15d42b88fd1141e15f415382b6857719c434e42b784f228aa156c48f01c50a9e5ee826f170d0a761378f6a8507193c3258532844f0f0410ac0030e721d9c32e41ff8c9e19242a241c99e7e1cda0e1c41b067905de23383be82bb0adc11a82e8820b06fc096817481b7036c145828711b9036e46c829511f9036634686fe80e70ec44b640718bf2038a014c2f309d2042a013c029004a009c0388073022e001c002801f01b207fc06d81c304660c041138105100220ac02e80f901f6017c411882f0dbe) (ReplayFast.packedGroup 6 0x19243268abb0066136c26b83a907421fc45498037006a014c02889d3116227cc48c82430d570a4c21e46a98066192c32481b5036e274c01b87f088572ba43258649085627cc0c18af28d2f01740d28a088a971924327854a8d0f1dcc335c75b0d0d0a560db83a900f1075e14a804f03ad0d263ad87730aad0a560eb804d00920a54325864905f60bcc2b4827714ea159421942958af200cc324863f0cd6237c3e18295069119ae0eb857900661934324863f09f213bc089848f052e038c21686ad0a321474335838513e21d0418583f11fb227a2339c183162110b6247842c86a30d4418f46698c96192436f8669155519be3ad86b08cd3026c584457b87ba1bf2170c2e1122a23fc06688ce85c30b844b480c914d510ce219827304da2e2a2acc1950a9510ce59c826f162d0d261d481b70a3a0d243d186690ed615621a4c64b0c92246431f84ef09d2184c30684810bc211d448a42e18196031c4ca41af84e605f207ec113017e128406f408585f60bcc13c4083852e123c03bc11301c500ce32586490c9e2ae43268ab7006622b408a8441048a020c03b81ae8107192c324864f1572193455b8083143e15f4014899b006622b412284410c7e0c041798095012e0a9c042822b0b3a174c3c486690d56022403b89168113045424786dc80ef192c324864f1572193455b8083143e15f4025804d13de14ec07c81d700ed02163278649006622b4014899b01322aa404a84f509d215bc2ba842881071924326864f156e00cc4568245069202140418aa4810b192c324864f1572193455b863f09de13a42bd82e116622ef41db846908e62aba041c64d0c9e03f4287843901060d3c32484f9060a0c1c1a480810fde10cc014899b156e00cc4568245088204543258ab90c7e13d4277808907e6245c14b86dd0d5619a434a80bb01322aa419983c3152a2abc1cf87088107192432784f9060a0c1c1a480810fde10cc014899b0c9a2adc01988ad088204543258ab90c7e13a40418397152a12dc02f84e115ee1d4c2bd8669010a2a921a4c1ef0691164634c87710d9510f608a85908867192c324864f1572123c243891701122a921a4c301069203f417d85a303f10d2621986490c9e00a44cd8033115a0c0417985670ac608ac1538097069110ce0eb86490c9a193c55b8033115a091422081150c962ae404a80bb0d2a01343348917091e1bda1a4c6490c9a193c55b84f509d22c2421486e084730ba405e86ff03a71e3434b41af922e123c36e84a10175055637f82e880530c1c01440fd8c9e192c3248307060a0bcc0aa81a50052281c4cd805d0fde012402380f90a7609ec07e8b6a82ab192c324864f157213bc27482fb05e63dfc13e847515fa29bc2f38aae81fb193c324830505e6066c0d28a0681b3036417440e1822a02fc03e80878d2e1e34341408581121aac36e89168107192432784f9060a0c1c04087ef09d20e7c1cb8a94806700cc04a864f0c92192c55c864d156e18fc27c84ef060e020c01489171336044c24782970dba1ab4358866b0cde1d043d58087010a03f430982a703ae1464055838515520c2c1f8843307be2a92043c64b0c92193c55c864d156e15ec2be8aa5010e287a042c64b0c92193c55c8297091e044c31f84ef09d20ae404280e10d521ac4339866f0d661eac07f860f095a178423a8aae810b192432784ef09d2021207ec6490c9e0c1c014899b09de13a4598808581922abc7bf847480670c1418082fb05e600cc7e040838c9619243278ab90c9a020c55b4033860e192c324864f1572193455b84e905e604344cd8033122e020e0428083009a012c55280f90a7627bc2bd80778a422f3a019c111003e192c324864f1572193455b863f060a0bec179848f052e1b7435586690d8e1bf403b89ef0066274412181af05d20af415c82b3140e0a9c53781a51f5e04e40e981550246287a019c6490c9a193c55b8039006629f43f781b101f901de32586490c9e2ae424781110dba1aac33487190d02007c3268ab709f213a4023804f0fde03e41d1807d00ee06cc02f89d1152a00e41cb8a7d064a10f41a440fd8c9e19243258ab9091e0e9c31f843d02261d4c27084b315521bf4340829709ea0c0403e8079003e00b407e88ad05d23e8c11c80ab054d1c2608980c9095a17e62fc80e08def1aac36e46f38eb61a6a36ec29701c510162be84048db7194c3a846b789c21a1634b878d0ea919b633686848ca71ec43594591817e128407144f38f2e1e020ebc4f30c9619342cd81ef0e76075c32785630a66164421c85528b23193c32584f30c9a14cc2cd81f70ca603e2279c73b03ae10e42b483eb0e76075c07c864f0c961a7415385630b2214cc2a9827b09e60304025808a89e713d4274842909e61b6a34ec30105e6158c1144663818202c2279c64f0c9a192437941d781f2193c326830105e61444287833f0dee0a0c2b4873903ae158c5cc86630b4608a42798b5e8cc72e54329c42b04f7193c32586490d3a1b7455c41d78ad2054407c864b0c920bec179856503ae076c0fb865306e610ac13d8bc30d3a09bc53a465395ae2f545a8800702521adc32986e704de073a0ebc5670aca0544326864b0b360f2c0eb8ad7178a2f5400383170e12194c39983bf08d62cb20ebc0f90c9e192c324837303ae002418b87110cc61af43b0812683af)) (q (ReplayFast.packedGroup 6 0x1e0e15486268edb053c0a6819502a21db23b1c763025607ec35c814f1e7e1e060ca817a8ef711a4383826d0e6e3dac79f81fb0eef05fc0ca814e8ee30cfc3b7c38706711db6369817a8ab315242a281950c5205ec2d985590da91d9e0f08763839a3d8c09547618436053a3afc18306e600243ad83668ebb09b4365475b8e361c947b086670eaf049c3aac17b0ea705443a8c19502951d3e136874d839e05f43a5c1db030204da3a3c3d507791d1615e810c8e831d643db4739870e0d9a397cf970e0d1c8e1de8f7506311c66234826d06d61c460e887098de21c92343c6870a9a11641c3836a8e0f11a41e047059e9a0daa381c5550e0311ec3704071822601c2108c1130421094e1d3825280670454019442d822610b2156c28f055907a632181e88dff120c38444db8876136a361c1130d850576321815c880b191420246f98492249a2ebc6450bad175632285d481bf044c06f40dd82260372317c6410c5d18c632086308c5b190431645d38c8a174a306c6430c1901f608b807c80f3045c03c45518c8e154205fc115017d02ee08a80ba8173045405c40bd822a02f2307c6430c1d184e32186128c17190c30546118c8618422aac6470aa91ad63ad86b48ccb1be433246f18df21bc2353c6f90d4d1a963a786a48dfb1dc439746e58ee21b92282c78d0a091bee3c687468def1d9c3bd46a38ece1a8a376c7830ec519d63cb867488871e5422146e38f2a1dda282c75f0a0913863ae84e08dc31d5c27046df8eaa138236ec75309c11b6e3a884e088871d2c22142e98e060ba2328c70105d1000e32880028ccb199400146558caa000a07fc11101fd01ee08b807a820304440804295822e0a52071c48301c5109e323842680e711340394105849e041236cc24f1fa1020608f80808213046408446cd8c8e3cf2313c64b0c4d177e32685de820f0464083410b8232042a31ec6490c79189632586248c47192c31146218c9618820e2c11f03891b260ab82e90dfe1e3436446cb83a21a240be46c78a9e0e1c2a446b185d2138450a870484eb0ba413a874d0df51aa637d82e88d370ba438387048d2f07440bf86899f561bb2343c5ff0c0214942a785468d0b10e4344467d8f621b8a33dc1fb03a119de2f78669970a1c8a32ec95f14b2017c3ee463f8cba000a319c6030a45173e12d8f6a8b230784092457b8e9e19f22acc7670f0910363b3879a854f1034014864b054e10342f28a408aaf11b41b5454b870e156229dc5ef06ca0f02259c6d90bde1be43cf44a596d2082c5bf442b96d62f441058b82881b192c1538a270bc628a2014c5e90bce00a21dac64b01f229542f18a5086931f643f280670f910c1e02f806112810b265438a850a3a278a13dc06d00063d5433d4253805a06c407041c5876a071404042438762124c27e422f8c8e155a0ebc64b04a616542ef415d852e1842086c1110732019c27086db020101461488643034e14840ae857b00a1038e08982890196037a067c117091a038a062c1130526038a028c643090e1604309403580063e2c0674033848a11042708685017500a6359864b0c920c1c27c830500521fc4040835b06ed00a601a8029157a00cc31f842b0a320a5434384268073129418b4035860e13a4179810b0d660ddc1ad83070c92192c27c830501021fc4179899f00ba28240d2864b0c92267c1bb86b309f20c14183835b01021fc402f8a9706660c0427a8035018a02d402e8a09028e0b2201ac6490c9613e418283070d660ddc1ad80810fe20d3c01481d709ea13bc274830105f60bcc458803500720fcc015809113a607e40ba856f00a20434214899f0cd201745248147141101460148301060a1acc1bb835b0c92192c45884f9060e02043f8834f006a00e401589d302ea075c17d84ef09ea0fcc04881f909d20bcc10d810b015900d632586490c9a2aec4588441048a1acc1bb835b006613e4182830701021fc41d481b7022e18fc0288095006a02ea028c6490c9613e418283070d660ddc1ad80810fe213a418082f3021a267c02e805f14122a5c1998aab0ada02643348ac9149200ac117814713a500d61a4869a80530ddc12180b700a21acc0eb864b0c92193455d864f067e168c1a7851102a200a457b8aeb15da003c00380310cee1be43898315062e0db42bf83d514462bbc0f6812d0ada09ec29d85528053168c325864909f20c14183803501021fc417980290d2e267a121c64b0c9222c4324864b09f20c14183803501021fc408b8243012a193455d8441048a02ec34d875b0ee600cc1d481b70d61090e02886490c9613e41828307006a02043f881170d660c9427a84e906020bcc062810d1162267c016802b14fe274c1218333152e152c02f8ae5012e18cc52442438c9619243268abb0882091418082f31556026425980bb0d261ec43a2840d0b3a1b7c52485a3045d014601a86b30b4601440acc34f06ed014601c8acd0ada140456f4039959e075c56d864b0c9213d42778ad507e60f5455340358242192c324864d1576007c1bb86a9007200dc01a89d31162090c0ac81150882164405f40398c92192c3f8811706ee0144354801f0242193455d80330c7e155c3b787750ee21c1c34c86cd02b2274c01c88b1048a173a0acc24302b11ace32484f90c9e13a41cb85448d6318fc2ab44db891210f2028c01f0c96) (q (ReplayFast.packedGroup 6 0x13fc1ce410d8156081c1ff83f708060fec5a385731c2a3664234826d021a0da439085b11eb60742086c46906da0dd419183cb077e1cdc39e83c51e7e1c7c378810d06d5081e1a787ef06720e1c10383670e423dbc1a783f5077a0f2c190439d9c2a1dec6cc4207869e07a61b6831e815704540c182070d0e13fc05581e90eae1d6c1ce870706e637222acc1a102ca052a0f4c009000a31740b5814b032a05ec36b8f710e0e3722055c115040e1a1c0c1859d03d202ac3ad839d86d2116c0c1875b06ce0e1c3b681fb0bc21b1c35c8127025605440a5819502f61b3c26c85270a52153c0da839d05221564117857d104502ae0048005015616141db844b183907a61b98115040e1a1c0c181e90f4a20b2423c00b192d20b63b681fb0aca15cc6e887671b711ec60b5835b0296053419c8541042e177c28b41e986e60edc2ce8005015607a4225c16b06b60ce419d8041072a112c21441e9800a0dcc6038c1d0ef607a438340ab8f6220b40b5835b029a02ac020482d983a1dec41647b1867a0cec1c3835b183a1cbe234872e8d0f100c1ff8687108e0fd40c186c70e1a21243ad83690f6211a46e44849801221246b4484787ea060c19e83870ebe211a343c37307fe060c42386870ae63a72343c1830d0e3722424c001000a31740b580c1029602bc01d819501d601bc0bd8cf100d215ee2bd86d6908f16c420183f50b3a0cf419d835b06ae211c3d28d2d0ae621240a5814d0a82085c2b285df0a2121260a881270d7a1aec2b286611eb62124626800b19c121260e681e11ba1211e0028c1d0d0e20b62b98c4c840f045410388470ae615944164845841a06b2416c82d03061b1c35c86eb09fe161442281fb029a05440b58127000a307a423c5730aca060c36386eb0e6e0fd43f783ff0b62211c42283690d0e1d6c1df80050796313c2c8c3610641081e08a81830b220db41034523842a0ef2103c4ff0a461b5c7b882070779148e2b9882d0d1e060c0bd817d032a053c0fd85650a461af435d8f711eb61c1c42245238296148c0a8826d024e001462745918aca15cc1fa87ef07fe0db42d88591032a05ec36b86d51ee23d6c423832307960efa423c469108916462b983f50fde0db43478591070e15240a5850b063d16462d883ff0b2205f436b86d51e9a3d6c1b5846903a236ea2c8c5b10aca0ffc2c8836b08d2159429186bb1eb621166dd81ad1bb9164638d8f610eb6148c0028687189d148e0a581510b2236ea0c2c5270a46061430743a5856200247b08f4709b204ac09383150a4e0a1411d81a9074a19e2421c33d06760e1c19f88419ea20d9a41fc66702f520f612286b090770d2c19c4837869e0ce23e4c1530f9120ae002878a822b140408a48258d6a0ba23f7c34f0675045608a88250fde13fc70247ef8fde060c27f8e6506e61b1c39b87071b551fbe3f7818310551fbe19f8837030613fc3f7483786c213fc61f8005030615cc2b28e571cf2078409586bd0d723dc4363880f077920c61ad834f0465209608a8825106e20c241cc321063e111424c84fc906f0cfc1ad834f1856380c24e870f1ede1c1c6c948358a26143c12b88338892177a418c7851b2520962f081830ae61594416883106721e141c38da906e620945e0483183060cfc1ad82330faa395473681e102561af4417cf710e0e36a2416c183069e20ae190831f07960db41de86c70e6d20a60058c3c904f3ddc0bd482583060dcc00486c706ce1f5435c870d0e3604ac093831909b20a141ea83d10a4e14a436688238c1e0f743b547d586e61f5208ac3ff0b3a16c42d285ab022a38140c185731cae1b2c410c26d1b551fbe732837300121f5618a86c70e1904562b98114846700240028c3c822b0fd419e833b069e0d6c1ab8353067e146441081830aca045436b86d5056e3d347ad87b11caa39b40d6c1e1039904560be817b032a06b408a85470abe141c4f8819305d60bd411441158c7214f4114824d022906b60ca81ad148e141c2a341ad8562159429e85f110460bf417a82330102064c4ec89dd0faa06b414587ee9047177c28889db037e05d2410cc2b1c0632ec003800b093a1f5e7a38002822b0ac411482fd05ea08cc123824b0102064c4ea88450fae27b4142811503561f9a40fc19b02f5206e0608040902b3dc47a6881388d20da41df880f86da081e1e58322821b09b40e880d502fe081c086412f82be04ba406c00b0cc1202610688078cc21bbc0e648038cca200639283668ffb3d6c3a747f788f608ba3f7c1170fcf0ea433c47e58c6e15120adc1a102b6052a1bfc37f064512761b9849c8fbb30040038d408fb70ffc2018d428fb309b42b98e148b2309b42c88ddc8f93001409347c383f6053a3d8c37300120c641dc83688f4b11a43ab875b0f471c1c3cdc36b0f2f0fd41c3833c8f0b11a419c833b070e0fd4397c36b17ae1c1a343c26d0ef616c436545b386e61616234872e89e70dcc3c2875e83d3001400081830e6a1cdc3998fc509e63cfc38f86ed1ec205f40bd858504b60654158814f02961a1c0fd81510c5202a405381250b66044411e8441017e0a140f481d30a4a06b40aa47578e6e1ccc79f8f610ead1e563a981268f1b0ce439b83870e3e0daa3c5c00d0cc11e261b9875f00121e1636383870e1a0ce419f83148d8f3cfc38f86ed02f60d9c29381950d8d) (ReplayFast.packedGroup 6 0x46c27b885b87e60232417ce551cbe0dcc1ea882190c21c3438f8367070e217419e47a58f4a1f660b0814d03f621d23d2c8210fb20dcc2c287a507aa36ca3ecc821105e1f62410c3f50b6216942d5833d067621d42a1850d02da06941658a468c7302ac42a886d038a18e440d80ab10aa21ac41085851b55208605588550b62208434b46c780063d1c4254639815621540e285650ae618e472a8e5f06e60f54430870d0e3e1b1c43883668c7302ac2b9856510aa18e43ec82b71ee21c1c43147d98dae1bbc3a7885b1b660dcc3ec48639b520dcc43146398ae621542ce83f50b62169419d887502de142c286854713ea18e41144875826a04cc0ed8181039a1a240bd486d81560714436855902c2168c42a814d026a04cc0d1824703020a840bd83090dae3d3440a882d164121b642b886c90e705c409a446f8d1a175a0bcc17908dd21c61c381810a920ce4285813287b70f6c31847fd8e3e0da20e2c195015621540e2850109fe1ff473a486b81560dcc4358e648ffb02ac27f850110da39941b98dab08d20da43fe881b8ae6395a189c71b1e8e0c4c19f87211ede212c00383bd187e100c0b8881b1aa10c4e1b9849d062630fc1ea81711cf221be0fb813490db02ac435c5731cae36ac433c81510b31b5c377874e838b065405581c510aa140466b88570156140442c886706ce0da41c3846910b20ce42b285490a1604cc0c086c70e1a1cdc431486790b21c6c7a38cd110c20f542b28cda90b30dcc66841c5832a02ac42a819510b214040e280aa8fab001c62141c5832a071473483730ae6396c4338367070e0ce42a4833f06b6142c62180070faa21a60c0813290cf36bc3fec7250cce1ff4390486186260cfc19d885d87ea1e922fec469077e17ee39b873d1e7e1bc43a741c5832a21742fd8367070e018419c835b03890d260038686838b15242a6850b038a18dc31c8133009e042c1a445fb832a0dcc2b98da908d21e147d8836b06b60e1c03085490a9a07142fd85fd0fbd217638d87210e4a3d1c7ad8f6f10ba15cc333856510ce39544308e5e90cf1d3c431486582e20d6c28948639b5236cc430c3d50626217e1de833f07ea0cea42ec7250cce1c847ad83730ae6216e6d4874f1ca92166055885510af14040ac88370fde20b41a783f509821c84190831f1ede0f2c222849907560ef45b384fc90ab05840a5483f907e1c9233dc67b029d214e136869690a3001c615476f869e1dba427cc1904da30ea426c007001a19621fdc01107f5212e1b98318907706540bf4823801a1ec632c86870e3e1dc23c4c1d10ecf3d6c31f47638236015a380c3931075145e7a1812689e709b40e840ab8ae202aa1cec2a50c4d0d0e2a0851683d309342ef418587260d4c19c4115841a0742055c1150156061405581e91c4e0dcc2ce84ff1c620e741b3838706720d6c1a18c331e8e001c662800b00050e7638d871f1e8e33141a184f3073a30ca279c16b086f0104060844a873b001c005865886870cfc1ad870083d302ac5a68b4f09fe0e7471841858b3a07a40c284ff027210dc0c18ba517423b5c1b980090faa1b1c35c870d0256049c18c83430b021de221bc579030610dc27981830eda07ec3b3875f8ae63a8221bc009000a208c630833b0896104c3d8418583d213fc0c181390bc21d8c5d28ba11dae0dcc004875f0d8e1d6c3ea86b90e1a0da419f839b0256049c18c84a902a20d0c23e84370eb2144c36787ab0a9e13640c24763830615943c48eec83d313fc2b281830b3a15cc42581e91d5a07843b1800518d60d840b58321029a010428a83ed0496177a0f4c1830fde0d3c0ac8339070e0e4c1ca81e906ce1c943ad8667000a05ec190831f032a111424c814b09fa05ac569484b8aca3c245e48bc7073b0e743f7423182fa1a240e7422d84620bb411647d784da3d92380c49d1865045628081148d930d3c18f4115822a02ac2b88e08874b1f5c18c41158156060c08a8373001213fc280884b16c62d8436387d50d721c340958127063210dc1a186d70d9e3d3426c836706d2149c1cd84a908fa1c043664343886e08ec1b9818302fa05ec14282b1074a06a438d86c906ce0da41a184a908fa1ac2425c00906e621242b8818302f605f4004837316ca0e943ea871b0ee1212636b82b71e9a0c543b8c77106cd045605581150ae21f6a418c4ff1cc905ce0b985de8fb713fc2808e74822b045405585710fb520b61a78339070e3e9c18f4823869e0d6c63047db8a0239a45b38b69073b0d3c19c84c1072620e208ac18301560cec3f7835b022a1b5c2808cd11062203461e411582f615c4086ce69033633d2055c10d073a04542c280ab09fe1f6a3a8c7510d2d1f6e6cc85651b421f661ea87a5877a1cdc399871f1e8e0d9c3b883128eaf3e5c1e046878fae0c52086c10d01560e7408a85851b2d0fde0b482170299045608a80ab021a0dcc1ce8d970ef615cc709439d873a0ffc055811507ee1f6c6cc84690fb20da439087251eb6199c0bf85b1032a07440a7821b1c290fee0058cc087ef0e741fa810d01560cf419d8387067e0d6c1b3871b1e8e16c41fb87190ae6384c24e8c2c87ef0fd419e838706ce1c6c7a3833b06b60cfc6cb849d182d0e76055810d07fe0dcc71183f5067a0e1c2b98e131b2e16c438c420786d62f5c1df410d822a043405582070ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x1934324830105f62f3c2b98b8303f207842d585a5144100c62d18892805f00a4141856b17a900a621c842b01f20dcc014802f09f213bc14186b302b20e142f0864b09d20c1417d8193010a27940c185170ada11c40188b4e81f300a418286b3005e10ac0ac85e108720a0c27784e905f60bcc5cc8b430ada15bc2388b9316ea09e40c9846704de060c4f040298c9a193c28883050a1e1acc1ad8301005e05d4215815102b210e407c8acf168600140c181270d721d6c79f802881f31934359842b09f213bc1418159070a10e4325837301f22494042c02f060a1acc21c842b06e6180c04284f909de0a0c0ac838501f2178c2f084e905f6064c164856708e10216327864d0a1e0cfc288815116aa2414272402f8856168c042802f020a0a9c301850116d90a9e27c84ef05061acc0ac838508720dcc07c864d0c962492082c6b302b214045af402f810a168c21584f909de0a0c3598159070a193c326850f06b614442f084390c9613d4274802f17322e5c2b6860308e20fcc5c98467150e2ab45588aa10a3e15fc4f58105143900be21c86b302b2193c326850f0a22054419f84f909de0a0c1c2842b0b4602142f0864b09d20dcc153802f16de2db42b6860308e200c45b442a789f213bc14186b302b20e14327864d0a1e0d6c2f084390c9613a456f8adb0ada180c2388ad50063119c543402f86e6001c24e800f0e161c3433a871f006200bc438864f0c9a192c5458a8f048a11041d481b70baa08bc23d878e810b10ac2b386b30b4615a434e856309f213bc1418159070a178421c864b09d211c40428467124e2f2c07c84a50bc628d2042c6b30b4615a434e856309f213bc1418159070a10e404283b5054e0dcc37a8b5f04162dd2042c5690bc20212215c5e108720a0c32684ef09d219cc2388bc508ce10cc2d1883b0ad22e0c34e856317a210ac2a98a3f054e16842e7483b88720a0c5e2846709de178427484710d6605645ca864b0c9213d45e783f307aa2a8c55085e5122e297a219c43905062f1423384ef0bc213a423886b302b22e54327864d0a1e0d6c56b80070a22054432584f516a224a435e86d7025210cc5e783f307aa2a842be8a9e8867193c2f086490ad210cc41d8546925310e42338f4d06d60e1c0ff4673850615b45e8850116d6168c339856706020bec2ba81f88ce7159c17d8305050615b45e8850116d6168c0c9864d0c9224b433989d70b3e2752339c4390bc213bc274892d122e24a423a867308da2842496c283179e2d440f08575170524a61418b2c924f0a0c5e283731725152e1b583870a960cf2492c59f151d2486139817e923f00143b648d18412073244cc3e90645145e14188d0887322644498b9f08722b4400885a316960014327864d0a2205441418bb70306145a44cc64f0c92151c1418bb71126193c32685110b4605640a38b4b171e060c44c487f8c9a192443f491d94d2031c489491b84de1a5a48bc2fb05e609f248ac46d04e63e1a44fc283113e2f521dac64b01f22a1c2f283b48593193c32582c8920b0a0c0c18bce91ff11a41df48eb80120c5246fc68d0dbd23761ea831691ab3d6c0e647998f320da2468cbd103062d5a2bdc57b00d9026e4af894f0136202a467c5e312d119ce14188a504e619cc59648af8c121ac2456c1950a8d229e1b68351113d2296141830506020bec1798bd503062d62451c59d0c5d227e5e183731739227608982930bf1152e1fa83c0805300a4327864902f6152c1b5489b80120c6243bcf8506cd1a160af813285070a0c1bbc33f06ed0a0e327864b05060e0429942838c9e193432584f909ea1444287815110ee1a141b18171050614d41b681811136139459e85031691226e3428b8d0a062d7a43bc28306da1934327851110ee224c0a385a30a1e0d6c325889b16862b3c002889d0ed9226e326864f0a22224c2d1850f06b60544325889b113b060429a489b90ee06542728acb000e05ec18a8f470d9d139600484e4913300243b6489780123d4244ac6f11ebd20fe41f8366912721dc18282f3034921ee43d8554912309bc7c7488f81da01b2259c4b302fd223620686d491171bbc0e843bb87aa0eea443c3dd0db91c1638286d6910b119c1e04029805205f243fc4230b8d21f6233875690f711ec3da48799e7e05fa43bc64f0c92151a438c0f90bc60da208bc1170dc21b7c33681d300f60b8c05f486d85a2042a226c44d088a0cd2435c1950f8521a6165822a90cb06040ed823090c70f743d7486183f6053242ecf8902f9215e0b0814c905f0654416c1fb0d2d07162b881c48c730e1c0e14313854206e418441c58a020c4c0e28639015620b40b081710fb639a46218373000e21242b9817f1cb609b46d7482d815620b42ac85a310aa05340d1856510b920b63ed8e6910d20dcc0bd86cf1092136400385271886153c432481b80161ec231cc313038a02ac27f863902c2215c3ed4639826606040bd86d71e9a20b45d18ba70c7239d23eccb27164a0c223d2c1a31f6518e60ad8133026a052c0a682a10346091c184431389fe14040e2886d0c7202ac3d28313103615640b085a30346053409a8133048e0a84184857316f10c4e05587d9015621ac73285651cf20f54189836908d236aa3d2c0ab0aca15cc3d2882f0ab205842d181a3029a217609a8133048e0a84184811d09e2) (ReplayFast.packedGroup 6 0x43c2ce85d50f0e1e4c7ee869b035606dc471890f0a7e18b417041178c02205c08b85ff0df51d262cb890a8df7042408d811f0f821bec570802d0056240428688d68df7047c08e86fb0a1a00ea37dc11f023a00f2302c04300562b8208bc4f709d60bfc1788117081718f42b285de822f046408d88c7102e042408e85bd0b7623a405980970c6a2c2a084c4eb05e21784084863d022e16f42dd840b04e6046408e80b309e20be42f0862512c229a45308a2701422c0c30185d9160d102e2f084eb05e218f42ce84f105f2189408c810f023a117c23584650f1e1fe418286430c0a03244b6809b12be10d436f86fb081518163218119023a02cc08f810f023622ec3df88e711ea025c11b82b9086a102c58187491702181415d86a90db601d405e478f8232046c4bd4117821213c417c85e10c4a046408d81170f1e25ee06680cb0bce23323c7c5e109d60bc431e859d023e046c4b7878f12da03243df83a9073e23e429e88f08f1f1e3c3fc4975823e04643e381b712c525be08c811b12ca032447d43058232046c182496d823e04643e383a9073e258c29e895a8ff3046408d811d0ff20324405478f88ca117c087878e84d7047c087811b023a23dc48989110f821ffc487826304d6190c1228441036e0ea434d87930eea174c3018554822f178427582f1021218f42ce84f105f21894139811692ab244406389909297047c08d87c111120e7c487853d120d237e063848f1325205e08c811b023a205c06387fe8f1f1914122844111be175208bc11f0232043c08d811d12c21f7c53488f71102299c321848f048a11042ea878f0f2211ec4448a650a7a296c25b839f0eb1042627882f90bc2189408f8119023604741708641127224dc4b087df14d223dc44084b9091e252c0db81b3035629944de81090a12142c2a08a67149a296c220802d074e017c08b494b823623dc27882f90bc21894534848f052e04644b084b905820474440811f0fbe1904087894b0d361ee4395895514ca167c5338507149a0e9c21f86b092ab043c34d8775023e22243ef494b8232258425c811d1102047c3ef8641021e090412289bd14ce142453283a90a1a08bc5268773087e1d6249ec07b0cda1942412c097046e209408049398232046c2f485e506ed24de08c811b0bc60c161828966926b0ce419e833f07ea20b2499c35b0f0924c62b2863c925f060c0be43ad86760eb419e492d9eee04aa2bdc57b02fd1746452846b0ba124a6392836a924f1bac39b81cf077e076c1e580928997132c31e434d869a0c82492c3e106410d961df83650bd9247e1a78512922f100c7b544d38c06134a482c119023a02bc57f44a183a6055216bc2d705b2128403b48ad852e183a453c24f048e053225dc18f026d12460f681348507124425d8282914b11ac1e0489f86b60ce2449c0170716200a444c1b7075208ba043c245088202f4043807a90ff0dbc1b886de90e309142e9483f802a002c61f483b88d60efa41cc47708ea12f4444418983120634140482d877a1fd67ba83168e47087c0a7471d88020ef2342c15f10aa04d4342870b829a0b2c12380288497092c0a6444786720cf422384288deb0b54265810a8d670584126814c8d3b13bc2ff467b898e0b3e167863c898b1314436467588ce081a339c8870c1d19c6233864e8caf05ac0a5464f86d62f5c1e041bf837e0a6c140464d823e04740af803a8c97046c08e8f9c8c9314d429b82a50b9f127c31145a380220074620457f898a041a2a9c37306cd00e600480388a3f16e40f4451b8b7e07a206fc48f07ba1a2c308827301bd145e26182cf0b8a18f227ec2a90a62189227cc44708aa02c227ac62509df159431344ed81ca022a274c4230679128625080ba89cb0e0418f44a58ab610e416985448873156c2a4443389da039c1f28251812602341288fa288570e0c189c55b0a6d00a60148312878700a441c42438052090a184c02909f90a06014830884ff09fc1758280876b060c48f405380a600fa1bbc91d13250c1606488fc82b309bc416410993f227ec2f189f6820b1bc40e7402f801219c418b40298d663dfc01481591efe00a40828b9d06ee0c140148f7f16e600bc0848b0d08721acc327864d0c921444287835b02a22b8c24e800f0e161b042808be310fe07ec4568144860b0ddc7bf8029020a2e742d188a51efe00a4327864d0a22168c0a884e516b50c0625c82c10fe90bee160863085e70f5439142c99fba18c20acc159113d07fe4818979018e2942084c10900523dfc59c8afd002603b40ff42a7916a24d4065892e83ff10e401780290d66193c324854703fe06541c3806d1f061b4438e817b06ce06041b688a70cad0a0e1e18472821313bc27481091efa192c32482fb05e617fc2b982768213012c0148b39021200bc3258283054e013457e80ed1272147c4be42a7850600a459c8109005e146c28e804d15fa03b4499428380522ce4084802f0c9e192c0268afd01da26644bd8521126d09e602f805d107d042604a84e905e60422082c1590d6503e63d580858cde037a017c28300522f540178571178900c60ca867a805f00bc359828300622d441db802917aa193c32684f509de0c0417d81ff0ae615945c18bcf03f20784287815906662e541f983d5143500be141802917aa1594141803116a200bc5e8802917aa)) (q (ReplayFast.packedGroup 6 0x255a044c0e10232046c07988bb0906043c3ac86dd09c21eac345873f0576038408c811b01e622ec24187f902120be427882af0af2189c0448304857b046408d808311750abe08c811f0f8e046c45d82f909e222b44b386270b2616544ae8949047a0a3c3c383de81e7047c08d80e101921efc15e88f9075206dc08c82af05c203cc2568109068f18c43fb87b485b70be4278869c857b046408d82af05c21904079811f01c203243df84ad0ff2042408e862d0c620c142ff87b30f6e1ee42408bd30d1a0af44b785090a0e181446942bd823e046c3df810f048a11042eb87590c120e7c34d88f10356150447042af81e6047c08d80e101921efc256810909ee0bfc08782af11f214fc29e862d11c223c415e8305035601741cf8af115f6190c31a856515f2177c57a896f0b96173445742af8236038406487f9021213dc27582ff02320bc408e82af12de16f425088e70166025c585863508150abe08f811b01921efc1d481b70c8e12b43fc810f08820abc15ec11b05f213c4240847d11fa23cc15cc58d0c4d0abe3ac81178ee608ba079c11f0236038406487bf0ff2042408c82db058203cc07782bd05720b8447088e70a7e16f447c896f0752021c010802b004a198446986c5028e05145b886350e85038608c811b022e25840708a65055e0c0616082bd05c214fc4fb42af8236045c47b811912c20384532862d123a0a5c247811d11020abc5338441048a0d1c08f87df0212043c18082e1097218c43db87b90eb21a6c1cf81ab0b2f296c2a089f68603047c3ef811912c2043c29f853d13ee296c0d584b7073e1ac217dc4b905f5038608e811711020abc5338441048a0d1c08d88f7023e1f7c08c8961021e0be42788303036e0ea407b891d0c4e0c0414a828f052628444f080e1005623d44de43018232258408d82c10c0e0b8214ac1b705d219ac379829501da02ea07bc1b70882091414b830101ee03c417486f301750c0614b848f075206dc22082450d6203bc01942af868e045c08e8881023623dc08f87df0232258408484f705fe043c17c84f112220abc1208237047a26f45138a110a1216f453282e1075212e42cb86270bbe143448e859d149a123c21f83008b2f0474440811b11ee04644b0810f0af2165c2ca8a5f123a122421d8672868f045c08c89610212046c17c84f10c862b1c277891c855f045c4898911055e0474440811f0fbe043c174866b05b2293439889bd0056141c1a38a648e63045c4898911055e1cc2489c11912c2046c16082b905c216f451349118236045c47b811912c20be4278828f052e2844488891c8e630474440811f0fbe043c17482d90a1a293216cc6f3087e1e1a157c11f0fbe06cc0db89bd0a12299208bc109023e0464087811b102e045c06382890f9a0b6426784dd09aa10ec21a843f0882262c4c6897313220abc25082e10b3216ec34d81b3036e24ac285898e8b770464120850d1255166627b82ff02321ee43d6862f0b3a177c2bc85930b31128627b84eb05fe0bc42dd840a855f046408d82af056a2544203c5bd05c10b6608c8117018e047c3e68289102e046c16c892b005606cc120840705c212844c783a901c1128608f81190f9a043c29e853f130225041cf830705622afc49e4407902e090408f8119018e1f34144810f0c820ad425042d98232045c063811f0f9a205c084810f02360be42788731080e0b6411b8245047a25444c8894d0a12263c1d485bd05c212d42ce85bf131a12c431787b70eb2237c488c5950c4d12d608c80c7023e1f3414484f703ae07a446f89930af2183c25a87a88b7b13dc27582f10b7a24c40f44407822e031c08c811b080e0ac415782b51282254417081470b861d0e27582ff05e218f42b982288e83181c31344b588f62222203c117018e1cc408f81190f9a0424087811b05f213c420381ab036e25044c7850b0a8214fc4b9898105c21a741d384b50c4a18c446f8740880f045c0638731023e04643e68289102e043c0aa81d30f0e25cc203850d132116663078992880f045c0638119080e253440b811f0f9a043c398828902aa074c174878712e6142c4c7866f0d361d0c3d682f909e2244431385790b32262c24483de880f043c08b80c70e620a240aa81d3102e101c05f43df817e033c1ef8021004a1a1a488c1170512031c084811902360be418188df13260574307857d0a3a253415388f5825a064a3c3c02d017d1cc608c86470c8a263c2848990880f046408b80c705f213c4203864309ea264a203c1170232031c40b811f0f9a00b44b981db0512043c08d84fb09e20ba433780cf03fe1cc4203898a8e63046c08e83cb011d1bee20083c0894300ac0d984a1017d045e08d81170c5a244a33ec59f0c5d18b627882f909e9181e27582f10ac624c208bc1190236231c159811f0f82205c300828b022e244412284410c0e17fc31681ab036e238c29f890e8c5b18042ff82450c86046c08f87c10232231c087869b0d521cc43ba867d129619e4487853d0a7e241c47184b700be0e44281819e8c0f046c08c810909d60bc45e9862d0c7a0b8408c811b118e12e4321811f0f82043c37d890f036e0ea434d86b10f26181c2eb46fb8232046c46384b90c86047c3e0810f0c621ecc3db87b90d1a1a6c2eb81ab0c0e238c3ac8541073e241a316c6430236047c3e081090232) (ReplayFast.packedGroup 6 0x9e408c8b37010a146408e8579021215a458a826f12c2220453580f9058212e453283a90572151c3b481950ca603fc04b8696857306dc2aa40f9823623dc0428519057227842968a69091e0a5c07c42b9823623dc042851905720a4c2958a69091e03e607c8612868f06dc1d4870285b7110441e4109966e0bfc17c830305e2042215cc181023e1d8a13cc279166e047c17c84f10fbe1fb413785e5162a1fac2b4862284f32cdc17f811f05f213c418182f105b6188c084cb2308ce159c3ec408983023e4a042c085021209e2042c2f901122cac04284eb023e13c417883470bc2189415c82da868f022459b810981122cac0848b2285b70b6c2f385e30fc50b6e3f085e90fe10ae631e811f0ade158c58a8b2f04de180c3f0427981122cdc27882f90c4a0214595811f0fbe1fac1378603162a15a4597410982120b6a042c089010a09e4591836d1656047c08d82f906060dcc58d80570302064c18f8ae700ba05ec36887150572192c58a42b995ce017c02c805d067e0d3c59083310a060fd4589890502c2028443a4279823602245958085023e13ec27882790302060c587805715ce2c8c1c2805f02660d9c3908f6f02c20bfc17c830305e22c4c2818b210a020d3c3f78b3306420fd420c83cb077a1f6213cc089010a2c8c13c8ae6845f05c409941178bb2143a071c5d90a210216044808501c62cac59181098c6a071459940e385b60212070c0e10bce17944ca40e1919e2582042c11901122cdc59580850c062cbc27582f1057204640448b37165602143018b2f09d60bc41ef40858232022459b84f105f2189404280e11326259c2f48289133e038c1348119023e045c3e940e3823a046440e8237048a254c2de899c810b022408c811f05f213c40428625166e038c1a3899312ce1f4c2f4899f0a7e04241178946868f04640428089166e2cac27582f10c062cbc1a383df92c2178c0798968868f13ac08c82f10573179c2f2899501e7158c31e40e392c6263c2f38998810b046407182db010a14fc2a18982810b0b6c0718119010a24fc29e8942810b0b6c07180e10112046408d82f909e204740428109133203cc3134109823214f43168986810b18d408c8ac109ee0bfc08f810f023a123c14b85650bbe042429e895b10221f2c042898482130a5c247811f0232043c08e881912c61f3c4cb8085856206ac122808505d1038e04480e305b6047c08c81090a7e2b9c15c87d300c2251a15cc2f909e213ba084c4f105f20464084899881c718042ff808909ee0bfc31a85650bbe2b9c08c808901c22b0408f82b901c61f1c4b180610a7e24ea15cc11f02321f344c7853f060d038e14b848f0232043c08e84a901c60ae41cf83df0a7e20141a3894487bf0a5c2478119021e047440c8997068f11042fc42b9823e04643e2853f0f9d038e14b811f0232043c08e82b100c21f443dd824501c619bc0cc82e881c3022408c811b023e22ec46387bd01c2232431688cd0bce2cdc2ff853f0a7a0ae2070c11b0232038431688cc857322dc460822f80c22b9a084c62702360474079c58f0b1a023a070c54f0232046c46388bb01122cac27b82ff0c02179c28e8b37116a17fc31a85730aca177c59788cb0afa22e436c85108113047c08c811b0212038404480cd01961ef407988c9036e0ea411782b905c20ad41a342b9845e046c0708089019a047c08c80cb0f7a03cc46483a90c8e043c17c84f1057a22243b98759090211f446682b911850af608d8119023a1fcc21a8441118a1284465422f8236038404480cb019a046417c84f1045e0a2c14288cd1172163c313422f8112038406680cb0232046c25582e1095223042a188b7056204743f984a7118a12844658245023e1ef407988c9022f0ea40db810f0cf103ce07080890196033408c811b01e612ac25482e10a7a2302079c0e101120334065811701e6046408d862d119a0a2c2408643023e1ef408e87f3021213dc17f810f0eb213843d582bb0c1e15e411788bd005a0af446585090bbe010c57086350bfd0af608c811d02361fcc12280be845f045c08c811b023e1ef408e87f30a0e142c46588b3048a00ac05f41178232047408d87f3087e110445e8507119503ce044811901c20334065811b0c5a23341458643023e1ef408e87f30212043c268839f074e230445e853d0a82141c17088b711960ad40d5824507b502260708109023e0464087811b05f213c43fc80f311761f1c205808912de091408b84d107520e7c4b1895b0a7a150427a82e112760c1415f81ab052e0f6a08bc0e10ff202244b78441048a102c08c811b01e622ec241811f0f8e043c11782e10956138415d81170f0e18144ab802b0a16248a117c40b01c21fe4044896f0882046408d80f31176120c08783df09c2061c08f87c7057a256c117853f127606ac0308078845f0464079840b01c21fe4044896f0882046c45d8483021e0f7c3ac877312c625d41174605857602fa1efc0f302320384254895b057b14f408bc0f30232258c070811f0f8e18b444483050ee619bc15e40898816046407980e102360f7c08b8089094e12ac4af84a105c1102e08c80f302360be427886410c860b843a08966822f046407980e10ff210fc4ab850712ea04644b183df023e1f1c2868923005601f4335811687bf046408f87c7055f0ea41d389630a0e))) (q (q (ReplayFast.packedGroup 6 0x1b94059819f027208a2038c10f00ea04644b0811f0fbe04744408043041e19142208077024a046c04280f70aca03cc17082c1052a299425c80710a320e7c02f8253036227842968269091e1d643d5861284a71944336807881ef04744408043041e11043228077024a047c3ef811912c201d4087811b05f213c41298a6501ee0a5453482c10c4609e62f882e084a704644b0807502360c04021820f0c8a01dc0388125023e021428c810f0236094c34d82970f5a015c2958269091e184a129c11d1102010c10784410c8a01c4092811f0fbe04644b08075010a1464087811b036206ac4f089f7051e14bc29f826914a20b842478613074612e4443404380ee01c4092811f0fbe04744408075010a1464087891304a62b142778a650a12141c4de804300562b62129c075122601dc0388125023e1f7c08e8881023225840428519021e046c2b280f305c219042058a65036e0a5434d84d508761eb452f86130b2629a203bc071024a047444080850a320b94122823d041e284403b8595085a09a203bc11d110209141078237016613dc28f4071823a220427b857900e208dc12280b30a3e083a038c11f0fbe01c44f081b1024a04744408075021e01dc26e84d508820314107866f12260ba203bc2f909e215e403b8a690c46047c3ef807113c20474440807509ee046408d8253149a09e4246848903fe297c18d857107e509e608f87df023a220403889e104a629340d881250232258403a810f018a10f4356866f0056074c4de80bb0a1a03bc107864505d101de08f87df00e227840d8811d110204644b08075091e01dc1078441048a1b0c07782d680ef047c3ef807113c206c413c8a650c86049408e888100ea043c48985090a0e26f4526824105b20ba2038c125023e1f7c08e88810232258403a8085051e09a4321848f052e0b8c0d981b7137a2994284852f041e294422083a300ee01c435680f103a602ea14bc28f04d2047c3ef811912c2021413c8a650a5e29441d182970cda01e402e805f0b2d0a5e08f87df010a0a3c134827914ca14bc52881250d5e033a13cc48f0c86049408f87df023a220408c896100ea021428c810f023603dc1d4820f1226109c3b9877508f619ac34d8279046e26f4059850d0b7a2934170843f09721b82147c125010a14b42988a6514a2123414786af00ed0a3e08f87df075206dc0428519025b11ec2aa4125823e1f7c08e8881010a0be427882df05260a3c14b89e1142229a42968a65025a00ac09289bd0af21b642b98622825b047c3ef83a9010a146403e866b0ee61552092c9e11422047c3ef811d110200ac0128021137a198409686bd024a163c5a9445b8c260e8c44344258236047c3e088f700ea02140d881b711b614b418143778a5624da185c07506ee02142b285790a32046408d811d01e60b841858119023622ec16084ad060a24dc24084250c150dde04285650af201d428c81190236032c06680f305c217a425582b506ee2334145860d084b0b243d04377823a046c185c5930b2a023a0f3c119023601d42b280f305c2231c15988170af2043c131893904e21654472823d0f5e25ac0f343038232046c48780c7131d09e6015807c81e713ac17880f2841f01d41078a6684d301d408c811b06ed084615a862e841f046408d8954816701d408c811b144e253c06488e680eb02cc2b5807481fb078410783bc80eb02cc2b882ff09ee021405985650bbe2ccc17c830305e21f6421284e515fe100c03a80fd16360e1413c40fd8232046c0598b230aca2cbc56084f709e20474185826907e62a044508a9b1312297454c890906de110414486fe80eb0bc417c811902360bfc18187d9084a139457f8b33080613dc04280b30aca177c5918b2f1582047c278811d06da0e043ab8b1b07e6116c230826915361fa44c48a5d121222842e685cb05660a2407e807100ea0842272c119023a02ba212c4f709d6109408d808501661594278811d070a216a1efc55b0a1d0e161a784e484f313fc590426985fe0be418182f107aa15c43ec41098ab603e42f88532816702cc04284eb05e20424130c63d01f104260848b370166098408c811f0ade2c5413789610fbe0174573426193ee09bc2b78b14821302cc59b84eb05e2042431e82ff05f20c0c178856d0fb2119c5914109810a03e62ad854681670be427880b301f2188c0848b3704f20e141ef85e90bca13dc17f8261156215bc2ef426185f213c405980f90c46042459b8279070a0f7c2f4811d0bca22a413082691582021428c810f048a102c55684ef836e0ea432f82b88817156c04243df84c209a404284f705fe043c08e856f0bbe0f7c2f388ab156609142ad8aaf036e1f9a1efc11902362b04042810f023a2ad44588919133e2aec24184ad088214642ad8347157104261c280b301f20be42788623021229d42b78b2f09ee0bfc59985df14e615f450985a703aa28aa084cb37016603e417c84f10c4609e427b82ff07be2ccc2ef862b0816178c084440b82362b040428519021e047453488fd110629c42418441068e156c53643df8ade0e1659b8b1504de02cc07c8085162a2cbc0ca817f0daa3d6c0e78f5f03b612ec58740b382322cdc27582ff023e0be418182f1023a18f42a18ae70ade2c54137856d0b82170c3ec833d01661974590840115fd04262cf8a6681f3) (ReplayFast.packedGroup 6 0x1f0400f81b3036e235c18180c5010a010c00f8075023623dc08f87c1036e0c0c02f842504d206c446d852f1206122c1d181b311ae06ac47182e305ce0464463811d0ffe146408782f1088201dc05e8095012e03c447487590df21eac20281d511c901de021801f084a09a408d811f0f8206c446d808500ea23dc0db83030a5e240c24583a305be0b9c08c88c70a32043c34a81d307ba1b7c30884b700f2241a039c0ed01ea1adc05e405f8236047c3e081b311ae04743ff802d0a16240200fc1190236010c463811d0ffe23dc03a801f00e603b404382dd050a239403b820f088202ec08d804300e60464463811f0f820174471805f120e150c47b807505c2026407a82b305921a4a043c119023601d4021801f00e6231c08f87c100ba238c02f89070a860b84320809901ea03b447b82b3023a1ffc27b82ff021e021c063820f019e1aa40aa8fdd03a618bc05e859d0876177c2c9890a818f11041228238810f026408d80430232231c08f87c100e601d407a801f11ee0acc08e87ff021e00ac01688d7120214341078645048a1aa40aa8fdd0d1a021c31882788133046c0218119118e01d400f88f7056604743ff810f05f213c404c4073803e046c02188f700ea046446382b3023a1ffc08782f909e201cc04cc5e104c6188c2bc80f305c219040f3820f08820914237815480e7046c02188f700ea097c08e811b00861ffc00f811f0f8201cc01588d7005a2404286820f048a191447b8119118e0acc08782e902aa1ad434680870be2046c02188f70232231c159811d0ffe01d417f810f05e20b842b584b90ae604044128095045623a2043c11d0236010c3ff88d712021434107824508820be427886230af2175a039c01f018e046c02188f70232231c159811f0f8213dc17f810f00f619ac0398087041e177c06781d70aca2394563828505d1021e08d811f00861f04063807b0cd623dc08c88c7056604743ff82ff021e0bc43228245010e0ba404a8097050a23a447281d5045501ce08d811f00861f04063807b0cfe3f7433588f70232231c159811d0ffe01d42ce8073041e021c04b809901e223a4486862f0b8a0b82039c01f0236010c47b8119118e0acc08780cf01be0ba4142807281bf046c03a81190c8209e456340cf823a046c02187ff047a01ce03b88e4803f031c08d804311ee01d408c88c70566047c3e08269019e1334245848703fe242c06f801f05c217fc039812500f619fc0708fdd1145049608e811b0ffe047c3e0802d004a0084480868701ef0c6c5cd40e181be046c02188f704d20a2c3218119118e0acc08e87ff010a146427b82ff021e1a0433583dd05d2183412285790bbe083a039c04302360464463811f0f82017c483805d11c601d400f82e101be031c47b80850a32150417d887b0605007e08d81190086231c08f87c101c2241c00f805d0a86238a00fc043023603844838269019e121c485811900ea122c0ff84cd11ee0a2c32180c7118e0acc08e87ff023e1f04087882511d216f410782450ca20ba433686b500f6040400f802d01322404486833300e5038608d804304d2033c08c84cd11ee0a2c32180c7118e0acc08e87ff023e1f04087805f104a23a42de820f048a094a06fc11b008623dc1398074819f046c02188f704d20a2c32180c70232231c159811d0ffe047c3e08075021e033c2f282e100f2241c02f84b7104a0b6c47485bd041d01e62f084eb05e2046408d807504d2010c47b85e505c218f42ce80790b6a09aa067c11b008623dc1458643018e046446382b3023a1ffc03a80850a3213dc17f810f0c221e843d587ad1fba1a6c11b8245047a23a410788e50b7a0b8425c862f0eb2167421d87490bbd031e08d804311ee046446382b3023a1ffc08f87c100ea021428c810f09be135c1d183a9073e07fc18189070a5e14ac13480db00f218443d6869b0482091446b80c58a12083a03cc0750232046c2f280718a7a0b82021c075008601e4062826700e1031608f811900ea010c06380850236191c3218303132614ac296805680f3047c08c80750086031c3e681ab036e2504181853f023e046403a8043018e1f340db8303010a046c0d882a70a5e25e429688df04d20a2428c80e102ba1eac33780ce80e3046403a8043018e0a2440b810f02360be42788071099e135421a843b088210fc4c6898b041e25cc25085bb05c21a6c2cc85e11272164c3114071823201d402180c7102e021428c811b00e208dc122823d12a2083c4a685bd05c201dc13488df127205743d58079096226342df840b096a0c0a03cc11f023201d402180c70f9a043c3ac83a908160c0a03bc4f705f213c40eb85950ad6188a038c11f023201d402180c70f9a0a240428519021e046c328869b0f5e11ec3d6868b00e201dc03c86b111be12340ff852b09de0c0a03cc0750086031c08c811f0f9a0a240428519099a1554181807904d21844070853d0a7e0c1c4c04079823201d402180c7010a046c29680c5054d01de087804305121ebc03886510cda047c08c8075018e01e43e64071823e046403a8043018e1f3414480850a32046c1d183a903fe0c0c29580df04d1010e03a82ff023e0464087811b05e204744b088810fbe049403b8043041e191422080f70aca03cc17082c109720a54532807114b615044fb8563035601742b48651104a)) (q (ReplayFast.packedGroup 6 0x10c32280cb023e1ef408e87f3048a00cc1538441010a146401688cd0a5a0d1c4644033850e06c434d402d808601d400f80210196046408e811b019a1fcc1228441023e1ef432280850a32043c14586110d361eac0db81b10eb2232415383a30a5e22fa015c04300ea007c01080cb0232047408d80cd0fe60914220811f0f7a19140428519021e17a425582b500562334240828b0c221eac3d687590d360e8c1d481b1117e232429782a68057008415a801f095617a402180750196046408e811b019a1fcc122811f0f7a1914042810f005611fc45f852b0a62232415381b7050e0f6a015c08500ea007c01080cb019a009415a84ab0bd2010c08c811d02361fcc2208645021e1b6c7ee867c804b046c08f81190f7a0e8c1d488bf0a562322010c0430c8a007c03a811f0232043c08d87f90882091401985650042032424187c701e60b84255807d003e046408d80750066159401080c901e60b84255811f0f8e120c2bc80430ff21104322810f004a0e8c3ac879100e5009600f80750042032408c811b010a00cc2b280f305c212ac24180430ff2091422086450a322564012802b0a5e1aac153402b8232047c3e3810f12c60ea403c40258232255c08f87c708821914015807712450086019856500ea007c3fc811f02361efc02f802d004a0084476807108fe11f422f88ef0d0e03dc4794071803e01d408c811b1176047c3df87f9010a00cc2b280f305c20b042568579008609142208645021e01c403d87910f261d6434d83a3075223bc47c852f0a56036a03dc44100e7167c43840718236047c3df8075003e1fe402f802d11da00ac46981b70a1623e202fc119023601d404280330aca03cc170801f117612b408f87bf0af2010c3fc82450882191428c810f00e201ec47c805f05be06c446c852f0a5a23bc22d830480bf046c08787f9023e1efc08c88bb095a01ec47c82c100e60e8c02f837711dd01ee0db83a900e501c603a80330aca007c22f845d0ace2f32019c11b003e01d401980c90ff20be42788087090211fc23e845d060a23cc311809b010a01d400f80330192046c08f87bf00e223e41d481b700861fe412284410a3201ec07680bd025a1a6204dc11b11de047c3df802d004a00844768687063615c45c8407b823e046c3df83a9036e01ec3358773084d021e08f811b003e01d401980c90f7e01c447c84ad00861fe42208645010a1464087834680e3046c00f80750066032425680430ff211043228085021e02cc03888d3010e138415d811f02361efc3fc8245088202fc016850b11d9021e00f80750066032408d811f0f7e010c3fc82450c8a021408c83a3073e23bc478852f11b214f40d882e10582021c02f4071810a01d400f80c90166047c08d87bf095a010c3fc82450882191408c810f01360e8c1cf88ef11e214ac18280b90bc601c205cc0c90236047c3df810f0ff212b4059809b074623bc29583050a5e036c01581b30a32017c30880ef0f4e074c05e40b38236120423f83050a5623ba04dc02b036601ce03984e1030e01ea02fc11f02361efc28c810f09ae0e8c477852f0a56036c182869b0f5a1842019c119023e1f1c03a80850236017c4ba81b103560a9c49d852f12b20e8c29f803280bf007c08c811b1176120c08f87c7008601d43fc82450c8a021428c810f00be0b84043803307460ea41cf895912c6256c297852b0a820a9c182893b0526184415f8862806701d400f811902360b8404384ab1176120c02187f908821914042851909ee13ac17f810f05f213c4178811d0eb21eac0ae83050c4615ac2b985710066025411584290135021e17c84f10bc2188c49b40778232047c3e3810f0a1601da03ec02d074e01e630284e080bf007c08c811b1176120c08f87c7008601d43fc84410c8a021428c810f00be156c03bc34712c5017e03a801f010a0464268851900be15542ad896280bf0464232811b1176120c28c82f909e21dac1ee815d060a17c43114043803e01d40428519023e0464087811b023a010c064848301961f1c405896500be14342848957055e258c21f8647084e1dcc16c8759046e12ac20380b280bf007c03a804301920464065892300ea007c02180cb023a0464064880b023e1f1c01581b312ca021428c82af00fa046408f87c7055e0474405802b03660904341866b03a61dcc2aa89630a0e01e44ab4043803e01d40428519023e046c03b804300be1fe43df80b9010e0ea41d388f90a0e23b2043c11f02361efc469802b0366021c03d40b9823e046c3df88d30056090408c88bb0a3203b42ad88f9084e1dcc37980b88133108c19d4087823e046c3df88d3005606cc12086830cd6074c3b9855511f2141c4768079887e02fa02fc01f00be167403a80850232046c06680791166021c2ad88c8810f046408e811b00ea007c06687f3023e1ef401580850a32109c3b487731fba021c15e82e10bd20842043c6f3048202fa021c075003e01dc04285190086143404c811f02361fe43df88f9010e23b204cc01f00ea021428c811f0232046c08e80cd0f7a1fcc46488bd010f06dc1d48427005a1dcc335807c80f3007c03a8119023612ac25382e10942231203bc119023625bc06688ca80bf007c27b82ff0616177a021c11b0086142447d4043803e01d408c811b019a1424465401f80ea047c08d804311ee) (q (ReplayFast.packedGroup 6 0x17c60ca84388bd311a413687190f2e3daa265c0190995179e003878a8bcb03b406a45e38cc200c22edc01900263362103c3d5040d12d600c84b48973006425c40318dde1b5c018445b801a213431f8227078a3d6c22d4207840e24d22ecc3d50859175e23385d38cca089c392879a8b9b0dbc358429387aa0a4a0b2c16512ed172e13787888b8b063c32484ba8b83119c1378f868b7f06043b644d583c213522dec3d5018916ee0bf85b5827e07422d3c00f057511fe23f85928b33005413784d28b2f199c23c45958016312a2c9c3d50fea0e8a2c7c4691d0d081e2338387040d16360a98c2881b303642e9455584e63e3229fc271022a004c3b3453d9e3e140473f44d7841a135a04fc09f01a914ae00980ed0a5618fa298c1830eb914be2d585ee8a5b0d5c2ed850e89eb006410484f489a3060c172826d0dae1344365444d802603b4226863e8a571a44054451f88ce09bc3cc451d8026146e20182268483100c12081148a13383c2b18e0c8a0f0e1c27444fd8bf620ea27dc5410a2513de236836889eb09c43c444ef8dae3e32272c5011cb11386384811489bf21540b081350e1604ca04ec0d5013a074226ec3731085135e69c82091b69022604487988073060401c430b802a0c2a26ac3d50355085e13684690ef60fd419e83870e3221ac7c3410583c204142164167842e059a269cf891f1913460a18660806309b401844cf83ce3042266c0150cc9132e1048806897309b425ac2090f1112b637784f289570f2c18b437b88da2582153c37b054d1286243831a892b066c247c18302f512362a98f491095122e35f86f10361121e1b9829689070db447544818026198223fc33f0f090d6600c843a86330d640e8419385de064a067c0cf063111f60c0878088f311a423c447b88d2199423cc73d0e4a1e8a23bc309083b1074237c395067911961ea843a811f076c06b83b9011e02dc052445f841239da185c661061511761b9882083cf079c079445b81aa02840e8444d8d460352220c785001a0d6c623443f83f6214a21ec0ed0d4110ee332842d8e7a1c4c149442980261992208c35708220cea107c411041d109e2348f4a884b0dcc1d3441387160b9c494440b8e0e0cac1b5440788021c1a202c26d05c60fe63448f5e87e709bc0bf43db84da21721d4c3d501710e9e2348f9707470f5447f4329865e0ca4416439f9ec6073a0abc6cd02ae0fe43ba4377832a195a1acc0d50d4a1bba1aac26d0455067e330819e8693060c74443478a0638021a1c5031c1100c6018817e8637060c35e86d70eaa3d4a185c6d7103d0c1e0ca8032860b005c00e8cd0820b09b408243039baa09b47544301802e198217fc20903a10bee200801b044d0ba61368f5f0d1224ba173c0170cc90b960c182e384da05f2170c16b05a90b7e13682db82d60534417814a85b300441a0834882ab0f540aa42d78802089a16ac22502990b261ea803885831bc43cf42bd8036100408c4187830e0c5a15dc46901650ae62348f56856b100439742b384e62172157c21d04210a9e1c1830885471af414bc2b71e9a1dc447541e7913e05ac0a5814d00ea079a14ac2b71ee20a4e42f8316851f106c19d428b87ea03ca143c3730f610a160fc82a3011909e606b80d284d71bbc7af426980361982133c4691f35098e23384d284bf1c7400383410fe9094e30185ec848b1bb435c42419ed20ef2017c341005d08f62818d068473140c68042378a063302115c767039d08460b5814c841f0d6419d416782ce05320ffc3e501ce024a0dec1bd0101079e199834283af103c1ab833a83ab09b40bf41d389fe33b20dcc12911aa1aea0dbc19103160a020d9c4690f0a0efc19f87f48363078409641ab88d209b47b941a188d20da20cfc6bd0dde04b60968128830f1c3c0aecf6f0e3905560f08009077a03f43998f611e8e04ac290889a825b054443081cc824b1cf438983bd064e0c5a08fc0070cc904761aa833882370d5c209833a8233199439e8706821f11a41b5410189fe337207bc501199503d61c3889e81e70d6c19d40ef88d23d62070c0190cc9037e0f088d081b7119c4258373019f1ff438640cb84da03263b38f5e818f06542a640c583c202fe138846b1ee502f622683f28177199439e883a8173006c2008522816708541df409b8c821a7a043c48d113902161f8832080fb005c41f407b86be249203cc2d5099501de326868480eb112428d4073893e13f2038c55b0a21017e23c84e308ed010e0d0814e806708940a7402d892a188a015c1b90349009614f85f70c4500860c78132803f046408d80850a3201d400f80210196033401582e10066009426684d10952230401688cd051618443d4847b0236047c08c87bd0a7a0ae4464402d8232046c03a802b05c217c417c84f1005900ce17c84f10bc21e3c016c0f30c45009603a802104ce046408d80750086007c01080cb023a03343f98441023e1ef432280850a3200b43ba8033054e0a1c0d8802509ae120423f88cd117e14ac2aa88c8804b1eb428c8119021e046c2708611004a2332019c11b023e04643de810f006613841d183a9117e14bc46440338232046c02f402d808601d400f80210196046408e811b019a1fcc122811f0f7a1914042810f00660a9c016805f890211fc4668531117d00b603a811b0232007c01080cd021e) (ReplayFast.packedGroup 6 0xaf400d8401022209a433280b903661b5c38b83d518f209b41a08331070e05fc31a80c683670af400d84010172089c1ea846b1e550446010808f042207ec13484ac813b0b7c047c0210a06023c04e81b3000e140c088817109fe31220d9c009034313fc707409d811e008428186ab057a3a12047c021011e001c281809d034205c408841a1988217ec2034111826a04cc0ed8181016f09b40e786eb1e7e0b8a04ec5030012100470384070b6609b439b872f1c163cfc1c385f102fd023e2b1808e812f076c05b8090811f008415e83a90db1008604a83b70042025c0478009000e0274225811104ba0902088cc3715ba137a04ec08f000e002404b8021013a100c10687290d7215940d98077022238d204ece3700ee31c2047c097004202541db809d011e068422586a904bb100c1068729042e159463e41a1811e025c04e81e703410906088821718f10686201820d0a561aa40888bf8811f025c04e8021012a0edc047844b03421594120408f813a097400980ed0852198431f842d0dde1a441e5826d089a00d404781ce84bb027404b802104ba00340d080771996122c690425d842e19942ec8f28848309b410b845b08d63cb20d0c21718f5027604b809d080608342958729034215943bd8f048367044463741a19a0a04461ea8240813b025c010826d1e0611a422d82df18e1025e0108095038e08b404b809d0222100c10687290a0215940d94111800e00240e38095045a044434481f71c1d04460e3820904da15941db827f00be289c23584691e590276010809d022209b40d08403041a14ac336846919a906ce0e383b704fe017c743826d08d2289a088c4b904da3a14234845b1266312204fcf430f91027604b8021013e100c10687290aca12e473e40978042025c1ea809d02220024003824103661cf437884f3041217ec70741b387aa0e8c1de828b18f5044604e809707aa00840d9824109723a1204ec09707aa00840888009000e090473d8e3718e2082404e4111812e0f540108241013f12e473d40978042097404b80070222140404f8e8282233a5c0888f288343006430340978342181c00c80971d0509760108f150a0239e20d3c5fb0745068625c8e9681e3052c0a680a1832a10fa010c56b004102760b8813303021d7204bc0190881008621e8021042e008421e809d01e2025c2b180a0812f10f401080f1013a11a42ce83a30e6e1cf479f871f0de2025c003836b070e227c3a78c38812f0e8c39e86f104e20bfc04b40a181423a64088c2090bd10286234827101420c440d087210d463d6c7b780d50cf20742050c0a1017e099c39481db06e6082434940f188fe158c07884b91d310276088856301390446004847e813b002404e83d1079a03c45ed8bd91d32006410484b509960464330826504ba07741fa83fd0d7a1b140798c8b02a61f240a281a70b9a03ba078c46904e212d422d809f9266311a04ec469077e0aec39b873d00320f14378809d1d31008621e859d09aa117c09c809f000e1ae404b85630041025e234827107aa0e8c1d38365014202fc3508733061e190c2be8729022203c404b84430a0a21fa04fc45f08d2027c23483d507460aec39b873d001a0f14378809d0d71117e2de856300420f5421283a30e7a1bc422f81d1039a09c40ed86b709763c4a22fc0950412117c73e86e11c0900860038e351e2e31bc1388171026600840c086831e1d16f623485630dda0f541d182bb0e6e1cf400c83c50de2027473e44d5887a11a400485bd09aa027e2b1809e8de707840d5409f9e2e09c422d8c6f02d605340fd872903a21bbc352809f0cc116f600485bd0ac61bb22dec00907aa16f415d80191cf91bb678b84f51cf11b960cd885288ef061423b410587aa041236cc4b91d0510f62b5843c8bcf076c049443d887a3c142f385631e5517e60fb88728bcf0f542f386ef0bf23a1c13681d11ebe07ec42b8e408bf3082427945e79ee20ef41fa80f30bce31f221ec563076e017c138846b038e1b6421e8411030a10742fc83d517722eec18480e7124e137c13f8f3f040238f447b892f08a217b221ec271087a0f5474182090e5207441fa86ef01e6179c63c443d84e220ec21e873d0de207441048cd48db309c478086d907aa20ec05f873d03b61bc40e881350412058473946e1817e1b7e0ed84ba8db7001c61c46d99c5e16f478046cd81da082418c443d84e211ac21e46c3858217b235cce3900ee31ca050c46b04e220ec39e86f103a2028435046b79cfa38e406f8f16813b09c404e46b187fe1ab2357c01519311ab6004882c8d03060c34046ab8036181a354c00d0c0d090613682408d3f1404781469b8cc20c6a34ccf3f1eb61d3234ac32d0cc91a4e70684bb1d211a26707887318911a160c1868388ce1a061b987988cff002433246278b6216ac31381d08cfb1404759445f88be35e233cc0a1114919ce39e88a48cdb083448b466b8c26074232fc55b0a6519760b880208ca711ac78246518a02364a326c18f1f25192e07685d08c8f07040404631832a18be31480f88c5b003c5f6462b8ab6144a313c2c10bdd184e2d685ee8c1f0db414b460d901a00c2305c5e70ddd092612482288c13001c61b46078806083431f82270d223d6c05480cd0229181600985d68bf320ec2fbcf710061122e00483d5091610b221dc00b0875)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82c69c4277858a0bdc13b43d187a2335a014c2c500510fae6d584ff1b690f466538ccf1926008466842218cca1c5c39283d1024908661108219050102461f580908dc30adc7b8829280a71a3c1b0822f02e2014a05bc0091a7a001c601822f001234f437081ed1a9a076c0c080b71a511cfe1b986a88dc3002469e800710e6300a194c3d506520eee3328124864f0024370812b064e1af47b883ba8c2b185429a403d818200f239cc005101919066e58dc91b7237546e68cab07161702258c4b10c821fea0e0c61d050106f604081bd0382052a398c41507c60c22387c373112e0da21f3c3e706410cc61a0800700220cc41b583f508b20c5c1e583c88e0f03040564393872a0e4a0dec3af0379090e104885280af137c12183f5000e002402b8c33182e30c43838c2f08020ffc2058c01186e1b5c112856b0eee09cc61c4707842e0cf46168387021e1c847b783a30ad230d2121c009000e30c460b8057186611a45f4872f0e0e0e1c1c58737185e3cfc1008217185a15cc61c8273018d015e02b8009000e30bc27f856d186d015e38783ad06760cf42b38559072a1c0c04083e501ce07fc2ba83c9114e090c7e780568e1f106c37bc4330e05102e2348f4d1ee2102a334c3690cd2094a348c26f046105b60b6813288a737c46f681c51bc500fe0b5803e888b03ac1fa80b487a30cc41dc836a837f0b140df435188a6177a166c0f30b220d4444f8445093213041668308839b0f5400483d103c20c5c216870f0de21bdc0e685a98b52161a04bc6911eb6025a01fc3610d1e012401f472787021a3a17bc2eb05ee0692141c7ef106e0d3c141424781da10042e84229837605d417681a483f3091c11482eb03f11c8e10c82210311087e391821f05a202b238ac6bd09d50a1614280908a93152416985448e1b3e7c67a42d385a618f232fc20b100d095e7b6891f04ae20cc3f7461b8c36197a14fc29f05010d7e1af83208e1709bc76f45f588360f2225fc4bf0215115e1d8830884b3115c12c85de805b17d4016429985320b1414045819eb63dbc20681cf077e16042f647058ab61512381c18503ae0c2420a846e818f17bc0bf8629018d1bfe73084ff1cad1be626185448deb359c6a481e11b191bb662484ff187d0e4e1c983088dc30024393812a89e713cc08545c78012212a2a1c6d70d4a034a24dc35b01310fe613783f902f912366f38def08ce37f2208c1831be9011e060804700750eae1128423067a0cec0a7814d0a1a150c2e34397818202ba1aec27309650c7e6108c77186231e41748c50859b0eac163c35d063d0a0e260831f07560f0a046c6d302f901be1178171008e0d6c01f406b80de03ac1c384c9075e104437a810b10da0bbc16682c70102198c06083f5008e0114045808d05060e5c0ed83cb003e126c20d84230666053c2ff804102a208bc07c806b091a1b666d686b98a0237a2246c48d1b6214046fb448d891a1a866d4853d8a02374a246c45d091901ae035853d091a1a841398ef0891b123435bce470a023822246c009091a0ef679785011d1101ae39783bd0e6a1ccc7c18f6100d613ac35082731dd101ae6618e07033601aa356cdf304de36fa350c44113ee1a8408643ed871619c200fc01f07d9126e00f849a869b007c1a6458f803e163a2d9c01f0b65090e00f8242856b007c15a42a7803e0a9a26fc01f09bd06de00f81b68313007c0c441bf803e06fa014c01f00510f0e00f83c28613007c1844281803e0a02355c3d5019d1aa61ea8f9a8d270db439c45cd8cca1c942e6836a8d130e2c1b3467988ce0da2329c4190fdd181e2ad85348be3076c11545e984b63e3a226c46d089917360338f8e8b7b24b440f45b7870e3d5a2a5c86b145913c60c0805689d70024094447586da1a1a239c00502a63d12017c3d5005d11c67af80050ecd0be61a7809885e30db43cc401f803e13ac27884710ae211cc2a5427d8e0a05ea00fc4eb09e211d400f409f801e027a00fc01f05f20bc413e454b85f20bc413b801e88e313ac17c84f105e215cc2ba847104fa007a1f7cf711e9a152a1a6c3ed06fe0d3418443ed87da0fbc18445b38086053c16882808b1f04d40df81368afb114c0f4453782c204d2282c27304de365224dc44509360c22279c2cd0162041a26ac4ad1bae194c77e44ad89063c342368dd8890711a42338de088ef0b34124445f802a198222dc1a30e45028607985b7014111466588d0b08da346a220c4410887110c234846b1dd1110e778846d1dc111066ea8dcd08ce372a21fc43f1b4a36742338d9a887f25c4236846b1c7510f621e8e8f1b5e11b473f443d887a11ac2338dac887b163c6db414984360522208c4c9020d101e1ca87e487fb156c29b85330552126c31143d187aa1ab21e6c15103710ea6235844c86af05c4248430f81d601b2098c19b061605140c081510261048e104801902450bfe25b8744813712c404d42b5882211da132c64308a1048e32a84cb0d82066c0a281230615090e1ab8242814f140471b4097814e025c0e6425d83361a5a120c29b04ed06ce19f84828223199c17140b981ae179a050c17106b6145204ec38b0569023e27f8e3e804302e40038009011e0084200809d022205840a680a110a904463bd8c308173008400d84010d560af408880b9044e0f542358f290aca3cb2088c5630042) (ReplayFast.packedGroup 6 0x22c69882d5044a05ac25f8c208117022c6eb81e907aa0124200825f02aa30841578dbc811708740a88496805f01240f4818702a2158c6f384971bae05ac610802f03c2022a24bc1e9052a022a0c3c049001207a416a8d310312379c1ea821d1bae061c21bc33f0c5508760f4804900120534370821d0d7a1bbc0d88dbc8313156c07140459b3637a402281891bce13fc6eb8049001207a4370831a831337a40c48645009207a41db85651bd615a46de8497184205ac1ad8436892f125c35d8f5b097e07ec51644bf876a012224bc1831ea506260248151031230840a584ff1bae0bce1ad84fb113d06260248caf0e720c6a022cde91b3637940c480451842191402481ef82d60d6c315404583d2379c1ea81ef1bca37a400480451bae156c37086bd0efa3d4c0c083130a6a0db430082f30b4a160a0dfc1eb03b206fc14c853485eb0604189429587aa00240f082950e2906266cd8de500120624610804902d60bd20c4cde91bca13fc6eb80491b3615946f580090ad232bc6de800b0312125c0a382dd01f1125e024814f032a22420f7cde5009205440f7835888eb18ac2be807086b318ac038857d029907be0a8800903de308417accaf0c5606241ad80171bad07be0a88009195e002c0c4c62b067e01c42ad8475031102860f08536809336b424b8283014100f6024803c83cb07bc1f881e5012502866d682f50db20d64050849686b3366c24b8dcb06b2158c6f34359801207a424d83591a6101ae383806b00790bd66e58dad05ea379c6108007001e125c23281e885eb158c36c41f985ea3ea2045c56f1b7901161a0851680770304331803b03f2011404543c786820eca0f4cde30ada07a425f8dd683d3378c0f485751b7907a61e38d9b03d2137c6d641e99bc60f1c6cd81e91a6214046f4856b195e1be46f541e98836046c19e856d0ace1ae46d6816110ae21540f485410a211ae62b686b8878f378c1e3875d1b96162e1a7858a8ebb10646f4841b1a62083400485011b5a159c2b88de71bd6078442281b90dd6054479f814b032a0fca1e3cde3078e15b46f44537800a054c10481b8878f378c29b80f3184207843f78dcb000a1c0c657800b078e202469843c787ca0f1c2fa45379bc6159c6f344bf89fe37a224bc5031bad010602082590a290f1e2ba85711b7a37ac2808dad0bc2017c2b68de9078e308402b84bf195e002c24b43c78bc20f1c02f44bf83b6159c6f381e10a6e366a1e3c3c701e5125e27f8dd70bc2017c0eb84bf09fe375c2f08839092e3f5a25fc4ff1bae14046d6805f04963e8c22d84bf0eba3e023e7c3cb08b217d2322c4ff1bad16e6108821d1b2a195c0ca81fb0d2e14142b58da4896316e403841638716329208ec3090726047203fc07f02c600ea15fc8950e79077e1378467110a0a740bf83690bde0afc1cc84b081b319140f081df01b11f3665b838b1bd11f2e233846d1b7d13ce2818e14815f13cc05742cf898e0b3a3e2c7c504de09b46fc47c59d9a09cc6e044098b021022312c36d07960da45eb817689331fbc41b83f5070e19c2249c18f06250f2613881ce866f1f041f48493097a0cda152c49309320f22039c0730c4a0a9409b47c38f8609b41398eb48f8736ec1378de08f830fa41e443e386120f8c1bf427984f2024a1f3c34f07cd15862b088348f7f0f2c0bb453b84e614ea04fc005013d1ef62808d708f771404632453b88d614ea2e1cd2d002632aa167c5c3059d1ee62808cfa875309cc1d447b3996236fc2cc8dae8f5f140468c47ad8a023b12181c3030f5709cc1378db88df309bc37c47a98a0236a23d3ceef0a0239a23d1c5011b5d1b96004800718651b76670819b1ca9115e6018c430042306220fc15309d50ce619c833d083e115a358c21b0ed901d603a824d06a20cea313c3730a510a76233826f0c4e09bc233829d0b5a14ea224c5df04b21124058468d8016032a321c133026a06040ed86908c23385c6cd8e3b004235122eac0130b130f5420185228a2f0f54358435987aa0d621eec20b0dc90b7628b867b06790a460f0878a847f190c1b7887f0dba1a341ee82910baa0b7411f86110b110a462c3858305221842321c6430c8a160a186c221061a04921cfc8270f910a7e1cf8f7885330b1414f424f849e0a62349c4390d260c4a178c18105e11e8630c8534866b0cfc1c383348a97119c1f786d70dde152c1f9479b842e330a3cbc1c51b351e46009888e8aff15fc3c7c0190f1d15fe2bf8c93001e2f922bfc01500261e4212ac019002a326a083c57f020e132419e424b84aa092a3cac7931d8e11b475b479388d211ac75f419f8016067a3c8c00b18051e3e009800d17d51e2e0c186908f13083429547878b2e2482168cfbf05a2053a3c0c005180d1dd63ca848e85170a2c1e047718a023a9a3b5c597035d1da63e18a2c8ec70034403475784121d5a3aec1fb100d1d6600988068e830db413345dd844a02d22c5c3e90641135e3a0809509ad0ece0048316856309b40e5427582d2177428841898b1614ca01bc3b3006e191a0b6c281031205b20f1c21b016106a600481830d7a1b5c7a9812b02fa05ec11d81a903c2078c15882748eaf0834737475589fe39ba2a1c26d0a8605fa3a4c26d1f1d1be6104825c8983130437c40878732021a0c9c2eb03251d167d680d48e87140c5f847419a52)) (q (ReplayFast.packedGroup 6 0x7ec0e586e70dd63d8479f81290ea60fca34ac14d029e05440ca84eb1eee0fca1ecc2a304c60f646ea86951b9e159c6e88575052236e234ac0790ace37442ba8db9060607bc60e8cab0a2f002c23843d980f20a8c1318695005e00242b385750db21c0c27183d9094237d43e281e10a2e072c0e1828f0dde0e1c19f86a087b307ec1ec814f10da3e0228bc0091bf234d43e281150b961bbc009851687b307ec10683d90ed91b662508dc08d7708343ac469584c601e415185670d291ae61b683128d430adc7a683b387661f3c1b54695801219fc3b6868788ea051c045467f830219de21587028ca3086c108461f89fe37222d2c4ff1bb50a8e151857108a713ec6f842a384c601e401785650ae237342298def0ae636fc0f08df103de308c1518d330c162112151c55b0f4a15641fb811b0bbe0a04038861902a214cc275836d054513166e984a11bed098e6d18d9d04c613142d845518a0a160a262c0791b2e13140f38057182e00bc6cf83730ae236946d187030aa2208c693455186e6075c2ba83f7083609fc28285df054a294c2d28a4e898b15c46d28da31b2e01e40f78c1700ae1c0c2ba8ca51b2a002c2518d27041a172a251c5590ab60fdc22d841b05020a9430f853284c7159c6ce41a989fe368a06dc67706d501e6017807903be06a406d84c51b6e364c24c8dab0ac636dc2a88db11b6615bc6d381e10946098c00283cb0b2230622f3c17d0b1b22341294551894600143938c188947119c25183cb0b220c8c60c836d00223d62251c1770cea1a5439e40db83be364c6d48009005e06a46db8079098a119c2a88dab0ac636cc1ea86ab01b60db46d8855b07fa0c4c29981810322188c25185e7064d15466db80090ac6081c6d944c583be15446d744a987020c8a0efc1df00f200bc25485030b1a15ac262867f090637846dd85631bba07843288473801e11ca33fc2f9059a158c33f8499005d19fe6e38d3b185202846fe4651983e18962c886250d1d16362b78078898b369424c8d988953077c03c85030ada36746ec82f9059a34cc61185631bde15bc0508dbe83bf06a425483b700f200bc2628d97088215bc6dc8dd516320c0c2b18dd103c216047af8f730e421b5437786eb07a60f3c1b58f710402077a262c4a9035201e42b78651005e158c2c684c508ce140c6dd87c31bba19ee0f083d51ee51636004858d08ce19ec33f83d50cea05dc1c3873d113e15fc332467f9b86166465a467b801213a404c8387067e0dac38d87251e8e23742668cb48b1b00246e38dfd03c2132c69d842301e6163414a466f842a05da328c3b7005e10fc6d285631b420f54354817706da0dcc39b8d9f1e7e0c4c6528181103d12a603c84a90ada37322bec56f1b7d15462b6807889af158c6ee44c58a063782254c079035212a42b780090ada1ecc6f944a98ada36721ecc1831a6904f609e814303710f5e0048f450276201a1cdc3d50aca36820d4c56b00f105e61b981a9056e3d342e388eb0aa60da41eb83d9073612a40bc44c1830612fe0cd848f1eee1f2224bc183013d01e625f8db500f2130460c82cd092d130625f8db51b2601e401784d71b5e13146db843d092e00142608ca6898b36d424b856504ae36d42ad84c489af12fc6da8497097e01e46c985751b4e00141a783e71b6607841478d2909ae1d8a25fc50100f20a0c25f436f86da0c8a19bc89908360cdc0e14173815637d206ec62b02e60f7a03cc0790d4102b63d5892e80f302b40178079076e017c1b78da31bfe36d406e8dc50012166465b40dd801237fc23380dd1bee0dcc35585691bf503760048dff08ce14642b4855b01ba37ea1b7c0ad00f20edc02f802f0ca2140421e8db706de0a746d344c18ba6002c60c80f306b60fd43c6888486df00241b78db106e61aac2b48db286df002428c855b0ad236cc06ec3d50d560db41b7837106260ff42998191153a188c2a880e70ee6242c33780dc85a71c1421c833d09820b4a124c4390cf603e203cc0ad0afa368c6da8df1097e00246da8dff0c8a37dc12480788c8b15d46e282910ace37ea03cc5670aea37ec6e281e1099634e40e180791f0118060a88181036718ac0d9831280f313244368f8100f203e22d8c4ff1b3115f6056857d0a02364c6db8daf0b62092604585670aea0b2c12484748afb14046c98db71b5e15f42d8cdb10aea369c14885671b6515f62be84968b070fcc0be819503021a4a2becdb71b26159c6d985751b4e09fc13781e10ab615f40e58a0b0dce19247b081811ef115f62d885ad09ae106c7c0807914c515060bd817f0302096c32481d88a6f003c3434517890e32ca27dc4ff1bb113160558db0897f140c6ef40ad815a12fc6ef85031b6912fe0568501092f13fc6d5443781563702157c36d05e9061e1fa8662815b159405681871b4636d46e982af1bf50b3e15b81a8855f0f5400485731b8a0a54216813d0cfd061e3d4802f0aca02b40c385730ca214046d38db3043b073414a8151086d02b605685711be1061e055818683d302ac6cf41878a0236c2056c5710f45025e0558dce811703e41678438809302b426280b0808b0f2c04b402f805e137c024402f9b3600bc022808b1bce15ac6f5856f1b7a012401f8c210506375c008815584de11c2045c563008b37a43228283005f366c0248dcb008a00bc6f285631bce) (ReplayFast.packedGroup 6 0x21c03c802f008a055407d8ddf1bfe119c0d18d3908021f3433841a3805e086c22d814f008606543e680491f0e092c12d843681f700bc02080790b62083c27f8d2f080600fc07d81a2841f13fc10d814f0086116c024824b01820a0460f81eb076a07646ed829b0532181a0d1c4830592307a0aac1550aea37c20aac0450aea13ea0a3c403110904962ad8256810f010403c802f0ae601140438da31bbe37140928df7030615946fd81e1007e309c00280111e8104962b28dfb03c2019c00280111e8204760c080ad87020c4a043c1550b62159401f8087015a078407d809709fe34bc1068807001a307a07dc00509fe307a04bc3f70ab2156c04b40ad89fe3772043c4ff1b75019e01f8c26808b0a0c020c0670082051c03c802f024a021c6e480451baa02b4696840107da32aa056c3b7006606543204087828e019c0928db9005e365c02083b700f2011402f84411baa09fc18180871b9e02b41f786d6810f0eac6968d97163a32ac08385c312c2174c07d8005083a158c60e8dd1041e04740f08581054e039c3488f730e42294447b83cf010e0daa092c56f0081019e02281a30012019c0a3804100f215bc13182a30249098e16a816b024a004400b8be6824b199409283d50ac6370c2298dfc83df005c0d4c4671ead068e033814700820edc03c802f008a10fc2b781a31b4a365428285631b42160439086d50aa1068e1358d9e80cf01e40a38041008a019c01781a3090615bc6dd87c30cf6135a0d1c02f00120edc1d5856f0346122c2b18d37091a174c0098cb4834700246e38d2b08ce174c0098ca880cf051c02083b700f200bc6cc83ab008a017c21f856f1b2a369413f8505194a041c4b085631b420f542c086750daa019c0bf40458ad601060a38041008a068c27f8dd2834701e40d184ff1bee002418d8301196d068e27f8009005e1f340d18c2702d618ac65b833f002e08820d1c01106820882022c1a90083051c03c802f008201146e481a303dd08560058f5683df37846ef81ef053a36ea0f7c483001207bc6ed83730d5615a46ee41ef801237842ad8cad0ad237741ea81770e6e1cf479f842904c634ba0d1cddf00f200bc0558ddb0ab6156404b816904ea0d6204bc7a5050218640db8534808b051c03c802f008a025a0b9c00b0ba5025e6e980971baa05cc0d18dcf037e30741da821b053a36e20d1cdd3012e37540b981a31b720c0c0f78cab183a079e00580050891068e08d821b04223074002876d03021a520cfc383067105ce6e983b71a5a112c2018c1d110a00140068214809f07840274097812e15946e885731b72078465581ef183a013e002819e808b051c0b98079008a013c01786d904d2068c26241bf82d60bcc32b41a3853a00ba027c02f001209a42628467009e068c28e84a11a69068e2508cb2809f09a4233800907ee15a410d876103ce010c3b681a3030a0604208828101021aac0728f94808b06fc0b9800900f201146e28dff04de112465b800b03de309a022c02f02e606fc0a3800900f2013c0228467053a32a428e8d2a808b34ec65c8dc7080608340098523008a18fa027c3b707ee156c2ac845b0aee0a0430e8533009e14d221bc28103d607620dfc14702e6002401781bf1bfe15a41038dfa837f00bc03c814702e615a41db8009037e112c21b82071a7630a40068588886f0edc2468cb50a3a34da0dfc3f704361d840a680430ab6116c0df828087b3100c164c00d044d05ce0a38079005e0b242628573086e122c2b28172859301e42b28573059237ec2458dc4859315cc03c8565001200bc1ec848b03de156c2ac8ca918361e9400585891a560fdc08d82810bbe18641ef80710a6a0cfc0a8818105910f662b2800903de32d4612873900160e6e36b87b105170db40f4c31308fa0422020c1471b2e36646d1802f0516365402081e9053a3692020cda30516365403c80411b4a09bc0f78ca5182e002c02b8448808315941cd805702d60d6c020439b873610b433281ef194a002c60b428b805e01e41db83d91b3e0dcc3cb843f06d21c847b785410516015a2a0c6ab0ad236821ecc079005e15cc6d285691b4207bc02b8206828f01e40a383d91b9a36742b5856f1b7e37cc0e581e10a1f158c6f744f9801a1122229c26f0893172c4358f8e87b315b40a342a38036005c647426b86e616e416c8c1684d312846fc4155815616920a3c14702aa114a131c21b0ad2053c0ca854082ab051c0aa861f1ba505560a382a304c601e40aa8dff04d219146fb426980f200bc6ff8ddf001215d46e2826f0ace37ec3e6826b1e9a09a41b38d3906c70db41fb845b036e0c4a0aac15507b215d427f8dbb1bb60a442b38ddc82ab05542b3868682ab0f642ba8009029a08443b681690302159c2ad831306c613fc6dd8d2f195a307c6ee801302a90d8e224850f076213e41b143d989fe37820a3c2a304c601e401783d91b9a051c2508dec828f37c40a38dbf0d5a1c54699844b022a182c61147159be6051c6df86ad0e2a0b740e581e11bde046c2ad80f90a8a06541c3839310ee0db430d47158012053c3b6819503020fcc35c8848828f00242b4871505ba11d40a380f88e2b1db40c0855b0d4310ac3248535004b00940ec4695862610ac19cc39306710f6603c82a304c60f646e98dff0ace37ec2ba8dc503c2072e004826f0d2a))) (q (q (ReplayFast.packedGroup 6 0x1c0c25084e3011a303c15382f4806b09fc01a828309c2028c00681bf17f9028e06585671a4500d613680130cc203b432a87490dde00d47e28195033a066408a81130296053c0fd852b0562028c1fa843503ba0cec06c850d12c91386287808701e205ac5f781cb03c2159c5fc44a381d2010413684a3197638442268d3c894709b4251857f01e6227c20c838709c235746498d5b08da245406d80630b5a0c62270c01319be33742708556894709b432c83c509463574649846d09e3173406a44a384da198436b817d03020b943a481950cca1c943498e950a1e33621d6c847180d03a62a0841b01d238040eb87ef06760cf4709833f070e21041b98e1b09460e4a074c5410082106c14781c3067e0e1c2be841b075a070c07981bd07ee106c0eb83870ab2116c1c98281054a0f9407485f508b20dac278875a8afb398c3f7846d04e6245472a870f01b606543178e5c8a8301042a08551837e1bda2a0cccf1a9a398c287c273089913ee27d8bed0026301227dc00b001a325227cc5011acd13be234804089af15ac75344d38ad63b9a262c6650e263d043008f44894b09b4246c6610e921bbc2da4483819604f60f0813c88f73cfc21b445f86da10de21c847d0625107617a809e8823140c33e43ed80ce01021b8c5711e150d3609d8f44861f15ac62c423f86e208fa179c65b08e90a8e2db889e823b14045fd410d8aca3ca207dc41b072d033600a80cc80cf15c403340cd83360a8c7c780cd1ead019e033800501f604345fa800919ea0b3411c410d81f6019c002810d17e61d0c004800506b22fba086c50300ce03ec004810d04aa0b3467f410d99e624cc67840fb81f6019c002811d021a066c1ee826d190605fc36a8f5b1ebe158c640410d8a06019c07d811d001204341ee856b059a3c2a121c2cd06c20214784410d800204e4770810d07ba09b41218eef04ba05fc6b681fb0da2126c3838f830e1a0c3a08ec50301f6019c00282f3023a15cc629411d859a0472179c0090ebd03ee28180fa807b1a3c1b0803c84ab1a3c179859081f709542b9806701f60d642b5800500120d3449983dd18c90d36004877081f70014004834d0aca15ac07d83ed03c206ac1e5859107ba31c21f6cc4f1d661c9c0558eae869b11a474e819b01af09b42a18f8d01ae0b5e79f892684ab15cc0338005069a159412a82d7059a0c7a12ac0090ad609521a6c56b1e060f7475542d7870a1c9c63442559d3e0f7477341559e9a043a033c50300cd0496234841280cf0494033856b0f5d049603380150ae615ac0cd87490f5904762b98eac80cf0554092825500ce0d642b2811d19ee060c04f893317dd047608e800f00320b5c21281c509ba327c2118d2085af24cc5fb411d8cca03bc39e837307463472033cd03030615cc033811c84ab33fc6868183013e2fcc16680f319e60fd412a86650cc21cf436b874705c6343c2b48ce484ab095421182d482ab04941a681550ae615942b5835905ae003c3c2833f06b62fbc5f68bfb039a2fe216bc46902721994392836906d60db41c38313021212940154155869a055467883810e4e0c8c5f883cb0b4d05561a684690ae6338c136867b0aca3412092c12502aa0b5c00a86610dae15cc24a8eb90196159479143b985760f2c191836d01dd05562b9801502aa09b42694125877204942b585650ae60b5c00a863f1ede000c7a386610dde0fb43eb80cb1e510fb674f82931d750ee61dc8469002a19943928369055f0abc18543b98ae6005433086ef1d561f5c2b58f028707140478f4359869e1e121a6c56b05a90bce1e58740824b15942b5812485af005423d42d58a023442164c09f17e10a8e00a819b04f50a6e22f826d09dd0a6600a8be884f30f2c1dc827884d713fc753426987e216420b1c00f17e105567578183023b0c2c67140fb9d623c541ee8d0480f3140476e406789a2340a022c5011e1501060208079005e019c07d8163023a0114134826b02aa00fc14c84670536006c20082d707da00145f3429b84de00fc60f800d08e2135a14cc03f02aa30a4002882b0d7a1bbc2b181b11bf9055669d8d2f02aa00fc5ff426b84d600fc14d826f0532006c2b68c2308e2143a14dc56d1be50a662b68dd884d715b46994269808a00bc08e80fb00ce09a4135856f1b8e36ec2008671071632a2135c56f1a5509a603382690ada36fa134c56f00cd079e13781e684c71af436b877482c703ec0338041005e349c08e8da50ada36740b18d9903471074380834c82c710041f68ca4823b15ac03340fb80ce010403c802f044a00cc2b68195075615ac07d856f02c6068c131811d007e00cc0ca8c290b820e2c5f3411d800a00440aa83b50cc237e436b811d02f5098e6f087c309060fcc36a858109ad068e6ec81a3007e308a0d1c1551be5058e2b7856b01f615f40b1803f1835058e2b78225076a37046e38467075636ec019819519520e2c08e827c81f70eac01981951b4a36746cc80fb02c6170207dc56f1b29021e137800509f1019e07d8087008201e402281a31b46377c6e28dff02aa019a0d1c04501f600bc04382630345055613781548347010404380fb008a068c2d884ff1b7637846ec8ddd07d20a4419183811bb5068e04380fb008a00bc0d1826389fe36ec14e8de0841f00441ff8226834701142b384fa82ab0014008844881f7) (ReplayFast.packedGroup 6 0x137c6d44075806a01d40708d3f001200146af82cd180903860708179000a077c280819c83bf00243de40e181c234f414187dd036b0b7c020419d859a304a070c0e1000a00246a781bf180d05a63048e2a82472144701407580ea03861f3816880eb01d407087710df204562808efa81c301d409c822d006a00240708e211c3e084c020827f020e03b4139894e81c3002407040a181da09c40504075806a01d408a8e551c2600140df8c4c822b00240038e01037e30b203ac1230ace01d47158efb1dee09bc7af86ef0d4a010423685e480eb083401a8001008209fc083830301da04544a786e905ba01d47e2896912ca16840544123806a00240918131837e015a091c22d1c22383c137820d020e010413f80ed129d02862368318806b15b40918131006a02842b885670a0200b465040a18ace05a40918131014200d42808ca11a3e33ec037841b06760dcc5fd833f0a6d048e2ba856d0ae200d400c81310a0233b40918d24826315c42ba856d0ace06d40988035002a199438984f9051e070c19f83871eae11642fa83cb062e06720dac567006a04c40da8035002a14040ef81c3070e0cdc7ab8efb08da374a0efc50102d235c20dac1b5005a14042cc8d90836b005433287250cc21d9428081b506e60d9c18a8387082a106c6c88d8d07c215220dac5010b323ce20cec50102d23a9a098c56d006a04c42808ed30a1e371209ac1f1026904c601a82090996076c01a80150cc21b140508015026102862b88575014105e62808d48824708242e540e18a0205e46a440a18ace15b407080a1005b070c08d841b0ab60e4c152831307fa14cc154802d0be90286050803502461404650412381c2028401a80150a02156c0ce8d490dea13146b840a1814200d400c80e10ab606742808ea71c3e199426281db0246103c20a81b503fe0c22091c0f3062a31641b6841c814300d40708123041214040508d2119960d6c0f083cd0c55048e01a8501024605e637c8e528247048c01a40e18ada05e4070803509f2106c14781c30fde0cfc1c385011d960ebc75341798ada038401a81790416077c1278cca83bf00d40bc820b01c2077c01a817903f60ac40e18f81070e03ac00a813f04f50ac601a801502f2082c07086f5069905e60708179006a03dc01a8501049f32846908d1f08360a3c0f080f30fde0cfc5fd8cfb093a0b0c20f4179806a03840bc850103bf3524725841b051e070c3f7833f070e0ebc7154179806a140401a801501c205e420d86f5100d05e600a87ef100e199437a81e10e4a1c4c1588ef681c315b401a80e10412084c70f8ed319da3b2c287864481c3038401a8019083205e467685cb1a4905e607983f5027214ac0ef40e1806a038410482131d9605a401a8019050e3a9a070c185006a0edc0bc834f0fde20dc1278387063a0db4070880082f31404050849f086a3cec79c8bdf1ca63bec5f0848302f1127e70f8c591d96060c0a986d3092910d600c85ca84af180c313416982d2095a050cced1a422fec0508cca8833140401a410b8992116c08543c3870e031a051c0a300810ece1398a68808f011c09943358dde1b5c137874c8563106c19d81c3067e0e1c1d94035806a137c15843158e4a1c4c1b3833506290ac62b8857507860ac41418e5487870f0c2ba8035056201bc6678c3b1cc6353400581c30cca0e1c6d387250aad0f0e01a806f0f1e0a1c2ba82b11cba00d41a9c55b0ace1712158c03509be15c401a8353056201bc141882919a10ac615883530cca1c941e143e18a9e18ca1e1c3c3051e070c1a783871b52155c73843c38506353a1a9c03500de0d4c2bf828f03860cfc1c383af00de15fc0e18387038e0f0c20c8cdf194e09bc1f044198016213c6258c1907c311b448a863101b50f0e622800b19b10d4e14382b10cca1c4c1a9828f03860cfc1c38f5708b212ac2fa43538cb23cfc33287251aba0d4c6ab43af86e621021d6c1c3064f0e1c2ab42b1806a01bc3c782b10ada0a0c73887570b950ac601a806f0f1e0c9c14382b0864f00d4037856d012a15fc32c8f3f0cca1c941d6820d012a15fc19343ad9d360d4e1378582864f1b7c40342b19d2a176c2e5820d054f15b474940358ae200d2131c18304c506d61a9856082af06d40ab41bd875e06f2127c3e10e6101ce24f8072837706ec127421582420fb20eecebb0ac63af20ebc3d5064d072e3888556833b194c1f3825682d30d3c2ae87ef082a0f0a089c46d1ead03a67af81810dde183c18940d998ce3aa40278ef880c31dbc2ab40358aea03a401a8061008203c420d856d0676142c22d846f021618f47c0865b0a8d028e2ab89150e4202460ca8f5b0ed1018601a80e90082106c07981c30ace0e1c0308cbb1c2230ac236821480c3018466f8e990d1a312a030c26d08da155c48a8f570e421a8c7ad80d51ebe018c66d403581d20104251810704fe00d40308d4b1922114c078800b02d63002030c061199a114c078800d02d62fa2030c26d002610a422680ed0cc21d2439286d70dde06540df8559030a05f408a80810302394c3e386930ca6018472685531c5900d60eb8107006a0a0c0518c97194603c40e5816902d6076c0f08fa30122327a051c0a301b2002c60a80f306b605ac108865708321454126886881b3032c2b38d8e8147075c136845303ce03c40a8816b075a)) (q (ReplayFast.packedGroup 6 0x3af40df84e4825f07ec0c3410580ce041409781310a02056c0378067005a126c308415b80de38fa098c10500ce04c2097c10500ce06fc0974105820a056c004826d094a057e0a181410d2d056e08282150216019c774830301e60fd40ad88a5057e3b920adc067020a33cc1ee85631dcd0416085815b02be0024082415f80ce057c0df8e8282bf019c0858563037e3a14079856507ea3a1c39485ad0a75056e03381bf1ccd04c60378e24825f01bc703410b859a00b40338eb71dc206fc73f810b00de38ea085c02d0012085479085011e3e13d424d8d8080cf0b3403340c99de21594776406780de019a057c15f02b6053410c872303e604ba033c02d00ce03240578795037e24cc0168e191cb6339c004819e815f032403381bf126600b40858e09198a39240578d4707ba126c723410b8012042c098846d04e206b42748423070e13741b587210d463d6c20680d31ebe09942f641ad84e2002401681ad19ae12d464e41ad88da0024016844d1aaa067e00a82a2826300240168d1b05363a3a085c02d021604c43d78cd6826309c42368009005a227c1c3836b1eae1c8400a8f5b081a19ac746410b805a3a3c2808f3481f706dc0cf85388193019c0df8933005a3bc467a8ea11cd2140477780af093635b2057c2090141019e2b58933005a019c0df86b680cf0d6c057811b005a019c0df85651d1a03740558e8880ff087c03f8280815f00b422580f307ea227c1c38933015e1adc03380091aaa3a341e887891cb502be3978e69042a389a031c183035d00ee2e78534806f060c62a4035832a2452016c03500c600ec0318035005a137c01b40638b1615d40578063002a00b40378035019215b463d819b000e3af406fc749005d02be0318035015d03262808062815f14042b68ee680c700d401684df1cce15d472c806f1882001c00586610dae1bbc3a7802e80b715b474240378a023352016c2830aea00d401b802d0ada3af2016c037006a139401a80371c2e3394020805b0836070c19d85710ace11bc0578ebf1d7611541c98273005a3ae41f281830bea11642f3405b9ac6385c74f80090026198436b85711d7e0c6c0d7867f1d7100ee2b68d10806f00d401b803b19aa15b416a403b808200d401b8cc303be00ec0e185710ace042c6898d0f1f0209c40f081fb037205443a8403b806a00dc2b68d111986326c2b88d1304e200d410686cb0a62060433b8d0c806f00d406f80371a8a00d42b68e3f042600d42b88e41008209c420d846f015e070c098810b1f0207ec0e886ef0cc2002c0608c30806f037c01a804101f606b4138803700b6159c2b6803b1d0a3ca400a80c8807715b40318e831ebe1bbc39c803b1881018e00a87671ec9016e6a980150cc21bbc7af85671b0500de02081ad04e2178406f80fb04fe154420d81c30676042c7c081fb145a1a5c37781950cc2052c031805b006e1f1a0d6c0df01f600d40d68571054a3a1c0f080150ada197c79641ad806a06b42b881bf18f907fe0df8c0a835b013c15440fb806a00240028d6b18be126c0e1803b021603ea06fc03501be01040d68e070ada0f7471f41ad8ae23904098853f0ada38fa098c1311c49037e0d686f9042a004c01a827b0cc21bbc06f82a4835b01040d680350ada09c400981ff0cc20a3c44541ff83fe002400281bf18bd06b601a827b0ada0a3c00986610dde06b4154c571054b159c795428f8026083406585671e5109ee00485711dd1093e1a88510845b09cc7c742138a02381a105c007186107fe70380091ccd077e67980091985072e00287ba833b14040b440358aea00d20bcccbd0012338201ac571006903663c087dc806b15b401a40759c5a0014633403580ea106c0798075066e036401a807501c2082c0bc8cfd033a32aa0bcc00700ae2fec28081fe81b301d406c833700de036426f803500ea05e40ef81cb1b721b7475486391229072e0e5853c83bf00d403a817903be001c0e58501184d05e606c803500ea04540bc8213000e06746d442139832067642c8f4d075903660ce80d88397066c000826d0d2e07ec7c080eb0c7215ea01dc41b0075067603a841b01e500ee07d86630ace11dc01d40d980ea0cdc01a804101b204740ce8123824600240038c2c833b06741ee8e2b000a31920cec009000e0f7461b40d9806a01d4020841b00ae0c0c091833d0216159c1c38f8101b207ec0e541239c26001462640d981b238b208ec233024501d6141819d00de067403a803509be04740ff420b99c2001c5f6411d8f72001c08e41ff97d6001c668419d833a0b3403a803503fe07c407b80090f7107fe0df819c83e332ec0048cd0833b01d401a858b01c303845f4800917dd03860028007197d01d603a806f01c200d40ce82830a0235c40038c12833b038403a8283006a137c05bc0b71a9d038603a806f01c200d40ce8c5b000e162c754419d85060674070803503bf1404753800718b106760708283006a045402b8db9020e03b4236843304fe0c0c41c8960822b30ec0038e5481c301d403780e1006a067414181df000e04520efc5011919067637c80e1850601d4070806f02f300d40bc84df1ce105e600380571895038603a806f00ea00d4070817918ca015c6244179806a001c21981071ba620e413f830301da0dea070c20d0142038460e803500ae3062070c035000e) (q (ReplayFast.packedGroup 6 0x3ac41ea83a7059e226a0e0c3d5075d06e6027803919c600fc627800500163aac2b88ead077236ea098c56b1d6500e62b2804f0072019c0988ceb17da00141418ce1094233a40168ce707aa1b840e08820826300e4016804f02620a0c1e684a11d82019c0168c5300160014330839a826315ac01c804f0506019c09181311d9e3a9c2078c588263019c09180ab0372019c62a8c4d18ae0f542ea882106c6301201cc02d009e3adc0278ce50ad6019c628800b02623ae40028ebb1d7a156c0c28283080e3a7c1ea85d51ac6046c1fb85df061201c41ef861702a20cfc01c8534826304c41418e9e8263019c62880050d35013e1f1804f026215c47184131809e0f8c0988d98854b05ac23a8210826338bc1368469054a15ac71b866d1a86116c2ad83f70ab20a0430c8130854b38bc2b582a487c7159402783e3083e15c4680441f809e0f8c6828cff0082106e0f0826d05d211a40d58d030cf60f2c2548cf087c715941f1804f008209b416d826d0ae23c2428b8c6a87db3c3c28b8c6c87c715941f142758ab61e9413a81b70c290f8e0da804f07c6010413684690836101420f867b07da00c220fcc5d0a2e3b6a20dc419083e0e0419183cb0835107e6368005083d0f8e1f18f0084c7060c131876d0e72120463882251811107e234826d00621a947a68661083b0354032836a883711a42fb83be88330ba41728c6f0e721b5a1f2c4711e1d013e016804f07ca0f9e0468d0a87cb0f94661821719490f96141856502b60f9a027c3e50aca00b4046806718ea013c14a43e585060f942b280670832002c0ad8e2500ae199471285d91c791066033815b18610f96141856500ce0f9420ac739006201021f2c15b07c9103e1ea843a809f013c78e44058012001462e43ed901a31ba1f3c02d1a1e33cc2458d0a87cb00b462f8c75091631e21f1c04f18d107d60fa84ec80ff03040b3807e864f11b419343e189fe3b9a1e8c07b07c50f36770808d1d410eb600483ac877b060c29443af8aca3ac21d6c00518c106460c0818b032208643b643938cc2098a1c2c01102330464195c32b05710dee004800518bd0de61b6873a869b0e0439d41879dd2061c75441c9907607240d7433b9e420234763433983022f02193c327018d04a623582731242034c0ca826502960d942f681510f3a04a47b881db066f09e4452433188161bba18ece21042e390218dc4ff1ddd0a5614a8e18862b09bc16d42f189fe3b1216fcf871c810b7639b8f3f0eed0b561378a2d0dde1bac7a68f3f04020f0c1b542c79e9a00c2161c40b00610afe1368448841f1e4c75e820f18a10ac627f8f1e855313fc6c442a389fe3cd2127c24f0a250a661518298854b38dc0558e328547002c0078cba852b023471d428f8db638b2125c379058d02c62ee80b1049616ca145c0eb0bb909ee1e58674843f1c5c39287130661087613885e4842713fc665420d83f611120efc9210b021b520eec26d08d23e1a048c6d704de05fc048863e839b13fc72341cb9ca609cc6d141c38016203440385230efa16a2011c2830046023428081c30012072c00785d70a02003c0048215013e1ec40c0836d06e60c4c79c41cb838e019c613829b17f5070e0118501042a02340e380670396319477d800f0bad008e0e38067030e0474011808d038e019c0e181cd1d36119c0b98cdc839b071c03381c3039a0a7466f41cd805a10f40b941c398920a746254023830e071c033811d03ba077c0e1808d19ba02ac66c856519b60a540f081cd004613120efc1c3037202320e1c08d038e019c62480ab0aca070a0eec1871cde06140e38067187a0474046829d1ce202ac735855b080e159473681e119a2002c35d8f411a9e060408d842b0611070e6248c47043a31120e0c6d7051506e62778172835b002440d419f88f201020c3c08d02b7085c0204159838203ea098c53505e214ca078c19502b103a630d839281930ce4189408d838e019c0168041011a03246198e0901d200b400382831c4d03a6016829b19890326020808d01920e140748005005a0d3c07884d1026103c674482e9010a3a2a074c26d038e019c0168c43042a321403087210e4a3d6c33385ba8193010404680f1000a09b4064800f091903260168041011a032407880e902b6335a074c005005a1e9c0748215001e140479a8749027e172a074c26d005a061c2b28e8b01d210120c3c02d1d1a3a3c21e8cd7000a09b439c800b0f3a184c2e5415b800a00b414d800b0196056a078c1c700ce00b46218c610dca120c2808c810ac6320a064c02d038e019c020808d0192001401680f1030e3a24098c29b0261061e17484d102b7158c7454131805a3452078c02d077a0b9426886d7090e39a2064cc4318c231fc37284d0811b0a0c02081c700ce00b40468c331c4e001c3068cc4811b01040e380670192128401881310082071c13680c9006200b403386e5052e0db4078815105ea0232098c02d18fe1ce468a40c9805a33d401681c700ce31840f3804f0191042e29881fb076904162f6826501a502be23383ee80cf019c037804080cf0b34082806719ca041403380af1cb2042c0378e16821700540cd8e9f024200241f686611d7e1b5c49040af820a019c0858e17015e04c2085c10500ce04c41d58d630b3a042c74f8ce5001210a439e871305260772098c067020a) (ReplayFast.packedGroup 6 0x2fb4091800318ae31440628c5307d212a462a81830ae2316c23680e984e6179a062c38b013a13fc6028c59006615ac0ca891518b50286139846b0bcd013e020804b0006013c0508ce5018a159c67340c5870a2fb2050c04f0ace000c027804b0aca1e542098eb70ac6083a027c04b0006013c6728bed0022046467384ff0ada33b2027c04b0006041402580e900060b9c39e87130142013c06284130ad61e52027cebb1d6e013c74f40e981d2012c001810585ce1c942b884ff0ada3b4c01c8ebc81f73ae401c8ecc81d3012c00182e706021cf436b80e90f2a104c75b8ebf041e1bec49083071ac503a618086d701d203ec1c081e881f73ae40928ec081d3005c1c940c58716005c135834104420bc2050cc5118ae314c1d18c4c81230e2c087404b8006012c0028041012203845f980a117f20d342b38bf717ea0b9420586d6814309b41748f5f17ee1bbc254840b07d22fd2048c04b000602442b380a1075a0b0c1bd40a1869a0014062838b014209b40c183791781031600284ff0ac631ea048c0050012024406284ff0ada3192062c091018a033e1f484a8818b00142b684ff19120ba4643409184da00140048091018a0eb41bd8c6306623d7a062c26d07020c8c1e580cf0ad603146408c75190a3d7c3848038818b03141c581ab0cea078464540c598fa031463c40cf819e13fc64140cf89fe31ec3798c888123024418f80a1858631fa048c51905d20b9418f8c810dae0e2c0aa404b808200c400180910096178a048c5e300222fd41618bf2809700442b6804a811713fc68c4031800600c402040839dca0494776404f87aa0f1a018c3010061012e27f8bfa80730e2c2ab4003800600e4025804f1c2a0c5471c407f8dae3e82032c08b029d013e001804b1c2a366401c8e3904de30bc1fd8453000e388c0278e310ace0fa471a84a91c5e38cc23682d504a607ec3cf86670eed013e001804b1c2a366401c8e3904de33041db846b1c5e0b54050877b03f6350c1fa814f016a0654075874507e5012e0258003005a386401c8e211c2e119c65e8067185a010402f827f0a0a1e1423c81730d4e199c09180d512420d2c02e81950fbe191c0a5404b80ce00b4001829500821e6c0018041009600b414a8283042e30c4712800b00ae114a025c02d000600e4724831d1b49000e001804b1d56338c01c8eb51b7611b40328c4f000a002c02740658006012c01c8ce31d563ad46dd846d007e3a74004850f1ac201fc0b380c109da07d414282a10796033c1b6837306263aba02cc657032a245449080650e89013e6dd87c30259012e02780030072342402c8cff04de32b423680310d4a3d3406a80d309ee155c25b839907221cb42b3868b1a0a020c0254059800600e40278d09062a0162043c6a31eb606e202cc003009e00e46848bf11a0233fc233826f0082106c0438cf10042326408580310d4a3dc4069805904ca1b0a043c41b1a0a0d340858d02809f00e400180fb0072000c0748091010e1f0c0208105080a159c1f484a9009d0566005812d8c7e1a8c278410588da0412050c03900be010413f80a0820b09bc15f80310d4a3d3420e40a1812a028407681fb05a22582074c0e90072000c07dc7c305b503a6074800301f6079c63540fb81d200e4001808701f60014043829d18e209bc233804100621dec35283f5043a03541458c0881f7119c07d800b101a3d5c36b879d070e09bc06340fb853a31c4137846708a6098c0098c6d181200cc0ca85c109660e1c314870481d300e40018091882a31ca043cf0503ce31a2040c659078a11ac05d8279044d013e20c83ec80971b0c7af4003807200b4025800319de339c0338ce517da00142eb84fb0932046c1fb8ce10942081c674808119d5000e0258039000600b4141804f1d6e1284760806718a6002c09187390f621b5c1b6808703220c4a043c02d0ab610dc2bb852d01d1000e01c804b0506013c0338123010e0244005802d0e72000c32c86650d361e747a383c50e7a0a4c020879504e60412048c03900960a0c043800b00ce048c332819f1d7d021e01c804b0506013c033812318b631442508c550bae081c27d8c5702360fdc040c55908b60562027c067024600b47548c4d1d42002c2eb8e9e809700b402583e70096013c033828301c2021c2458091010203ec1d5815b193503ee0118c9b1a1e046c1fb80410ab2116c08582811a1a187407d409182b62fca043ccf317de008c04383ab192d0206006882b0121013e025802d0072346c0ad8d12809700b401c80670096013c04681e718e9013e01c804b03ce00e40258067025a00241378067005a06142ac808100be010413f846b00621f7c352804f0cc104b62a5828318bd012e033802d0676061c00481c100161ce434d86650d7a1bbc216812d0796076c0ad8f27012601340258312830f0a0c0c341c182b631f20dccf6f00b309c423588a500b2074204bc3f50e51016610680d4809f016406a4039809e00e470a8cbd005a38640dc8e1300ce048c616800b0382386c2b28e1d0ad6387c2ea80971a7d070670b83730f62385a0dcc039009e0a0c70a4039809e00e40dc85711d5906e601c804f03723a747558009059e3abc0e082110ab609d42ac82a503221e8410c41c19d3a07046718eab0012313c00582bb1b750b3e5bb8b7b0bc20dcc0558eb30ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x322a064c42b023603220acc003007e00c40b2804102b2002c0b5856902cd05ae00486e10dae07fc10d8761032a012449080c118f9059e0df8c7882b30024232804b02b1059600980090b12146c02083a908d205662b48f2a829315bc78540fb8ade349206dc5691a4503662b7809b8ad23cea047c4eb02fe076c04d40758ad23c52032c00b1af61944637404f87aa09cc16e883a807f000c032803f009e15bc18d404f807e01940018075000615bc032803f009e00141f0838b01f6000c02084ff0e5e319406d8d70810709cc041404f80ca005c01f803109fe3b9c0278efa80eb13fc2b78cfa807f019403a803f000a000c04784ff0ade320a047c0050006023c27f856f17f5023e001856f000a000c2b980d909fe31ec646808f0951036600180050ae613fc63d8c8d190e0e2c2338671030609f420081951826052410d83f702c901d6001856f000615cc03a80030ad204b203ac06500ea022c032807501b2000c27f8f2f1b12060c35840d980ca01d40018573012a010415484290e4a0ac401c82a280eb00fc001856f00ca000c06c8159000613fc6888bfb1a3e15cc692846705f601d465040d980ca000c06c81598ad215cc09640d9802e000c2b984ff01b2049402040d99e4a3cb40c182b3008101d610d83b480cb000c032807501b2101476b856f1dba3b542b98edf08ce056439b8f3f0e3e0dac1b4838706da195c21b8195091e3b620acc147110a35a406dc3f50182078a06cc005000600fc63580d90ade31c206cc03f000615cc6398bf1007e31a4233804104e6020c604821b029e1ddc0ca86d706ba3dc42d588848107100c325407580ca00140018283037e0384630837b183a11a423c86a70ae601d413987870bca06543b080d880cb000c032808319e215bc0018d010ae6342467f84671a0e00fc5f883d91932086c3b683b5030202b46814083800615bc032828319e633d40018cfb0ae633f423381bf17de0f6464b8761032a1e1c65540658062020c06d8ed7007e31ac0058f0d02b23c1c0328195045a37620acc03f18d6002c0c182b31bb1036e06d81558ade000a06dc0830062000c06d8edd1dbe055410d821118ba002c0258dc882ab3b746b4851d08ce3b5206dc00301b6086c2b48003007e1db40c0818302aa156c18986490a6a0df401241559dfe31b4005814b8772010206dc03f01b6031602084d5075209cc06281591811036e26a80d39e3214746bf40c59e0614746ba4083800615bc0418003050606fc63080c50436046c3b683b503021a5477540c58062020c1418ef11dc235b405cc50f008102c617982488137096c0ec408380060a0c01880830136156405887610436116c1fb8195050207ac0ec825b02fe165c02040b18136119c30281bf02e6301a04dc1bf1dce317c005804b0081020e1418efb037e319c00580830436046c3b683b503021a5477a40839ae6110428d405d8b5a167c51f404b84e611ac33082270f3a14ba019c1950ec100c62b98003809600c4001803309fe15b470f4033809600c465e8e190006385c1c5805d1c42119c27f867106d6387c20087251a7e199c01981950a0a05fa02ec003009600c427f856b1c3d00c6018804b00ba000c2b6821280bb012c0188cc50062012c6618003008209b4234877b07ea0ffc2008ccb1922089401980b1032a039416b817e806300c4001804b00ba020c05c8e2d01363892041c571010502e60da8056814709b406980b9039d017601f805c811f0e2c13d405d814601740258003008215b404784ff1ca60b1c01c40a38ae20176001804b010601747248e3b01370e2c051405d8106000c025804100be09fc21f826d01360e2c08784af14b61c840de86a31eb63dbc3ef80d303a2073c1df805d091208d416f85810559026e041804b0006026c020826d087e390427f8e3f0066158c0ca81df1c79026e0258083000603141c580fb1a962c04338846704de17041b580db03321c843928f5b0cce07440e7817d051a026a062c04b000639046a2826f048e0102048ce53018a3522041c0910006012c041409180060104025856b011e0e2c23482c706d5020e2b581cc809702440a5804b010600fc0bc414b8106002402580030122052c0aa8e9f071636e42b88ea906ee24520aac083001202440a58ea101060024048814b0096000c74f84ff1d4e0b846af80fb813a0102041c0fb0ada020c04881d3000503ee041804b000602446738ca919ca13fc67682bd05c23252048c1b50095020e04180fb02aa012a041c08301f6000c0a5804b0082005c33280910cca1c4c0b582110cae01c40d982cb049a06da048c7251d3e0244750408381f6012c0aa80fb0296012c0018083002e0c0433286d70e2605ac32b847d0365056e1c5815a8107005c18086bd0dde06c427f818502ce020c02041859dee114c2b28efa82cf05ac0c4415b802e1994186889282ab159c0b5821109620a9207dc03102aa000c00b804b0cca1c940ad80410ae203ea0aac0310296012c00181551d423b0475b818307161d6c2a9415582ce005c33287250d36055475c41679d46056e0c183010dae0ddc0bd415587160c34344414b807e012a096c38107fa0c8a085c38b03dd04162ad83130a6a19242e782ab03f103162008670809f0e2c0d4404b8006012c0278005018a13fc2b18c58818b012c02780051836) (ReplayFast.packedGroup 6 0x38ca034c4670c49017601a804f1c6a38e40248467025a0174719406586de0da202ec03500ae09cc6cc40578b1a3e32027c0490506140402780571c56393c1ea82070cea03d40b44057802a15bc033805d00ae048c37c87dc80bb019c23384e90ba60ad402083870246039c138810f0e3e249a02cc9330081015e23380150ba5013e02482830a0239447168e5307aa38b400a804f1c9a15bc033828f055e0e92027c45d1c59012e2ad82d2809301242808e170ade38fa024c035038e01247178e411c4a019c10585988093140401a8e2f1c8238fc37c82f91a8900d6001850309fe00d42bc8508806b000c006856b0062000c1a180350006140c7088e0d1c0e09bc1c58467081100d601a80030ade0d1a021c01f06be0c2201fc56d001900d6001800c8063000c013c56d005a00340538e04801b140c0d0400380060034021856f00690036006802702aa00c46658cc5005a0192018c155004e000c006803f009600c410d80431c8e1d842b981951c9215a46ce8049087e017c02e404b8006003401380431c4e055401f8e310ae6367471d80951c92143c2258056808715d4001403f801a055401380030aea0732018cd47005a350a013c0030ade00c40068027199613fc013800d199a32fc6528043192200fc6654043801a000c2b9821b199a013c2b48cc8807f00346618cc1080619c443e80af070e0db41b986d7086e331a019c0e1040d009e0068003004e00fc6d180331a92027471f403f9c6e38fc02080331a9215cc23484790d4e072c2f240338ae6086c2b4803e804f13fc1db8031001a000c02080270066010c02c8056806738b46a08e251c4600cc3c34043801a0edc0188027087e01a4021804b1a85010e020800d0006116c10d814f00860654024856901860a040f581d904b605fc7c786d700163dc461a83a3186101a600683b7004e016600182110436112c6a14027801a0104018805f087e00d400180950026100c076851d07821cd439b8f831f8a0f1405480a50bca03440fd820305120164083814f032a1e440348387004e111c26d84e3131615a405e4035801a00d4665828300cb13fc6604035801a0a0c01a81cd1c6100d6006828300ca38dc0018da31c7e0e2c2b98e530122086c01a814e80cb0a0c00680030ae6020c21f80650436116c02183f7029e0a040ca81eb01ca0764049825b07960efc43c87368107000c2b98283001a13fc02c406589fe350a02ccd99010638e2025cd4502e6300201fce2b1ca6368c0278e4e801b000c2ba8003009601642b78d1909fe01640258003001a32742b7821b1a1600fc68080310ec205340ca81510ad21284047829701823452006c04b00b2000c03280030ade012c02c80311a02342c04a803f001211440068387067a111c26184a10e0a3452006cd0b1eae00340df8bf480cb15bc0454059800615bc001804b013600c401f805900ca0e2c00b80091e6a044c020409b89fe0166025800300b20524018804b00b200fc0018065013615bc0048d89043612843b680c51e5d026e2b78065001202e479a40658ade3c7a02cc04b000600c402c80651aee3c3410d814f0ad206542ce804100be135402e804880cb000c2b48003007e012c018805900ca034c04d80030ec2065410d859d0082017c024846d00bb096402e835c813700fc025859d0942361c0df809b181a0db40d640d38012362c250821b1e621db4062c181019101960048efd1b02086c3b681810306032478d40598062012c01f800900b20194786850f1bb1019602c8031009600fc0018065008103061b6809b8012059a032c0130b3a002414387b106da143c798856902cd01660098031009600fc0208f210b3a0024116869b032a3c6c124814e8097000c2b78059000600c40258065007e13fc07d8ca1043615a40ac8d2080cb019402c804b007e0024001801b080213fc01886650e7a221407d40658096000c032856f1a21019627f8059809600fc0018059006201946848c99043615a40ac8d0480cb000c01f804b00b200c403280090182081c057809b0ad2327a060c00901b6328c370809a80cb002467f8c9b04361db40c081830192343202cc04b007e002400180310ade01640328d071a4a081c03ac5691a410196001803f009600c402c840300ca34240a3887d0ce21cdc1b68373070e3cfc21b8d0280cb000c2b48003007e012c018805900821284004878508f20cfc35386bf0cce164c0948d2280b315bc67f8d11001201642b48d0e80b3162400681bf17e5012e01f80090096056c02c404b800615bc001803f009601640188065018235f478c807504360562060c0090182081c05780c50137086c3b0814d032a026a062c5691b1903060048d9104361d8406c814d032a1b8404dc151011d01962b780090136019478c409b801210a4389873d0c0a0a4c04d4059809600fc0018573018215bc7968d85043615a40ac8058818315cc2b780091e5a01961d4804080b315bc794404b89fe00fc0018031018205940b580090082012c10d814d029e15a40a88195011e3dc433083a300c9012e02084d50b3a034c062804b04e601620b5cd751e0a086c2b48f0102b3013c02040c1807e000c018816502b200240604167816216fc189408f8d7a1b5c04740c18006010423484790f0a05cc333833f0b2615a4267821b0ec21ddc02482730182)) (q (ReplayFast.packedGroup 6 0xa1c2b28f36818b001c0e380670a02159406240d18a02321a063c6650efe1c4c39e83d511ba0e8c3a386c7074a0efc1a284a7165208fa062cc89034e309a061c051018215ac01985011ba600d623c85fd08d21a9c3788034818301440e38067005e00cc060856b0a02029463d800708ca0432060ccf307ba134a028c56500a102be003830a80a3140c02885010ad63c2a028c503006615ac03c85011e063c540d38dde805301241628051037600a40994033806602bc10a82830ad601b2057c0af0066140c2b98501050604c205ec015001e2fea057c283015d02e625e869c815f02bc28180330a0202141b888671bbd02be2b58032809b0e042494033806622641f4832107620db42ba856d005a0f4402684170f82116428187c3015e0da439286670a023e3468340af806615b4016808480ab226409b80551eb902a627b8709079101ee1f48590809b0fa42c8832300f6013412840a78ab6192200cc01d00321aba052c015001e2fca049c439098e03e2048c01501250216281869e806700cc022c34d025900ce0198121008a0242019c033050600c40528503010a3c4c77f80691e0d02160428ead1e1a0a44121408586c2021405340a580660a0c01885010a0602940328eaf18da3c4c2b1826f001e0f92052c183014a1cec2b1836d1e323acc781851f1e15029624b8c6f189e0a44639403383ca0a0c01885010a06029401980a71e2601a477f40a78d1e0db40c180a719fe3c1478084950c061de2053c25500810296281850105060294019cf0b1e0e3bf40198d00814b140c1418031014a31b477f800f000a052a052c5030062060c0528cff097e31a2052c0310306140c16480310306140c28084950d9e3d843e4803318e1024614180910a063c1a048c0910506140c77f8ddb10ce3aba048c2830ade019628085031e210116022809100c9026e2808d24812b3d347b88369101e05da048c091050608e2049c01d02c5024614180910a0633fc671886719590246141856f011f140411e4065850601942b1806d827214040068e3680cb0a0c03285031c5d0196141806d008210fc2818e311c6a09cc301825306ca1e741e58f4d00c901b62818e3880c304fc5164045808a00c202ec27f14d101160228519011e01cc141805d00c21404036407387e20214437873b03ee1434039859a811f023c022819b002a07b42b48491026e05440c0850102f61b44360814503f6076412d8f2d1e523c7c017846b00ad023e2b785630b3a011402e828300c201b62818efd033609bc0bf86d51eb61be40e7891b03b6081409b81811e02066c0bf86d5081a1b3c26c86d11f06005430180570bd614a4292846308d61cac1d087b50f6e1bf435a838f01fe01b2030c5031d550176281804505063c12022c503011e0a0c0228503011e0a0c048819b08ce0184280859904de0cd45d88baf00ae3d347b8805c80c3140c030808f050619f2048c5011e31023e03085030ac6023c04882831d5a3c2413784ad00ad0246047850303463c32047c0610ac6140c0cd808f0932119c048859904de0cd402b8f4d1ee22eb45d5805c81233ac43e18056811f0a0c75a88671bc10186281819b03da04dc0c0850102f61b5c7a6856f011e3cd478580611be1023e40a8dff0932377a045c00303e1020e001822880a301242c740238242008a027c0031c1101260b78134806700c40c18495013e1b5c3678f4d1ee21364024803306da1b2434783230f7e31aa024c1a318e61a3c1b684d506d100ce1de83690c06119c1218c80806300c40018cbb0066331401682368067000c0188cbb046e00cc0188003197614042b58cca806b0f2c05140338062330c0188035006633340018cbb08ce15a403380e10532174a019c031198600c465f8cc9199a01240338032809300c40018cbb0ade03da01ac031199a12646614031806200d40248e31009e15cc14a404f8062012471d8049006200d471882950ad200c40248e49006a38c40018e090336013c619804101ea2452027c0490062000c7048e49009e389c722819b000e010421f8273019a0d7402b83870c521c14721404f806200d402482831c61012602785650092000c7038049006a000c702804f1c1a014470183d50ae6019c08e8c2b00160aec6c94051809200d400182831c09013e0248003006a38140278e071c222cec23380830ad23804033826f023a30ac005880d0c7e21747c786650b961bbc3ce8f6f0e4a073c2f6817700a20da2041c4670af215a439d8e0106da09bc1b4887d0e423d6c2068a2d0bde16bc284404f8092000c7038049000638442338e0d009e380c1ea81770cea1cdc1c38f3f0402031c1398040809f00d400180491c0a12647084049806a013c02485650ad2385471c8b45168e15e40cd859904de3e3436b8f4d1ee238bc02ec4670b820da40bb8885071a0e24242842f0622139a027c0490aca0124018804f1c82010421f85550dae1b543528f711eb620ec1e585690146385a027c04900ba15a4033804f0ac6067202ec015006210fc2e9404f80920d3c0424049806a01240278e151c5e36640cd846901ad01260248e3d0506389402780671862001c00a84648093013c0338283002a01240208469033a174a024c56b0091013e2b98049806a01240278e351c72119c02e8e2307aa1aa40bb867506da0dcc39b838708f6) (ReplayFast.packedGroup 6 0x133433940b3817a31ec5fd8215191a03941858183190d021602c80090a0200b4028856f1906346478f889f070e033402040598a020854028856f010a02cc63280591dcd02ce1668c7b09323232042c02d1dde0b34641406d8a0601b410a808501823aac05984110ac63ad42338eb107aa1aa439f836d1d5e0c4c0c081c91b7502ce042850301863ab2042c0c100da140c2b480b30ade021207dc21501f504160c187c9048a095a059c0b3002a14042b78d068167140400482150cca1c9408280b31e2e19e407283731e1d02ce00486650e261cf4330877d0e8e23741ea843102ee02cc1d285c71766118411f41058a0215d40a4406d80a2140c70a80510ade01b207fc051006103ee0ed8649030216f2072c1a90cca19841c387250dae039421b40f78ad23cca073c46701cd0266016809881b3140406c40f5802a18b2054c1db06da02a200ec01d002a340a076c5010a063b72073c46b005d03961b68678817709cc79f871f04020c9a048c22b0e962172043c6610dae19943cf826f08ce0f0c0d44057810e18fa028c0570aea140c2808057005a02ec281809100a2015c01680e4808f05c402340e58f86037e117886510e503660688f188123015c01680330122140428180c58ada3b72048c057005a0244061c5010a0602ee2b68eb28123140c2808057005a024405d88590cc2001c2b68c708177015c016856d1bbd02be016856d1af9029e00a800f17f902961ea80ba80cb05c432140618c7e1964137869880af015c2b4805700c2140403280998ac63b12032c03300a2015c030850100ca3e4c0c7856301323c7c0528df080c3015c28080511f26063c0c080330ac6029c7698ecb00c23af41b980d71b89029e0288f93031e07dc2b188730a02060401980a7015e030c13780d10d06001c64340c3991a001c1858d24815f14047c9818f030215e4028812100663bcc77d846704de03943cc86cb06ea04fc0fe82ad0a86374a053cf2d1dce31ec00385991a2102662b18f3480cb158c77740618ac63a9a02bc05100ae01840f6856f026e12ec0c080650706140479a8f2f06e6035c6f8406580a207b425d8137030215bc04c80650a023cec79b83731a4219e47a7881e80cb07b425d856f0a02029c233873f00ca01bc6438007040d029e28081ed0976014479c84251bfd02660f68137030215bc280835718f602bc688406180ae018404c8ec30a063c240338c811a2e001c14d8dee8133026403080c500ba014405380df00a21884760860300be09fc6df87cb0765029e02b80c500c2026406184bb031e014405340c38a06029406140c986e619a2061c1391bb2019c61180070f650296281885908da3d34068836906d6001c1b9838718fe227c783409980c2015c75b85031dfa019c63a800f000e03246854061818a017402b8051014a018406f80c31d920dcc33c85010a061c6c3928ecf1d623d1c0378c5719d6001c24e8429067e02646b240c38a06034400380c3184a019c6ee40c38bfa21641888f4d0cf1018606c8503031e0f54030805101ce019c06140e79b761ae41d340d987aa0184233873f0a063abc0378c55001e001c33740a5818a015c28180a51d763c040378c791a1e001c2cc40a58a06031402b83d501b23aac06980a5000e02ec01740d980ae0f5406284fd005d031602b8051018a036476340df831e00ee189855b0075036602885031e1a01bc6428d1b000e0a6c6f940c580ae014406c80df031e140c07680e7018a3c5a076c18f018a3ad2073c1a7031e03146f040df80ae0364028850301be3b4478b806f1916348c003829b1bf9037e02880df1d9a10946e340df8a0601440d38df90e7e0f5422e84d481b3014475f85031e0a01bc63e8d13014a001c064c19b01bd031611780c38192041202ec1f3031a04da02bc05101b6031428080c30066015c0f6856f026e3bbc7798ef70302119c2f382731ba5015e06280c300a200cc02b8eed1dd63a84301826f01b207cc310844100be017206cc137030211042f340578066048423380d903b603947518ea500660144670830300ad0366233803300a204dc0c080d91d463a9418185e681b3119c281850104de1b2c0be813f04121b542e080d9070e3bdc76d84e91add03162818501018600cc0288efb1dbe0144019856f1d5233f40cd8441060603142838f8681cb119c13781cf04621bbc3758f4d1e7e080433c836b07e617b41cc81970be5036e0c780a70975030e02880331dca3ba428085031dce3b542b78e9f19e61be406d8d6b01863b8a06dcee904de110402b40d984de160206bc27308da1e62068c26f02be09bc2e5813f1f1d0186137846702ee160439e86d50de201841f940a5802a02940338cfe818b33f46b986cd1ba901462b88573018a0144280856b1d89031602880c501a215cc280806f061e001c007856b0aca3b3c75e83d5057615ac6e240d380ce3142068c0510a02140c2b98130818f18ac1a88070818b014401985010ae6135a061c18f0191030601985010a062cfc74e4051818201440e3803300ce1404061856b1906001c68c829b1be1030e2b58eee8183071c02880c100ce030c2b580c5018e12ec0c7856503b6132c06885010192304a068c4bb03b6132c0c7800f0a0211940648d8c818f15ac06281c700ce031c0688501017a0a1a063c56b018a17840078501018e))) (q (q (ReplayFast.packedGroup 6 0x3a02029c053005d015e13885f10101014e0298c4100ae3a1c2b285731cb209b4741803d001611c47038091000e043202bc05318820edc2f080e700be025c72c802104e2354c0638057000e00147338e07009a0174089827f1d0218840368e82818f014c62080a5801600f204bce8700a631042b481171d06399c003803d00160292029c0971ce6019c02980fc812f0edc07b8e87087a03d472c802104e2354c06380eb0e0e0e5c0fd8096818f1744097831880db180c5344021804201b407940218042399a036c325018e01b473340c7864a031c08380cc818f0c940638e850ac615ac7038e8303c23a1c096878b1d01041e2b58e87020e17ec017410788022294017405b8202016c73f80dd9d060f54083405380ce15a4741806700a6048c6a9405386b63a0c03383b70ade046c06e8e8100a615cc7434123822e399c03681171cce00242ec84290079045e2b78e850506031a029c5e1087a014a089c0071cce01ce0268072821f00f4703800b0cc20cd42b28e86821b0a0c73340738aca01ca07ac56f01e9014e01782730bce06040c180531c0d041e27f83291d0a0024703856f020b3964017856b09fa3a1a036ce73020a01b412f8c40820b0f54741810189fe158c7424021804200ba036c03d09fe3a1403680091c0e040472c8873045e15ac0ed81810d223a1a080c03d002e057431f800901fb0d5c703405b89fe016a07dc05b005a031a07bc4ff0ad63a1207ac4ff1d0903ce1418e7281cb005c01e40b3816639fa05bce691cce077472a40b386e63a22045c7db1d19014e0f68136807b00f466880f319ae014c07a8cd5016e041c66980b30652022c003865d17d5014e08080b7199e00f46688cd500a6041c08280310ac6008a029c03d19a203cc66b80e507aa014a072c0f319ae334c66a84ff19ba02cc01e8cd102ee1ccc7a3855b01ca03d408b833f062e193404540e58166178405b8ccf007a334466a857901b600c40f080f6816f00f46688cd50ad203d42b98cdf01f6043a059c0f319ae335401e8cd119b202dc0598569199d02ce66c80e501e6335c07e8031007a334466a80b30ac6337c0558cdc81fb00f46688cd501fa334c08281018aca337a07ec03d19a233541b982d90bf22faa072ccd901e6335c01e8cd119aa02de07a8425194d00f6141803d0af2014e6698053020100f601e80f480a7158c07a403d850603940798cd719a633540898ccf007a014c5f5810d0062001415e8ca680a703cc66b840100a616441b080310796078438e80fd0e661b8c2b5858719be172430183df19b100f6649803d01e6335c66a8113199e0a0c0728beb016e04340918030821b043466a4123800a0ee465341138506043e2b780e4821b03cc66b856b012a337a083c10d020e03d2086c0f501f615ac66f4107999e008c01880f319ae069c653410581f603d40798cd70ad2333c0fb8f930976060466c826f0d0503ee0798cd708ce0f5439f8cd901f600c425d81db01e6335c0f68ccf017e329a07dc00901e6081c66b40f781e6335c23386a906da1cfc66c82f503ad023e2b680c301e600b404740f581ee03d4001803319b503de02884df19b503d667c80c319b60144018800901a6348c068c0d1001d03ce0168cd30ada0402072c10119a5034e0288215006102de00880b6819b3a14063c4ff1ce5030e26f80028027006c0098cd280e301c435980c6813716441b083df089e0372049c09304c1005600a80a700ce15bc04d40c1838e003a05ec783073a04da04ac33508ce025205bc00b19a5027e0288e23042a3b7a044c0090061021627f8e6080eb01d46a9809f1a9e02dc6a8802d1aaa071c0338089180602f46ac83d5010a35742b584bb1ab6076c0e18c92817b02f42b28d5c817b071c033857f00c102266a88d53013e353c0168d551aae0dcc05e8d5d08ce021413780891ab102f605e81c51ab502f60168d5508ba0f5405e409f9aa234f4060809f1ab903066a8802d1aaa354c0428023017b158c6ac40b384de1a1204fcd530ad6008a04cc4ff0ada356a042cd51010a01d603a8d50810b02dc1038d4e80eb354c0168d5500ea35742b9856b1a9a008c69e88671a5101d601684991aa901b600b83ba8027005c0098d5080b300b40468e7e806f1d5473240258b2a337a007c0250a0203fc036802d006e01647628ebd042a3b4c002800f01ca027c0c18eca80b303fc01b8005001e009410a80510cc21b5c02c8ebf19ca1554020405980da03fc2808025006e0164002800f042a174c04f84670302060c766842b05690166002800f042a00b409c8eb7013e19940c081830e4a3b0404c86930856181c17b8622806f0094036806701fe085462d802d18a6034c02880f517da126409180e5006e0c2a012c50101fe08540368059001e001404280b30ade0094688819b09823c942b4855b016203ec2f481d8804b001410a807503360e7c0c080bd0ad2156c058842b0a6a03ec01240bd8982085479c8005040e15a479b4075800a003c10a8d2500ea039468f4075842a34940828074816701b407f80590a020854016856f1a32066c1cf8181030603dc79785790ab602c4350408580b214042b78085033600140a9800f08e619847c781db0d8a096c0a281fb03b102160198cfa80b3140410a805100b20024042856f016603cc44f83f5070e01043978d111e5a) (ReplayFast.packedGroup 6 0x13fc7a680f10ada36d2078c051009613dc1b6889881bb001c028802f1b5209b42b8804b01b611b473585e703020372057c03f0a0600bc00d80050196010204cc0610ae2012a03ac0f1015e014404c807481e3137c057c0750006140c04c4075805a01d42b88d7e80eb02bc0e3850100ea000c42b80f110a903f627f8e9281cf00b402d40d59cca042c67840a781a23c6203dc46900f61cbc196822680f70cbc195406f86ae3122025c025005a041473e4025804a012c1418e7c8097009403d8020804b39c474780a71c2200840128e7d009601ba053c0091d1e00846db80251cfa049401e406f8202312a025cdb700de012c017406f9b6e00841d383730cba3a52025c103004100960168e8f00de00940258c4b000e008415d8db68097012c012c02d1d1e009406a8db680df01bc033802501f901be0168e8f07aa039a025c02d1d1e227c03783871b6e0084708800905710066274804a802700640094025814e0092087c02d1dc1043614d800e8217097400741078972003a000c0010279029e06980a680f701ec01e4101800e0d0400886610cca1b5c389849d1d2a04041c3845f05b1040600880070cca0d0410f82211d1d01ee08284ff1d36158c017810100f63842080ce8f020236da03dc38b002e041c0028c4b1b6e01ec12a8e8e820f36dc15c80cb1d1e15d4731410589fe15b474d4103820624cc6258479004a047a081ce7d09fe158c74d410190ce15bc73140fd820203f4738410180ce398c6db8c4b005a3a3c08080050062219c01041018772008207ec0671896001c0168e8f1b6e014e332805281bb09c406e40fb9c62014473a40f98a060082049c17501060bbc049407580ea353205bce031b5215cc72a80b71cde008c41840b7876e18d407c8705032a0e1c05b40e381c639aa02ac02100aa380c72a846b07de216202ace5500aa008207bc5690aea39a407b8da90aea39a401785731ce207b4301827308d6094c1b2879d0d4a3dc419b40f79c06038c6d440f3805a00da071c0f701e6060c090856f01c61dac01040f79cca13fc737802108161b5c031856b1ce103ce72a82e50dae04840798661023a019c73280f588160082079c2e50cce014c1828e6481cf15a401740e381ce008206ac933004101b60288e6500da076c737802d1cd22d740108da904da21640e7846903561a947a686eb01aa0dac3368369079e0f4c79f82ff02fd01b60288e6f097601b47354035838e019c61581c700ce00d460c4055838e019c1198023064a01540c180e3090e03cc61e40e38d7a1d94093812b0a4e05440f0854f01c600ba079c023064a3d3441583670a0e01d2073ce6f015639c205dcdab1ce602d473b82730976076c0f68e57039e02ec37540b581ce39e40798271016903ce0738e790ace39d407586d71f423e4a075cf4d1ee2109c4098e6481cf11b413982530f3a3d347b8836906da0dcc7328899102639d206ecf93026e00bc0ed825305820f2201dc5711cfa15d472b802f0ada026c06d8e651c0a09bc0f0829f030200ec17582f70125033617682fd034a024a05ac5691cad02a66d580a90ad2395c01080b51cfa158c14e8e7a816b36ac2b280a98136399401783d50042099c1b6809b1cca00bc010846907aa23fc39b871f06d60e1c23d409b809a38140678e75069a00bc6d584a90796008423483bf0e6e026c2b986f31cad026e05d8e7c812f002432e81a0810f01442794081805a395c034c56d0109016e0078e5680ab0dcc73281830242016c020402f810e397c0348e0d00aa39b40178e7900ce311c003803d101a21646d9402f81023a2c02a8e6d004200bc74880c700aa39b40348e0d000e1974623402f810e397c01080551cda01a4706837305b2311c0328e990ad600ba043c0971cf213fc04340978ae63a640408e8b0042119c02a8e6d00d23834037803d188e001c0b9405580aa36ca036c1c500410156010806d1d2201a470680551d1611a440a88590dae1e7472f85731d3209cc0d785ef0bda148443e85ab010f15bc74b40558ae23a6401080691c1a15d444c80550152397a036c069009a3832034c02100d2311c00280871cf200b4745806d1d3202942eb406d8ae615ac0364087802213fc74b856f0ada15ac72f8e8b010e3a62034c09700d200243938e6c80d300840348e8b010300b473c84ff0ada3a5a034c097016a39b40348081013502d605a80671cf2031e0ad803c816b02d473c89331b6502d62b98e99021600f204bc0971cf2008474880b51cda0dcc0168e8b0012060c06384870d7a1d946d98f791ea6149c234823b02ae1c3a063c02d1d1639b401e80211d220dcc00580ef1b6502d604b82831cf1025e27f8e97012e15bc72f40979b6613fc74b80211d22060c17186d7081615b474540818ad63a62036c0231cbd016e088847880a711e4010402f89fe3a5a010c0c700a6399c02d8e590042381c0408e8303c200bc0368c41000a0d542d180f28103014c0408e6680b7014c08b8e6680a7014c02d8e728043008404b8e66804303cc07d8e7f0496012407a805d1cb205b406683cb06fe0d7c18484ff1d0a00846a982230842040c05a40cd81f639fc07a84ff020a3a1204bc0971d0617e404b8e830ad239640908c41000e043a04bc097018f03ec73f40978af2014c06e8e7281030404079406d805e09a474182e90e4e)) (q (ReplayFast.packedGroup 6 0x160098e6900a2003c046810e8003003407f8011001a140c0028003042a005c0c0801d00b6000404f870b1db6060c7af81e11db21bbc2ad86a51ee2372432488a504f202fa000c00d0a06007410a80090002034478b4001800a0034281805b000207841eb401d801a08542808503000600742b180a6803b00242b180ec802f003428180050006005c74e80ed003a158c76d401d8a06000c1fc809e802f0034004830b042a140c0688d088023004c006850301f6004c28180031dae002410a80130a060344786400d8026003400280030022007472a8e69002e36a200ec0130022003427f8005000600747308e5b004e00a408a800702e208bc32e856b10de060401d804b014200ba00ec0130022003400e8daf01ca09b406f87d501210076006801d018e0082014c329003f158c017401d800e004400e86ed01be09b41f5401d8022001c00e8013000e115c2b581710c86012a00ec00d008e306400bc0f510b10046009800d000a000c0088e5b1caa009c044807b004100460098021001a000c0208011023a022401e8e6907160274234864f0e3204bc6a74011802601ec02780e507b619943a4818103061c940ca86931d11003600280031cca016c6d5826d001a004c6d58e75004202a473b80eb10b1003670280131cea00840548dab1cee11a434040058ade03040018005005200340088e051cf600840148003000a02a40208e7708d20dcc055802d009500460f685690ae604dc017804b03020f540e48daa801b00840148003000a13fc00b800d00de001c00881191b69005e0728003000a0024090802100520464020400581da00da001c013002e00c40018033007a00742b5804b0ac610f40968021008200bc00f825500560d6473b8c45000a0492015c1830141007e0098e8901d2004c1a4804e803b004c015836d003e02b400b8003006600840208031003a012c21e802d802613dc39286670e42103413980630bde3a2474985ab0b090076019801700060074020801f015a00ac1b68031005a00f401085730c6e15341c3839506ce00a4390846904aa099c3518f5b00fa0f2c40180a3000a30ea016c0130042138c0ca82f7007200942b9863704ee02e417b8195004215142af81a5058a00b4025803989ee1c943338920805b138c2b9869d08b20da4392866703aa123c72e402b803e02b400b8041000600cc010801d06461b241e5802911fe11a439b8f3f0e3e0dac1c3802b0c6e15340ca803d00620e2c2478e768057005c001803300420104364802906460f2c47f87370e3e3cfc00f80ad009600f4018803900c639da00fc0170006060400f856500560e04393818b0212156c0d2808305da093a015c01d0302007c31b85730aca005c00184e303261e0c12085ff097a00ac2a6401f808a004c01980170006012c0208021087a007c191836d01ad007e0098017000600cc1e583f1005e07240748e88802f137c00e84e3009a00cc039802f017a007c025802d0ade005a016c033003e012c039804d003a138c05e802f050600a41f58021002e07b440a827300fe04da00fc033003a012402e816d009a15cc010856b0c76007c1e5828300520fac47f85fb0dfd00a6009808a803f15cc03984e3017a0c8c190836d003e0e1c25e85ff04b609dc2a3850b067204ca00fc32306da0c842a68545032a00a428585ff026611640c08f98803b092c021801f06fd005e009827f0042017c21e8017002609bc04a8a690c063a2200bc013087a017c13f807714d2180c72e4013807e140c047803f0026005c090802d0306140418580890066031200bc03f01a6004c0908017005a00740348f131a06003c0cd826f1f1e02240198ed880d3140c01f406581ae012a01fc0c30ae2012c2b3802f002615d401f84ff00d20a4403240698186005c153403f818615c40258567005e004c00b802d1cee0a4472b4013806201440618021018600c402880130ae2012c44c836d0aea00f400b802d010200fc73b80b51b55004e2ba80510186159c017856d004201a40098071007a00b403a80470ae201f4025809900ee001c064407784de09cc6d340718ada01440384075818603ca038c0c3002e00b407e8e7680d3030c04280e68077014472e807718a9009e0078da6802f15d400b857106a5005e00b80c3019e00b40138e650ada01e2013c56d005a005c06180e70ae2159c04480d90075006e2ad80cd0126093a00bc01b00d201c406780270ae20144025803d002e01d427f8061000e15b404b8c4880eb01442b6875480d301c40168087003601a2038c5030ae20484001804b09fe019413780cf0ace00bc0f08f5f0dde1b9c15b8f610ada39bc14f860109d501962b68e60807f1a247a683348037000c0b0856d0ace01c2009c01309be000c009c01b005a00fc0098e0501760192009c03f003600b40908013011239942b3809b005e39dc1748daa802700fc00d8075005a004c2b3802f019636aa032c5711cf900fe00d807500a203fc01f8107008100fe10a820900a20224019802d0e16035200dc5030042159c00d84ff005e15c4025826f007e1bbc3758f4d1e7e0fcc0be819503021a4c0188291054d00fe0178f5f007d006e27f801b0ae2012c03280ae819303242368c18815f15b4624401b8ace01d4057801b01ba0266028809881bb01d407c80af01ba01442b8804b066a) (q (ReplayFast.packedGroup 4 0x3403380191876009c05280ee8033000c0008005002200c400b8007001a00d43d8882100160f54653802f0b0a11e413681f70d4e09e2003c067000e00d408a400d807a004c002837300020044018801700ce00646d38c19001a002c0ed81f700c200bc01283d50ad6070c6da401986e6005c033847f005e07dc7c9818100321934622401986e6002c1ed84bb1cb9005e00980671cb6310c0038daf007a09b400580908023008400b80050022022400085730ad2012c103802e802f004c6d780210026004400280890002005c6aa856f1d1a00742b485730162006400d8663066601aa00ec013009e3a2405980ab0306019200bc013007a143c2b980248023004c0f680050ae604dc02581810042004425d8daf0166035a008c1ed026e06042b9804b0ad200bc1ea846703921cfc006c4bb1b610016001800d1b52003401e8003000200140108469002239544998c3d02e6047407b81ed097639aa008c013000200340018021038e019c0028da90022009400b8e03016e038a00bc013001a000c0008005038e019c00880250aca00bc192856b00d9004661e803d001636a40e385e100aa015c735811d0c9a036a006c00f002600040e380670006014402080d304da110c13f805f001a03840cd810b13ee04ec04189bc801b034c068810d19f9) (ReplayFast.packedGroup 2 0x186000c02880310006003c0008215000a050c0a0891b0029001600280090006003c02884a50081000e0098005000600240088001000e396c0138067007a30ec0058052800f0014001800902420004010804100b2008c23f801e800700840018001000a00440188017000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34274 : (runProg 6 (evenMask 217) (s34274,get4 s34274 0) p34274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h116 h119 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u71 := (R u70 (R u69 (R u65 Z221 65) 69) 70)
  have u77 := (R u70 (R u69 (R u65 Z225 65) 69) 70)
  have u101 := (R u70 (R u69 (R u65 Z227 65) 69) 70)
  have good : Claims4 f s34274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4921,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1368,Z5545,Z1368,Z1368⟩,⟨Z2204,Z6765,Z2204,Z2204⟩,⟨Z3158,Z7490,Z3158,Z3158⟩⟩,⟨⟨(R Z404 u71 71),Z5007,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5796,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u48 Z2351 48),Z6866,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,(R Z7607 u101 101),Z3393,Z3393⟩⟩,⟨⟨Z749,Z5152,Z749,Z749⟩,⟨(R u96 Z1654 96),Z6237,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7138 u71 71),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3617,(R Z7773 u101 101),Z3617,Z3617⟩⟩,⟨⟨Z1095,Z5287,Z1095,Z1095⟩,⟨(R u70 Z1969 70),Z6515,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2965,(R Z7370 u101 101),Z2965,Z2965⟩,Z3852⟩⟩,⟨⟨⟨Z146,Z4937,Z146,Z146⟩,⟨Z1404,Z5651,Z1404,Z1404⟩,⟨Z2234,(R (R Z6785 u77 77) u101 101),Z2234,Z2234⟩,⟨Z3206,Z7521,Z3206,Z3206⟩⟩,⟨⟨Z531,Z5036,Z531,Z531⟩,⟨(R u96 Z1556 96),Z5845,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2389 112),(R Z7066 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3445,Z7690,Z3445,Z3445⟩⟩,⟨⟨Z883,Z5196,Z883,Z883⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6314 u77 77),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2754,(R Z7170 u71 71),Z2754,Z2754⟩,⟨Z3666,(R Z7802 u101 101),Z3666,Z3666⟩⟩,⟨⟨(R u119 Z1181 119),Z5327,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2044 48),Z6573,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,(R Z7408 u77 77),Z3005,Z3005⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4958,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),Z5700,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),(R Z6810 u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7545 u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z593 74),Z5065,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1582 32),(R Z5895 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R Z7086 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3500,Z7713,Z3500,Z3500⟩⟩,⟨⟨(R u51 Z955 51),Z5230,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1822,Z6362,Z1822,Z1822⟩,⟨(R u119 Z2823 119),Z7310,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3710⟩,⟨⟨(R u96 Z1244 96),Z5376,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6626 u101 101),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u121 Z3037 121),(R Z7439 u77 77),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4763⟩⟩,⟨⟨⟨Z310,Z4981,Z310,Z310⟩,⟨(R u21 Z1475 21),Z5738,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2306,Z6841,Z2306,Z2306⟩,⟨Z3325,Z7586,Z3325,Z3325⟩⟩,⟨⟨(R Z695 u6 6),Z5104,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1635 32),Z6026,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2471 48),(R Z7118 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3533,(R Z7741 u101 101),Z3533,Z3533⟩⟩,⟨⟨(R u116 Z1019 116),Z5263,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1860 116),Z6413,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2878 116),Z7344,(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z3810⟩,⟨⟨Z1316,Z5459,Z1316,Z1316⟩,⟨Z2164,Z6711,Z2164,Z2164⟩,⟨Z3105,(R Z7460 u77 77),Z3105,Z3105⟩,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4925,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1374,Z5586,Z1374,Z1374⟩,⟨Z2210,Z6770,Z2210,Z2210⟩,⟨Z3176,Z7494,Z3176,Z3176⟩⟩,⟨⟨(R u74 Z504 74),Z5016,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1522 32),Z5810,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2361 48),Z6881,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,Z7613,Z3399,Z3399⟩⟩,⟨⟨(R Z773 u77 77),Z5172,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1658 96),Z6288,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2672 116),(R Z7144 u71 71),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3632,Z7779,Z3632,Z3632⟩⟩,⟨⟨(R u70 Z1133 70),Z5292,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1981,Z6528,Z1981,Z1981⟩,⟨(R (R Z2971 u50 50) u57 57),Z7381,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3859⟩⟩,⟨⟨⟨Z154,Z4941,Z154,Z154⟩,⟨Z1408,Z5661,Z1408,Z1408⟩,⟨Z2238,(R Z6792 u77 77),Z2238,Z2238⟩,⟨Z3211,Z7528,Z3211,Z3211⟩⟩,⟨⟨(R Z538 u9 9),Z5049,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1560 96),Z5859,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),(R (R Z7071 u71 71) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3451,Z7696,Z3451,Z3451⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5201,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u51 Z1775 51),(R Z6329 u77 77),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7294 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3677,(R Z7815 u101 101),Z3677,Z3677⟩⟩,⟨⟨(R u32 Z1206 32),Z5344,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z6584,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,(R Z7413 u77 77),Z3009,Z3009⟩,Z3877⟩⟩,⟨⟨⟨(R u70 (R u69 Z277 69) 70),Z4967,(R u70 (R u69 Z277 69) 70),(R u70 (R u69 Z277 69) 70)⟩,⟨(R u96 Z1444 96),Z5707,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z6816,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7551,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z622,Z5069,Z622,Z622⟩,⟨(R u96 Z1602 96),Z5968,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),(R Z7092 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3510,Z7724,Z3510,Z3510⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5236,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1843 u52 52),Z6368,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7318,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3724⟩,⟨⟨Z1255,Z5394,Z1255,Z1255⟩,⟨(R (R Z2131 u73 73) u97 97),Z6644,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3052,(R Z7444 u77 77),Z3052,Z3052⟩,Z4775⟩⟩,⟨⟨⟨(R Z321 u5 5),Z4992,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u21 Z1481 21),Z5745,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2313,(R Z6848 u101 101),Z2313,Z2313⟩,⟨Z3331,Z7590,Z3331,Z3331⟩⟩,⟨⟨(R u74 Z716 74),Z5133,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1642 32),(R Z6116 u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),(R Z7123 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3555,(R Z7747 u101 101),Z3555,Z3555⟩⟩,⟨⟨(R u116 Z1024 116),Z5267,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6424,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7353,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,Z3826⟩,⟨⟨(R Z1333 u10 10),Z5493,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2171 74),(R Z6734 u71 71),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3121,(R (R Z7466 u77 77) u101 101),Z3121,Z3121⟩,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4929,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1379,Z5603,Z1379,Z1379⟩,⟨Z2223,Z6776,Z2223,Z2223⟩,⟨Z3182,Z7500,Z3182,Z3182⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5021,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5815,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),(R Z7054 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3427,Z7624,Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5184,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1730,(R Z6296 u77 77),Z1730,Z1730⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7150 u71 71) u101 101),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3639,Z7789,Z3639,Z3639⟩⟩,⟨⟨(R u70 Z1141 70),Z5304,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z2002 u55 55),Z6542,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u121 Z2982 121),Z7397,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3863⟩⟩,⟨⟨⟨Z165,Z4945,Z165,Z165⟩,⟨Z1412,Z5669,Z1412,Z1412⟩,⟨(R u48 Z2247 48),(R Z6798 u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3235 u55 55),Z7532,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5056,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z5866,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R (R Z7075 u71 71) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3456,Z7702,Z3456,Z3456⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5212,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1787 u33 33),(R Z6340 u77 77),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2780,(R (R Z7299 u77 77) u101 101),Z2780,Z2780⟩,⟨Z3688,Z7826,Z3688,Z3688⟩⟩,⟨⟨(R u32 Z1215 32),Z5356,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z6595,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z3019 51),(R Z7418 u77 77),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z3881⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4971,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u96 Z1451 96),Z5720,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),(R Z6831 u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3317,Z7565,Z3317,Z3317⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5074,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6000 u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z7097 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3519,Z7731,Z3519,Z3519⟩⟩,⟨⟨Z989,Z5253,Z989,Z989⟩,⟨Z1848,Z6384,Z1848,Z1848⟩,⟨(R (R Z2861 u52 52) u55 55),Z7323,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩,Z3758⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5414,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2141,Z6684,Z2141,Z2141⟩,⟨(R Z3073 u52 52),(R Z7450 u77 77),(R Z3073 u52 52),(R Z3073 u52 52)⟩,Z4781⟩⟩,⟨⟨⟨Z359,Z4996,Z359,Z359⟩,⟨Z1485,Z5750,Z1485,Z1485⟩,⟨(R Z2342 u101 101),Z6854,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3339,Z7596,Z3339,Z3339⟩⟩,⟨⟨Z737,Z5140,Z737,Z737⟩,⟨(R u96 Z1646 96),(R Z6150 u71 71),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2480 112),(R Z7128 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3561,Z7753,Z3561,Z3561⟩⟩,⟨⟨(R u116 Z1031 116),Z5271,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1929,Z6446,Z1929,Z1929⟩,⟨(R u121 (R u113 Z2936 113) 121),Z7360,(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩,Z3830⟩,⟨⟨(R u74 Z1347 74),Z5507,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2182 74),(R Z6739 u71 71),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u121 Z3132 121),(R Z7472 u77 77),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4933,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1395,Z5624,Z1395,Z1395⟩,⟨Z2229,(R Z6780 u77 77),Z2229,Z2229⟩,⟨Z3193,Z7515,Z3193,Z3193⟩⟩,⟨⟨Z519,Z5031,Z519,Z519⟩,⟨(R u96 Z1546 96),Z5838,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),(R Z7059 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3436,Z7631,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5192,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6309 u77 77),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2734,(R Z7156 u71 71),Z2734,Z2734⟩,⟨Z3653,Z7796,Z3653,Z3653⟩⟩,⟨⟨(R u21 Z1151 21),Z5308,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2032 48),Z6564,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2991,(R Z7402 u77 77),Z2991,Z2991⟩,Z3869⟩⟩,⟨⟨⟨Z187,Z4950,Z187,Z187⟩,⟨(R u32 Z1420 32),Z5686,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z6805,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u119 Z3252 119),Z7538,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z586 u10 10),Z5060,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1578 32),Z5871,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R (R Z7081 u71 71) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3491,(R Z7707 u101 101),Z3491,Z3491⟩⟩,⟨⟨Z936,Z5220,Z936,Z936⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6348 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7305 u77 77),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3703,Z7848,Z3703,Z3703⟩⟩,⟨⟨(R u96 Z1229 96),Z5363,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,(R Z6618 u101 101),Z2084,Z2084⟩,⟨(R u121 Z3029 121),(R Z7434 u77 77),(R u121 Z3029 121),(R u121 Z3029 121)⟩,Z3886⟩⟩,⟨⟨⟨Z305,Z4976,Z305,Z305⟩,⟨(R u96 Z1458 96),Z5726,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,Z6837,Z2295,Z2295⟩,⟨Z3321,(R Z7580 u101 101),Z3321,Z3321⟩⟩,⟨⟨Z681,Z5091,Z681,Z681⟩,⟨(R u32 Z1628 32),Z6018,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2463 48),(R Z7102 u71 71),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3525,Z7736,Z3525,Z3525⟩⟩,⟨⟨(R Z1015 u52 52),Z5259,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1853,Z6398,Z1853,Z1853⟩,⟨(R Z2866 u52 52),Z7329,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3762⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5450,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2153,Z6705,Z2153,Z2153⟩,⟨(R u116 Z3080 116),(R Z7454 u77 77),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4817⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5001,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R Z1514 u85 85),Z5771,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6860 u101 101),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3384,Z7602,Z3384,Z3384⟩⟩,⟨⟨Z741,Z5144,Z741,Z741⟩,⟨(R u96 Z1650 96),(R Z6162 u71 71),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2484 112),(R Z7134 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3613,Z7767,Z3613,Z3613⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5280,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u70 Z1963 70),Z6498,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2946,Z7365,Z2946,Z2946⟩,Z3845⟩,⟨⟨Z1355,Z5540,Z1355,Z1355⟩,⟨Z2193,(R Z6745 u71 71),Z2193,Z2193⟩,⟨Z3141,(R Z7482 u77 77),Z3141,Z3141⟩,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4922,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1370,Z5546,Z1370,Z1370⟩,⟨Z2205,Z6766,Z2205,Z2205⟩,⟨Z3163,Z7491,Z3163,Z3163⟩⟩,⟨⟨(R u74 Z497 74),Z5010,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1519,Z5801,Z1519,Z1519⟩,⟨(R u48 Z2352 48),Z6867,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R Z7609 u101 101),Z3394,Z3394⟩⟩,⟨⟨Z769,Z5160,Z769,Z769⟩,⟨(R u96 Z1655 96),Z6274,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7140 u71 71),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3618,(R Z7774 u101 101),Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1102 21),Z5288,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u70 Z1970 70),Z6516,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7374 u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3854⟩⟩,⟨⟨⟨Z151,Z4938,Z151,Z151⟩,⟨Z1405,Z5652,Z1405,Z1405⟩,⟨Z2235,(R Z6786 u77 77),Z2235,Z2235⟩,⟨Z3207,Z7522,Z3207,Z3207⟩⟩,⟨⟨(R Z533 u9 9),Z5042,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1557 96),Z5846,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2390 112),(R Z7067 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3446,Z7692,Z3446,Z3446⟩⟩,⟨⟨Z894,Z5197,Z894,Z894⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6318 u77 77) u101 101),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7171 u71 71),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3668,(R Z7809 u101 101),Z3668,Z3668⟩⟩,⟨⟨(R u119 Z1192 119),Z5337,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2045 48),Z6574,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z7409 u77 77),Z3006,Z3006⟩,Z3874⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4960,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1431 32),Z5701,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2266,Z6811,Z2266,Z2266⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7547,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z594 74),Z5066,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1599 96),Z5934,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),(R (R Z7087 u71 71) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3503,Z7715,Z3503,Z3503⟩⟩,⟨⟨(R u51 Z956 51),Z5231,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1831,Z6364,Z1831,Z1831⟩,⟨(R u119 Z2833 119),Z7311,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3715⟩,⟨⟨(R u96 Z1245 96),Z5377,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,(R Z6628 u101 101),Z2110,Z2110⟩,⟨(R u121 Z3038 121),(R Z7441 u77 77),(R u121 Z3038 121),(R u121 Z3038 121)⟩,Z4767⟩⟩,⟨⟨⟨Z317,Z4983,Z317,Z317⟩,⟨Z1476,Z5742,Z1476,Z1476⟩,⟨Z2307,Z6845,Z2307,Z2307⟩,⟨Z3326,Z7587,Z3326,Z3326⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5110,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1636 32),Z6028,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2472 112),(R Z7119 u71 71),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3536,(R Z7743 u101 101),Z3536,Z3536⟩⟩,⟨⟨Z1021,Z5264,Z1021,Z1021⟩,⟨Z1866,Z6415,Z1866,Z1866⟩,⟨(R u121 (R u113 Z2921 113) 121),(R Z7345 u101 101),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z3813⟩,⟨⟨Z1325,Z5476,Z1325,Z1325⟩,⟨Z2167,Z6712,Z2167,Z2167⟩,⟨Z3108,(R (R Z7461 u77 77) u101 101),Z3108,Z3108⟩,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4926,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1375,Z5587,Z1375,Z1375⟩,⟨Z2212,(R Z6771 u101 101),Z2212,Z2212⟩,⟨Z3179,Z7496,Z3179,Z3179⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5018,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5812,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2362 48),Z6882,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3422,Z7615,Z3422,Z3422⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5173,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1712,Z6290,Z1712,Z1712⟩,⟨(R u116 Z2673 116),(R (R Z7145 u71 71) u101 101),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3633,Z7780,Z3633,Z3633⟩⟩,⟨⟨(R u70 Z1137 70),Z5293,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1990,Z6532,Z1990,Z1990⟩,⟨(R u121 Z2973 121),Z7382,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3860⟩⟩,⟨⟨⟨Z158,Z4942,Z158,Z158⟩,⟨Z1409,Z5662,Z1409,Z1409⟩,⟨Z2240,Z6793,Z2240,Z2240⟩,⟨Z3223,Z7529,Z3223,Z3223⟩⟩,⟨⟨Z548,Z5050,Z548,Z548⟩,⟨(R u96 Z1561 96),Z5862,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),(R (R Z7072 u71 71) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3452,(R Z7697 u101 101),Z3452,Z3452⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5203,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u51 Z1782 51),(R Z6330 u77 77),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2774,(R Z7296 u77 77),Z2774,Z2774⟩,⟨Z3680,(R Z7816 u101 101),Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1209 32),Z5346,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6589,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3016 51),(R Z7414 u77 77),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z3878⟩⟩,⟨⟨⟨(R u70 (R u69 Z281 69) 70),Z4968,(R u70 (R u69 Z281 69) 70),(R u70 (R u69 Z281 69) 70)⟩,⟨(R u96 Z1445 96),Z5711,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z6817,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7559,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z628,Z5070,Z628,Z628⟩,⟨(R u96 Z1603 96),Z5976,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),(R Z7093 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3512,Z7725,Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5237,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1845,(R Z6372 u101 101),Z1845,Z1845⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7319,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3725⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5397,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2136,Z6648,Z2136,Z2136⟩,⟨Z3055,(R (R Z7445 u77 77) u101 101),Z3055,Z3055⟩,Z4776⟩⟩,⟨⟨⟨(R Z324 u5 5),Z4993,(R Z324 u5 5),(R Z324 u5 5)⟩,⟨Z1482,Z5746,Z1482,Z1482⟩,⟨Z2314,Z6849,Z2314,Z2314⟩,⟨Z3333,Z7592,Z3333,Z3333⟩⟩,⟨⟨Z724,Z5137,Z724,Z724⟩,⟨(R u96 Z1643 96),(R Z6120 u71 71),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),(R Z7125 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3557,Z7749,Z3557,Z3557⟩⟩,⟨⟨(R u116 Z1025 116),Z5268,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6432,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7354 u101 101),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z3827⟩,⟨⟨(R u74 Z1339 74),Z5501,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2172 74),(R Z6735 u71 71),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7467 u77 77) u101 101),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4930,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1380,Z5607,Z1380,Z1380⟩,⟨Z2224,Z6777,Z2224,Z2224⟩,⟨Z3184,Z7512,Z3184,Z3184⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5028,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1533 32),Z5816,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),(R Z7055 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3432,Z7625,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5185,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6298 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7151 u71 71) u101 101),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3641,Z7790,Z3641,Z3641⟩⟩,⟨⟨(R Z1143 u85 85),Z5305,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u119 Z2009 119),Z6544,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2984,(R Z7398 u77 77),Z2984,Z2984⟩,Z3864⟩⟩,⟨⟨⟨Z184,Z4946,Z184,Z184⟩,⟨Z1413,Z5671,Z1413,Z1413⟩,⟨(R u48 Z2248 48),Z6799,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3236 u55 55),Z7534,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z563 u67 67),Z5057,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1575 32),Z5867,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R (R Z7077 u71 71) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3460,Z7703,Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5213,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1796,(R Z6342 u77 77),Z1796,Z1796⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7300 u77 77),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3697,Z7830,Z3697,Z3697⟩⟩,⟨⟨(R u32 Z1218 32),Z5358,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z6597,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3022 u57 57),(R Z7420 u77 77),(R Z3022 u57 57),(R Z3022 u57 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4972,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u96 Z1452 96),Z5722,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z6832,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3318,Z7566,Z3318,Z3318⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5077,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z6002,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2459 48),(R Z7098 u71 71),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3521,Z7732,Z3521,Z3521⟩⟩,⟨⟨Z992,Z5256,Z992,Z992⟩,⟨(R u116 Z1850 116),Z6390,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z7324 u101 101),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z3759⟩,⟨⟨Z1281,Z5417,Z1281,Z1281⟩,⟨Z2142,Z6686,Z2142,Z2142⟩,⟨Z3075,(R Z7451 u77 77),Z3075,Z3075⟩,Z4782⟩⟩,⟨⟨⟨Z360,Z4997,Z360,Z360⟩,⟨(R u21 Z1486 21),Z5751,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6855,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3341,(R Z7597 u101 101),Z3341,Z3341⟩⟩,⟨⟨Z738,Z5141,Z738,Z738⟩,⟨(R u96 Z1647 96),(R Z6152 u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2481 112),(R (R Z7129 u71 71) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3564,Z7761,Z3564,Z3564⟩⟩,⟨⟨(R u116 Z1035 116),Z5272,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1930,Z6448,Z1930,Z1930⟩,⟨(R u121 (R u113 Z2937 113) 121),Z7361,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩,Z3831⟩,⟨⟨(R u74 Z1350 74),Z5508,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2183,(R (R Z6740 u71 71) u101 101),Z2183,Z2183⟩,⟨Z3135,(R Z7473 u77 77),Z3135,Z3135⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4934,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1400,Z5632,Z1400,Z1400⟩,⟨Z2230,(R Z6782 u77 77),Z2230,Z2230⟩,⟨Z3201,Z7517,Z3201,Z3201⟩⟩,⟨⟨Z522,Z5033,Z522,Z522⟩,⟨(R u96 Z1547 96),Z5840,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2386 112),(R (R Z7060 u71 71) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3437,Z7632,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5193,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,(R Z6310 u77 77),Z1749,Z1749⟩,⟨Z2748,(R Z7157 u71 71),Z2748,Z2748⟩,⟨Z3661,(R Z7798 u101 101),Z3661,Z3661⟩⟩,⟨⟨(R u21 Z1160 21),Z5309,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2035 48),Z6566,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2998 u114 114),(R (R Z7403 u77 77) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3870⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4951,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1424 32),Z5692,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2255 48),Z6807,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3253,(R Z7539 u101 101),Z3253,Z3253⟩⟩,⟨⟨(R Z588 u10 10),Z5062,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1579 32),Z5872,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),(R Z7082 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3493,(R Z7709 u101 101),Z3493,Z3493⟩⟩,⟨⟨(R u51 Z945 51),Z5224,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6349,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z2786 u114 114),(R Z7306 u77 77),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3704,Z7852,Z3704,Z3704⟩⟩,⟨⟨(R u96 Z1232 96),Z5365,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6619 u101 101),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3031,(R Z7435 u77 77),Z3031,Z3031⟩,Z4734⟩⟩,⟨⟨⟨Z306,Z4977,Z306,Z306⟩,⟨Z1466,Z5727,Z1466,Z1466⟩,⟨Z2300,Z6838,Z2300,Z2300⟩,⟨Z3322,Z7581,Z3322,Z3322⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z5097,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1629 32),Z6020,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2465 48),(R Z7104 u71 71),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3528,Z7738,Z3528,Z3528⟩⟩,⟨⟨Z1016,Z5260,Z1016,Z1016⟩,⟨(R u116 Z1854 116),Z6400,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7330,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z3763⟩,⟨⟨Z1307,Z5451,Z1307,Z1307⟩,⟨(R Z2158 u10 10),Z6707,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u116 Z3092 116),(R Z7456 u77 77),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4848⟩⟩,⟨⟨⟨Z378,Z5002,Z378,Z378⟩,⟨(R Z1515 u77 77),Z5776,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2348,(R Z6861 u101 101),Z2348,Z2348⟩,⟨Z3385,Z7603,Z3385,Z3385⟩⟩,⟨⟨Z742,Z5145,Z742,Z742⟩,⟨(R u96 Z1651 96),(R Z6166 u71 71),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2485 112),(R Z7135 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,Z7768,Z3614,Z3614⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5281,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1966 70),Z6499,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2958,Z7367,Z2958,Z2958⟩,Z3847⟩,⟨⟨Z1360,Z5541,Z1360,Z1360⟩,⟨Z2201,(R Z6746 u71 71),Z2201,Z2201⟩,⟨(R u121 Z3143 121),(R Z7486 u77 77),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4923,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1371,Z5548,Z1371,Z1371⟩,⟨Z2208,Z6768,Z2208,Z2208⟩,⟨Z3167,Z7492,Z3167,Z3167⟩⟩,⟨⟨(R u74 Z498 74),Z5013,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1520 32),Z5807,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2359 48),Z6868,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,(R Z7610 u101 101),Z3395,Z3395⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5164,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1656 96),Z6276,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R Z7142 u71 71),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,⟨Z3619,(R Z7775 u101 101),Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1104 21),Z5289,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1971 u101 101),Z6523,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7375 u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3855⟩⟩,⟨⟨⟨Z152,Z4939,Z152,Z152⟩,⟨Z1406,Z5653,Z1406,Z1406⟩,⟨Z2236,(R Z6790 u77 77),Z2236,Z2236⟩,⟨Z3208,(R Z7523 u101 101),Z3208,Z3208⟩⟩,⟨⟨(R Z534 u9 9),Z5044,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1558 96),Z5849,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2401,(R (R Z7068 u71 71) u77 77),Z2401,Z2401⟩,⟨Z3447,Z7694,Z3447,Z3447⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5198,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,(R Z6322 u77 77),Z1765,Z1765⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7172 u71 71),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3670,(R Z7810 u101 101),Z3670,Z3670⟩⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z5340,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u48 Z2047 48),Z6575,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z3007 51),(R Z7410 u77 77),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z3875⟩⟩,⟨⟨⟨(R u70 (R u69 Z275 69) 70),Z4963,(R u70 (R u69 Z275 69) 70),(R u70 (R u69 Z275 69) 70)⟩,⟨(R u32 Z1432 32),Z5704,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z6813,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7549,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z616,Z5067,Z616,Z616⟩,⟨(R u96 Z1600 96),Z5943,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),(R Z7088 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3505,Z7716,Z3505,Z3505⟩⟩,⟨⟨(R Z957 u17 17),Z5232,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1833,Z6365,Z1833,Z1833⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7312 u101 101),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3716⟩,⟨⟨(R u96 Z1247 96),Z5379,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u121 Z2112 121),Z6636,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3044,(R Z7442 u77 77),Z3044,Z3044⟩,Z4770⟩⟩,⟨⟨⟨Z318,Z4985,Z318,Z318⟩,⟨Z1478,Z5743,Z1478,Z1478⟩,⟨Z2311,Z6846,Z2311,Z2311⟩,⟨Z3327,Z7588,Z3327,Z3327⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z5122,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u32 Z1638 32),(R Z6108 u71 71),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2473 112),(R (R Z7120 u71 71) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3540,(R Z7745 u101 101),Z3540,Z3540⟩⟩,⟨⟨(R u116 Z1022 116),Z5265,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1873,Z6421,Z1873,Z1873⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7350,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z3816⟩,⟨⟨(R Z1328 u10 10),Z5479,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2169 74),(R Z6732 u71 71),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3109,(R (R Z7463 u77 77) u101 101),Z3109,Z3109⟩,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4927,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1376,Z5588,Z1376,Z1376⟩,⟨Z2214,Z6772,Z2214,Z2214⟩,⟨Z3180,Z7498,Z3180,Z3180⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5019,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5813,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2363 48),Z6883,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3424,Z7616,Z3424,Z3424⟩⟩,⟨⟨(R Z775 u71 71),Z5178,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1723,Z6292,Z1723,Z1723⟩,⟨(R u116 Z2674 116),(R (R Z7147 u71 71) u101 101),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3635,Z7781,Z3635,Z3635⟩⟩,⟨⟨(R u70 Z1138 70),Z5298,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1992,Z6536,Z1992,Z1992⟩,⟨(R u121 Z2978 121),Z7395,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3861⟩⟩,⟨⟨⟨Z159,Z4943,Z159,Z159⟩,⟨Z1410,Z5665,Z1410,Z1410⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨(R Z3233 u55 55),Z7530,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5053,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1572,Z5864,Z1572,Z1572⟩,⟨(R u48 Z2405 48),(R (R Z7073 u71 71) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,Z7698,Z3454,Z3454⟩⟩,⟨⟨Z920,Z5205,Z920,Z920⟩,⟨(R u51 Z1784 51),(R Z6332 u77 77),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨Z2775,(R Z7297 u77 77),Z2775,Z2775⟩,⟨Z3682,(R Z7817 u101 101),Z3682,Z3682⟩⟩,⟨⟨(R u32 Z1210 32),Z5353,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6591,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z3017 51),(R (R Z7415 u77 77) u101 101),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z3879⟩⟩,⟨⟨⟨(R u70 (R u69 Z282 69) 70),Z4969,(R u70 (R u69 Z282 69) 70),(R u70 (R u69 Z282 69) 70)⟩,⟨(R u96 Z1446 96),Z5712,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),Z6829,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7560,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z634,Z5071,Z634,Z634⟩,⟨(R u96 Z1604 96),Z5980,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R Z7094 u71 71),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3515,Z7726,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5242,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1846,Z6374,Z1846,Z1846⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7321,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3733⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5403,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2138,Z6650,Z2138,Z2138⟩,⟨Z3056,(R Z7446 u77 77),Z3056,Z3056⟩,Z4779⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4994,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1483 21),Z5748,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2315,Z6851,Z2315,Z2315⟩,⟨Z3335,Z7594,Z3335,Z3335⟩⟩,⟨⟨Z735,Z5138,Z735,Z735⟩,⟨(R u96 Z1644 96),(R Z6132 u71 71),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),(R Z7126 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3559,Z7751,Z3559,Z3559⟩⟩,⟨⟨(R u116 Z1028 116),Z5269,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7355,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩,Z3828⟩,⟨⟨(R u74 Z1341 74),Z5503,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2177 74),(R Z6737 u71 71),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7469 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4931,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1388,Z5610,Z1388,Z1388⟩,⟨Z2226,Z6778,Z2226,Z2226⟩,⟨Z3189,Z7513,Z3189,Z3189⟩⟩,⟨⟨Z512,Z5029,Z512,Z512⟩,⟨(R u32 Z1534 32),Z5834,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),(R Z7057 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3433,Z7626,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5186,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6306 u77 77),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7153 u71 71),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3644,Z7794,Z3644,Z3644⟩⟩,⟨⟨Z1148,Z5306,Z1148,Z1148⟩,⟨(R u119 Z2020 119),Z6552,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2985,(R Z7400 u77 77),Z2985,Z2985⟩,Z3866⟩⟩,⟨⟨⟨Z185,Z4947,Z185,Z185⟩,⟨(R u32 Z1414 32),Z5678,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2249 48),Z6803,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u119 Z3248 119),Z7536,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5058,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),Z5868,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),(R (R Z7079 u71 71) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,Z7704,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5217,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6344 u77 77),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7302 u77 77),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3699,Z7832,Z3699,Z3699⟩⟩,⟨⟨(R u32 Z1219 32),Z5360,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z6604 u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z3026 121),(R Z7421 u77 77),(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4973,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1456 96),Z5723,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),Z6834,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3319,Z7578,Z3319,Z3319⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5078,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z6004,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R (R Z7099 u71 71) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3522,(R Z7733 u101 101),Z3522,Z3522⟩⟩,⟨⟨Z1010,Z5257,Z1010,Z1010⟩,⟨Z1851,Z6392,Z1851,Z1851⟩,⟨(R Z2864 u55 55),Z7325,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3760⟩,⟨⟨(R u121 Z1284 121),Z5440,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z2144,Z6688,Z2144,Z2144⟩,⟨(R Z3077 u52 52),(R Z7452 u77 77),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4801⟩⟩,⟨⟨⟨Z372,Z4999,Z372,Z372⟩,⟨Z1489,Z5752,Z1489,Z1489⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6856 u101 101),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3352,Z7598,Z3352,Z3352⟩⟩,⟨⟨Z739,Z5142,Z739,Z739⟩,⟨(R u96 Z1648 96),(R Z6158 u71 71),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2482 112),(R Z7130 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,Z7762,Z3566,Z3566⟩⟩,⟨⟨Z1036,Z5274,Z1036,Z1036⟩,⟨Z1932,Z6496,Z1932,Z1932⟩,⟨(R u121 (R u113 Z2939 113) 121),(R Z7362 u101 101),(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩,Z3832⟩,⟨⟨(R u74 Z1352 74),Z5529,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2189,(R Z6741 u71 71),Z2189,Z2189⟩,⟨(R u121 Z3137 121),(R Z7480 u77 77),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4935,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1401,Z5645,Z1401,Z1401⟩,⟨Z2232,(R Z6783 u77 77),Z2232,Z2232⟩,⟨Z3202,Z7519,Z3202,Z3202⟩⟩,⟨⟨Z529,Z5034,Z529,Z529⟩,⟨(R u96 Z1548 96),Z5843,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),(R Z7061 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3439,Z7688,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5194,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6311 u77 77),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2749,(R Z7164 u71 71),Z2749,Z2749⟩,⟨Z3663,(R Z7800 u101 101),Z3663,Z3663⟩⟩,⟨⟨(R u21 Z1162 21),Z5310,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2038 48),Z6568,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,(R Z7404 u77 77),Z2999,Z2999⟩,Z3871⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4952,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),Z5697,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),Z6808,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3260,(R Z7543 u101 101),Z3260,Z3260⟩⟩,⟨⟨Z590,Z5063,Z590,Z590⟩,⟨(R u32 Z1580 32),(R Z5882 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),(R Z7084 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,(R Z7710 u101 101),Z3495,Z3495⟩⟩,⟨⟨(R u51 Z946 51),Z5225,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6352,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u119 Z2821 119),Z7307,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3706⟩,⟨⟨(R u96 Z1235 96),Z5368,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6620 u101 101),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R (R Z7436 u77 77) u101 101),Z3032,Z3032⟩,Z4751⟩⟩,⟨⟨⟨Z308,Z4978,Z308,Z308⟩,⟨Z1472,Z5732,Z1472,Z1472⟩,⟨Z2302,Z6839,Z2302,Z2302⟩,⟨Z3323,Z7583,Z3323,Z3323⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z5100,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1632 32),Z6022,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2466 48),(R Z7105 u71 71),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3530,Z7739,Z3530,Z3530⟩⟩,⟨⟨Z1017,Z5261,Z1017,Z1017⟩,⟨(R u116 Z1856 116),Z6411,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7331,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z3764⟩,⟨⟨Z1309,Z5452,Z1309,Z1309⟩,⟨(R Z2159 u10 10),Z6708,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u116 Z3093 116),(R Z7458 u77 77),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4853⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5004,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5785,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2349 48),(R Z6862 u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3388,Z7604,Z3388,Z3388⟩⟩,⟨⟨Z744,Z5146,Z744,Z744⟩,⟨(R u96 Z1652 96),(R Z6168 u71 71),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2487 112),(R Z7136 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,(R Z7769 u101 101),Z3615,Z3615⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5283,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1967,(R Z6504 u101 101),Z1967,Z1967⟩,⟨Z2959,Z7368,Z2959,Z2959⟩,Z3848⟩,⟨⟨Z1362,Z5543,Z1362,Z1362⟩,⟨Z2202,(R Z6747 u71 71),Z2202,Z2202⟩,⟨(R u121 Z3144 121),(R Z7487 u77 77),(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4924,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1373,Z5583,Z1373,Z1373⟩,⟨Z2209,Z6769,Z2209,Z2209⟩,⟨Z3175,(R Z7493 u101 101),Z3175,Z3175⟩⟩,⟨⟨(R u74 Z501 74),Z5014,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1521 32),Z5809,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2360 48),Z6876,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,(R Z7611 u101 101),Z3397,Z3397⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5167,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1657 96),Z6282,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2671 116),(R Z7143 u71 71),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3620,Z7777,Z3620,Z3620⟩⟩,⟨⟨(R Z1121 u6 6),Z5290,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1977,Z6524,Z1977,Z1977⟩,⟨(R (R Z2970 u50 50) u57 57),Z7378,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3858⟩⟩,⟨⟨⟨Z153,Z4940,Z153,Z153⟩,⟨Z1407,Z5658,Z1407,Z1407⟩,⟨Z2237,(R Z6791 u77 77),Z2237,Z2237⟩,⟨Z3210,Z7524,Z3210,Z3210⟩⟩,⟨⟨(R Z536 u9 9),Z5046,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1559 96),Z5852,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),(R (R Z7069 u71 71) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3449,Z7695,Z3449,Z3449⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5199,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u51 Z1773 51),(R Z6324 u77 77),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7293 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3672,(R Z7811 u101 101),Z3672,Z3672⟩⟩,⟨⟨(R u32 Z1203 32),Z5342,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z6576,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z3008 51),(R Z7412 u77 77),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z3876⟩⟩,⟨⟨⟨(R u70 (R u69 Z276 69) 70),Z4966,(R u70 (R u69 Z276 69) 70),(R u70 (R u69 Z276 69) 70)⟩,⟨(R u96 Z1440 96),Z5706,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z6815,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7550,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z621,Z5068,Z621,Z621⟩,⟨(R u96 Z1601 96),Z5951,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z7090 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3509,Z7717,Z3509,Z3509⟩⟩,⟨⟨Z967,Z5233,Z967,Z967⟩,⟨(R Z1839 u52 52),Z6367,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7313,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3719⟩,⟨⟨Z1254,Z5380,Z1254,Z1254⟩,⟨(R u121 Z2121 121),Z6642,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3050 u115 115),(R Z7443 u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4773⟩⟩,⟨⟨⟨Z320,Z4991,Z320,Z320⟩,⟨(R u21 Z1480 21),Z5744,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2312,Z6847,Z2312,Z2312⟩,⟨Z3328,(R Z7589 u101 101),Z3328,Z3328⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z5127,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u32 Z1640 32),(R (R Z6110 u71 71) u77 77),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2474 112),(R Z7121 u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3553,(R Z7746 u101 101),Z3553,Z3553⟩⟩,⟨⟨Z1023,Z5266,Z1023,Z1023⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6422,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u121 (R u113 Z2927 113) 121),Z7351,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,Z3823⟩,⟨⟨(R Z1330 u10 10),Z5480,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2170,(R (R Z6733 u71 71) u77 77),Z2170,Z2170⟩,⟨Z3115,(R (R Z7465 u77 77) u101 101),Z3115,Z3115⟩,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4928,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1377,Z5597,Z1377,Z1377⟩,⟨Z2217,Z6774,Z2217,Z2217⟩,⟨Z3181,Z7499,Z3181,Z3181⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5020,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5814,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),(R (R Z7053 u71 71) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3425,Z7617,Z3425,Z3425⟩⟩,⟨⟨Z777,Z5183,Z777,Z777⟩,⟨Z1725,(R Z6294 u77 77),Z1725,Z1725⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7149 u71 71) u101 101),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3637,Z7788,Z3637,Z3637⟩⟩,⟨⟨(R u70 Z1140 70),Z5303,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1998 u55 55),(R Z6540 u101 101),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u121 Z2979 121),Z7396,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3862⟩⟩,⟨⟨⟨Z164,Z4944,Z164,Z164⟩,⟨Z1411,Z5666,Z1411,Z1411⟩,⟨(R u48 Z2243 48),Z6797,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,(R Z7531 u101 101),Z3234,Z3234⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5055,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),Z5865,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R (R (R Z7074 u71 71) u77 77) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3455,Z7700,Z3455,Z3455⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5211,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u51 Z1785 51),(R Z6338 u77 77),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2776,(R Z7298 u77 77),Z2776,Z2776⟩,⟨Z3684,Z7825,Z3684,Z3684⟩⟩,⟨⟨(R u32 Z1212 32),Z5355,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),Z6593,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R Z7416 u77 77),Z3018,Z3018⟩,Z3880⟩⟩,⟨⟨⟨(R u70 (R u69 Z283 69) 70),Z4970,(R u70 (R u69 Z283 69) 70),(R u70 (R u69 Z283 69) 70)⟩,⟨(R u96 Z1450 96),Z5719,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z6830,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7564,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5072,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z5992,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R Z7096 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3517,Z7730,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5247,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1847 116),Z6376,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2840,Z7322,Z2840,Z2840⟩,Z3756⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5405,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2139,Z6680,Z2139,Z2139⟩,⟨Z3068,(R Z7448 u77 77),Z3068,Z3068⟩,Z4780⟩⟩,⟨⟨⟨Z353,Z4995,Z353,Z353⟩,⟨(R u21 Z1484 21),Z5749,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2318,Z6853,Z2318,Z2318⟩,⟨Z3337,Z7595,Z3337,Z3337⟩⟩,⟨⟨Z736,Z5139,Z736,Z736⟩,⟨(R u96 Z1645 96),(R Z6144 u71 71),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2479 112),(R Z7127 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3560,Z7752,Z3560,Z3560⟩⟩,⟨⟨(R u116 Z1030 116),Z5270,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1925,Z6444,Z1925,Z1925⟩,⟨(R u121 (R u113 Z2934 113) 121),Z7359,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩,Z3829⟩,⟨⟨(R u74 Z1343 74),Z5505,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2180 74),(R Z6738 u71 71),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7471 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4932,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1394,Z5611,Z1394,Z1394⟩,⟨Z2228,(R Z6779 u77 77),Z2228,Z2228⟩,⟨Z3192,(R Z7514 u101 101),Z3192,Z3192⟩⟩,⟨⟨Z518,Z5030,Z518,Z518⟩,⟨(R u32 Z1535 32),Z5837,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),(R Z7058 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3434,Z7630,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5189,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6308 u77 77),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7155 u71 71),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3651,Z7795,Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1149 21),Z5307,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2025 u71 71) u101 101),Z6560,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2988,(R Z7401 u77 77),Z2988,Z2988⟩,Z3868⟩⟩,⟨⟨⟨Z186,Z4949,Z186,Z186⟩,⟨(R u32 Z1419 32),Z5679,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2253 48),Z6804,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u119 Z3251 119),Z7537,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z565,Z5059,Z565,Z565⟩,⟨(R u32 Z1577 32),Z5870,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),(R (R Z7080 u71 71) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3488,(R Z7705 u101 101),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5218,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6346 u77 77),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7304 u77 77),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3701,Z7846,Z3701,Z3701⟩⟩,⟨⟨(R u32 Z1221 32),Z5362,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,(R Z6612 u101 101),Z2083,Z2083⟩,⟨(R u121 Z3028 121),(R Z7422 u77 77),(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4974,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u96 Z1457 96),Z5724,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),Z6836,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3320,Z7579,Z3320,Z3320⟩⟩,⟨⟨Z671,Z5083,Z671,Z671⟩,⟨(R u32 Z1627 32),Z6012,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),(R Z7100 u71 71),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3524,Z7734,Z3524,Z3524⟩⟩,⟨⟨(R Z1014 u52 52),Z5258,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1852 116),Z6396,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7327,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3761⟩,⟨⟨(R u121 Z1287 121),Z5442,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2150,Z6703,Z2150,Z2150⟩,⟨(R Z3078 u52 52),(R (R Z7453 u77 77) u101 101),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4810⟩⟩,⟨⟨⟨(R Z375 u6 6),Z5000,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5762,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6858 u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3359,Z7600,Z3359,Z3359⟩⟩,⟨⟨Z740,Z5143,Z740,Z740⟩,⟨(R u96 Z1649 96),(R Z6160 u71 71),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R Z7132 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,Z7766,Z3589,Z3589⟩⟩,⟨⟨(R u21 Z1044 21),Z5275,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1950 u6 6),Z6497,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u121 Z2942 121),Z7363,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3842⟩,⟨⟨(R u74 Z1353 74),Z5537,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2192,(R Z6743 u71 71),Z2192,Z2192⟩,⟨(R u121 Z3138 121),(R Z7481 u77 77),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4907⟩⟩⟩,⟨⟨⟨⟨Z141,Z4936,Z141,Z141⟩,⟨Z1403,Z5649,Z1403,Z1403⟩,⟨Z2233,(R Z6784 u77 77),Z2233,Z2233⟩,⟨Z3204,Z7520,Z3204,Z3204⟩⟩,⟨⟨Z530,Z5035,Z530,Z530⟩,⟨(R u96 Z1549 96),Z5844,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2388 112),(R Z7065 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3443,(R Z7689 u101 101),Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5195,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6312 u77 77),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2750,(R Z7165 u71 71),Z2750,Z2750⟩,⟨Z3665,(R Z7801 u101 101),Z3665,Z3665⟩⟩,⟨⟨(R Z1173 u55 55),Z5312,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2039 48),(R Z6572 u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u51 Z3004 51),(R Z7406 u77 77),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z3872⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4956,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),Z5699,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),Z6809,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3264,(R Z7544 u101 101),Z3264,Z3264⟩⟩,⟨⟨(R Z591 u10 10),Z5064,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1581 32),(R Z5883 u71 71),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z7085 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3496,(R Z7711 u101 101),Z3496,Z3496⟩⟩,⟨⟨(R u51 Z954 51),Z5227,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1818,Z6359,Z1818,Z1818⟩,⟨(R u119 Z2822 119),Z7309,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3708⟩,⟨⟨(R u96 Z1238 96),Z5375,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6624 u101 101),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R Z7437 u77 77),Z3035,Z3035⟩,Z4757⟩⟩,⟨⟨⟨Z309,Z4979,Z309,Z309⟩,⟨(R u21 Z1474 21),Z5733,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2305,(R Z6840 u101 101),Z2305,Z2305⟩,⟨Z3324,Z7585,Z3324,Z3324⟩⟩,⟨⟨(R Z694 u10 10),Z5101,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1633 32),Z6024,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2468 48),(R Z7106 u71 71),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3531,Z7740,Z3531,Z3531⟩⟩,⟨⟨Z1018,Z5262,Z1018,Z1018⟩,⟨(R u116 Z1858 116),Z6412,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7343,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z3787⟩,⟨⟨Z1312,Z5453,Z1312,Z1312⟩,⟨(R Z2162 u10 10),Z6709,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3101,(R Z7459 u77 77),Z3101,Z3101⟩,Z4854⟩⟩,⟨⟨⟨(R u70 Z391 70),Z5006,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5788,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2350 48),Z6864,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,(R Z7605 u101 101),Z3392,Z3392⟩⟩,⟨⟨Z747,Z5147,Z747,Z747⟩,⟨(R u96 Z1653 96),(R Z6234 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7137 u71 71) u101 101),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3616,(R Z7771 u101 101),Z3616,Z3616⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5284,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1968 70),Z6508,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2962,Z7369,Z2962,Z2962⟩,Z3849⟩,⟨⟨Z1363,Z5544,Z1363,Z1363⟩,⟨Z2203,(R Z6764 u77 77),Z2203,Z2203⟩,⟨(R Z3155 u117 117),(R Z7488 u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4916⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34274 ok34274)
