import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s38304 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 747687705479266340) (lf 90117)) (node (lf 1351112876781576228) (lf 1144014369366499382) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 58829979639883) (lf 9298140890235679752232) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 909817295487451172) (lf 2007269) (lf 2007269))) (node (node (lf 43433863667727) (lf 3440973) (lf 7748524321546269409330) (lf 43433863667727)) (node (lf 33538661834789) (lf 8855148803294062952464) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948559) (lf 9150485880549023481910) (lf 16174948559) (lf 16174948559)) (node (lf 13503584177088541343790) (lf 1157559257941311558) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1777817) (lf 3539321) (lf 9076843030437243453514) (lf 1777817)) (node (lf 67624059232307) (lf 6862963500321660567580) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385289) (lf 9372081006510169096264) (lf 5973385289) (lf 5973385289)) (node (lf 135805189939383) (lf 134149814779916) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88253503491431971867082756) (lf 927827290380328988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516153) (lf 9150485867354883948574) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 76974471888908) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 9076707889463073259534) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1171591) (lf 3424553) (lf 135250937036836) (lf 1171591)) (node (lf 61026049777679) (lf 981896874993221667) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432139) (lf 7600878309163263246382) (lf 14027432139) (lf 14027432139)) (node (lf 1621361844068098088) (lf 1157533967026012198) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 927837191354318991) (lf 3473751) (lf 115462009143366) (lf 927837191354318991)) (node (lf 1499191) (lf 9371765723749927010320) (lf 1499191) (lf 1499191)) (node (lf 133605361361107) (lf 9298140897932261146678) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 1157562557281550418) (lf 16577880243) (lf 16577880243))) (node (node (lf 120407194837147) (lf 3383707) (lf 1126034055449444462) (lf 120407194837147)) (node (lf 12550824091) (lf 9150422815860589019164) (lf 12550824091) (lf 12550824091)) (node (lf 1794139) (lf 9372026966613175435342) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 1107962482066833420) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1026919682362613892) (lf 927828389891694622) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1515681) (lf 9372080983420424912926) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 801729253887852558) (lf 6375989279) (lf 6375989279)) (node (lf 2105597) (lf 7748371185964799000602) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989886728962052) (lf 3326259) (lf 7305712385186817523750) (lf 1188989886728962052)) (node (lf 3288702993) (lf 1135024766928781398) (lf 3288702993) (lf 3288702993)) (node (lf 61028197523471) (lf 9371873826633658515502) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579047833768) (lf 1157536166854606898) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12147990681) (lf 3228003) (lf 137453047332946) (lf 12147990681)) (node (lf 12819292339) (lf 6862891440528599253016) (lf 12819292339) (lf 12819292339)) (node (lf 16443449557) (lf 9371873833230728282170) (lf 16443449557) (lf 16443449557)) (node (lf 139104933028021) (lf 78074720927756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832345243) (lf 819734301515366416) (lf 14832345243) (lf 14832345243)) (node (lf 12685107381) (lf 6862945487022662680606) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 9372026973210245202010) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243499579) (lf 738668411596603406) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 819750800968704134) (lf 981877083783626787) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468216364308684866) (lf 9150404808059149271080) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 729169) (lf 1157559254183215118) (lf 729169) (lf 729169)) (node (lf 3449251) (lf 7305712378589747757082) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95117487743109) (lf 3547567) (lf 9002920926362240368678) (lf 95117487743109)) (node (lf 32439284441139) (lf 6715299469142098378768) (lf 32439284441139) (lf 32439284441139)) (node (lf 999913480378728590) (lf 9372080992216517935150) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138554573095084) (lf 14093918290) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14429708441) (lf 3375473) (lf 945864780781600838) (lf 14429708441)) (node (lf 3825639449) (lf 6420178592157042720796) (lf 3825639449) (lf 3825639449)) (node (lf 14564384967) (lf 7896134315027861192776) (lf 14564384967) (lf 14564384967)) (node (lf 69826975031351) (lf 7305658327697637818380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12819095695) (lf 1143993478645309456) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 8043591150937750011934) (lf 4228309023) (lf 4228309023)) (node (lf 9224362949183415074970) (lf 725164211797442572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 108861181181966) (lf 2072701) (lf 2072701))) (node (node (lf 128104984289445) (lf 954858784151855150) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436416071) (lf 7822338313941447966760) (lf 5436416071) (lf 5436416071)) (node (lf 2105553) (lf 1157540563290570778) (lf 2105553) (lf 2105553)) (node (lf 3408145) (lf 9224281848650087874586) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1161964990027087876) (lf 3522847) (lf 97867541135396) (lf 1161964990027087876)) (node (lf 1450157) (lf 963872580610580538) (lf 1450157) (lf 1450157)) (node (lf 99740291179273090748661770) (lf 9372026945722454507560) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 1157552658589745188) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593105864873598986) (lf 3440975) (lf 9224263847445717893170) (lf 9961593105864873598986)) (node (lf 12416622771) (lf 7379454313390888255504) (lf 12416622771) (lf 12416622771)) (node (lf 14027432081) (lf 8855364996966898057270) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132323012656) (lf 1157540566511796298) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 32437673631771) (lf 3219847) (lf 9224480033421971603530) (lf 32437673631771)) (node (lf 11584834534455804051482) (lf 6862972507520915324956) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973286937) (lf 9372081008709192351820) (lf 5973286937) (lf 5973286937)) (node (lf 9150697582724241866934) (lf 7748524300655548481548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10773132750418740527108) (lf 981870486713819164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1056825) (lf 8043708244528061857822) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 1157560353560641548) (lf 16980353229) (lf 16980353229)) (node (lf 140204578889919) (lf 9002956941965119864846) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1630343) (lf 3440941) (lf 891802893555384356) (lf 1630343)) (node (lf 11879702671) (lf 981897974504865827) (lf 11879702671) (lf 11879702671)) (node (lf 13758980237) (lf 9297978763947629002798) (lf 13758980237) (lf 13758980237)) (node (lf 132506789404841) (lf 1157552658723962918) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473615) (lf 3490139) (lf 135253218738246) (lf 3288473615)) (node (lf 65424633258023) (lf 7896107262643771342864) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089988771796639938) (lf 9372062982216054931510) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9224480056519836713138) (lf 1157562558757945448) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119857371906203) (lf 119859854393379) (lf 119857371906203) (lf 119857371906203)) (node (lf 9224227824150620029082) (lf 7896107269240841109532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626341195859) (lf 9372081013107238862932) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302812229816) (lf 84671925010446) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10846928735012546469922) (lf 981891931754414110) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105505) (lf 7895990182247599030312) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 891801246435426318) (lf 17114587355) (lf 17114587355)) (node (lf 3187075) (lf 9076536759274302636058) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1812062219) (lf 3408183) (lf 9224173768856100552742) (lf 1812062219)) (node (lf 7583703057) (lf 1117012562409111619) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 8043744282121173909550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255266891) (lf 1157559256599134258) (lf 8255266891) (lf 8255266891))) (node (node (lf 14295670937) (lf 3178857) (lf 16375513198) (lf 14295670937)) (node (lf 16577388723) (lf 8043492068447412797464) (lf 16577388723) (lf 16577388723)) (node (lf 48934106587207) (lf 9298122885732774887482) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664330421) (lf 6051225687487578062860) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 918813493921603600) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 6862963501421172195358) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 9298276037806919712880) (lf 122610245066955) (lf 122610245066955)) (node (lf 13946306040904549089338) (lf 91268994875406) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1035927981531652230) (lf 1144006672785104936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486189767) (lf 8043618178033072422952) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827037) (lf 1157562552718147598) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 111061009776666) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112711552835717) (lf 3260743) (lf 1107976775717994534) (lf 112711552835717)) (node (lf 1378133375436873762) (lf 6862891436130552741904) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465229) (lf 8855364995867386429492) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574827) (lf 2105454) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282224775) (lf 3482023) (lf 1044943972583931974) (lf 12282224775)) (node (lf 8120639513) (lf 7379409283991684235292) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 9371873840927309676616) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537855774774) (lf 9224119711366920847372) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 270367) (lf 981868287690563608) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 7379535385880762466334) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 801729253753634828) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658288700) (lf 9530359822) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1044931881915957412) (lf 1080959575597105187) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12101532535098593321030) (lf 8043708250025619996712) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 876579) (lf 1107974029354909722) (lf 876579) (lf 876579)) (node (lf 3408153) (lf 9076743924857162055706) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 13020217476) (lf 3309861) (lf 8560090981101837107236) (lf 13020217476)) (node (lf 12684992653) (lf 1144016568389681187) (lf 12684992653) (lf 12684992653)) (node (lf 981897982156300482) (lf 8043618180232095678508) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15503777959) (lf 1107975679092113444) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198713999) (lf 3277139) (lf 9002920932959310135346) (lf 113811198713999)) (node (lf 134702322573477) (lf 7379472327789397770256) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 8855392018564662329398) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 141300801060938) (lf 16174948529) (lf 16174948529))) (node (node (lf 32437673615371) (lf 3375485) (lf 1108000964973805650) (lf 32437673615371)) (node (lf 12685107355) (lf 6863008536317934354460) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 9298122896727891165262) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393833) (lf 909804097925365772) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517145063557) (lf 1135014318951071772) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564849) (lf 8043735266125826129950) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 1157562552583929868) (lf 6376087639) (lf 6376087639)) (node (lf 1153061709118423230) (lf 1098956382189502478) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 2751668229) (lf 3408175) (lf 909817292064899108) (lf 2751668229)) (node (lf 12819226767) (lf 1144027563506122787) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 8855337970971087274030) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 1157560355305472038) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97316511015053) (lf 3408225) (lf 13556891722) (lf 97316511015053)) (node (lf 11437512784544570728486) (lf 7896134284241535614992) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327403610195) (lf 9150485882748046737466) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305913909) (lf 141304022384750) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 33537051025421) (lf 702640711203520528) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124061) (lf 8043708243428550230044) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 9371927891819419615318) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979499) (lf 9224065669270903930894) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 100617059377319) (lf 1144001175226703902) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 9297942731852075089960) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 945833992576573454) (lf 14967038111) (lf 14967038111)) (node (lf 3252619) (lf 7305658335394219212826) (lf 3252619) (lf 3252619)))) (node (node (node (lf 24740152582155) (lf 3391803) (lf 127554489745446) (lf 24740152582155)) (node (lf 16174686383) (lf 1144034165206794330) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 9371909855430677545006) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517069) (lf 13288874054) (lf 16980517069) (lf 16980517069))) (node (node (lf 14295670917) (lf 3359083) (lf 137455329034356) (lf 14295670917)) (node (lf 16577388711) (lf 8043618169236979400728) (lf 16577388711) (lf 16577388711)) (node (lf 12617996333166656897094) (lf 9298140900131284402234) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9298276040563618382004) (lf 90169349013516) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960966121102983182) (lf 963849490866397200) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 16980091053) (lf 7600842271570151194654) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 88520082333708) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067032763) (lf 97866064740366) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7046766631) (lf 963877534184423468) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 9371783751342576058408) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826977) (lf 1157522971104264218) (lf 1826977) (lf 1826977)) (node (lf 3326217) (lf 134150754304026) (lf 3326217) (lf 3326217)))) (node (node (node (lf 918828891648401540) (lf 3457353) (lf 111062620389426) (lf 918828891648401540)) (node (lf 133603213631667) (lf 6198817656675055681552) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448841) (lf 9371927873127721943092) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 16510099574) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100066162573446) (lf 3211639) (lf 9076897071433748742214) (lf 100066162573446)) (node (lf 16711622839) (lf 8043492070646436053020) (lf 16711622839) (lf 16711622839)) (node (lf 14967038151) (lf 9371909869724328706120) (lf 14967038151) (lf 14967038151)) (node (lf 140204444672183) (lf 801717706868277260) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319071) (lf 756690503801831452) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 8043618172535514284062) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 17248124940) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245789) (lf 7453376396575170412558) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550791341) (lf 1144009971319816227) (lf 12550791341) (lf 12550791341)) (node (lf 118761216090310) (lf 9371873823335123632168) (lf 118761216090310) (lf 118761216090310)) (node (lf 1876163) (lf 801730904430362660) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 1098962979259269146) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 2483134469) (lf 3227943) (lf 111061680865316) (lf 2483134469)) (node (lf 12684992653) (lf 1117002666804314179) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 6715425586424339398702) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 1157522971909570598) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198828687) (lf 3424597) (lf 945853785665323058) (lf 113811198828687)) (node (lf 16443187381) (lf 9150368766067990708240) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157712302146) (lf 9298122883533751631926) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16443662547) (lf 1157552661676752978) (lf 16443662547) (lf 16443662547))) (node (node (lf 10404368998033204142090) (lf 3473789) (lf 1108013059601711208) (lf 10404368998033204142090)) (node (lf 105015911276699) (lf 7379535384781250838556) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 9298140911126400680014) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950812216) (lf 945832894944395276) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 125906229436549) (lf 783713199668355102) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548465) (lf 9298140884738121613342) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 1157515273717448718) (lf 6376054863) (lf 6376054863)) (node (lf 1056893) (lf 6567779565245240213530) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4899282961) (lf 3162419) (lf 1107975676206366756) (lf 4899282961)) (node (lf 3288719401) (lf 981902379597906006) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 8043708253324154880046) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063176) (lf 17248436274) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 127557442535506) (lf 7674638256168252850316)) (node (lf 12416639143) (lf 9372062961325334003728) (lf 12416639143) (lf 12416639143)) (node (lf 134704738771155) (lf 7896134307331279798330) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 1157562559697469558) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020239958042) (lf 774698303698001936) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107765) (lf 9371927859933582409756) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 9372062999808240975958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732002875) (lf 7305649321597894688782) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 127004935774343) (lf 900827139132686376) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 7379517376979811090472) (lf 1728707) (lf 1728707)) (node (lf 778333) (lf 1044923633766301710) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 747682207921127450) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217707533) (lf 3440961) (lf 137450094542886) (lf 42334217707533)) (node (lf 11879653521) (lf 1144046259834699888) (lf 11879653521) (lf 11879653521)) (node (lf 122609439662223) (lf 9150666020136072118318) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980418733) (lf 13557047370) (lf 16980418733) (lf 16980418733))) (node (node (lf 116560313385092) (lf 3260783) (lf 9002920943954426413126) (lf 116560313385092)) (node (lf 3825655849) (lf 9372062965723380514840) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 9298276008120105762874) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 9076536751577721241612) (lf 2023543) (lf 2023543))) (node (node (lf 10671579279) (lf 1080943082922860560) (lf 10671579279) (lf 10671579279)) (node (lf 4228341807) (lf 9150368773764572102686) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675210) (lf 141303619682337) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1144052860663513274) (lf 8560090969007209201678) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 101716168335525) (lf 900815587818102830) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486430125394151096454) (lf 8855337967672552390696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810593) (lf 1157533966220705818) (lf 1810593) (lf 1810593)) (node (lf 3244303) (lf 8560181047596826542106) (lf 3244303) (lf 3244303)))) (node (node (node (lf 43431850270731) (lf 3260747) (lf 134152364916786) (lf 43431850270731)) (node (lf 133053390684339) (lf 6862900443329807499280) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436416017) (lf 9372080995515052818484) (lf 5436416017) (lf 5436416017)) (node (lf 69826438094895) (lf 1157536168196784198) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117659959279750) (lf 3408249) (lf 9076743951245441122378) (lf 117659959279750)) (node (lf 12416524441) (lf 9371657643955939688476) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 9371927884122838220872) (lf 5973401685) (lf 5973401685)) (node (lf 135805995245751) (lf 111060070252556) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 303139) (lf 837755297094647836) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 9371783745845017919518) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 945844441829752844) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 7748542316153569624078) (lf 2089087) (lf 2089087))) (node (node (lf 1523884) (lf 927841584031383587) (lf 1523884) (lf 1523884)) (node (lf 127557846040777) (lf 9150548923247225389096) (lf 127557846040777) (lf 127557846040777)) (node (lf 133056343867586) (lf 11006910500) (lf 133056343867586) (lf 133056343867586)) (node (lf 3326235) (lf 91270471270436) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 9002758795676143108132) (lf 548869)) (node (lf 1351112876781576204) (lf 1144021519950659638) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 58829979607051) (lf 9371927866530652176424) (lf 58829979607051) (lf 58829979607051)) (node (lf 1876133) (lf 1157536165915082788) (lf 1876133) (lf 1876133))) (node (node (lf 9961448981879765196810) (lf 3457357) (lf 8560181060790966075442) (lf 9961448981879765196810)) (node (lf 64324987412517) (lf 9150296708473952649232) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 9371846809433940754486) (lf 14027448465) (lf 14027448465)) (node (lf 13503584176538449985582) (lf 1157560357452955718) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14564139161) (lf 3162491) (lf 1098989367538335818) (lf 14564139161)) (node (lf 67624193450035) (lf 7379472334386467536924) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901717) (lf 9371900864724097204300) (lf 8120901717) (lf 8120901717)) (node (lf 9372063017957968363734) (lf 135249326424076) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10773132750418941878306) (lf 954870333855924252) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 516145) (lf 9371846796239801221150) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 141296640311308) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 9224281842053018107918) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 137449960325156) (lf 11208351879)) (node (lf 11142112670088899641358) (lf 1144026463994478659) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724082829) (lf 7822239238048180518958) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551554600) (lf 1157536166049300518) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927837191354310790) (lf 3539287) (lf 127556637229126) (lf 927837191354310790)) (node (lf 65424767508519) (lf 8043618164838932889616) (lf 65424767508519) (lf 65424767508519)) (node (lf 133605361377491) (lf 9150666024534118629430) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 141302814326888) (lf 16846315731) (lf 16846315731))) (node (node (lf 120409073885339) (lf 3473791) (lf 1126035154961088622) (lf 120409073885339)) (node (lf 16845856947) (lf 9297996768450533867548) (lf 16845856947) (lf 16845856947)) (node (lf 51133398278171) (lf 9372062995410194464846) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905641107641) (lf 1125976880844750860) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1026919682631049348) (lf 927828389891956766) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105529) (lf 9150359772062875484200) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 1157522970298957838) (lf 8523603999) (lf 8523603999)) (node (lf 2105593) (lf 8560027925209495666714) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1006739467) (lf 3391797) (lf 7453286337776762372134) (lf 1006739467)) (node (lf 7583703085) (lf 1144031961552699459) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330831) (lf 9150539919346505515054) (lf 61029271330831) (lf 61029271330831)) (node (lf 9150666052578913616040) (lf 1157540564901183538) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14295474329) (lf 3260771) (lf 15570157672) (lf 14295474329)) (node (lf 135802505322675) (lf 8043483061248158040088) (lf 135802505322675) (lf 135802505322675)) (node (lf 16443482325) (lf 8043735281518988918842) (lf 16443482325) (lf 16443482325)) (node (lf 136905641074869) (lf 7453124193896525578252) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121508719730843) (lf 837748700024881168) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107373) (lf 7379454321087469649950) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139083) (lf 9298276025712291807322) (lf 138003542139083) (lf 138003542139083)) (node (lf 67627146502203) (lf 9002749776382260445198) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1035927981531660455) (lf 1080956277062393896) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762355195970) (lf 9371765736944066543656) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056857) (lf 1107974028549603342) (lf 1056857) (lf 1056857)) (node (lf 3482023) (lf 7748434236359582302234) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112709673787525) (lf 3162439) (lf 9076707902657212792870) (lf 112709673787525)) (node (lf 11289668611578937106466) (lf 9371630615761105649680) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 999913480378695822) (lf 9371765743541136310324) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 131956697825452) (lf 17248698450) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 12282175623) (lf 3408241) (lf 9002956972751445442630) (lf 12282175623)) (node (lf 8120639541) (lf 6641539521041959993372) (lf 8120639541) (lf 8120639541)) (node (lf 16577667287) (lf 8855365006862502707272) (lf 16577667287) (lf 16577667287)) (node (lf 1684415537923154006) (lf 7748380185467472363532) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14966579343) (lf 1143993478645571600) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 6863008537417445982238) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956382669815962) (lf 738678858970333196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084797) (lf 111060204470286) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 128105521160357) (lf 963865983540813870) (lf 128105521160357) (lf 128105521160357)) (node (lf 5973286983) (lf 8043699242826365239336) (lf 5973286983) (lf 5973286983)) (node (lf 1712289) (lf 1157552657918656538) (lf 1712289) (lf 1712289)) (node (lf 3457297) (lf 8560235090792355086362) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 7305712384087305895972) (lf 1106053)) (node (lf 12684992677) (lf 981886979388424227) (lf 12684992677) (lf 12684992677)) (node (lf 99740291233316286277107722) (lf 9298275998224501112872) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257831) (lf 141298250924068) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3490127) (lf 7748542335944778924082) (lf 87420906365063)) (node (lf 103915996995749) (lf 8043537100045640073232) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948553) (lf 9150512902146787754038) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 1157552661139882058) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50029859676187) (lf 3244411) (lf 1044950569653698642) (lf 50029859676187)) (node (lf 12685107379) (lf 8043564128240474112028) (lf 12685107379) (lf 12685107379)) (node (lf 8120901657) (lf 8043744299713359953998) (lf 8120901657) (lf 8120901657)) (node (lf 9372063017957162926262) (lf 891789699415851020) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517413531813) (lf 981870486714081308) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 8855364983772758523934) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 1125976880844120076) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118619870) (lf 1044913186258354190) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 9076689887159191650340) (lf 13356032135)) (node (lf 97318524477583) (lf 981897981551394894) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432077) (lf 7600896323561772761134) (lf 14027432077) (lf 14027432077)) (node (lf 128108608430249) (lf 141298385141798) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5435957263) (lf 3539291) (lf 137452242026566) (lf 5435957263)) (node (lf 65425170161703) (lf 8043681215233716191248) (lf 65425170161703) (lf 65425170161703)) (node (lf 1089990970819895490) (lf 9372080996614564446262) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2007157) (lf 141303619682414) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952629915) (lf 139651063988259) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 8043681221830785957916) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 8855419057754612645974) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854497302006923448) (lf 7305604285601620901902) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1324083581899038754) (lf 1080950779503992862) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 9445588753034933305504) (lf 8043564134837543878696) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 1157533965415399438) (lf 14967070879) (lf 14967070879)) (node (lf 3195139) (lf 9224110711864247484442) (lf 3195139) (lf 3195139)))) (node (node (node (lf 5033287691) (lf 3424567) (lf 108862791794726) (lf 5033287691)) (node (lf 11879702701) (lf 1135026961187029027) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 8855401021365870575662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1630370142700265546) (lf 1157560356110778418) (lf 1630370142700265546) (lf 1630370142700265546))) (node (node (lf 12147990661) (lf 3211625) (lf 16509747310) (lf 12147990661)) (node (lf 12819292327) (lf 8043537104443686584344) (lf 12819292327) (lf 12819292327)) (node (lf 52232641470535) (lf 9371909862027747311674) (lf 52232641470535) (lf 52232641470535)) (node (lf 134705544077493) (lf 84671790792716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 34636696870927) (lf 927820693310300176) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058205) (lf 8043555122140730982430) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 9372063014101892137072) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140467) (lf 7453232281387094294542) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1384489) (lf 918828887084204067) (lf 1384489) (lf 1384489)) (node (lf 113812943986823) (lf 8855274917277769089064) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 738678859909857306) (lf 1827033) (lf 1827033)) (node (lf 3178761) (lf 115459056353306) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112711552966797) (lf 3293511) (lf 1125991174495911974) (lf 112711552966797)) (node (lf 102816619602099) (lf 7379400270195359711248) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465225) (lf 9150512901047276126260) (lf 5436465225) (lf 5436465225)) (node (lf 62129856929871) (lf 16375619700) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14429708423) (lf 3506545) (lf 1098987168515080262) (lf 14429708423)) (node (lf 12416639157) (lf 7526983236581629083676) (lf 12416639157) (lf 12416639157)) (node (lf 14430134471) (lf 9371900862525073948744) (lf 14430134471) (lf 14430134471)) (node (lf 136905775538359) (lf 97865930522636) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 270365) (lf 1143997876692082712) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 7527109338470707314718) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 9395511308) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227422780) (lf 134149948997646) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1044936279962468516) (lf 1080959575597277230) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 8855364989270316662824) (lf 128107132035271) (lf 128107132035271)) (node (lf 194620672196642) (lf 1157560354500165658) (lf 194620672196642) (lf 194620672196642)) (node (lf 3424537) (lf 9224317877447106904090) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1089541) (lf 3326245) (lf 801730901007810596) (lf 1089541)) (node (lf 1548461) (lf 927851479636181059) (lf 1548461) (lf 1548461)) (node (lf 113263389532354) (lf 7527172396562072010796) (lf 113263389532354) (lf 113263389532354)) (node (lf 1108013067185733798) (lf 1125990077601628196) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 96217938911367) (lf 3293523) (lf 9076707909254282559538) (lf 96217938911367)) (node (lf 16443154611) (lf 7379481334988652527632) (lf 16443154611) (lf 16443154611)) (node (lf 50033618231379) (lf 9371900852629469298742) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011328954544) (lf 1157559258209747018) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 50029859659787) (lf 3391869) (lf 1126015363751723090) (lf 50029859659787)) (node (lf 16845873339) (lf 7896026204447548293148) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 9371909873022863589454) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393817) (lf 9002920912068589207564) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125905424130181) (lf 1144000075715076124) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564833) (lf 8043744273325080887326) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 725164211931660302) (lf 6376087631) (lf 6376087631)) (node (lf 1153061708849987774) (lf 1125977980356378638) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 4899282949) (lf 3440943) (lf 9076707901557701165092) (lf 4899282949)) (node (lf 855780697969049742) (lf 1144030862041055299) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523139599) (lf 9150485876150976970798) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905372803241) (lf 1125991177113255974) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697059469) (lf 3440993) (lf 134153975529546) (lf 114908697059469)) (node (lf 101717107957927) (lf 9150512881256066826256) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045651) (lf 9298059835337991585850) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 1157560360539963508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237069837) (lf 711647908310794256) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107771) (lf 8855419025868775440412) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 9150666042126304673878) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979483) (lf 6125057700878335901710) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 96218610196615) (lf 1144001175226966046) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 9371729708147047514152) (lf 680003) (lf 680003)) (node (lf 17114587343) (lf 945844441963970574) (lf 17114587343) (lf 17114587343)) (node (lf 3260675) (lf 7453232287984164061210) (lf 3260675) (lf 3260675)))) (node (node (node (lf 15944059559941) (lf 3350935) (lf 11140972582) (lf 15944059559941)) (node (lf 11879686313) (lf 1117024657037197379) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 9150566940944269787182) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517037) (lf 13288611910) (lf 16980517037) (lf 16980517037))) (node (node (lf 98966516727940) (lf 3162479) (lf 137455463252086) (lf 98966516727940)) (node (lf 9076653869361651925158) (lf 7527172385566955733016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856315822162) (lf 9371927876426256826426) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9150688575524852891828) (lf 7453223273088327909388) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551960982613844549658) (lf 963877532305375248) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 16980091037) (lf 7895990176750040891422) (lf 16980091037) (lf 16980091037)) (node (lf 120410684874907) (lf 141296773898254) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578660539) (lf 7305712371992677990414) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7046766629) (lf 981879282806915107) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173319) (lf 7527172394363048755240) (lf 127007486173319) (lf 127007486173319)) (node (lf 1810649) (lf 10805788698) (lf 1810649) (lf 1810649)) (node (lf 3244301) (lf 135250265948186) (lf 3244301) (lf 3244301)))) (node (node (node (lf 918828892453732493) (lf 3490121) (lf 115460666966066) (lf 918828892453732493)) (node (lf 102266796671155) (lf 6420178585559972954128) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965261) (lf 9150666023434607001652) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 17248993398) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117658348617862) (lf 3252619) (lf 9224471024023693590598) (lf 117658348617862)) (node (lf 12416622761) (lf 8855148809891132719132) (lf 12416622761) (lf 12416622761)) (node (lf 16577650887) (lf 8855419050058031251528) (lf 16577650887) (lf 16577650887)) (node (lf 136905775440055) (lf 9076599801972504543244) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1319069) (lf 774704900767768604) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 8855274911780210950174) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 891801246301208588) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245757) (lf 7748524301755060109326) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12483674284) (lf 1144009971319988270) (lf 12483674284) (lf 12483674284)) (node (lf 127557309112518) (lf 8043735271623384268840) (lf 127557309112518) (lf 127557309112518)) (node (lf 1990887) (lf 1157522971775352868) (lf 1990887) (lf 1990887)) (node (lf 3244315) (lf 1107970178648227866) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1155205) (lf 3260711) (lf 115459727441956) (lf 1155205)) (node (lf 1433647) (lf 1135017070347386952) (lf 1433647) (lf 1433647)) (node (lf 1495245659191222346) (lf 7600869301964008489006) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 62129453998121) (lf 11141390374) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 783713206245908614) (lf 3490133) (lf 1044932977467654194) (lf 783713206245908614)) (node (lf 12685058213) (lf 9297942718657935556624) (lf 12685058213) (lf 12685058213)) (node (lf 1522266157846519874) (lf 9371909859828724056118) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16443662515) (lf 141301337931858) (lf 16443662515) (lf 16443662515))) (node (node (lf 10404369013426366930954) (lf 3506557) (lf 1126027458379628648) (lf 10404369013426366930954)) (node (lf 12819325083) (lf 7527109337371195686940) (lf 12819325083) (lf 12819325083)) (node (lf 16711885001) (lf 9371927887421373104206) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955257345633878072) (lf 1044912086746726412) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 810742502202318980) (lf 783713201077731358) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548449) (lf 9371927861033094037534) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 747686058359308302) (lf 8523604055) (lf 8523604055)) (node (lf 1056889) (lf 90170288537626) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4899282969) (lf 3195187) (lf 1125990074984284196) (lf 4899282969)) (node (lf 3288719377) (lf 1080981565829988419) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 8855364992568851546158) (lf 52232104534031) (lf 52232104534031)) (node (lf 9150666052579048063144) (lf 891810593559330866) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 936845490254913678) (lf 3539297) (lf 14093762642) (lf 936845490254913678)) (node (lf 135802102669479) (lf 9372080975723843518480) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368595) (lf 8043708259921224646714) (lf 14564368595) (lf 14564368595)) (node (lf 139104664576181) (lf 6051171644292049518604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020239958028) (lf 783705503086960656) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094009373) (lf 9372026939125384740892) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 9372081014206750490710) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727731871803) (lf 7453223274187839537166) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100617059360903) (lf 927833887450095656) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 7896026211044618059816) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 1157552657113350158) (lf 778329) (lf 778329)) (node (lf 3326211) (lf 9076545766473557393434) (lf 3326211) (lf 3326211)))) (node (node (node (lf 42334217805837) (lf 3473729) (lf 891803993067012134) (lf 42334217805837)) (node (lf 16174686377) (lf 1144050653250650179) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728646) (lf 9298239972726016966702) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 15369609389) (lf 17248632906) (lf 15369609389) (lf 15369609389))) (node (node (lf 116560313417860) (lf 3285391) (lf 9076707920249398837318) (lf 116560313417860)) (node (lf 3825655833) (lf 9372080980121890029592) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 9372062984415078187066) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511255) (lf 9224110704167666089996) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12819095707) (lf 1116971880478695440) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 9297942726354516951070) (lf 4228341791) (lf 4228341791)) (node (lf 8191345281055680184474) (lf 134151224172660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1144052860663316666) (lf 801718806379905038) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 128104447402149) (lf 918829986596020270) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 9150485872852442087464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1777873) (lf 909815645750247450) (lf 1777873) (lf 1777873)) (node (lf 3293455) (lf 891797395997245466) (lf 3293455) (lf 3293455)))) (node (node (node (lf 25840603766799) (lf 3293515) (lf 135251876560946) (lf 25840603766799)) (node (lf 133053390700723) (lf 7379409277394614468624) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965201) (lf 8043618185729653817398) (lf 7583965201) (lf 7583965201)) (node (lf 13503584177088541573198) (lf 1157540566243360838) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1253401) (lf 3424633) (lf 9224317903835385970762) (lf 1253401)) (node (lf 16711622825) (lf 6862945485923151052828) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 9298239987019668127816) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323415) (lf 115458116829196) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 319523) (lf 878304192388087836) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 7600959365160463040542) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 1157540562351046668) (lf 14832853205) (lf 14832853205)) (node (lf 69827243729007) (lf 8560199055398266290190) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1523886) (lf 963870381587324982) (lf 1523886) (lf 1523886)) (node (lf 1663051) (lf 9371909852132142661672) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 17248321572) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 7305658340891777351716) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286731) (lf 3408159) (lf 9076545771971115532324) (lf 286731)) (node (lf 11879686309) (lf 918836583665786938) (lf 11879686309) (lf 11879686309)) (node (lf 99740291233317385855918146) (lf 9150666016837537234984) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443547813) (lf 945846092506480676) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593097067841052682) (lf 3539277) (lf 891810590136778802) (lf 9961593097067841052682)) (node (lf 11363464596172608782372) (lf 9297870661063897497616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027432137) (lf 7822347328837284118582) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 1157562556476244038) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 3187075) (lf 1107996566927294538) (lf 1269787)) (node (lf 67624193450011) (lf 8043555121041219354652) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 9372026965513663807564) (lf 5973385241) (lf 5973385241)) (node (lf 9372063017957968363702) (lf 137448349712396) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10773096719422698307588) (lf 963856087936163868) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 499769) (lf 8043699237328807100446) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 1157559254048997388) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 8560235084195285319694) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13355835527) (lf 3375405) (lf 7453376408669798318116) (lf 13355835527)) (node (lf 11142328850567662002214) (lf 963883575726948387) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832738507) (lf 7896026214343152943150) (lf 14832738507) (lf 14832738507)) (node (lf 1621361843598065704) (lf 945847192018108454) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1140973581) (lf 3359067) (lf 13288456262) (lf 1140973581)) (node (lf 34638307680295) (lf 7527172381168909221904) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929206034056162730178) (lf 9372026953419035902006) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 1157559260223012968) (lf 16846315699) (lf 16846315699))) (node (node (lf 120409073901723) (lf 3506559) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001260109979) (lf 9371783744745506291740) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398212635) (lf 9372081009808703979598) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360920) (lf 6051225688587089690638) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1368103) (lf 963857187447791646) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 7379481348182792060968) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 10805690382) (lf 14967070935) (lf 14967070935)) (node (lf 2105585) (lf 738675008666370074) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1812045835) (lf 3424565) (lf 8560090982201348735014) (lf 1812045835)) (node (lf 3288670225) (lf 1080983764853276707) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465414) (lf 9298113871936450363438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255299691) (lf 1157552659529269298) (lf 8255299691) (lf 8255299691))) (node (node (lf 12147957893) (lf 3309923) (lf 134155988795496) (lf 12147957893)) (node (lf 12282388647) (lf 9371648634557661675544) (lf 12282388647) (lf 12282388647)) (node (lf 1098999269854716114) (lf 8043744288718243676218) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664461525) (lf 7748272099076415275020) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12684861581) (lf 900799095143686160) (lf 12684861581) (lf 12684861581)) (node (lf 12685107357) (lf 8043537107742221467678) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 9372063002007264231514) (lf 121510733373595) (lf 121510733373595)) (node (lf 13946306041455445885018) (lf 9076536752677232869390) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1035923583082487942) (lf 1116985074618228776) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468220762757849154) (lf 7379535391378320605224) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1056849) (lf 1157560353694859278) (lf 1056849) (lf 1056849)) (node (lf 3514795) (lf 801725403449671706) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112710479126669) (lf 3211591) (lf 9224281855247157641254) (lf 112710479126669)) (node (lf 1378131176279400482) (lf 5829873768000938803216) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 999912930287337614) (lf 8043618184630142189620) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138554572898476) (lf 15570575464) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14429659271) (lf 3441009) (lf 9076743949046417866822) (lf 14429659271)) (node (lf 3825541145) (lf 6715326497336932417564) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 9150512912042392404040) (lf 122609976631495) (lf 122609976631495)) (node (lf 1684415537923153974) (lf 747674511339733004) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 8191210140627843104910) (lf 756688304778575896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 8043600158137004769310) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 1157515273583230988) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 115458251046926) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 828759099802173604) (lf 981880382318559267) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7047028807) (lf 9150503887250951602216) (lf 7047028807) (lf 7047028807)) (node (lf 9445732885817342951584) (lf 88521021702170) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490065) (lf 945840591525789722) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 7453286336677250744356) (lf 1597573)) (node (lf 11611185293) (lf 981886979388497978) (lf 11611185293) (lf 11611185293)) (node (lf 99740291233317385788735498) (lf 9372062974519473537064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 1098968479837356068) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 3195219) (lf 8560199075189475590194) (lf 96216999387271)) (node (lf 12685058227) (lf 8855193839290336739344) (lf 12685058227) (lf 12685058227)) (node (lf 14027399313) (lf 9298086854736732602422) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161131920359472) (lf 111058056986657) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 50029725442059) (lf 3277179) (lf 9076843034835289964626) (lf 50029725442059)) (node (lf 103916399648923) (lf 6862999529118679597084) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384981) (lf 8855401038958056620110) (lf 14564384981) (lf 14564384981)) (node (lf 9372058511608756486326) (lf 9224263826554996965388) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 95119098552453) (lf 981891931620196380) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564861) (lf 9150512888952648220702) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1125988426924900364) (lf 16980353181) (lf 16980353181)) (node (lf 1153061709118619838) (lf 9003056021156922195982) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1677860869) (lf 3522861) (lf 9224263839749136498724) (lf 1677860869)) (node (lf 12819226791) (lf 1080977167783411747) (lf 12819226791) (lf 12819226791)) (node (lf 14832738445) (lf 8043618181331607306286) (lf 14832738445) (lf 14832738445)) (node (lf 136904835899561) (lf 1157559255793827878) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219409) (lf 3318163) (lf 115462277578826) (lf 5436219409)) (node (lf 11437260579666835947558) (lf 9150485859658302554128) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1089990970954113218) (lf 8043681238323460374586) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 135250735710318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119859250954395) (lf 684626312694005776) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094124085) (lf 9371846795140289593372) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 9150566962934502342742) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854496202495295672) (lf 7748326143371455447054) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1324087979945549858) (lf 1080950779504255006) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1597507) (lf 8855220874082240544808) (lf 1597507) (lf 1597507)) (node (lf 14967038159) (lf 909815644944941070) (lf 14967038159) (lf 14967038159)) (node (lf 3219847) (lf 6567788572444494970906) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033385995) (lf 3473719) (lf 111061815083046) (lf 5033385995)) (node (lf 11879702697) (lf 1144034160575987747) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 9150548926545760272430) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517093) (lf 1157562555134066738) (lf 16980517093) (lf 16980517093))) (node (node (lf 14295474309) (lf 3309929) (lf 16778215534) (lf 14295474309)) (node (lf 135802505322663) (lf 7600842268271616311320) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 8855419042361449857082) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513108) (lf 6125057699778824273932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 52228882915343) (lf 927820693310562320) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 6862972508620426952734) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 9372081028500401651824) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204713140411) (lf 747675610851360782) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 2751782949) (lf 927836086473351212) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 9150422822457658785832) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827025) (lf 747686059164614682) (lf 1827025) (lf 1827025)) (node (lf 3211529) (lf 127553684439066) (lf 3211529) (lf 3211529)))) (node (node (node (lf 774704907479523460) (lf 3342663) (lf 9224471006431507546150) (lf 774704907479523460)) (node (lf 133602945179827) (lf 8043483056850111528976) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965263) (lf 9371873829932193398836) (lf 7583965263) (lf 7583965263)) (node (lf 62129856929839) (lf 17248977012) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429905055) (lf 3539313) (lf 1107994367904038982) (lf 14429905055)) (node (lf 12416639145) (lf 7600770212876601507868) (lf 12416639145) (lf 12416639145)) (node (lf 16577650899) (lf 8855401035659521736776) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672231) (lf 7453286323483111211020) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 270361) (lf 711654507528044572) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 7600896314765679738910) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 10805673996) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025498824769596) (lf 135249460641806) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1044936280432255142) (lf 1116988373153112110) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107668906183) (lf 9150512894450206359592) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892581) (lf 1157562553523453978) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 9076843004048964386842) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 106501) (lf 3162407) (lf 9224173767756588924964) (lf 106501)) (node (lf 1417357) (lf 981894683016511560) (lf 1417357) (lf 1417357)) (node (lf 119860459299010) (lf 9372026947921477763116) (lf 119860459299010) (lf 119860459299010)) (node (lf 1908841) (lf 1157562554194542628) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955783) (lf 3342675) (lf 9224281861844227407922) (lf 113810124955783)) (node (lf 12416622757) (lf 7895990169053459496976) (lf 12416622757) (lf 12416622757)) (node (lf 12470404365078758056002) (lf 8855401025763917086774) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16577896691) (lf 1157560357721391178) (lf 16577896691) (lf 16577896691))) (node (node (lf 50031738740763) (lf 3416479) (lf 9224471030620763357266) (lf 50031738740763)) (node (lf 138001394393243) (lf 8043600157037493141532) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 8855419053356566134862) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393785) (lf 9224281840953506480140) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99517413499013) (lf 1144000075715338268) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105535) (lf 8855419026968287068190) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 1157509776159227918) (lf 8523604059) (lf 8523604059)) (node (lf 2105473) (lf 9076897040647423164430) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751668241) (lf 3457327) (lf 9224281854147646013476) (lf 2751668241)) (node (lf 1450033) (lf 981902372551442467) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 9371846805035894243374) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789159081) (lf 1157562554328760358) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 792721505079378060) (lf 3473761) (lf 135253487173706) (lf 792721505079378060)) (node (lf 12416639155) (lf 9371873810140984098832) (lf 12416639155) (lf 12416639155)) (node (lf 12544308438262711230546) (lf 9371846811632964010042) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1675407239156768852) (lf 1157562559563251828) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10478020867438799962124) (lf 711647910458277904) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094074925) (lf 9150566931048665137180) (lf 4094074925) (lf 4094074925)) (node (lf 67626072629275) (lf 9372026971011221946454) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827377979451) (lf 6567779558648170446862) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127005338443943) (lf 783718698635870248) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 6715425583125804515368) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 945833995731091470) (lf 14966972575) (lf 14966972575)) (node (lf 3285391) (lf 7748380193164053757978) (lf 3285391) (lf 3285391)))) (node (node (node (lf 24740957921293) (lf 3375425) (lf 134151559610406) (lf 24740957921293)) (node (lf 11879686289) (lf 1144046255204073507) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 9298140893534214635566) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174915757) (lf 17248600134) (lf 16174915757) (lf 16174915757))) (node (node (lf 116558702772356) (lf 3211631) (lf 8560199086184591867974) (lf 116558702772356)) (node (lf 1515577) (lf 9371846792941266337816) (lf 1515577) (lf 1515577)) (node (lf 12618104422856315822150) (lf 9150666026733141884986) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9298262528114529304756) (lf 7748371178268217606156) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 86441664369572614550798350) (lf 981863889644052496) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564735) (lf 8043564129339985739806) (lf 1564735) (lf 1564735)) (node (lf 138003407855771) (lf 141302814277665) (lf 138003407855771) (lf 138003407855771)) (node (lf 138005018534075) (lf 7453286324582622838798) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 89464347826477860678582308) (lf 819750794189783086) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486466157489772093634) (lf 7600959370658021179432) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810641) (lf 17248239642) (lf 1810641) (lf 1810641)) (node (lf 3162383) (lf 137449289236506) (lf 3162383) (lf 3162383)))) (node (node (node (lf 918828892453707908) (lf 3195211) (lf 127555295051826) (lf 918828892453707908)) (node (lf 1089973376620331187) (lf 6641539514444890226704) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436448785) (lf 9372026952319524274228) (lf 5436448785) (lf 5436448785)) (node (lf 69826438324303) (lf 16778535034) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117659959279768) (lf 3277175) (lf 945866979804856394) (lf 117659959279768)) (node (lf 12416622745) (lf 9150296715071022415900) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 9150566955237920948296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775308983) (lf 9224173754562449391628) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319065) (lf 878296495806578716) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 9150422816960100646942) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 1157533965281181708) (lf 8389369933) (lf 8389369933)) (node (lf 16980549853) (lf 8560181040999756775438) (lf 16980549853) (lf 16980549853))) (node (node (lf 12483674284) (lf 981883680853491747) (lf 12483674284) (lf 12483674284)) (node (lf 127557845983430) (lf 9150539916047970631720) (lf 127557845983430) (lf 127557845983430)) (node (lf 1892547) (lf 11006148641) (lf 1892547) (lf 1892547)) (node (lf 3277083) (lf 1125984577426145306) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 11074117765) (lf 3309863) (lf 127554355527716) (lf 11074117765)) (node (lf 26941189316623) (lf 1144024264971190339) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493458444) (lf 9150395804158429397038) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500509225) (lf 17248337958) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394321764486) (lf 3359063) (lf 1125997771565678642) (lf 927828394321764486)) (node (lf 16443154597) (lf 9371729694952907980816) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 8855419040162426601526) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846348531) (lf 1157559258746617938) (lf 16846348531) (lf 16846348531))) (node (node (lf 10404369013426501148682) (lf 3539325) (lf 9224480049914646020200) (lf 10404369013426501148682)) (node (lf 16845889723) (lf 8043618171436002656284) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 9150666037728258162766) (lf 14564270233) (lf 14564270233)) (node (lf 136905775554793) (lf 9003056020057410568204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026919682631073957) (lf 878304192522305566) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105533) (lf 9372026940224896368670) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 747675612126429198) (lf 6376054815) (lf 6376054815)) (node (lf 1056881) (lf 7305649328194964455450) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1188972293469110276) (lf 3277107) (lf 9224480012531250675748) (lf 1188972293469110276)) (node (lf 7583703087) (lf 1117010363385823299) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556239) (lf 9150512897748741242926) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855486620552901755048) (lf 1157533967831318578) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 936845490254913676) (lf 3162467) (lf 134154512400466) (lf 936845490254913676)) (node (lf 16577405111) (lf 5829873772398985314328) (lf 16577405111) (lf 16577405111)) (node (lf 14832804051) (lf 9150512904345811009594) (lf 14832804051) (lf 14832804051)) (node (lf 134706483601589) (lf 6124958620587021942796) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10537361549) (lf 783705504496336912) (lf 10537361549) (lf 10537361549)) (node (lf 8389107757) (lf 9372062967922403770396) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 9150666044325327929434) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243630683) (lf 7748371179367729233934) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 127005875364007) (lf 954855485616971816) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 8043600163634562908200) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 88520216395790) (lf 761945) (lf 761945)) (node (lf 3350935) (lf 9224119719063502241818) (lf 3350935) (lf 3350935)))) (node (node (node (lf 81000834017446539126980612) (lf 3506497) (lf 7748542329347709157414) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 1144050657881211000) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 9298276001523035996206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980222125) (lf 14093533217) (lf 16980222125) (lf 16980222125))) (node (node (lf 10671562887) (lf 3309935) (lf 9224281872839343685702) (lf 10671562887)) (node (lf 8120639543) (lf 6198817663272125448220) (lf 8120639543) (lf 8120639543)) (node (lf 14564384979) (lf 9372080998813587701818) (lf 14564384979) (lf 14564384979)) (node (lf 69827109511223) (lf 6567788564747913576460) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14966579355) (lf 1134986279256612880) (lf 14966579355) (lf 14966579355)) (node (lf 8523341883) (lf 9371729702649489375262) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675162) (lf 725157614727577612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1135045111048782010) (lf 9076599803072016171022) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 128104984289447) (lf 927837185984806947) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489704943750) (lf 9298059825442386935848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105561) (lf 1157536165243994138) (lf 2105561) (lf 2105561)) (node (lf 3326223) (lf 9076689881661633511450) (lf 3326223) (lf 3326223)))) (node (node (node (lf 43432789811215) (lf 3342667) (lf 137450899849266) (lf 43432789811215)) (node (lf 1482805) (lf 7895918111459421437968) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 9297996782744185028662) (lf 14027448525) (lf 14027448525)) (node (lf 13503584177088541573166) (lf 1157552660871446598) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1261056277933719577) (lf 3449251) (lf 1044946171607187530) (lf 1261056277933719577)) (node (lf 16711622809) (lf 8043537106642709839900) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 9372026963314640552008) (lf 8120901719) (lf 8120901719)) (node (lf 140204310323383) (lf 127552744914956) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 417827) (lf 900827138327379996) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 7896107270340352737310) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 1157552656979132428) (lf 14832853197) (lf 14832853197)) (node (lf 69827243663455) (lf 909805197436993550) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1417261) (lf 981884780365135907) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 8855419032465845207080) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443580645) (lf 891802896977936420) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 7453232293481722200100) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548875) (lf 3490079) (lf 9224119724561060380708) (lf 548875)) (node (lf 11879686285) (lf 927843783054745658) (lf 11879686285) (lf 11879686285)) (node (lf 99739700883462732043010058) (lf 9298239969427482083368) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577798375) (lf 1157540563961659428) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105863934074890) (lf 3359055) (lf 9076689894855773044786) (lf 9961593105863934074890)) (node (lf 101716973740197) (lf 9371657637358869921808) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948557) (lf 7896134305132256542774) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 945866983227408458) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17044376608779) (lf 3195259) (lf 9076897073632771997770) (lf 17044376608779)) (node (lf 67623924949019) (lf 9297933718055750565916) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 9372062994310682837068) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968232630) (lf 7453376395475658784780) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10773132748219717271556) (lf 963877533110681628) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 466993) (lf 7896134291938117009438) (lf 466993) (lf 466993)) (node (lf 14832803997) (lf 1107974028415385612) (lf 14832803997) (lf 14832803997)) (node (lf 140204578889951) (lf 945833994456023054) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 1368199) (lf 3391789) (lf 7748524313849688014884) (lf 1368199)) (node (lf 11879702695) (lf 963883575726948419) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 9150404811357684154414) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803303) (lf 1157540564095877158) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 26939175854093) (lf 3391835) (lf 134153707094086) (lf 26939175854093)) (node (lf 65425170161715) (lf 7600959357463881646096) (lf 65425170161715) (lf 65425170161715)) (node (lf 981902380739748034) (lf 9298276005921082507318) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16309182643) (lf 1157560359734657128) (lf 16309182643) (lf 16309182643))) (node (node (lf 102265185861787) (lf 3539327) (lf 102265185861787) (lf 102265185861787)) (node (lf 16845856923) (lf 7527172387765978988572) (lf 16845856923) (lf 16845856923)) (node (lf 67626206978075) (lf 9372026969911710318676) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445854497302812360888) (lf 6125012664882062114830) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 30239724216359) (lf 981871586225446942) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 7600842277067709333544) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 17248141326) (lf 14967070927) (lf 14967070927)) (node (lf 3162371) (lf 9002749782979330211866) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033271307) (lf 3359031) (lf 801732000519438374) (lf 5033271307)) (node (lf 7583703081) (lf 1117012562409111587) (lf 7583703081) (lf 7583703081)) (node (lf 100948774286038799349235726) (lf 9371900848231422787630) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960523) (lf 141299190448178) (lf 7449960523) (lf 7449960523))) (node (node (lf 14295441541) (lf 3342691) (lf 135255500439656) (lf 14295441541)) (node (lf 135801968418983) (lf 6862900447727854010392) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 9150548933142830039098) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 9076437672385918910476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414157133615939724) (lf 918813493921341456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 9150341752166807830558) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139035) (lf 9372081016405773746266) (lf 138003542139035) (lf 138003542139035)) (node (lf 13946297033705294348346) (lf 9224110705267177717774) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1035927981128999046) (lf 1135014319756378152) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393167559) (lf 7600896320263237877800) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 1125988427059118094) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3547567) (lf 108861986488346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552868493) (lf 3227975) (lf 9224317884044176670758) (lf 112711552868493)) (node (lf 1378133375302656034) (lf 6198808649475800924176) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1712209) (lf 9371846808334429126708) (lf 1712209) (lf 1712209)) (node (lf 138553767592108) (lf 17248878696) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 14429905049) (lf 3457393) (lf 9224317901636362715206) (lf 14429905049)) (node (lf 8120639529) (lf 6862900449926877265948) (lf 8120639529) (lf 8120639529)) (node (lf 14967038163) (lf 9298086864632337252424) (lf 14967038163) (lf 14967038163)) (node (lf 1684412239320891446) (lf 9002758782482003574796) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1318945) (lf 927825091357073432) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 9150404802561591132190) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 747686058225090572) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227619388) (lf 127552879132686) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8560118009301034123428) (lf 981880382318731310) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047094345) (lf 7896134297435675148328) (lf 7047094345) (lf 7047094345)) (node (lf 876611) (lf 141297579835418) (lf 876611) (lf 876611)) (node (lf 3375385) (lf 9002956948562189631514) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 7748434241857140441124) (lf 1597575)) (node (lf 1417381) (lf 981891933633462330) (lf 1417381) (lf 1417381)) (node (lf 120410416455883) (lf 9372080988917983051816) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 1157559255659610148) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 3227987) (lf 909824988646293554) (lf 113809185431687)) (node (lf 12148170917) (lf 9150341744470226436112) (lf 12148170917) (lf 12148170917)) (node (lf 16174948497) (lf 9371873831031705026614) (lf 16174948497) (lf 16174948497)) (node (lf 16175145137) (lf 111059332350026) (lf 16175145137) (lf 16175145137))) (node (node (lf 50031738724379) (lf 3309947) (lf 1098993765584846930) (lf 50031738724379)) (node (lf 138001394393267) (lf 8043591149838238384156) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384969) (lf 9150548944137946316878) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 8560199054298754662412) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 1116978477548462108) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564857) (lf 9371873817837565493278) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1125976881314611212) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 9076842997451894620174) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2751602693) (lf 3359023) (lf 7748542328248197529636) (lf 2751602693)) (node (lf 11745419407) (lf 1117005965339246659) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989769868) (lf 7600959373956556062766) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 128108474212521) (lf 1107976778603741222) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849072140) (lf 3375457) (lf 127556905664586) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855654) (lf 9371846788543219826704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 8855337977568157040698) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 141303753916526) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119859250970779) (lf 702640709056036880) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094124077) (lf 8043699236229295472668) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 9298140915524447191126) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 693632415322816526) (lf 2056315) (lf 2056315))) (node (node (lf 1324087980348203042) (lf 1116979577060089886) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 581699) (lf 9150368779262130241576) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 1157536164438687758) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 91269800181786) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155085) (lf 3506487) (lf 115459861659686) (lf 1155085)) (node (lf 11879702673) (lf 1144034160575987779) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 9298122879135705120814) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175112365) (lf 13288128545) (lf 16175112365) (lf 16175112365))) (node (node (lf 14295670941) (lf 3342697) (lf 135256305746036) (lf 14295670941)) (node (lf 16577454263) (lf 9371765728147973521432) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151174) (lf 9150566947541339553850) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298276040563618513076) (lf 6567779557548658819084) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 52231030431771) (lf 954842291477438480) (lf 52231030431771) (lf 52231030431771)) (node (lf 12684992669) (lf 7379481342685233922078) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 9372081032898448162936) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067229371) (lf 9076545759876487626766) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 57727112241189) (lf 963864884029186092) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007083520135) (lf 9297996775047603634216) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105567) (lf 1157516374034399258) (lf 2105567) (lf 2105567)) (node (lf 3293449) (lf 10335666202) (lf 3293449) (lf 3293449)))) (node (node (node (lf 918820095555379332) (lf 3424585) (lf 108863597101106) (lf 918820095555379332)) (node (lf 133603213615283) (lf 9371648630159615164432) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465169) (lf 9150566944242804670516) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 16509747233) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14429905031) (lf 3178869) (lf 1126008766681956422) (lf 14429905031)) (node (lf 12416639129) (lf 7895918118056491204636) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 9150548940839411433544) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672215) (lf 7748434228663000907788) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270353) (lf 878288799225069596) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 7896044219945569435678) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 9396297740) (lf 6241820749) (lf 6241820749)) (node (lf 16980599029) (lf 137448483930126) (lf 16980599029) (lf 16980599029))) (node (node (lf 1044936280432255140) (lf 1135002771931029550) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1044953874766045382) (lf 9298086847040151207976) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990885) (lf 747687708901818404) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 9224416956638909235226) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 303109) (lf 3211559) (lf 108862657576996) (lf 303109)) (node (lf 11611185293) (lf 1080973869248479299) (lf 11611185293) (lf 11611185293)) (node (lf 119860593516738) (lf 9372062976718496792620) (lf 119860593516738) (lf 119860593516738)) (node (lf 66528037642313) (lf 801732003941990438) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198697607) (lf 3391829) (lf 8560235103986494619698) (lf 113811198697607)) (node (lf 134702591025317) (lf 8855220860888101011472) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522263958689046594) (lf 9150548930943806783542) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16846332147) (lf 1157562556744679498) (lf 16846332147) (lf 16846332147))) (node (node (lf 50031738707979) (lf 3441021) (lf 1099005860212752488) (lf 50031738707979)) (node (lf 12819325107) (lf 9371765730346996776988) (lf 12819325107) (lf 12819325107)) (node (lf 16711885013) (lf 9150566958536455831630) (lf 16711885013) (lf 16711885013)) (node (lf 66528440295513) (lf 8560235083095773691916) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 125905692565637) (lf 756691603313459230) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548473) (lf 9150566932148176764958) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 738678859104550926) (lf 6376087583) (lf 6376087583)) (node (lf 1056895) (lf 6125057707475405668378) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4899151889) (lf 3506479) (lf 9224317882944665042980) (lf 4899151889)) (node (lf 3288719405) (lf 981902372551442499) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 7896134300734210031662) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835670185) (lf 11946696754) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 936836693155233932) (lf 3490145) (lf 137452510462026) (lf 936836693155233932)) (node (lf 135802102669491) (lf 9372026932528314974224) (lf 135802102669491) (lf 135802102669491)) (node (lf 1531287651155116117) (lf 8043699252721969889338) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1675405039931916340) (lf 1126035157578367094) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10478164982626875817996) (lf 756683906732064784) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4094074909) (lf 9298140883638609985564) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961290) (lf 9298276023513268551766) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732002907) (lf 90169483231246) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 127005875314855) (lf 900812289283219496) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 9150395800859894513704) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 1157540562485264398) (lf 17114587295) (lf 17114587295)) (node (lf 3293443) (lf 8560036932408750424090) (lf 3293443) (lf 3293443)))) (node (node (node (lf 42333143965709) (lf 3408193) (lf 135251071254566) (lf 42333143965709)) (node (lf 16174686381) (lf 1144046255204073539) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 9371927869829187059758) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980418765) (lf 13556596769) (lf 16980418765) (lf 16980418765))) (node (node (lf 116560313417880) (lf 3244399) (lf 909835983762571334) (lf 116560313417880)) (node (lf 3825655861) (lf 9372026936926361485336) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248672326) (lf 9298239979323086733370) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298276040562678857908) (lf 738667312084975628) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613844549646) (lf 981863889644314640) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228341815) (lf 8855220868584682405918) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 17247879201) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052860663513306) (lf 7748434229762512535566) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 97318121824421) (lf 837765192699297838) (lf 97318121824421) (lf 97318121824421)) (node (lf 7896134315035445444742) (lf 7896107275837910876200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105565) (lf 891801247240732698) (lf 2105565) (lf 2105565)) (node (lf 3211535) (lf 7748524308352129875994) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171471) (lf 3244363) (lf 11946278962) (lf 1171471)) (node (lf 133053122248883) (lf 6715326490739862650896) (lf 133053122248883) (lf 133053122248883)) (node (lf 7583965257) (lf 9372062981116543303732) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324271) (lf 17249026170) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117659959230598) (lf 3309943) (lf 9002956974950468698186) (lf 117659959230598)) (node (lf 16711622837) (lf 9297870667660967264284) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 9298140907827865796680) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 108861046964236) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1319057) (lf 783712101566103580) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 9297996769550045495326) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 909815644810723340) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 9002902898769591320590) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1425580) (lf 1144013269854871604) (lf 1425580) (lf 1425580)) (node (lf 1044953874766045382) (lf 8855401018067335692328) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990851) (lf 11007172644) (lf 1990851) (lf 1990851)) (node (lf 3293467) (lf 6567788577942053109796) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1351813) (lf 3326247) (lf 11006754852) (lf 1351813)) (node (lf 34637770711055) (lf 1144024269602144328) (lf 34637770711055) (lf 34637770711055)) (node (lf 1495245659191222284) (lf 9371756733043346669614) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1621361844068098120) (lf 891803996489564198) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 927837190414786694) (lf 3424599) (lf 111063962566726) (lf 927837190414786694)) (node (lf 9002857885867424759972) (lf 9150404794865009737744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605092925651) (lf 9150566945342316298294) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 1157560358258262098) (lf 16577880275) (lf 16577880275))) (node (node (lf 102815008792731) (lf 3359103) (lf 1108019656671527022) (lf 102815008792731)) (node (lf 138001528610971) (lf 8855274910680699322396) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 9298239990318203011150) (lf 16711884953) (lf 16711884953)) (node (lf 136905775554777) (lf 9224416948942327840780) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1026915284316102788) (lf 900806791725080606) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1515697) (lf 9372062969021915398174) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 1157516373229092878) (lf 8523604047) (lf 8523604047)) (node (lf 2105599) (lf 7453223280784909303834) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188989886728896516) (lf 3309875) (lf 97867675353126) (lf 1188989886728896516)) (node (lf 3288703017) (lf 1135024762163740739) (lf 3288703017) (lf 3288703017)) (node (lf 52232104501263) (lf 9298086850338686091310) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150634525732254580904) (lf 909824992068845618) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10537345157) (lf 3195235) (lf 135254024044626) (lf 10537345157)) (node (lf 105015642841255) (lf 6198808653873847435288) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443416787) (lf 9298086856935755857978) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 6567680478356856487948) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12684861595) (lf 810727102260609040) (lf 12684861595) (lf 12684861595)) (node (lf 8389107741) (lf 9372080982320913285148) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 9298239996915272777818) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243630651) (lf 8560027918612425900046) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 127005338427527) (lf 963862685005930536) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027664488512367419458) (lf 8855256902879259574312) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 761937) (lf 141296774529038) (lf 761937) (lf 761937)) (node (lf 3416479) (lf 97866870046746) (lf 3416479) (lf 3416479)))) (node (node (node (lf 86321394720901) (lf 3522881) (lf 909818391576526886) (lf 86321394720901)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 936862535504150670) (lf 9372062977818008420398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 138554573095116) (lf 14094180434) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 12282224793) (lf 3342703) (lf 8560235114981610897478) (lf 12282224793)) (node (lf 3825639465) (lf 6346391615862070296604) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 9371864833728054919240) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440148023) (lf 91268860657676) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122606218076303) (lf 1135014318145765392) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309039) (lf 6862999530218191224862) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029609626) (lf 1157503178955145228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1144052310303523002) (lf 9224173755661961019406) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 128105521160359) (lf 927837185984978990) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 9371846801737359360040) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 945844442769276954) (lf 1777825) (lf 1777825)) (node (lf 3375377) (lf 9224263834251578359834) (lf 3375377) (lf 3375377)))) (node (node (node (lf 43433863553039) (lf 3391821) (lf 7453376416366379712562) (lf 43433863553039)) (node (lf 31339638579237) (lf 8043492064049366286352) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 8855337975369133785142) (lf 14027448521) (lf 14027448521)) (node (lf 13503521126143666798638) (lf 141300532625478) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1515673) (lf 3506553) (lf 9003056054142271029322) (lf 1515673)) (node (lf 1531963) (lf 9150341751067296202780) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 9372062992111659581512) (lf 5973401625) (lf 5973401625)) (node (lf 140204310192311) (lf 9396142092) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351717) (lf 918820090991108124) (lf 1351717) (lf 1351717)) (node (lf 516157) (lf 8043681222930297585694) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 76973196189708) (lf 16980353243) (lf 16980353243)) (node (lf 69826975227999) (lf 9002920913168100835342) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11068316686594672459788) (lf 1116992771199623222) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 58829040082955) (lf 9150566937645734903848) (lf 58829040082955) (lf 58829040082955)) (node (lf 15638241445) (lf 1157533966891794468) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 7748380198661611896868) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p38304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac8e9c02901f1466e0bd919b035d46560bd82a9232a27ea8e8c86b115a20728d6c83b0f5b1eb440b91aca39f052407c51cd8f4a1e8c30d861d1945471e1d991c69a67186c30e8d32a3971eb443291c987ca0f028e3c4cd23530f1424d919190ca24244464c1991e621da409c7a10f3e204c3ad87570bde1a5c34e86a30d4a39a460c8e388f4f1e9c0044c199832398a8a1c20d034530660d2839507460b4c17f87a50f420e743308d1f03e20a7c73683b31bf605ec3cf91a90506318c60c8e038cee45f24fdc17b2321204e3d0879f13f6380c2f78759064638e23d4c7bd102512661d987a30f4217ac45e88c30f521ed44058891030e126413e84af0da1380e8a189fb0bae173c701855b076e17e43528e38a38b1a948e1c3230eb1450e3d0879f0be61d641919142a36b0ecc24c514393f638e268fc7a50f4246d25dac009228606224fdc5d70b9e380c2ad852102f61e843cf8bb50bda17cc3ac82ff13f6347c41e8e62991f03440084c898cf219c4644483d8be617b412f817b0f461e841d991c30936126426384af0d9a4714134883b107a1eb43da88171186383c6e08c8f0c0e3a948d6c1d10359323e1d981a502f61e943cf83a3072a0b4c75984cd1d0211548d686db194a323c33585ea9c1f05ec70751c58f461e7c15082a90e0e3aca8e1c3b30be617b40bd87a30f421e7c44688930f5a1ee4432883f04d2099c15082a904fa1b3c759860d0c0e1c1c7408ea5098e467268fc7a30f423a6c75583b30d9a1b3c257827d1a3d27ee4fd8e68a37713348c1514187661abc3568d1f84ce459424c4c5b915a224a4fdc5d70b9e156c17f89fb076617b429087a50f461e843cf8c5b107a20fc3da87b91186224c24c91411a3e46ec6a5866b2362348a8ddcd1f0f4a1e843cf86ad1a9a19ac8dd4d1f8f4a1e84334867523861ab48d88d1ea3871e943d187a12362347262dc2ff0bae173c2ad852102f61e943d187a10f3e099c62d91c1238635246a78671236e31728e1c3b30d6246fa8ded1bd0bd547061d986b3237f17ac24c91bd918646e646d889098b71e943d187a10f3e316c8dc866b0cda46f48db8c5ea37b1e943d0879f0d5e46ee8d88d24a3731e943d187a10f3e352c3578d4c98b71e943d086690cee46e435791b718b546e63d287a30f4231648dbc1f10cc1453e00f81a293f717cc2f6817b0f4a1e8c3d0879f1d3627ec30686071cf63a648a782a10e0e131c8d988650f5a20ec8c38e07236b083c33051b3875e46761f283c2a29f05ec3d287a104d220ec3d688170cc2083c0d681cf1c0d27ee12f81a502f61e943d183a3072a0b4c74f82a904d220ec41e87ad0f6a205c43288f1118627ec74c871113fe1b948a78ca293f717b40bd87a50f461e7c2ee85cf0c1213d473d89fb035a06bc0e5864307be0f04339867919492ed67018bb50d2e1a743aa919d1cc546c6207865ea35f08cc0fd51ad8f4a1e8c3cf8ca9194619bc645519d9cda46a40d2825f072a0e8c169817b0a4246743da881b03f6086c0d7519d87661e8c3d0883d112209948ce8498a35717ac40b8909117d46a61548e72a29f19a42f54bb59c06175c2e7855b076e14843d187a10f3e1d6417f85f9176a0a8415487051ce52ed65da914f0766398a8c1c3b3093609a48b2c893115a20fa5dac17b0f461e7c2f38269107e1ee44498e6309362ed42638702976b05ec134883f0f72224c2f3849b034a097c1ca83a305a62ed47394e0f844206ba5dac25f034a1e8c3cf83a707460e7430086030bf60a7c0f38bb51c1e2f0436d8bc2976b0e8c1d381a503ce37ec8b28283176927ee3d1879f076627fc50089fb0db63a7a8a7c17b22f9380e29081a50f421e7c1d1839507721a8c2a8875905fe0c8c8c185f923420b4c71c914f1c05469e484883aa2b7073c0d64e0382f644b48ad8e95055209a441d87ad0c0617ec40b8e030359456e8d2915b234637aa8d2c6471cd1456e026915b081a468c75784371d05468e0bd82a922fb17ac8be8268a3431e8c3cf84ed0e05467e32f841922c5460e2a89182a33b1ac43598ca6a337205c3d6883b04d146662f687a50f4617842ee860907e2190a8cbc01f002146560d79193a25e20ea8c8c2a904d1463e46185eaa31b20e48c5c905101546268c3917d0bd5461e1418266a307460c2f687a50f4217842eb8661230b085421751838bda46063d287a10cbd45fe3d187a1097e1b328bec8c322f7236c41e5179801221dc47987aea2ef181c75751758dc2317a8b9c6e122e31b7c691516f8f461e8414886cea2d701348b5516da2b210328b5c5eb086e23148b4c40d22cf22b443d4e039c06073c74551659bf6073c7335163a2b2102a8b0c7ad102e06aa8afc0250021383e70781cf1d4945763d287a30f3e30346028671175d456e0bd91598f6221da8abc40d22ab0f148a9d13b10e945463d1879f09d21c0a8a7c02909d612a48a6c0f72297031c00851498f461e7c4ea89f30dba27b28a3c0210021451614986cea287202c48287a6a28305ec2f5513f8bd60f1489ec8bf2277242443251399bce3a442988e9a8f631ec489bc8c10bd5306e3d187a1183630f43578c3ea26b346c3388d14a26713ac256513191e62302897c909102d44b61d783b11cf144ae0bd81aea253183c382426382fa098a893c17d04c912561d98494a24b0e9c1d181b103cd) (ReplayFast.packedGroup 6 0x1e946a585e10b9e11b423d8d231572023c22e52b198c646042fd92b10d5a39b2958c5e10bba0fbc3d1879f19fe4abe72a83e51ccd4ab648488f0a5570c1c8be4df382f205f46f952a78f461e7c95347b38f660022954c7a30f3e0e8c1ca82d30d2a1834953c4f30e054a162ee85e107e21e943d187a10bfa190431c92950be64a12952c6cf191e1b328a2c7a30f424512951c0c500214a8630e8c08a53f18645ef529d8f461e8406180c10da14a662f085dd07f21e943d1879f15ae2b6494c8ad4a5371e843cf85e10bba0fe401b8d00a533185c73352978f4617742f083f10f3e33fc56c803b18194a563d287a30bc217741d383a303ca0fc43058638a28b1a6c8a2528d845e0712941d13d0bd548ce2f085dd074e0e8c9194d098c0a0a748a74d078bc20ea41d380bc9a0b1e843cf82a91d72340e3ac8cdf864e204a655c5ff0f4a1e8c30581db0c7532a615482e6994b22f42f54c9398c61e843d2879f0f46341c6848d050bc217742eb8e6d0d5a340c8c085ed0bde17ec2628e670e22185c66f83ef22a239ca631c7a50f42180432f48718ff624543f446438f86239a320c6430bda190236bc8e910e11b4636b85ef0da12f0e00e8010962f0e9c567c3a303d92a8601480108b83009c00842e78f3e1e8465587a319520b9c2fd928d0c023a943568c930d5e318c2ee80c9159e180c2f083a707464a0a173d28d0f3e1e8c65487a5194a1e8465587950bba175c330865f05ce2f0c2de85c10a06142c6498acf098a1aac0618b17067e1db448987bf1406238c55082490d192f0e17387a10f3e1e8c6548cab0bba175c5e186ab0d5a131464952918a6a3a225e1d28d0f3e1e8c65487a5194a1e8465587950bc20ea41d38bc3162e05ac2bc833f112e1db41c3891312361efc3e288e30ffe1a3409d847b009e02f45504bc38f4a1e8432f8661251a1e7c3d18ca9194a1e545e1871b11f61f044728a031542326e124847b0d19320e19c876c97870ba41718acf0182318a44bc33f0af21c6c3b688f9093f245448942e78f3e1e8c654929117860b9c24887a50f42197c330928d19561e5444b8c93252e127c38d86af18c6280c550803501922b3a501c5e107520e9c94a449f8f2a1e843cf8cab0f4632a4946849125222f0c17388971926280c2f085dd09fa141c64d8c83093e17e41e683f0a52f1e7c3d28ca5048e1e8432f8661251a1e542f083a9074e23ec3e088e50d1a11ec550929580ce02f244bc6ad0a0615c438d84b5112e23e2948d29125271a648bf52918f3e1e943d08661251a280c1d1929118c6487435385f91cce1e843d286610746182c92e52918f3e1e8c65487a119561abc736528f9a3e07ba946c79f0f4a32943d18ca90c2e320c945c615251317842ee83f88fe31f1c3f852878316079a942c29d0d9d4a0e1fc81ef190600ec5e15281920a22f293fc579067e04e493ec7ff0f8a246c3b6527b873a0e544098328a4cf1a8c93352798d4a0c9413d52778762012c20452759d0a10dc75852738c0a45be34d916ea4e3126c937c0091122236c3d9526d82b204a2935c03f102a1f2e48287caa4d346ac0d752678f421e7c3ab85551025477640f91dd078549962759258a4c700a492c52618f3e16cc2f2525f8c661cb292ec25303160792583d25d06660cbc583525d96020cf4591525b8f3613f42c885c6a4b30ed41ee5257890a0fc291cd239027549562e78462a4a70e542e7816490ff171c45887bf10fe107a91ac5c7246a12da928c5c724a21e028ffc5c723fe494648f88aea49f05cc2c085a70bc949362c1842ea497215c1c55249894e12a4351855e96f72dec03f807d169d2dee5bd807b185d491e0f281ef0c160722922c18b03dd1c1e38385f30e15490e3508278a48317dc008523f8d3a1c0a91ec7c7117548ee3e088faa473171c3fd89151161209e48a8826a46f05cc2c5806b028d48d64588897922a225a45bc7c5116e171a48fc921123d40de81b85312069210e48a8842a46707b401583f6a463146c39552138056484a3f9c8f30fe548be6fd8df7075548b611681faa4571ff43e18883083d48a6352827aa44f18dc3964d659aca358c1d5522586d607ea911ce131c2a0eaa422c8fd1089488634e85f8a43f1a5c2fc521d83160d2414f521b8bf617e290cc34904a60eaa90bc515090a0fe290ac29503b20682909c6110391484614780d2a41f1a942fc47d78fae242443a488f9832223a906c8ad121d482e17f9209841e07e28fec33f23f9481e044920590321f6647987d8a4070edc20b5201864607ea1eac3b507a91e163cb859f0f0947fe3cb8784a3fb1e642bc838b0276215c8fdc9150ff547e63ce868b23ef0e2c47388e910b51ed60018001023a1fd43da8879081947d648a88e2a3e7223c8f8c8f3121547be10a806ca3db083403651a1924222725e6d1ab03552f2e45f85ea8e8714cc8e347398bc20ea41d3806701711cde3d0879f0e6e1ce439f87431a8d2f163d287a3179a2f1430b8bca8e7b1a7c8d047378f421e7c39e8cd30e6e337239ec73d0e6233428f5d1d1078147a6456886aa2f345e420647af8f5e00228f3c2a101f11ef640f849b0f7a22528f2d18b102934ce3d287a31a651ee600487b78f721eda8f1c40d22a60f028f0c7bd103d477e40f83c523bb1ef443651db90ca0f128ecc3b32351475e48487d6a3ab)) (q (ReplayFast.packedGroup 6 0x23a3e4c79f0f4a025459d87a11a9a1e8c6a586ad0d5e355225ac79f0f4a17841d383a90ae202f455b80951676296401b80a515ae370405f915e827317842ee83f90c5e4602071c91701571f0405540d184d60ca2055c899096902563d0879f0f4a353419f857902d61e8c6a587950bba175c05587bf1226038c3b686ab0d5a349c55c8ad70a160ba407e87e70f92227447c84c509220254207849d1a4234d42cc84d10776023a04ac0e30f421e7c3d28d4d067e02ac3df89130af21e543d18d4b190631d43b686ad1a4e05ac3fd813911f2034452c810500220ea46a0841702162e7404a925291f315c42f085d7085d038e64980ab0f7e1fec3d0879f0f4a35342bc816b0ae217841d483a7248a015c07148578c06347a402c2c90e0d1fa619f857905bb05ac09d40ab8f3e1e940b587a31a961fa40558ad70a160ba407e40ab8ae21e7c3d285e107520e9c05580e3817a2ada055c79f0f461e946a588571a6a13f445888050f4235342bc816b0f2a038c1c082dd05ce037c5ce859d0b8e02ac0ab40e391f21e7c3d28eb318ea1e8c6a588571a6a13f452c87951572031438c86df05ce038c00848578f3e1e947598c7511f2215c3d08d4d067e05ac2b887a31a961e542f083a9074e03840738b9d05ce0b741b0838b1572032405e8d27156e140c12282410e36302460a861508ed3ace40287e90f3e1e940b585710f46352c2f083a9074e3acc56b917f0b7613f469a80e101ce2e74173836102ae01dc05c8ab70f3e1e943d18d4b22fe13f469a85bb0fd23acc56b82e310ae20143d08d4d067e05ac3ca80e101ce2e741738361071602a40ab517f8f3e1e8c3d28d4b05c61e846a686af0f2a23e438d86150f3e1e8c3d28d4b14b20e9c1d1928914ba07b40f78027232d3ace171816b0a1603f2633c7a30f3e183c16386a10e09208e4748822986b006c106819e97070cfc50f485991fa1faa3f7c859071515c63cf87a500362e0c3cf87a30f4a352c61a8ad705d2142c3d08d4d0f2a319c2bc85710aea2cec6938c93019e019463a8ab70d5e1f1438d8615006e00d467e923318111f160b688ff0f8a1fbc07e4d559a4e033c63a4ceb8c0245fa44dc7c51135319e3cf87a30f4a352c61a8ad705d2142c0b6804f0f4235343ca85e10b9e0ea4010802901fa1fa43f587bf0f821fec4599245167604f49298b9d18ce171c2d084631a41319e3cf87a50bc20e9c1d480bb156e177423c83f119f930d602787a10f3e1e946a687a31a961e542f083a9074e30d406e80e301ca00845578b9d05ce34d405d8b3b02d20b741b084fd0b3a2adc2bc833f23fa02b491c4c3580361e943cf8b8394b2004255cc7a10f3e1e946a687a31a961ab43578d27019231d2423c921108d2abe3d0879f0f4a35343d18d4b01864a7469386ad0f3e1e8c3d28d4b01c6039417387071a6a1b7c7594a1f8f2a244c3b6446d91fe22e43f7408f8f4a1e8c2f085dd07e2023c2fd864108da083c94a408f8bba17841f88ab9011e1e943d1879f07520e9c9578a1f19fa33fc67592b11aaa3a943578c67019e03240688b2d25320ba495d8bdf048e00d455780bd0176013c8fe8011011602345c1836518694aee95785dd0bc20fc43cf87a319fe2ae49588ea50d5e319c3d287a1074e0e8c0f784772567180c33052b1957217743cf85e107e24abc3d18cff143e1e943d083a7074629740f781ed003e180c32f8661140611dc10b8aaf18ce1abc6c280a5251e3702950c5790b8d4a7e73e8e8b086e3a8a94bc03915694a3e0118010a48b0cfc09d4c838d5e320a55cc7a30f3e17842ee83f1250a4abc67f92850c020e9c1d1928f0bba17841f892851571023e3d187a10bc21774257808f0d5a0fc473686d1250a305c23b8ab89ab317ec94a4c178f4a1e845cfc6010cc12ae67338a5d8f4a1e7c52e8617254129763d2879f253e33f223bc3a707464912236c7a50f4211b2047d2b10ae212bc3d287a30f3e352c6ac847715b2141495d800b01aa03640478a5d009e10a40358065027a305c55c8243252e1e8c3cf87950bc2173c1d4925308ba2e7c69185a100fa171c05787c31169297604787a30f3e29743ca85e10bae0ea41d3839d085e051c0829297256602e420b8d23157204840918b9f19b6168403e835b0b8e0554960d2b5115d4ace2f09254a52f1e943d083a300464a5c58b925d08db17ec330408f8f3e1e8c3d28d4b0bc20ea41d3846d08f64acc6918ab90852023c05c52bd8fd623f445952bb8f3e1e8c56c85e10bba0ea41d383f119fe4aec05e803715714aee3d1879f14ba4ae600d801088ef35643d1879f14ba4ac42b892b9167a0cfc95d86b318ee031423b80108f871f0c3f144778f461e7c59e87a51a961e542f085dd01ba2e7c1f88cff01ca140423b8d390b3a48e402792c10bc2175c21787a30f3e052495e8129081e348a960c5e10bae10bc3d1879f01ba2e7c95e8d23081e35140858dd4a57f1f1c45552bd8f461e7c2f085dd07520e9c1f880bd19fe2ae4072802100fa34e41de8daaa5771e8c3cf92b9167a0cfc6ac8571095e1e843ca85d70b9e0e741ca876d12361f143ff8139020a39b430091450d9a1a5c34c83290aba336c0878d44a5731e8c3cf929d018231dc3598e6c9ab31e8c3cf816b02da2cf456c929d018235643598c76a56f10dc69152b59242200a959c79f0f46) (q (ReplayFast.packedGroup 6 0x32c0934b83898e0f125a8cd49180e187467d4b3f8bc217741fb4b3d8f420b9c63d873318f92cee3a0873b00d52ce60ac812e965b2c9468d87351a312c963d0879f197633043998cbe95f31e7c4f985ea952f19bc54b807d16ad2b6e33c8673011d2b666f385351d612b5e0bd8bcc95ab1e7c1d383951b7e36546e484370a6a36ac308860d046637143bd808f0ce6315a562c7a50f3e2e3c5c5867116a12aee2f5913d07812a9e6178ce90ce2338a362cb7b154d1ae635c86c50bf12ae612a80b8956f16a43c94a6f8b5e13d2531cc2722ea31321fac48f04ba02ea1f9c3f30bb60fd252fc4850afa179252cc79d0d151b2636485850eed287e3d082f70d821ca2501c33f0ed523ee1cf838f0c2208ca475c471083d2396010809a910f171c96081568a7305ac2cb810b02a614e495f88088ff713fc07e413b82de015c2bb813a8fd705ac19d80550275140e0b587992541112634c83b9097e12aa09bc2e90a16171c95e80fc80d71e843cf87a31a9e0ea42f083a70ff602f455d816f00d62b6c174850b11ca23f43f580fc80d717842ee806b07f2185409b80210f3e1e841d383a90ff602f455d87a31a9e297c0478795254631e400882e3018e34a428186b10e3623ec47e888680d704dc010879f0f4217841d383a90ff602f455d806b0f46353c52f808f0f4a0e8c680861711d62b6c9518c790022007c06384491a521ac475280210c820794304822f07b6038404d48eb8f421e7c2f083a707521fec05e8037157523963cf87a10bc20e9c1d487fb017a2aec94d8615011e1e54443c8e519351fee3d0879f14be006c3fd48038d3a1d623fdc7fb00211ffe8ee81ac8ff7008409b47e5845e07ea2d0c60d0b4104de09b8da68fc717ec52c41378f421e7c1d485e1074e02ec55d80a5026e35c23f0cdc11b761c446e247df8d4e17e22d0c69f22a111262ee85e107e21e943d18a1f1ab2190209bc1370f421e7c52f92b8826f00a409b879f0f4217841d383a901762aec22487a50f46173c1ca864108c616840d982328b431e843cf8d25011e318433987de826f1e7c3d08137089311243cf87a10d7a2aec1d383951a4a168401382330fbf1e843cf8d2518c201fc6df46cb91721f9235ec3a90bc20e9c05d45a18f421e7c04783a7072a19cc6308027046511262f085cf0796118a0aac24908f602ba035cc1700d600a43d0879f0bc2177494283f1026f4abc680406b8f421e7c52f80110f421e7c0358c6302aa04e4063813682ab01ac09c87a30f421b44631879f14be4a8c09bcadb026e280c55d4137a50a4a6a035c7a10f3e297c00d806b0021037634a85fd0c0e17e2035cc6302aa1e7c3d08067157601ac59f801b009e297c35e83fb011e11ec0b787a10f3e1e8c6a780dd17421124692840f1a8e15b408581371002218445d925b01ca34ea224c08f08f609240b787a10f3e04d403e85a1021202bc66e87df1242221c224867303e2318235ecadb01a6035436586bd006a00dc94d8c0f1a02085e31585f882ab023c3cf87a118c6019c55d847b049201ac59f801b009e1aac3d18d4f14be1e5410b87e1020a4ae45318615004205546928135174203742368ada82ab17842e78460826b05bc03e85a1015e1f7c3f1892111d2200c3fe815506fe04d23f0ca6f0f421e7c3fd8d4714be0ea42e783950c2a00443f08ba1004205923fdc5d70b9e157c2ad869719d51f86047847b049205bc3d0879f0f2a17842e7856d021604dc6ee87ff0ff622e448a88eb0fc21a2c057843d00ee11846924a6f8f421e7c52f801114c700a450fc7a10f3e17842ee83a7074607bc1fb8c0f00723402489c57924fa49123dfc4eb01e504e648981050d560ed43d187a10f3e1e542f085dd07520e9c0088139017a298c3df83f90c2a287c0b6846d1a9e49fc59e446d82da0ba428580fd08da1c6a3dfc08f0f461e7c3df8a1f15b2185c56a4a638f461e8406380c50da11efe04787a30f421e7c3ca816d14c649fc6a78abb0f7e3402531c08f0f461e7c3ca8b3d165a29bc3dfc2e90c2e1efc64d47c191721ffa3dfc16d0f461e843cf88e311ca1efc3e087eb01fa16f42858d4f17062cf250fc08f0f421e7c3ca8a63158a2b6c23d82490af20cfc34691f5143d0f761da85e10bba0f741eb8aaf8c120fe252cc7a50f46182431d4913876a0e741ca891314b20ca434d89170bda451252cc6970f461e8430086cd0d9e0ed464749178c0217e2489c5d7073a0ea40a3879f122e244c6318a591baa04860908b39164a045457c4a598bc2175c1d4925311f210ba090c12116f2042c66949178f421e7c34b8758922718042eb85cf2526157247cc3b508aa105a44ec3b50d3244ca3e4c7a10f3e1d6a3e3c7c7101115c68fb868c896b023c3d1879f19b618645e84121821e04245cd40959c523a9c1548e44811f1f242b8808f02423612047c79f0f4a025459d813914b22a843d2879f0f42023c6a641398f461e8406580cd0da1048609c879f0f4a17841d383a90ae202f455b87c90bae0e7404a8b3b028e29642ee80a51b8212d456b803719fa2274005842f07e2115420b8121013922763cf87a514b2451a25ac79f0f4a025459d8a59096904e63cf87a50bc20e9c1d48571017a2adc04a8b3b14b204e4604803515ae12d605f8aaf002104e62b8879f0f4a318c3e48d850f42353409c8cfd096a) (ReplayFast.packedGroup 6 0x19bc62c861d03551ec63d0879f17a233121dfc151077e3722064c0c901e90efe6e28dab075e367c0bd85f50f3e17842e783a7072a08cc6df846303f619143bd82ff077e105c6d784371a360c8429a8d94877f1484132c7490f62242a0a8c5f50f461e7c0a8917519d600841328e7f1d0a388471e8e7b0c8a05ec1d983bf0e0e0a8463f8159002203cc05f812719f70bfc8be4c7f9c7a39ec1d98e85255637621dfce8502f639fc32280210bea17b43d287a1098e1c0467d815918fe0efc0084cfb9cf60ecc7428dd90a6633ea132c0210bea1e8c3cf83af04ca05640088e031ba21c1c07982a1017e341c09388e505fe086c8e68e2b1c3219148edc17d22f947361d7817b035e207c42988c72336391c8bfc6450bd5341e00d8d069c0717d401082650022181c59f8b1702b20ebc3d1879f1c6a39347548eb102f629746e8870701e60a8405f812705fe380c8cd4dd18bea008400881590bda1e943d0870118fe0efe07880bf236e049a132c3af19d6181c3d287a30f3e175c2e7839d072a0ca42ae81fb043609941508707098e45fc6e88e291c5638647138dcf0a660c1c24d8ccd199e334c44686170cde242443283be9ba31cdc8e68dd123ba390a8e6c737075e17d48e6916123b610c421b84171d1237748eec5331aa5476e0bd83af227d45860bd87a50f46379c74d83070a66126c6668ccf111a18648b051cd875e1e943cf8ea31bc63a64183853319a6126c666888d0cde24248ed517f898e0e741ca83290b9e175c2ae80211d423ac48bf8deca333215c0f3517f9d5238d42fa8b17167e0044009917f03a22f128bfca5d02f645fc67981170a62340474b8431240533ce3d287a319e634f430e8bfca2ff05ec334866f1aa6045c6804265873a0e5419481fb0436173c2eb855d075e099439b91f71c3245fc6e74265873a0e5419481fb043617cc2f687a30f420e9c1d1826499d7181c3d1879f239a33ac7428e3d1cfa0e741ca8329233237628e6c7a30f3e4734675cceb1aa92eb63d287a3175933ae2f085cf0e0234ec0ac845b19d5473630385f50f461e7c1ce8395065207ec10d84ed0e0e0a840108011002647348ee91f3246638a470c91991b9d48ce32291f7875e05ec93451f5860e378a8f9c3af1c6a37b46c8817b008a06bc3dbc0090f6e20728eec5f5257147361ce839506523ac47518e471bce46661839198a37b202c0e78019030946663d18b17167e2f145a8861b19631864658517f82fa4aaa8bad13d02a134a60108d2899330e541d182d30f423ac47158eaf1c8e3a6c0bd82a9099a0b9c64c873522a31ccc8c151459c4e373c3bd84cd0a6634c289ec6130bea0e9c1d180212332465c0f242659c6a39340bd81af102e242441d826504fa1b3c75a828310ae488a697c39507460b4c73f8e851d0638846978e3c9d6723cc46b86829ab317ac00487b71189353e7588e2b1d5e391c6f382a9060e466a63fc5f5075217841d3802102b2004463f809a82a31e8c3cf85e10b9e0e9c1ce83951b92367c6d58da302f60ebc69a82331b7e118c0fd864505fe0ca40a88db71a9e354c2638c4d989a1c1a6a9c3af02f633ea6a7c5f50a4214bc20b8dae90131e946a74151820a07ec6df86d91aa617d42f987a50f461e7c2488d590e0234ec2568daf024a10dc5628c250b3a054440488611146134c27e8d23187a36163388d1c984b1e943cf8c25186d35663d1879f1aab13b43834d4fa33632241734d359a6a3722653c735194d353610d919a99e31e8c3cf808f1a72185c6784d4b990e1b746874d4794ba2ea43388bf78f4a2fda676c2c501f130c62fa8023002217cc1d383a3058a30c413b4cd5858a323c13b4caf8dba460a606ce451cfa3a9c04a91bb1d312d4652e87a50f462d4439a8bc519aa18746574b518f4a1e8c3d08b50980f1e943d081a70ce2301c3998bfc97ef2fdc6998cec94bb1e8c3cf808f14ba303430d8cfe98671d248f9849a97f31e8c73f8ea31d5e3a6c5dc84cd17f61b745fc8d3319dd30c60e08191248d2ea63d287a317512ec630c861b18652eae3d0879f17662ec43998baa975b31645d6861d1861350639991a89a7717d42f98553095934d61ca83a305a636fc6cf8dc51b4634be3bd8ca89a53056407c4bfb8f461e7c0478d390c322fea693c1590042004409380bf01e53136150917c975331345d486191895349636e917c9a4317cc13d4b8390ca2e0a68fc4c7227d34061d783c5001233f643289090f5533ee8de849a99d717d4640c3a90bc20e9c0108011013a31fe00d80bc97731e943d18bb9239a31fc30c8c8099bb22b466dc89309351ef61d78eb91c9a3a8415484cd0f7a06ba65fceb9232a393264bce29012a2efe8cd8e4497731e943d18bbf1782185c5dc4c95a35606b25f5cbeb185d324e2fa80110be609dc631c0c501e12eee64a8bbb0c32325a5f5cc630ce22fac68e861d19c52fb65f58bed0c2e2f52606c7a30f3e29746064c7d9d464a7c63cc77b0d0531d605f80f094c71e8c3cf8a62985f1e943d18c3d1876185c6174c638f461e7c52e8d22984b344c3388d0c94c7298c63186dd0db63092631c79f0f46298c17386df18a1318601081590145235648488d4982b0e8c1ca82d3012a0b9a607c61717f130261548e4297a334bc39a8d30973b17d42f98b9c9743231c2f54b9d84f200840ac80111717)))) (q (q (ReplayFast.packedGroup 6 0x15742ee84f501be298c1df82211c42380c71a43bf8b9e175c90081fb0642157406f80770bc2118c7588e7f24061d0c0a8c4391d21037e2f987a10f3e054430883bf0eb21d5c19183270a42037c6d58da31b7e36541d7817d1b2215446d7864722d536461df879f0be61e843ac832301be368c19381510c1e37140be86111b560ea492987570a420bfc2ee85cf09ea36dc2669183054235d601380f881bf1e7c2f987a1077e1d5c0a886110bea08bc01181f70022037c2a891de81bf17d40a880230022007c06f4c319c8e05f46c840df9aea0e8c0a883bf0f3e17cc3d08759064608bc01185f50022177461880df064e17b43d183a90bae0e74952801b053e13140a380d69b233abc73f8e4723763a6a6bac1510bea008c008822f03ee182c6afc3a7074623c40e04d3f82fa09a269ec83b121221943f0c3af07810efe1df839d072a05443f0822f03f60ca42fa8cef80460044673c1591863341c04d48f1831a07ba3f0c3bf02a218442f985ed0f4a1e8c3d08dc91b56368c6df8645075e05f43308857042a07f46cc8d5f0032202c13e82830d9e37021dfc1510c1e184430585f30bda1e943d187a1077e37246d58dbf1b8a19141d7877b0cc2215c10a81fd1b32357c0bc8019101617ac13e88bf0d9e09dc48487e1054223c43724ad597ee33bc30c8bd6901706242f59281101512660fd81bd04f50efe0a8822f186105462f987a10f3e0efc0a8860d0bea17cc2eb85cf07460e5424c82d31a6a009456a84eb095a32841eb84551a52157a650c3c907b92b562fa80250022175c2e78ad508aa105c2ae8c0782b2301a56ac5f5004a00443048b170c1a0e541d182d315aa34a40ac83d1180f341c04e4bef8ef638ac7238e9b1d2205ec1548bee95ab175c2e785590c1a18243d1839d072a0ca456a8eb91d4e392c6f58c9f100a0c1c667861917912b561ce83950652175c2e785590c1a0e8c169860915aa38d47548ded1d423a5c726853105522ef256ac60d072a0e8c1698609193e301c04a8ce719e9126624c85d70b9e054456a855f173a369c012845518dd2b561d3839515a931be27583dc973b175c2e783a7072a157456ac32103f62e74119449982a217d42f9913302a2183469e86090f461e7c24c9203079211546e48dbf1b7637146db8d950ef614cc0478d450c2e33e224cc1510c1a34f430485f50be61e8c1d383a3073a0e547348ad51b9238d47548eb91bda3a8474b8025162e05ec3238531002233d40098ce7177a31bc13581f9032a488c0e78bff09323282637c5f30bda1e8c3d086cf1d6a1c4463791c11a852b5673481510c1a34f464f8ad51c6237ac74f8e9502f601341d986450bda1e943d0919e9a7b0e9c1ca8c718642318e0fd8b3904652b56734877b02a2182464f8ad5162e318c67a8e9895ab1e7c2f085cf08c236bc56a8d1a98c71dec32286090bea1e7c0128b17002233d46018e2918c631c413581f9032a07347044c718f3e293403585f30bda1e8c3d086cf18e247047524c638f3e1dec52786450be609ec17382ff18c630ca64fcc9d2522378264ec5330a5e37725dec7a50f46327c64e8619177933d63d1879f011e351430c8c0299cf1e943d186e10dba34b469e8bff079a186c67a4ca18e223ad259ecb3d1676301a631c7a30f3e1dec36f8d44980f1e841738b3d0e6a32825f7c2e70f461e842978ca1193e1cd436d9182900b1e943d0808f1a7e1cd466641518be61e843cf8151077f1d6419388131c3905460a883bf227a201419082c91a412eae5f7861b19cd23068ba8866900b05441df8805227a13b48e648bd94ba301c5dc4805a27a181c2f687a50f42201473f8e851c4239f473d864502f60ecc2f5866110ae085445e81fd1bfe35d448291bc900b173c2eb855d227a181c3d1879f162e2eac71a8ded1182131c40248c182f63ac43038ea9167e17d42f991eb0e0209dc01080110026230474b9203082a10c468080451b2201a463181f6a3d729743d1879f0e0e2fdc15086710cde34aa5d5c607167e17d458b85ed0f4a1e848e684c70e0234840108011236e2eaa631c5f500420044901809918c52eae00985f503ee477c901841500d210c43d191f323d633cc5d58bb1175947ae7148de323d635f2679ca5d177219c46038cf31c4e14cc6e751f39c56379c6c191eb82f6011468051df875217842e783a708b6027c8eec061017947363d1879f100934ae1d791df225531263d2879f1a8e378c74c8533189234c43388d2a9a171e943cf8aa699971e843cf8d111a261ccc6854cc9875e47ac89547b18f421e7c3d88b3b19961ccc6644eb39d66219a8bac8f311ad45162988d0a9c071e7c8a28e2a8e873a6c3a18de698ff1e943cf8eaf1d2a3a7c21b852f18fd2f465e892751d2d37466798cf50c362ffa662ce311d2a362474f817b0c9214bc023917897a33ae47508ded1d2e14c48e3490b8ef61d22460d275009a34021dfc1510bc2173c1d383951b92367c6d583bf0c0e08cc6df84631b7607ec1908d95198a14845e882ff1b7e19143038dbb075e05ec3d287a30f3e1c1c15085eb117e230448488f310ca205c48581af035a1d2456d8671078233ae30e8d1c998b17d43d2879f082e36bc21b853518ff44d461c4bd1898e07ec17f8645075e05ec3d287a30a4217ac45f88c1121223cc432881712160f141e1874915b6) (ReplayFast.packedGroup 6 0x3a6420b817b0a422e74722809523052e761df86111b2a2e725d4ca9501be01dc1df8611072a0e9c11987a50f3e2ea456d8c4b0cde31425d4ca9501be01dc1df8611072a0e9c119860d0c120e8c7578e2b1d462ea40408cdf05a6391c1548bba99bf0efc74d80df00ee18441ca83a7046607ec1d485d70b9e36541908eb10aba494c6f3853317252a561df8611074e18241d1919901be01dc1df8611072a0e9c11981fb0c1a18243cf8499152a0f346888ceb1c523a9c1108c410ef6337c7544ceb9a161e943d18ceb14b9344630886091c563a8c5f5c1d117612a563d287a317ce34346878c250c323a8a24cc0df00ee18441ca83a704661834304879f07460f241e887431c523a8c753822114c63144169877b1b2a3aa21dfc5dd0b9e0efc30784f501be01dc2f987a10f3e0ea424c8759064e494c0138a95037a03e254ac3bf0c1e17742e784f50f3e17cc3d084990eb20c9c2eb87570ab60ea406f807724a62a546af85f50bc2118c20987a503ee1ce45f58adb152e2a7403e8b5c97d7173c06f8077077e1e7c2f987a109321d6419385d70eae156c30785dd09ea0ea49298a95004e357c3058bbd17d606dc07c4beb8b9e178406f807708c6182c3d287a3167e2faa675cbb11b3230ba54ac5f50b9e178406f807708c6104c2f687a50f4246dc54a4b879cfa11047514a9581be01dc0fb8a950e7229f4558cb8700f62ac224cc5cf0bc2037c03b83bf08c6183c305849903f606d46758bbd181e357c59f8bab96a229743378baa99d70efc24c81fb036a06f42ee85cf0c1e13d42f080df00ee118c3058cb9167e1d0c5fc84411cf932e63d287a30f421e7c65c8d0d1a26343c6888be70c321cd47544c399a96344a24cc5cf077e183c2f080df00ee118c30585ed0f4a1e8424c8bbd167e357c8db85f5004e004430587a50f4607dc61c81b714ba2eb456d86711a1633ac5d84d5f97ee3aba61cc0271abd12662f687a50f4246dc24c839d072a0ca417f85dd0b9e0efc30784f50bc2037c03b84630bea07dc51281510826105c39c8125152a29f603f808114f928963d187a10f3e344c5128d0f1a2230947578e471d363ac436e915089330efc2f984991b2a173c1df860f0bc2037c03b84630bda1e943d085d70642157490181511bfe46dc2ee85cf09ea1e843cf8d41188230fc61c8733181d37fe2e785d70aba177427a87a50f461e7c10d8d41181e327c68b8d151a361b6c3388eae9a8330946ff8eb0977f1c1c41ec2a123350efe3cf87a3107a350426387070542037c03b8395074e08cc0fd82ff077e181c59f8b1722662eb45df8e28a26720f430383bf162e2cfc3cf87a31a82131c38382a101be01dc1ca83a7046607ec17f8dc102f608847238ea3235a09a26a0c0df00ee0e541d3823303f60efc2f987a10f3e35043ab83270a4249ec7108e27175e47626a0c0df00ee0e541d3883d046607ec2e785e108c60efc30387a10f3e0e741948b3f162e44cc5d68e7d1d463aa474c83af088231046a08c3e975b1e8c5d6513381be01dc1ca83a7046607ec0fb86071b8208845f68ea30e021d0a6e0c077072a0e9c11985cf0bc2118c3d287a31c5638a45d78d0b14ba2ec46ccc67119d52fb62e785e101be01dc23186070bea08847518bb9034e2ec40a8807f0102104c20b8739024a29c25d8c7a50f462fb241ec0df00ee0e541d382330b9e178423183bf07460b4c2ee84f50f461e843cf85d703f60bfc5d88d2f197a326456a8c0f088205ec1108a63188230f461f8e4b1d3e1ccc61c9141107a15625d8c0df00ee0e541d3823303f60efc1938bb124f62eba65ec077072a0e9c11985cf0bc2118c2ee84f51a5e32642208c2497771e943d18bba99631b7475c4bc78f4632c45e24bab96a21e8c3d08bab0e6a2f1c30c8cbc981f3a146078eb895ab2b547184d059a0a393264ec21503f12ef673e8ea7099a3a625d8c3bf0be61e843cf8757064e148493d8e211b8238c25d7ce21088238aa5a9c5cf0bc2037c03b84630bea1e843cf841702a2310461f8c3918361ccc75a4a9580ee0ea42f083a7186e2d4c03e80bb15290efe06f8077072a0e9c1df82330b9e178423186070bae36540fd83210aba480c0a88bbd0e022c5c5d78bb0977b47341df41519b32054473f4bb18b9e175c2ae87a50f4630ec61e8c39174e327c30c8ea8975f173c2eb855d0bc201dc23187a50f3e2ebc7108e2b1c4e38d42208c9d22692ebe2e785e100ee118c1108e7f1d4644e47488bbd0872069c5f44bad975a2ec45d7861717490efe1df8e8301be01dc2f085d70b9e0e9c1ca8d951d72118c11981fb064215749018c7e9c070c8413d4dff8f421e7c2eb85cf1a26344466587350aba0c8465c4ad59c42133471347438f461d0c56a4dc1a38e389a1dfc857077d366621e84411cf136562f987a10f3e470a1dfc3a701be01dc1ca8233077d36460658010981f133475043bf8bba173c27a80df00ee1e943d185e10bae0e9c1d181fb24020c842ae83bf054209ac3098463240634cc60783df03ca1902699c5cf0bc201dc2318eb11cfe3a445fb84391995303e2e785d70aba178406f807708c6480c2f987a10bda1e8c3678c0f1c4239e47408221087a306a607c5cf0bae15742ee84f501be110473b8e03044233225fbce7f099a3a6a3a1c7a317ee34cc60743bf8b9e175c90081fb0642)) (q (ReplayFast.packedGroup 6 0x29c473e8ea3170e3aa4322877b1702086c0de868315770b9c46e91e915752e0606f8077075207ec1909253004e0b146494a71854602545a986110b9e178406f807708c617d42f983a9079a054424c925314e206f40df8277254603c2538c3a901be01dc2fa8095054618442e785e108c60f340a8849924a6104c3d281f7175a1ce403f8081150229ec30d8a7096a718443058b3e8547037c03b83a7072a08cc15143d196a229743d187a107a22f1c30c873517b92d1e8fa8c96951f2a3c6954abb875e1e8c3cf917307892ab638886e687a32e0403e8aac879b1e945d883cd0c3a186467143cd8f4a1e8c68e861b19c90efe5a387428547025406f80770bea1e943d1879f075207dc15183cd0c1218347188ea71d5e08845d683c9173a10f474a841309321ce49298a97077d0f3615180df00ee17842e783d1079a38c43038463175e2e7471443cd87a20a8c0fd809501be01dc2fa87a50f461e843cf85e10b9e499c1e6927b08c61264896815118822e7461f8c3b1576181c32091771d063ae474a83df0cd21ccc02591e29577037c0a8912d012a499c3d1879f0c2639f47518ea91d1619a4399804b081a21d44848865102e0f1470783dd898e0a8438343cd812a499c06f817b05461e943d183cd0c0e19048bb8e831d720f7c1d784410c8a2aea1e8c2a301be17842ee83d11c62181c1fb8dc087a30a8c0fd81f7012a037c03b85e10b9e08848bb83cd24f6184c2318ea307a21c0459f8d3b02a22faa1e8c61324f62cfc5f643cd879a0b2430943cd812a1e8c3cf8d550c250a8e1e682a316a61b641d1839505a60254275802903f6037c03b83a90642494c1e883dc96a702542758a6287a302542fa85f307a20f4c5b384a885470f3436c80df00ee1e7c2f085cf07460e5415184631c562ebc62082ab0ef60b4c6ca8e3485470f3436c81fb012a037c03b85f50bc2173c1d1839505460b4c93d84630556054424cc553082d0a8e04a926701be0f340fd80770bea17cc2f687a50f461e842f085d70b9e0c846e886150c82118c1ef82a304d61b3c5a9855f0932104a3b1c0e7093a035a24cc5dd24ad0a8e2e785e101be01dc231809524ce17d42f985ed0f461e843cf8a6305460aac0a88441082e3a1424e877b0d9a01ac62f8c470d5a3a02155c3cf18410a8e53184c72292173c2f080df00ee118c04a926702f617d42f985ed0f461e843cf8d571cfe3ac41e1886510d624244568875103a12640d781ab082e0aac151849d0d9a3aac1e784350ec61b740358a9f8d5a311a3b1c7a50f461e8462c8c5d048e1d8a1e7c7a30f3e310436e8c3c879b07ec06f87a50f460f34304864107be0f3c54f8e211c562ebc70c83af078205f4432890910ea22fc562832722fe38d2562c0df0be61e843cf839d072a0ca46e787571b3201242908e230c8e103254fc6d9072a0e8c16987a30f4a19041ef860905fe025406f9267044249ec6978e47075e0aa454f84c719be0f0a54fc2e7012a173c2f080df00ee118c3d18d3b02a2321c547c6db19150f3e1e686090b9e178406f807708c607ec3cf83a9074e36541909253079e38ac5d78e35158a1dec03d80bb15690f3e1d480df00ee07ec1909253012a36543d187a5079a19041ef86090b9e1784231861503ee17d42f985ed0f420e741108d571cfe3ac41d783cf098e0f0c432890910ea126420984170e7248dc24e86cd1d562a3c13580e701ad2a3e10e821f04421e943d187a1153e1c54547807f010210d45428a810ec71d8c8fc4a8f8f421e7c5478c8d0d5a3212547c1a70dba2fc224ccde7009239fc1d78eb102a23a4456c864908190f3e06f8077012a36542e785e108c617d42f985dd0bae12b42af925708250f3636c81fb01be01dc1d483a3072a374454782d318de38ac7148adb0932312c6758327079e0f3492980f8893338ac1e48ba9093131be36c839507460b4c04a80df044213ac7518e4705522ee41e78ca0951f374436c80df1b2a2a3c7158e291c6a312c3bd83c914b92a3e1d480df00ee07ec1909253012a37440fb82211d462a3c0148c6e951f037c03b85f50f460f241e9849914ba004436d8bb303a22a3a6e8c6d90c25366604a85f31a971e843cf8d118aa21d5a66fc865121220ec4fd4c51875e0f14373886911eb236c47a490d91b624325b3c011018e03ca5a3c6e117712a7e54781a716ce01ec54f4a8f968e01ec5474bb3875217841d3806101712e763d287a3174e30f430c8c3a95f31e8c3cf8c410db630f21dfc08f18be18645d94095877e18441d38609074607b41df8af9079e2e7404a84c707b9312e3d1879f15b608847148e311c6a1dec0478d230c322fc25ddce291c62389c7118e350a5e1dec67a4b9d81be01dc1df8611072a0e9c11981f70c1217d41d183c907a62be40f3818d00212be606f8077077e18441ca83a704660254263860d0c120e8c5ce8ba902f608845d68ea714c60a8416981af1b2a207c75488530c8a1dec4638af897530e8c1ca8e291c622974370877b177238d490082d2973b037c03b83bf0c220e541d3823303f6025430686090f460e8c7578e9b1d46297436d86e117720b4c6ca8321173a3ac46f385331ba12a562ab8812812b0efc30883a70c120e8c0f68a950862037c03b83bf0c220e541d3823303f60bfc30686090bea2ea41e68e6915b610f45d68e8b1c52) (q (ReplayFast.packedGroup 6 0xf04169927b101221de69482329013069493d83270bba173c27a8d2f19320e541d182d305fe05ec40488772406148460688c7088234a469a48c7834a34bc2ee85cf09ea326443b83a3074e318469a822103da2e7243bc1a5072a0e8c16985dd0b9e13d42f08d2924a920260d285dd0b9e13d46978c99072a0e8c16985e108b621dc7268eb90552202243bc5d70b9e15640d28c99072a0e8c1698c7f17de298c1738adb086a28921e0c0950bf21e8c3cf85d70b9e0644190869b0aba0f0440fce7f1d0639f47428dd91cf63a043bd87110a6635121e0c7a50f4219842e785d703220c842ae80950bf209c434d818d034a07c440f890910ca21dc20b843107820f1458b83df1abe2ef46078cf3175921de2e785d70aba177427a87a30bc2116c5e88c9f18fe298c6ff929f15b62fdc75587111a59207e2e785d7032215742ee84f5034a22fc58b881f1d623aa46078b3f1a8d207e0c681a502f6207c8bf8d5e903f2c5c2ee85cf09ea17841fb8c4917f10b8e0be82e28fbb025439e47638d3e0c843b147dba27620ea385d17d0bd60a8445f870b12122e0a3cac6a10ec70b2413d4731874e0e8c1ce839505fe07c4133918704fa453c91146d18542131c385468b898e2efa1eec7a30f3e219440b83c507ba44aa315c3270eb5167e718817d1c420ebc3d0879f0bba173c27a8e2715aa0f1443289091076223424d84970a42167c13382ff16761d6c71a459f895e1e8c3d0827d0da238b438886b31a6d141e1d791c88a07481c895446d8f421e7c1938a950eb510d62668c08877f025439e8e191c4e373c71487a30bc217742eb85cf073a0e541948e350aba0c1c2998805199e185c1f78cac85c70a0c0c142ab9d522d1c72242a390a61f7210fc8ad0fb508760f88664837f1a840dcc2c90e0906d61df8a5c83231e843cf91c4831b0ebc1d98e7a812b02541d18611037e0e9c3049198812b02540df81b50372182c2fa83a7074607dc06fc8f1002102560c8809501be01dc2fa85e10b9e0e9c1ca8463046607ec0c68151175e126493d418d81be01dc1ca83a7046607ec0fb85cf0bc2118c0c881bf012a17d42f983a30546181c10e8499064e44b469782ab043e049425680eb03190aae30380df00ee0e541d38233032206fc0e587a10f3e392c3b191771c623a5475c817d188230fc0d5864500961ccc40f840d10a621f210fc0df072a06441d1860705a601dc1d38233037e072c3d287a30f3e0ea42f082ab079e0f1443588ad103a02ec5598a710dba27e464481ad1c5508761ca819107460a8c30382d301be01dc1d3823303f6173c2f0846324f638847158e31075e2b141e79154832306fc2fa85f3074e0e8c10e860b037206dc0088277032207ba10ec1bf074e0e8c10e860903d908762e785e101be01dc2318395074e08cc2fa83a9073a36540fb81fb0642494c10e821f02a2104c39c923705c60a8c303917708823a0a171c0df00ee0e541d38233175e05ec0df81cb0356207c42988c70f4a1e843cf86d90c26185431582e300fa2a7449e8a9b152e3ac439885ea85c71e8c17187a50f421e7c3ca8a7316ba2d5c5ad8b4f15c211ec124859f152e141c281868b0c8622d2171cb5900fa2a6210fc21d01be01dc1ca83a70466173c2f08463037e072c3d2879f13be310461d89dd043e0a8c30391771c6219a45e642a3874e2b3c0df421f843a365406f8077072a0e9c11986d905461854309421d8752037c03b8395074e08cc0fd832124a607dc2e785e108c606fc2fa85ed0f4a1e8c3d0879f07460e742368151175e01fc0408adb0826087c10e8d571cfe1ce491b8435150a29945408a8715060cfc171917703ce45bc0c58eab0d5e29d2171c6d90dba184c53b861504d647e41718a7488db037c1d381bf074611b43b1860703d91d8e71882211d5d11b61d480df00ee0e541d3823303f60c8492981f71b2a173c2f08463012a17d43d1879f0bae0e7443b855f08261ce491b846d04d629c455986db0ec62ac2559cb8f00f62ad2538cb8d00f62aca43bc0df00ee0e541d3823303ee02540df85f50be60e8c256846d01de0636008818d03c911b606f8077072a0e9c11981f7037e17cc1d1925d04ed0f3e3d1879f079e45c417343cf8db61b8464542a38b9e178406f807708c61e8c61e879505560f3c57c82a3186e09ac0738c1b08da2b32151c7a10f3e310461f8c2b15f21cd471a8d2b1d0906fe04a80df00ee17d42f987a10f3e17842e782a30c161844307846314e22e0473e8ea7170e391443b821b037a06fc5d4849915763aa4193875895773a8c74586471cfa1dec55d8c7c975317d4008801302fa037c03b83a924a6378c0248d0116a7131c07c48778546182c30885cf0bc2037c03b846314e22e043078ea7170e2d4c75185f50f3e07dc0fd8d0b10ee0c9c754877b17e2009c0088bb3252d21de305861101be2e1c722817d1cfa0ebc75185f50be61e843cf839d072a378c19480490eae36642908e8b0c8e10340138877002223cc00987ae97030a8c30885cf0bc2037c03b84630c1e2e047418eaf08822d4c1e64b81854618442e785e101be01dc2318b8114ba0f340a88d99175239fc3bd8e84975311047344b8196a60a8a538c2a30c22173c2f080df00ee118c307860b16a629c47538e831d5e11041e64a719b2a0a8c30885cf0bc2037c03b84630c16) (ReplayFast.packedGroup 6 0x6e42f587ad117d06e63d287a3074e0e8c1ce83950cd2301442b81cf2445063610e85ef02f602543d1879f0da239fc39b86450e0a1c0c15084c7037238f439e818d1cf620262f588c522fa22b459d8cda8da308742f780950f461e7c40487050e060a842638e69075e05ec36841af875e05ec4328817078a2b6c0d746d18c8a285436883c4942b19141d7817b250506e63d1821d0bde02543cf81b910110996322877b04c927e63ef8e689013069459f8b171cce39cc734877b14b91f7e3bd8e728e6f39f473f81a50bc217741d383a31d061cc63bd885703ce0fbc52e46d195b649a2345c6450c923a421eed27b10ee2022171c0210557004c008421d812a175c2e782ab0fbe1cf434583b70bf21a7410e8ea905c6105c2ae8737034a0aac04a87df0d160edc2fc869d043a3aa41718eb11d0a17842ee83a7072a08cc6e4822108820fdc61742e3812a17e434e8e850d2a3ad4726873d031a17842e783a707460e741ca843108c61b440fc81fb03fa086c1ee8909101a215c17192228da3008434e8e4d0d2a3ad40bd927b02b20044683809b04361cc48d383dc843b087472a42e3839e0b8a10ec2ab012a1a2c1db85f90d3a069439e818d0bae173c1d38395043a07ec11986d1082e157439bc15919011b460fd821b02f610c41ee8909117e17ac3d287a123621cda10ec2ab012a1a2c1db87df0e7a06340bd87a30f3e0bfc93d8e690c8a087420b8521024a32044fc84411b6e368c8be86d11aa527e60bd87a30f3e17ac45f890910ca0f741e28221098e27e210ec2ab012a1f7c93d868b076e17e41db87a50f4217842e7846300420564008870b017e341c094809b081e0872385c0f10df203ca345c68b05561c2c74288f19026231e19388028e171a2c2f085cf08b60aac04a81a50e7a06342eb870b10063a842ac8e971d62191c4788ea91bda14c493a88c691e30e9c1ca8c62918f1e943d1879f1a36345c68a86190ce22b5a401c7a10f3e200a385c68b055602543ef873d031a05ec3d1879f05fe49ec1938e971d62393493a86470e151a2e3458e79055602540d2873d1cf614bc73e8e7f0bae173c39785590bc2116c1d383a3118e0f04402866f10ae079c67a48c78d1606943ef85cf0e5e178422d87a50f420e741ca832911e205444638daa91e323c473e468b8fbe0aac04a873d0d162854512c5d70b9e1cbc2ac85e108b60f040a884371c8236bc59c85d70b9e1cbc2ac879f193e377440283070cde334a1e0cb2516760f0250ac5cf012a1cf439785e108b606343d1879f073a0e5417f8329142a054456d84371c8236bc8cd802105421c146039240942b1cbc1ce839506520bfc322817b0f461e7c2f588bf121221941ee83c5043608842638c6113f331346d148f18bc2173c22d85dd074e0e8c42b81e7103f0fdc1e6468b85561f7c75180950e7a3a6c748852f1c8e175c2e7872f0ab2178422d818d103e0f040a88dbf03f6086c59c87a30f3e379c8b083070d15207e04a873d1d363a442978e470bae173c39785590bc2116c0bd87a50f420e741ca82ff0652207c0a88dbf118f46dc630481f812a1e8c3d08a2b1a32345c2fc91410d2a3aaa3efc2ab037f02543d1879f037d1ef61dc85f887831e843cf8b2c85570f0415583b9034a02542f085cf07460e542fc86a705a61ef424c855308c600840ac801118ea04a23dec1a5072a0e8c1e08095077217e435382d30d32499c3d185e10b9e116c3de8e971c9a3ae47548eb524ea0aa43888c8a8f7b17842e7845b034a0f049338095077217e43538d2f072a0e8c16986990f461e8440f8ea31d5e3aac3ef87bd0e22329c173481f875e05ec322881f1d4e3a5421b85eb239622fa40fc1a5072a0e8c16987a30f3e1dec60a82e7055239247208711256d1ef60d292670d4e34bc1d78e471d5e3a4432491a285571ef493d81a5102634bc1ca83a305a60f041dc80950f4a1e8c2fc869903f6086c1558d4f103e19147268eb91d6a0aa438882e70cd2328a40fc3af03a22b5a3efce4705523aba3dec3c1077202543ef43c1834a17842ee83c107de207c3de88770bba17841f781a5103e20240fd4877834a0e541d182d30bba173c27a83a710ed1ef640987bc903f0edc2eb85cf074e0e540c8855918e21ef62eb85cf076e15643cf87bd1cfe3a0c742877b193e29423dec5d70b9e0edc2ac85e108b6177427a8bd1193e285451583bd14710f062ee85cf09ea06941d383a3072a0f0440f82d3086a21dc0fd4435834a0e541d182d30bba173c27a818d02f6175c1ce88130aba34bc0fd821b055607e421a8e4d17a237b475c8cbf181e1ef420a82a9021e48dc58944358b9e175c409855d034a0e541d182d30f4a1e8c39b87b1167a10d46f58e9f1c960c1c2998ccf199a186456b481f812a17e43d1879f0bae173c0c8869b11e21574463881e91e30f042ee85cf09ea06941d3839503f6349c11948c7878207e40d28395074e0f040c881fb0466086c2e785d70aba177427a88c7082e10c404b809911e2303c8f38d2a91e306941e0819103f60e541d382330b9e175c2ae88c7082e026404b84310436177427a818d0e6e1ec45de8b3f01f22c5c1508ad716a2186c66448c78b9e175c2ae85dd09ea06345e88c9f0f6220146af8bbd00422c5c008821519ea004c337877b19890f062ee85cf09ea06941d383a3072a))))) (q (q (q (ReplayFast.packedGroup 6 0x21ae2e788770bc2116c0cc80690772063435e881304d21ce41e085210c8a0ebc013886b002239147458dbb002605f4025917890ef204c0c68069033217842e7845b0d7a0ee4397839d072a0ca41ee873910ee131c013801100260f447228e8b1b7605f40258d0087a319141d783d10ef6392c0be913e90ef06640c680690bc2173c22d86bd10261cbc1ce839506520f7439c82ff0c8a0ee41d78027002221ac7458ea71b76012c3bd88770a42103443dc749241a21ea43bc79f0f46348c03583b907460e742568699003e0a7c75286af18d921ae32283b9075e1e943d083d10ef6392c74a8dc502fa012c39e840d24ee148420c84ad0bde197a1e8c7a30f3e17842ee83d0902f17bc8c04813831a01a40cc85e10b9e116c35e872f035f1a9c0d7473982a210dc6d746bd8f461e7c2f085dd1c5238c4711877b086e0f460478d230c2e0fbc674419980d20ee4397818d012a17842e7839d072a38ac75181990d7a1eb419481fb03f208bc231841708260f44251865b0bf10f460c68e2b00d23a8c0cc86bd0e5e0e741ca87ad065207ec11781f90772173c2f0846308261ce41d481651b7e391c6f38307004e03e40d88b3f178a2d441e6861b07a11eb61dc85e10b9e126436884628d7b391c0be8eaf0e5e0ebc3d1879f0bae173c1ce83950d163a4435e855f0652379c56c830719a6349466746bd9d221a2c2f085cf08b6391c0be83af07ba36fc0a8804b1a3e0ebc7578e4702fa1cf4206852107721af42e0473d875e456235ece4707721e8c1d1839d095a1a64755801f0e22382c14f8677850631aa0ccc069012a0ee435385f9031a38ac1d383a3004e0b1400881c704ee06640f74477812a0b1417341af835e19da134c3a90bc20e9c1178023013e07cc0dcd1dd002106be35383b90bae173c190855f0956009c66a4069837206bc1d785e10b9e09a41db84770e7a2ef401386bd03f607e41178463082600440098b3f00d2204c3bd84cd14ba36dc0d88441079d1af60d781b908ee1cf40138bbd04d20edc2ee85cf09ea1cbc1d785e1073a0e5419486d108c6004420b80130d7a2cfc09280f900361eb4409ce4b1b8a36240be844100861ec60048cfd0a0d1eb63cf877b099a29746db81b108822acc57c473d835e06e423b82690bba173c27a83af0bc21cf43d881fb0a4208bc23187ad0f3e17842ee8d13088236ec1f78cf08e7b0edc2ee85cf09ea1cbc1d785e1073a0e5417f83290da2118c20b85210e7a1eb63bd8e9f1b8a1d0e22091a88e7b19141d7879f1a2611046198db68da308bc67744778bba173c27a818d074e0e8c7148e3115aa1dec8cc8bfa84d306e40d785dd0b9e13d4397818d0f461e7c2f085d7074e0e8c1ce839508b615641348477177a289419483dd0da21dec266808f1d1210dc69188570c3207bc5f846d18c8a0ebc74f8e951b8a10dc297804b0a0e454c20644778bc2173c22d872f073a0e5466587b102a210dc1948daf07bb08bc63042698bae173c39785590bba13d456a8e23086e332a0dcc1af0bba173c27a872f075e06347158e9b1c8e3abc6af817d037209a43d881fb03f21484117849b1b7e215c10a88911c16360c46d804300321eca134c3b71c8e05f42f085cf073a0e5417f832904d20a848c180270a4200449018463045e339a134c3b7012a17842e782e708c6105c0928d74837305f474d872f0f461e7c2eb85cf0ab23a443d8852f05fe34b46578d30835f02540d781b904d20edc1ee85f908ee19de162827a88ef0edc39785e10bae173c190855d24061054231822f0cb607da236c06900210f760d781b904d21cbc04a83dd03f2009c16281c708ee09ca1eec0950bc2175c2e7832104e21574901846305cf08bc01181c884d317742e784f50e5e02541d485d70ab2009c16281c901f203dc1179253064204b413d80bf248106e62ee85cf09ea06341d383a31c5238c456a877b03722fec38881e724e638b20d7c5dd0b9e13d40c68e2b1d463abc6af81b90e223aac34d8601012a06bc10ec3b70bf106e639787a30f421e7c2eb85cf1a6e34e439a8733198e34b40dac3210ab906be74d872f012a175c2e785591d221ec4699852f1b7e28e40cbc22f004617e413881c8831b1e843cf821d0bde06340cb8d031d09065e0cb809502f608740c683af11e21e8c2f7879f0e0a0a8438184c71d6206bc484883b111a22fc39e8eb10bde1e8c3cf80950e06131c38282a10be20b247268ea104d2126c2f582ff0a42191c74b84150cb607e20cbc3af031a08742f781a502f60e8c1ca819705a606e49338eb91d62341417383dd036a131c0d78909117e17ac33a86771a5506d60c6821d24ce3aa42f885ef034a0e9c1d184ad0aa62cfc93d81b503f2063c0f343dd85ce3ac43d287a30bc2173c22d8e97191249d454741b983720f7421ac46d10250f760cb85dd0b9e13d40d2839507460b4c0c6821d0be21b4469483dd086906e62ee85cf09ea06941ca83a3032e0b4c0c681b910ee34a43688737864e07ea368cc0f197a34d20dcc81317a1065e1d7818d043a17c40d2817b074e0e8c1ce839503223ae47588ea9162e1b442638b3f14ba0f941e1886510d6242445688bf103a06e45dc87ff225603bc0e7821b0022488c0cb81f683730ebc0bd86dd037217aa368c1a5031a064475c8b171d523ac41d7817b167e1d0c52e86e10db6) (ReplayFast.packedGroup 6 0x1c920b2c17102c91e463cf87908f1f1e7c3c7478d8f3e1e323c5c79f0f151dde3d0877687eb05dc1fa4755869e48da3a1c8fd10411cf61c585c7247a217a39cc13d02591b4642a838a8d7b0e2c430885e8cef056404e462b804a49622cfc17b22b506be1d784cd035d11962f5913111ad117e23285cd08bd12b6351921a88ef191463c44178d4e486a1e8c21b03f50f3e2638d2887530ebc1d443cd8d3217e21e0c921105d0efe89d880c875305ec3ff41bf88f6171c45a88e911ce326a0dac3b7082e06d40fd406980d202543d287a3037e09a62fd8638837f17842ee83f083730bfc05fc1fd03f1023e33a866b011d01a672a80bf0fba01a20c7c22f0046028a0c6c32103f502fe034818d012a1e8c3d0879f037e02fc34e88030eae1c1438182ff0a420a8426382d11c32389c0a8c17d230502fe03481bf012a1e8c3cf80bf02a239a40c784c7004e0b4438281c90bde17dc2e785e108c60ebc0dc8ea11c9a37240be844123520f142908865121222fc2f5864724063a5a0dcc5cf0bc2118c1d786450372105c290826902fa17ac45f88c5121222b44328893078a110424d8db684d30ebc72187431b4506e63d287a1236e28920c7c151031e01a20d7c52f2351063e3d1879f05a21c1a0a8c5cf0bc202fc2318069037e0ebc0c683a7072a38ac71a8e191c4e08cc6cf8645088207ec17f8151098e46a4290852f2406388a0a8c17d0f461e7c62640bf80d202540a880be81bf0edc20b8125014502fe06f83b700d206fc1d7818d1c560efc71a8e191c4e19140ac817d004200440c784c703261c2c05f85eb025223142908cdc832705f404a87a30f3e1c141508808831f05f43d1879f0e0e349c1508cfa81bf01a404a80df02a30b4417340df8bae173c2ac85e108b606343d287a31c5638a471a8e271c4614bc21b8d151a2e186458b8be880d31e843cf815101be01a43518d1080d301a473b40df82a20edc06f84170a42063c0dc81931d4e3a646dd81998882471a0c9c15103260edc06f84170a42063c0dc85dd0b9e13d41d781990882368c6db8dc502fa13341d4419982a20edc06f84170a4206bc0dc85cf0bba13d47398b3f033106e61d78ea31d36357c24d888d121221948ce418f82a20edc06f8417032601a40c68095037206bc134818f0eaa17e20d7c151076e037c20b85210bba173c27a8193075e06347158e291c322b5471381af02fa0ea624d889111b6230c59f85eb0cea33c20dcc1b91c69037e0a883b70b9e17842318431035e08bc04a81f7004607141d383a301bd06e611781fb073a0e543688328835f064c0c68e290b3e38620c9c151076e01a40c68095032238d4435818d00d2064471a8eb10bc2173c23b84631b9211041d4415180d20ebc0c680950f421e7c2f085cf08b60f040a881af03720ee41e78739095a1a8c2fc875905fe0f4415083cd0bc217740c981b1103d064e0138095038a02542fc83a70746064c00843d1804e02541d383a310250f3672283d11d1506660cc87a50f460f3435e81b1184a30bc36d8d84895b0ebc74b8e4d1b92191c025817d0e7a103493b85210832205c68f83dd877212b21e7c3b9012a0e741ca83dd04d20ca4351818f0bf106e60d78151031a01a41e085e10b9e116c1d787a10f3e177427a81b90e720ea41e783270eb607ec29086770332392c74a8dc502fa191c025862a8cef17742e784f50bc206c433b881f177919de1d787a50f46343c6868be70c3246a474c43cf80d206341e08151035e06e439c83af079e392c74f8e951b8a37ac0be8647009614c4315c73d08190f3e03485e10b9e116c0c683c102a206bc0dc873907521e7c3d085d70ab61d5c2f7875b05fe177427a83af03320a841e784cd1c863a241e8c17d0c8e45f21e7c7a50f4246dc61243a98bba173c27a87a50f463ae47548c0f0332343c6128d0d0c3206c45f341b98bc2173c22d87a10f3e0ea42eb83a7045e008c04f83dd0ab60f3c3ab81f70bee06e21e7c5e10b9e116c74b927507a106be0c68069078206440d7806903223ae40a8818d078217842e7845b0bba13d41e78739181e35041e8819903620c8465c43d18b9e175c2ad85dd09ea3a5c7508c0f228a37b21e7c5dd0b9e13d42f0845b045e480474b8c0f24ea35020a8c18d00d20f042f085cf08b602543d183a3073a3a8c7588eaf0322391c1e783b90d4617e40c78dbf02a2215c3008e0b1d560a7c3888676831f02541d383a3045e008c0fb81c5031e07ba1e7ceaf03220ebc3d0879f17ee3a6c1e78dbf02a246a4290862b22710f3e2f085cf08b6025411782e707ba07ec150913905fe30c21e0c5e10b9e116c1d787a10f3e17741d183951c5638c47118e350c8e10dc0c882d31c3205f40cc84f50d461d5c29085550bd6373c462804d22d106661e787a30f3e30e2034c0950f3e0ea42f085dd0b9e0e741ca872f00d20ee40cc83c107a221dc3d6832903f607e4117846302ca105c20983ef004e196c2fc84a301f206c45d58e451d4e378c6dd877b060e1104660487783320f4403483b9012a21ae1d383a30d4e17e401382c5102700440e38193832607ba398c02719d91af63d1879f011e348c30b8ce887a306342f085dd074e0e8c71487311c610f060cc864500d20ee41d7818d0bc2173c22d86bd102621dc13487390782148443584c707a23a2c6dd804b22ad)) (q (ReplayFast.packedGroup 6 0x10d422a802503f606d406f83288d17191c3458e968d5b39a473686ad0d2a1a6c35789f91ce51ab6734806900561e943d085ef0cc21abc54f406b80d202543568bc5054200ac0e28e690f4a1e842f7866103fa197c3d185dd0bae01ac3578e6d0df239cc3bd87df1cee317435186a5098a1f7462186b318391be673680950f4217742eb85a10d3a1a8437c8e63098a39dc71c925914c6103c45f8733189e124c62247df8d5e39b43bd87111cee399c3528cab1c722a3c6fd46af8d2e1a543ef8e7680d7025403486ad005607145e287a50f4217bc33087a30f3e01ac62f86af1cda2a7e10a81388d5f1aac3578c1f04da1f72356c0690f461e7c2ee85d70d5a01ac62f8c090b421a5454f4c099ce61ab43d1879f18be01ac2ee85d713f21a6c3538a9f9cda131454f49f99c3a0e8c1ca82d3195238e2356ce690f4a1e8c3d085dd0bae0e8c1ca89f90d2e1a8c34e86a505a6387471c8e73098a39b41548c0f184e1ab461449f99cee39a44fc86a10fbd27e62f787a10f4a197c034809507460e544fc82a12552302416985a10052496473b8e1d1c72398c7368a63081e22fc59d919a94c7398c2eb85cf1cb6156429788be93f301a453184f313f239da531c7a30f3e298c3838e72983738d475c82a91c99305662d8c04981f32443388c22981b13ac1ed4c098df213ac354405d80860172603ce9f0ef63a820dac6a70b9e1a942eb81b4980b19a42f54bfba2ca46d245fc7a30f421e7c62b8c5318aa1cd445f4bf9901a2fde89781ac97e302f404f4bef8fa221b25f6c42908252fae3388bd897cf07340e98e2897bb0bc43954bd1868a051a5e6c57b0abd2f1e04c8bbe978b00ac0e44bbf86f205925decda51b4e17925d9c6a30aaa12aa310c7110c412ec61ef863c975f007c0cf4bab849e02f2373c70f0dcd2ea662d849a881310dc2044b8f899a0f123edc7db224d127e24f924a971b0a840e34b87855206b25c1c55515712e062da816496bb0ee40084b5b8692092c1d54b599af635e41d54b579bc2377c1d54b5187ca18925a7c2a9224d2cf63058b3c968f13341e14b3f89020f6259ec1db03892cb6257852123692c96244882e962f0b4c0784b138a422ae42638a9695c313ac40f83db08fe2b8257cc4af09552b861ed8ab907da2b1256dc75d0eb20ddc42f4ad985e21ca256ac4c707852b3e0e881ac959b14842638ab8958b14fc2a585e49577462c5014ab98d460f72058c0b100d92ade14c86d29563182c5584ab588722ace8f483c49563077c15c81c6953b00ac5124a9ba2f634fa320c7290c812a6634b85fd0bf1244e2988912940707345014a97886e0f1254ac0170f712a3e141801712092a1e8a9840c950b0aa48954a8385060622540c521093529de141912694eb1c4435b4a73a322125a538c83f224d0c7e0ac88e4862b0c5418f4a51891202ea18fc31f075528e628f80d885370a6c0d14a2b8e9617e2512c3b5257128560e98a03802e0612490c4c70862496248ac53107b20f6c21884c71227103444788e88fa7072c0e247718d2e1dc43ae405d814a00543d787d300b924261418905a24e23f68c6818891e700640c248f185fe235a477c13d00e90c96352832504f123ae1da8aa091d314c424d48e788720f1246dc6890c8621da46bc6e909361de4290875e91a305e440548cb876630ca09ac46f0269232604a8916826f05b409b45398ada14e2462c16b1225225e3cc889691870ee492448bf82fa450245dc16b24fd22e60b591fc8ff705b43fd48b58ade23aa459c799140522c63cd8c82915b1e8c92f48a985e64862430c7a3244d1c6e3cd871a8f031e5c3c047838f2e1e0a38cc79b0e311d9e3cc8766830b05e40c243c3875e0f0a0c0c179030106260bc8188830f05e40c3418382f2060a057c16f015d1a363ce868c81fb05b407e47698f321da23b6c7990ed91d963cc87648ed71e643b5440987621022205c3b10815101e1d88406880b0ec4202440d87621032344c79d0d1120b6430882c90032184400488b917222a2439c8b91115214e45c8872900f22e4403400990a60022420c85310811fe642987f88fa3214c3e847f7915a1fda3e7c8ad0f9d220e4748882906b23a441a482b91d220aa44fc8fd113d226647e889890df23f4437484b91fa212a453c915114d214648a88508c97248432548a5924222923fac8db0fe91f4e47987d2915f242446547cd92121f32449c90511dd224648288c88c97234432545eb918a17aa2e3c8bb0b8d21de45a85c690d722cc2e3485d9162171a42dc8af0b8d0e2e42e838a8f77216c1c540098f7600223d5c7ab0011125e1d9849689370ecc24d415382d2054a432c17d230d099e0be8266835b05ec0d641a982f606a20d5c17b03550f161d783c482af05a40ab485f8f3e2ada364c7a10d9121563d19230905f05dc55c415582de0552410c79d1935207e0149264902f025495348138a2a495a404c2f324b9200e242924c8fff00748f647dd85e648723d6c01f242902f60bb80bc816f05dc05b40b582ee02d205dc177017502e60bb80b8828f05cc0a34413876e104a349c7a50d2512a61dc84a8894f0ee425344a5877212921edc3b507b50f5e1da83d687b30ed41ec44ab877212aa208c3b7082110561db84148e5b1e8c39647938f3e1e4a395c7a30e551ca63d187288e4f1e8c39347258f46) (q (ReplayFast.packedGroup 6 0x36e00d813d01b5178601381c48bbb05ec8d58e0e8baf0c8409745cf8ef6232a2d0c553082912d63998b78874f12fc254419180560f6a04ac6a30bf1023e263849a80d3023c0348e5a80d70aa469540698bc201a404a808f0b9e1184035822f0322191c3248eb11c56499c405419190ae1ab403485e1012a023c2e7846100d608bc0c883b1043605e45d08e1d23c209a60e781aa832309a4733409583220f7c035809514ba0f62134c19107be02543d287a304d1064604787a50f4217842eb81910bf619848c2865e8323399c047806b012a1e943d187a10f3e17842eb86150322215c1d385dd0b423274217865f0bde1c1489284b51ced16860c8806900d61e943d081f10cc217bc40b43a780d216842eb85cf0ab2231c2ad43a3886234aa0c9cbfb04cd06460c981910922202a1ced1e503550e568f088ce8327064c75c839d1d6a1c440478eb10d1624541d8806b012a01a442b839514ba38540bc8bcb115e18940e581cf1c6a0b140e3439d811e17842eb8601182e46148c041918326064473b439590ae385475c87110d5618543d183a707460e741ca8e4d053e0a0c32d8e351836079c16981cf1781196e3d187a518e61e7c63b808f00d617842e7822f1d6211843378c6a832318543d183a707460e7432d8e9f14e63a7438888570322381c14f8e43050607bc0e98bb694e701ac3d0879f0d2e305c531c1f10eb1196e48a879f0f421a8c3ab855507721e7c3d087570a420254131865b032210646ea8df3009a46944fcc3b122c524560478e5a91e70a8413e82769017023c2f085d70b9e196c2ee842f0ab620161938c9c896b201425a4193a516064a25ac4b5167633d2402c7a50f461e844028b3b0e66335c66c8619179d20163d088051016186460087351791202e3d187a11a861cd4667419383261e8c3cf8e730e222a3c67f4193832639b23f1c1fd0309064e03483b50c021cbc047806b012a1e843cf85d70b9e305c2fc81f10d3215643f18b3b03251f8e3d0879f195a33e439a8cf6832732d43998cb2811f023c034413994e60f12047c8570272398c1d98e69011e39dc3228dfb02f21e943d08ba10f52064c2f7865f0cc210a40fe8d7111e6072c3f18a151ccd064e734808f1cee19146fd81790272398c1d985eb18b601ac52e821b012a1e8c3cf83a7072a202c3bd8e730e06131c0c98e390936319c29088f90465202e0bc83b3179623542f58c5b1cd20254341843124b2131c3efca8124051b8e38886e2827339a40478e770c8a04e46fd817900d6297410d80950f461e7c2d08e730ef6202c3ef85fb1cce1c4452d8bcb11aa4ab423b89210dc5202e09c8dfb02f21aac3d287a10f3e0e8c1ce85ef0d4e197c330829f1c7210a40fe82831ae227dc00c880a811f023c48a8e630d46352a48ac1391bf605e43d0879f0766463c652917b231624542f7875905fe21940c88e38922b04e46fd87a50f42197c330842903fa35c40c88019150638e2047c1391bf605e4734806b14ba1aac04a87a50f3e0e8c1ce85e7011e196c2ee81910a42103c2a8829f1c7249647318283098e126c6348c1518d9232627583dc8f9311545f641398f9204e473648bfa3d21f8209cc069122a1e843d286010cbe10a445f86950d321cbc0358a5d0272298c46489f9151f1dec7344a638bc2175c2e783a7240615740ac80bd013929761d38395004a00ac11949f9917e1a5434d8e4b02fa1a6474f83b30f421e94300865f0832305c0fe805d1b8924563d087a50c02197c2148419117e1a5434c869b182e07f4397806b074e0e54034885708aa37cc119802b02722324734877b180e37141d9805c9193360c3bd8d888f9339b41db87c91ced22fe30087df876e02542fc47c98d2e232232dc06b0f4a1e843cf86650cbe07c42f787588bbb01ac3d287a10f3e1d5c3e485ef236d01ae1d383a3073a0e5442b806b245d10d6486874880d739a41d386af0bc201a421a83b500d602542fc81f70cb6104c22a80b90bf6215c2ee85d70b9e2ef43ef8d70917b08840d547df9cce1e942f085dd074e0e8c0f783f914ba2eb40e980a50ce22a3237cc0490f7110d67348069076a01ac04a85f90d5e17ec42b843507460e9c04a802b03de0712357c21503ed10d621a885700d20ed403580950bf217ec2f085dd0bae173c3578e1d04422ef2357c6af012a009494483da8d5f00941d383a303ce1e843cf85e10bae173c94480bd01361be427980ed09d61ab42ad8be70eae45743458bbb0d5e22f452e8cb117711be601283a70bc202f40ac809a8d5f02547458d7d1bc63a640238914886b01a41da806b012a17e430085fb10ae17841d38435004a07dc0fe82150d5e10c45f846af874e0e8c0f38e67012a1e8c3cf8bad173a0f1c38186ad0d5e3a547118e930e22073c8ae46af82f21abc8c58e1d1ae2073c47946af8c8e0ec465246ad874e0e8c1ce8395245d10d62f085cf08c20e9c1d181e70bc217741fc8bad1d1638a46dd8e09039a10f45d342638c0617e20dac19504f1017e093805f0135037e297849a80d71e943d085ef0cc2197c2f085d7230a0254034806b005607140e58bc505421ab43d287a10bde19840fe865f085235c41078dfb03f623cc17f8271101e38e48bd828304c501ae0358e690f4a1e842f786610cbe01a42f085dd0bae173c1ce83951c3a0854110842f177a) (ReplayFast.packedGroup 6 0x35dc6ed87ff1c02049c61f82ff1c7e006c0bb817302ea01b40fe88fd04fa034a47ec00111fa099a689cd0b0096011c6ae897f82ee05cc4bf4d11803601ba687c021013934360bb88569a1705dc0b88021013a17442f1845b1a16013468687bf0ba217646ef88050ab1343602383a107360e941c987bf16b1342e74387bf82e205d43df4d078e3a1b3a3d0c005000e19243d04d05803635b2681c0fd10b321643f74cff86fe0e0467a4cfd82ee33ee214885699f307f40c44cf78d3609da67ac87105b933ce15080f099e30bbc0e34a5589062952677c2f305d6071a676c01d22850a6e105829a99d714cc24d4ce988723402204c64708112966124847b14b1339e1da83b70902116a672c2ed049a06c40f64ce38d4e338c13d8cdf86de05942738cde99c71a9c1ba80ed02ca337e2d583dc99bb14cc8da4cdb876e4ae266cc5150a1a0f6a66bc5c90baa1182364c34d0d91335622a841299a7323459f8692999709446188c8d1855332612583aa998f183c9104cc58a221c92660c7cb007d0b2e01382cb039132fe24680ba997b04f40934cb9838e0dcc1758068996b08340fc4cb38f5a0eaa63ec3f907b527764ee843d088241fa4eed08f087242124ccc37d0b6e05924a5c483017924ee0ec82f505de066c0ce800b18f924ce49d89a1133224ca49dc9dd127602044a549dd80f626644ee4cb1828e035a5e0c22703e22f0264dc1f903f6082c1028c85845a0eaa5e0c1db0bfe07dc0fc8c85178208b41758c9a986b083461a4c918afe197a63fc607244130d60fb81f9177230d2639c60716f129561278091017128b639a8741149527a652a8c7313d219e45164c738ce219bc4ee4baf98e6083c63f8c7300b6180c6488c97175d32be2d487530f1d32ae1bd837103f529565188a550ce627c2654ca31136201f44b04ca786e64892651c37b18e132862d983770f1d3176209920307b249642d28c5c993f0bb40ce4c93841e180c3334c898b622efa4ccc07f00fa266261ac01d041a30d46448c930345326e1a083aa992b002c0fc81f7033e068c64783411929324e1a08c9299330c9c0964c9783f207dc64ac36d192709341d54c9198e6007c647c1a305e6067a644c20d003a30d417981a298ff31cc1058c8918fe0a6a615c02b1855323624586929917007c0cd4c898c0631ca643c4f301ed32160ed860b033e002c0e34c8380564962640c20b03f131fe00f8c7298fb17b40e34c7988fa118263bc34503f131d62d9879098e705e40be90088c5b0bec31681ee98e316cc3c94c6f85f203c2447c52f111d244e266891298db182c54c4c6b8aa22ae21a1c1fb068607da634c21303f1319e188813f024d318e247825d18bf1abc05c4c5d8a1e297a62cc43d0819223e206888f0935315e34c89168dd70bc45ee872d0dd6245a62ac327025d314e1098c4f862607e242bc21510ad312e308802b189531360fb836b05da310a625c1c505da07ec1b58c45988a07ea624c45f005616d422f84610c2211fc07683da8faf10f420687d70111311e10881f8988b07dc621c25306860eaa620c2ed075530ee29a8748987348940e04bcf840a07da497c023125d202e0b881751015016e0b8817502f205ec02d8bcf187637bc61c800b101530fe0b881730642049a5e7c05b02e605d400f80d4939705dc0b8892e928f009c95c405b874205dc0b9839b074a0e4c0bc805b128e35944bfc01b23dd251e0bb817302fa25cc3ff8d6880b7016c107894692e7007c0b981752421251e0bc8df6925f08bc04d405b809e05e402d892f1bed24e63068bce925f17642f1842f076e05f40bd801f0c06068c1478c3f1c2d016e0bb817300b6272c49c805712e5016e0bb892f00b601544a3492f82ee05cc4bf8059125d30fe00f8603191e07dc0d9819e987b07340d58abb9576205261dc17d02f237c261cc17302ea035261bc6a7095130ce3308663069a16243bb4c31890209443494c2fa3d22332615c61107b130a62f68667184f1984612c4870d25308e2868c218b5a179260fc00b002644ec3e6912f078601040d684c701f60a8407b4c1d8d4a09e260dc6490a6a103260bc3b122d93056897913b07861b7c0d64c0f8d4a09da604c0bd049e07da603c2f115b21cb437586f324353006276869f0951218617d88609607209c1014a918b5e0ddc37f878e94d729ac02b805b152129ae581805914d52fee12e80bc872b0744312839503592fc628f85130e0d18be287851d01ed085e317821697cf006c0694bcf805213cc92c487190e203f25e2c51f0e592f062ff819c9777154420a4bb983ee0db40fc4bad8afa160c2554ba784aa02ea5adc1df0576071a034c06916b52b860348ae0958b01a4562431580d20c5252fc06914bd2e76034924e915301a445445e580d217921d5c06907552de63498251169708240fb4b4980d207dc0e281c904120bb41d54b3b898e2ea259bc2ff03f5231e4638b989647042c5914b2f80861ee256fc5a306d2494254fcb2f170a042465b4a9b95be2d2c0878b48951f0c9c0fc4a8383961892540c17b192929ce0e881aa94bb007c0d0408f8862023c92c491585fe2a6a465c4f305a5231e6688109166d215e00d8070902f475c043480b858a03c23d2c53123691e8e026840c8f434564202446588ca11da3cfc02b038d1ab68c7868ba2f6449a32dc21b03ed)))) (q (q (ReplayFast.packedGroup 6 0x107403b807d03051d9e0bb8aa3066e231c35d8ccd0caa32dc08387fd02751aee2bc8799020e05dc551817515a205c45b88dbf0bbe0e840b38173029e11ec59a872d1b56185441088ed0c861af401a82db17922c444308da7195a048428485a310ed0cde08381771546194c32e8ccd196e015c2bb83370ffa0b7219bc177154611ec12485d10bc61f0c441864302aa10743448077087a060e1fd84611975041e6df817116e2041c0bb8aa302ea2b4450783a1073617641d2833b066e0cfc6088c6519a200d401b8183179232b4355818b0fba1ddc0f786a5042d060e6088c6502ee2a8c0ba8ad1141e283402d83a1074a00d401b802d179232b43dc818b102207bc0c182170d7638322b8c24908f615c23b2c5d107261e42376cdbf0ece352c355817102e605d44bd86ed0242367c0b8817315ce0da42cb817714d22b042ef83a116462ddc2b587651222246448f86430f021b64395861510422c7c3198dd1806a2bea3b3cd4b0d5636fc2ef83a102ee05c40b98175021e0454532896f157a1bb409087410b2a0d745998af706661d9c4888919123e190c3c086d90e5618544108af30c662e5601a8adc966705d40b98d9e955705c40b98b3302122e5201dcdbf0bbe0e843958ac902ee18cc3188dcf006a00ec5554dcf82e205cc57e810916891e3e3c785df07421cac0bb8aa302ea2b44667c633006a2f223c7c5e3074a1c7434946ed8ba20e4c3c786ed1aad2cd66df8b35199d231e6df817102e6231a63dd193035907d610781f496c704245874b3582e205cc59a4b119b7e05c40b98c7b16c6042c5884dc9804e03ca515c6571455371630785f898e31d743ad869d18e137062188c169b7f05c40b9812b1ba536ee124868891b7092423d88da9b6f1dec3744daf885210525cdc69b052609e23d0c5fd0e3a18e231dc5fd0e3a18ea39dc7a113f112d625a873b0e6a2e6a25ac4b516e136b62e885e308b613a47434d038492340a0a7c2490a160ba419f8dad029e340a6d6c57908f604da6d5c17116e205cc1b483610242369c63d4da18bbe05c417282e1168a2d84361886095b3177c1d08171124e24743c086d90e521aac35f8da094b317441c986ef0f251dfe0b881730212369c090817714fe11ec19885df0742059c50f872b15b236645cc875b0c2a1aac75b87691232246c32188b70efe29626d3c5d107261bc43c94da38ba20e4c435c79310d61e426d0c7691731367e36086bf01ad21ae34e875c89a721ac44f84d2972f05dc0b88a7904922dca590c17102e62dd40858b20964705c40b98b22958305c40b981751582042c5634b35966a04245cb4d99821215e45cc4ac982e205cc0ba8ac902122b0a6cac17102e61d0439a88c696ef05c40b9873316472c8c5bb4d89804e071a43dc647009a0c1c29a8c1b0ef621ea6c2cd6510da1f826c1ccd90bc935f61bd82330c1e1e4a3b8c57d0ee135ee1fc848b090a19926bcc3b3217131f66af8c7c9aef16040a34d7185ee1b0c3964d6d84aa02f26b4c049001135960bd80089abf0f6c23f92589aaf1a5448b4d558d3a1d7a6a9c41508fa480a6a7c4210b41352e34b876f0eb9351e24086929a8b0ec421e91789a7721f42064c418642007c147827304f217bc0c681f90342092c1b9820b188134c619081f889330edc24c4d11846208a41d54d0d84f20bac13d4aaf8b96173492c8aaf07ad308e0c481b904cd2ef63018c9491fb013421b8a9722a6306a446c47d0d462eb43518ab9184612aa24ac4bb09ba129a0c9c3b3237d05460a885d90ba223f4248855b0ab205cc0b88327024d054647e817702e205cc0ba8521177a103c6868d3b095e344424a804302a234c469b8c3f1b42034c13e812705fe064a0a8cbbd0a4223f40b98177081e34440058d3102a112562578431092a05c40ba84c7099a03d46c382a105a20b246b38d69236a223444a912f1a3b210469a415182e205cc0ba8d37187e049c68e82ff02a134ee69d8d319a1a2ef421888fd02e205d42908d41001634c269dcbbd081e05dc0b98d111a75350e0b88175001603ca24ac3c5232212526a0c3b7228d34c669891d89a772ef4686843111fa14840b881751a760a8407a84c723b134ee69b817302e2049c17f8c3f1a3a05d40029183098e03cc69cc00b01a9349610d84769a1b23f469c8d0d1a7634dc61f8d1d1a4a00ac0b8817302ea148409382ff1a82035c25791b5112a21046798d3e9a8334dc0b98171024e0bfc61f8d1d02ea09f4133883f18b634c424d4d3b82ee05c44974d0d977a103c6864d399a722ef42078cd51a1a34dc61f88ca9a732ef42078d0d1c3e2ef40bb817102e634946b980451bae30fc71d812705fe23940b881750436025c679919a91970e840b8839302ea00a407888cb01e534de69b80430092358269bcd5d008a364a5deccfd177934d68958d3f1a67086c59b4bbd97da2ef40218d6c977b177c2e885e30bb22ef2698c4c701e534be07880f5005213d20a8c0f101e60a8426381508b9f19142e74d2d853e035a693c17102ea009c16880f09a4b35cc0218da89a47466c68fc2a101e934766b480431b41346e1ef81cb0c7d33f60bb81711a1d23f667e8d6d1cbe011447e85531ba5346634f921a9a2f47443f04d1582ee05c4689c02508aa027267eccfd11f9342e8f2818491fb342c0bb817102e6344c6d680430092) (ReplayFast.packedGroup 6 0x48420e814d02760d6c3f387ed123e190c221868d0c32373a172c5d10bc60e941c98d7d0f2211840a7ca2b0829044620e8173007605c4578817714da0cdc03d8b0b1b7e053403b8107163a04441ad81751586262c4c6805b0ba20e840b383a5006a00dc0168afd16561ee40a78b350f360ba436887ef123e48ec172844302421d2c6be821704c607ba221c173074a0e4c3c086dd162a06c4119441d82e605dc01d8a6d02e22bc46df8b1d022205d4561898b00b6107219bc17300762c746df817115e204440ba8ac302ee29b44c5805b066e1076397876502421cfc1e4c02d1ab10cde0b9803b163a36fc0b88af1022205d4561817714da262c02d8035005a2bf43dc8811066e0cbc1968b05030a2c3c404818b0fca365a19bc17502e600ec561810702ee29b401a8afd006e2cac0a78b3505d21e6c58e8dbf02e22bc402d8111131600b43dc835b131a177c1d081670bc60e941c586d10fde201c48f923b05ca0cdc3a5821707ee07b40f7861104c50cde0b9803b163a05c4578835b1b7e0484182c5a302ad0b960ba817300762b0c57e8b2b029e2cd4174850b119a2c740b88af106b6262c6df805b073617643bb86ab0eca1c6c09085a30f063014311414f82ea05cc2ef8d9f10c1041e0838da30eb639d2083c72f0ba20e4c0b881731b7e231c01d8107163904ee0b9803b163a05c4578835b02ea2b0c0bb8a6d1b7e059c1d285c50b7e11d423d846f153e2aac59886550ca2231c583813b0ed6247435e82e505d22bf459a86331a8d04ee6df85d102e205cc1c9872f020f1cd4039c791024100ee6df8107021205c40bb8a7f159204ec039803b060a053c6cc88c7116600dc5bf89190c860d645aa835716ca00d45a28ce50c2a18d44108aaa829f36fc0838ac9021204ec039803b02e205cc1ae812106b22d541ab8b6502ee29fc198814f15560cdc54d865902e226a42e8839307131e443c986fd24410cde23d80550406209c471868d006a18546728b44829f05c44d485d10bc60e941c9864d0d261e4463f879280e705dc0b88dbf020e042453f81730f3a1e645558b990ca2194c5c2807300ae354209dc17702e236fc083810914fe17440b983930482092454d8aab0ca621ac0bb81711b7e041c0848a7f04922aac0b98241153619545c286531b32231c19884b51166246c3e0813a807705c46df810702120cc4564816702e60e6c2ec803b0b7616f427f85050a1614245c98b91166a2dfc52c8da102421af456c872f1b2a1afc3bb403b82e236fc0838109159205cc0a782db05d20b845b28b3516c2369c0908183118e36646ca88b31236244448f83370b362e4c37a803b0efe2aaa19bc17702e236fc083810914fe059c45b847b0f022aac36c803a8307177c1cd85d9143e1b046aa8776829f05dc0b88dbf020e042453f83311592177c0b381730bc61eec92588830c8600dc5bf814f006a060c19b873d1b3215dc54f865115560fe430a8570866f36fc083810902e22d145bf85e3074a0cdc3448aab070f18d434943378b7201dc0b88dbf020e04244d4817714fe17440b985e30726110c5c4846108c60fec1e383c91726166c09087910f261a743ae8a2b170a015c20e418382ce041c198924b029e1af448e87bb0f8605dc0b88dbf021229fc2e881730726170c05785b900aa015c54d8a9f0cba231c3b5872f0f2212d20a7c17702e236fc083810914fe0cc40b9847508f62a7c55586551536015458141079b7e05dc0b8816702e6178c1d2817516e22b44551810703060e1c19b8b350f36142c0a78d4b0eca04841b48d03071233322e1c7bb0e7a1f0c09980ae829f05d45688337166a142c3cd8387020e05dc551817116e2283c6df816702e60e6c2ec85c3199a053c6818cd106d20d941b08777024230b4588874b006a00dc5e48cad042e33922e1c17116e2283c6df85d102e6178c1d283930b860da409086930f221e4c361c6070d771a7490d45c382ea2b4419b8b350a160e1c0c1810702ee2a8c0b385e3074a0e261c486150d250e263cd88970e36334448086530d7a09046084337870e060c0838177154605d45688dbf0bbe0e840b38dab0712356c39686150ae20cdc66643899b7e36ac1c38183020e05dc551817515a205c40b381731a961d9409087970f1e33341248d030d7a16f4282891d19861db435f8cd0870f060c0838177154605d4568817116e236fc0b3817307120b6c17482e116222cd46328da70242168c1c386c10d86231c66185790a0a1db4462891b00aa015c45b8c11153e11ec32a8ccc870f05d456882e9166a0b6c5888a0f0bbe301a0c1c17515a2283c2ef86ab03060b6c1748b11180e2cd20c1c1771546060c6088241020e05d45688dbf02ce0e1c2e185bd0a161fac59a87c11b560e2a1c3c39b0bb21aac1c38cd10eee05dc551817515a2283c2ef85e3006e32b435d8573198600d45e483f9098a1a8c10b46bb82ee2a8c0ba8ad10306304443887ea870f05dc551818318220154120817515a215e41c38b350a160ba467f88b8870f1aac0bb8aa30306304412086bb199a05d456885df07420cde667872c83071aac0838177154605d456885df07420cdc463857903060e1c1228249179233344568655166a32dc285805719e9060e19b88c70af205dc551817116e217442f186bb199a195465b847500ae1d9c3e18883015e)) (q (ReplayFast.packedGroup 6 0x5cc08a8abd05d2142c0bb8a650f36059c199876b0d7a246c1248241116e2bcc54d84750caa2baa039c1071b7e00ec016810f02e205d40b98115157a0ba4285817714ca1e6c0b387410b2a0d740398af70ad60ccc3b5891b123a22dc35e847508f609045758af30caa2a6a039c02d06ba00ec2ca8741020e36fc087817102ea05cc08a8abd05d205dc532879b0bbe059c2f180730ad22bac328865d15e62a6c124832f0ae21af430a8617124e2ba43c187810cde1b6c1f78aed078e2bba039cdbf007600b40878115015a0d742ca8741020e05c40ba8173157a142c4b6817714ca045c3cd805b02ce01cc574885b123e22943c187810db21b6c5778111092214dc32383c8822305c40ba8173157a25b40bb8a6500b6177c2e884f5078e2bb433a83c8815b05cc0bb817114ca11d423d8aeb0ca22bca039c02d007636fc087817102ea05cc08a8abd02ee00dc532402d807636fc0bb8171158200b40858a79006e00ec6df802d021605c40b980731a961d9409085950ada041c560817116d205dc53c850b0f36177c2f180351682060c1fc402d80e6352c6df803b005a149c73a402d807636fc0b8817315ce016c0bb8a69158200b408989790f7200dc01a80731a961d9409083690b2e1aac08382e90a161e6c0b380ad022223fc48088b70d7a11d423d8b1b163e19543288b0682232334174850b0f36016c0b3871b0c46301446d40ad82e605dc5348dbf00762b0401b8b19006a2bec0b88ae700e6352c3b2812106d2165c083850b0f36059c1248241047602b458f8b011612216c45b86350ca6211c48d8b23116204ea039c173007636fc09b810b042e2c040bb8a6900e62c7c23d89790b2e044c0838ac10a161e6c02d8167005a0444591865d163615a443b888308360ff46ac4111807636fc09b810b02e62b040bb8a69006a2bec10b8b0100e62c7c23d82490b2e041c174850b0f360e840b383a50ad606fc2e381110c2a1af40f7833903162c3210bc17702e600ec6df8137021629a4560839b0bb2098c2b5852316461ddc01a8afb02e625ec0bb8a69006e0b9458c82170d46397a172c17702e629a42ef85e3006e0fe458c426382ee05cc01d8dbf026e042c5348073163e11ec12489790b2e044c0838ac105d2142c3cd805b02ce00d446d81bf10b622dc57d8615108e04441c58335005a04ec584866d1ab104ee0b9803b1b7e042c4bc817714d2044c0838ac105d2016c1d083a5005a07b467287b9034a2c4441f8267055904460838dbf00762b04285817702e604dc0858a6900e62c7c3cd859702ce06fc30a803515f60d941b08b0919ca2c42039c173007636fc09b810b0b2e041c560850b0f3617440b88167072604ec1318afb022221dc45b888312360d6c5808337163619441728b230e5e1ccc039435b827605dc0b98a6915820e841d28653164622c4586818b006e07bc31a8b18866f05dc0b98a6900b2107a172c13b02e619543288b070ed62c8a088c03b1b7e04dc085817304c62bec0bb8a6908f22c6431a811084c736fc01d810b02e605dc5348035158104ee0b9856b0ad22c8c3288b1a826f36fc01d8ac102ee05c453c81370275053e30c8820826f05c44ce817714f236fc0b985e3074a053c5cb8241153619545b58475026e098c349414f807605c40b98ae70ada05dc53c81071b7e2b04174850b0f36059c0a781210b2a00dc5b4818305ca04dc23a847b08de2dac5b98b6d0caa19446188a9b16462d3419d876b06ce127a09bcdbf007605c40b981210b2a2b9c2b6810715821e6c09b42e587361764397877716ed060e0b8817714f2059c30a863505c9053e01d817102e62b9c2b6899d02ee29e40838dbf1582142c3cd8167029e060c30a826305cb06fc5b942638ba20e4c31487930d761e420c1c171133a17441d083a507261e4c3c8869d03da07bc3078262829f05c44ce8dbf007617441c9852d0a56164c2c88b6d16de1e4c3c88dad0dee1bec0a7875c8223178c1d28692820f00ec6df85df02ee05c40ba81070216043c53c8ac716ea060c0888861006e2da2088c183007636fc083810b02e2043c5ba85e3074a04445cb86330d25044635581071b7e00ec087810b02e22dd45998b23067e15b43b689190c86244448f81731a961d940908b770b2a060c0bb8a790bbe0e8417283810f021b6439586150c6604443468b7285cb1aac0838dbf0076043c085817116ea2ccc591833f0ada1db448e81731a961d9409087970306059c35e82e506c62c42172c171133a05d4563817714f2177c1d0803716d218dc39586f30dd5060e01d8dbf020e042c0b8810f02ea2b1c0bb8a79027700d45a0411188f611e45b9863116d1041e01d8dbf020e0444560817702e637445344111807636fc0bb817102e605d408a8a65172a2af2083cdbf0076041c2ef86ed10c204440bb8173158229a401b8b18822300ec6df817702e205cc0ba811514ca2af401b8ae8820f05c40b98b21022a2bd201dc03b020e36fc0b98b1d02ee29b41248aab02e605dc536824515fa05d456185e3074a00dc1c38b2a820f05c40b9803b15e205d4561817714da2c744c68107066e01dc03d807d16162cc41728111070a0cb45878183166a142c07e817300762634083833700ee05c4578817714da01ec585807d16620b9458e8111065a2c3c0c18b351b7e0cbc58286531556) (q (ReplayFast.packedGroup 6 0x2a6a340c7790d011bee65185570df511963228464960b22c44324b03808a3b0a580c81d03592bf60bd81791ff52bee0fb82ff1a992bde62d88f695eb115468a8c5c95e71c241bb8c74881701342054af1809a10e45588d3a90ef220c43b426985fe086c432919304d12bbe300905495db18047e84aeba16617f4857440990fa1022574c6031da12b9e8f08d1c95cb3bf42fe8f0095c7010c7924ae1839e342c1344adf903a20fc69a4a698c0629a2042d1d701092b762a892028dd71bac5d04ad98aae480a568c1cd15932fe40c34ac78e1e189237cc3af0df12b0e30085fb21892b060e78811103a196e0c2865b04d12af60e482ed03892ac61d78d68955709f40c34aa390da22543b54a9f939617b411782e70a0a31343f24a9b8f5221046114a95845e04ea53fc1c503920bb40f74a79a02207447fb4a6d85a21c22534c5fb2039299616881c694b30c8c0fc466d8a6201343364a51840e07e2216c42d0bc928ae2d38bcc943f131c1c44a0f827a0352506c30b069207e24d4d203082616942be855c80eb01b4528807491df05cc0bb806c81770d2c1a488ef07320d2c1a480bb00d926763e78810817f462c17f80bf0311262e20985a70ab925ee1758341053d25be1a4834103f1249e14483aa923f0efc3f0491da2ca125a48cc37300d1244e43683c2922334f4133490180360514108806c91ff08b40e448ef80ea122403648ed86d60eaa471c45309ca2aba08ac5ef0bda238a087c8ed022a2b8c0878b60822b04545b148ed961a31940858b5e8fa71ea410d87d3030d236e3a888da91c7136466c84a891b70d1c3bb48c7a406354c61048c5804e0ae463781c6917705d40b980d29173093c05d468b830e1a2c40748b786f61e42459c45d0b4e16b40f542198432081c1d548b185fe3272205c531081522b6408883f112f225c0c348a5831206e4432489783962e34893488d858e09da2e0c5f10b8121c6162827690d7093c119486182f22e843d481cd1406196c56b48398a861052416c02907da13841ed482188522fb46d785a708c6120c42b47ef849608ca3f5c57b0b0610523efc4eb09511f0e02680088f7f00a495c47a185062d3a3c7c4dd0f0712ec254477f803603623b6c4dd09511dae1e284310fbd1d9e19183388ecb073450181ab0cb707f432d474b8aa22eec44692028e8315ec2f2473fa31620e44324735864209e238dc4f30dfb00a41ed46fb864e1d7a37bc21b0d5d1bd60e78283030d1bce18583aa87ff165c5d043fd87fa0ffc33646ed8a5e19240c946eba3c2476c36ecd3322551b065dc83288d7f34fc3a482a10ef21c32356c211189d1a362ae802c8ceb0c8c64e466da4de46d2328c6471a8919360be86ac837f1e740df463b82fa49c2319c04b19d118a60bc91888b8b05a456f405f8016017a2e1c60915c10b9630182e4820f0d5c08345bf82fa35a22dec04d122516ee0bc8a948a730d8429c45b9867e23122cbc3af1ac9164e17087fa8b2308b461c45799ada30222b8cc4b242515ae1138bce8ac71e6445d456188f636ea295c6070f41148e303863a8a0b008c94641eb8d4e0f720f4c1eb073e07a225ac20f1779127e00d88ee88f3181c5ad4443809a306a20fc37b0f2510762bc88b28277009c09d407386e201ca1e4c5171ae10e2e01487be8713184464143878b66339a0c8c61103210e1628d886087070bf45e24381891e2fea1bfc371195d0d76353827a86b7009c55843398d4e09e219bcc150c490cb629084c707b90b96107819d04c707dc67282768493071c0e481d903ae321210bc4830171079e1da86110bf1062e22082211a55060e1858d1082cf158c2e48560829f45d440c413b8c1e0b440e441378d420b2413b41218afe1dda089c3470e9e1dda088c25b0c52351a083c32d05ae1eea056cf751f1610dc7bd40738ea616a43c8403b8ba20e4c3038792805b17440b88173072636fc039812110d605c40b98dbf00e6048401d802d022a043c08380ad0b222bbc088896f0eca1d2c2fc865903f104462e883930df61e4a083c72f0ec902b60b881731b7e01cc0908107007600b40878175022a2af4285817714ca1e6c2e88167072604441bf835715ca044c0568af70ed6246c45b846f15da31c43c840ad820e1e6c6df803b005a043c08a817102ea05cc55e850b02220dfc039812106ae2b9408980ad105a0e0c0bb8a6512de17441c9813715d604ec54d8659071104ee02c8202826f19740fc411382e205cc4b7856b0ad22bdc57585d107261e443c986fd145504460b881731b7e01cc0908107007600b40878175022a2af4174850b02ee29944b7879b0bbe17440b385e3072604440898a9b065e02b42b5856915ee2bac3288af30ae2185430b8ae90f221e4c515860d07dd02b648e817102ce05cc2e3876b015a2bda089c17302ee05c453281670226171c23a847b15d61954579411382e205cc09b4111820e36fc01d802d021e05c40ba8173022a2af4174817714ca1e6c0b381131536044409bc56b0ad22bdc32e8aea822336fc0b98171007600b408a8167020e1e6c087817714ca05d455e82e902262a6c03981210a1625bc2e883a1074a0e4c0888af7015a21dc32186530cb22bcc12481bf029e1cf430a8add065a1e443c98ae30e96062c2fc860f03cd044e19782410d7904460838dbf007600b4087817102ea) (ReplayFast.packedGroup 6 0x8040ab89e4840348045d740af93ca01645d79201015e055e0ab8d4d1489055e3388673149a28a46558c74815f0f044708059015e317a0aac3210259054e0848331061102be233848f0d12291202cc929175e05e40bd82350732054c4f2805912aa095412c8d5502aa055c4d38d5b1332112c2da8a4d240628a41b3905f1e9a40041128439015e416c00e8aa082af2ebc6aa89e502f60d9411286af015d055602c895504ba29140a989e507222ebc3388673149a28a49008c74815f274c0bc8831104e02bc4c4833b040102be4e98179028e1634525833d040101660a989e5073208d45d7817b02ae2704129825b13a6355452280af134e01ec1b28223106e1b2c0aa804f00aa01644c48a210b17162c0a341578396054c4f28235175e05e40bd844b0b463ccc10289d31aaa02bc4d38d9d02ad168e0a989e5175e01ec4d3818d015d112e01382c50381055e0ab8035124625a2057c15313ca0e445d78ce313320594526858f0b6a16c43c28a29146a02bc4c4415782de05ec03d8365044600d441b83c112d2201c368815705b216744fe80e71469054e1c88baf0496112c0a98a4d14b21e420ffd005200e1dec80041538722112c125824f049a27041288a450f3a17240b289a70b460da44aa816f13a608d40bc803512d2248c0a989f505be1b443dd92b51056055c05281fe82a7274c11a8955006a25a449188730b460da40b78baf02f201540ff8825104e4ad4925815305b204244fe826b1415248e19a833b13ea21ce06089888b9334c45d7444b975e17242eb85b5089517261278955049a092c1138baf0b92006c439828f033521ce0bc817b1ff117262e489d307322ebc0bc817b028e262402a8ecd051e322a3c2c5c907322bf40a3444ba40630d451440af88de08d40bc817b00fe0d9c33c8225106e20d43658873124602bc225878500aa13344e982051e7930d65d7805b188206340bc817b044e3ff4799843d20012bf62d88a35175e07ac2db8a4d0b6a28a4901892902f205ec61a8d650dc227f416280e9002200745578afd1ffd30d60278baf00b605e40bd86a112720b2438685ed0c1e30d46278f33088240026b2c20702f607dc1138f4f20d210f48314d5b8722093c12a81651aab0c840f94d5184ba02e257ec4cd15f9318e63189329a9b123c62f4d458a361c9269ec5f31a77105425583dd0b0634d628688c6947315ec28685a50bc91b4e51c86d28e8b14bc3248744967f0bac17886ce8c730fac59f86389a5b086c0c647b782f6010c3db4d2b849633fa37dc6fb15b1347609e8074961b012c5864b1587622c52585c3b11615342e1d787b88f870ec43e1463b876618ea0dfc16f037d34261d78d848b8b1e5c2e245c38052170a642c6011909044e2f7811296db0fec5b64d07876e4882681c3b7241d16e63cc85b8995f17f46574c398bfa30e204ac3b9012920b6304882c8e37183438d480b804e202a67fc12f06f208ca52fc3ed14bd33d63068d5699d305240974ce78a4204ba668c3b70021333e1da915e999b1a5c30081e699871dbc3ab4cbb8c02487a65cc1cf16c52cc600e8b30953f008c54f4cb785fe07ca59ec5ff16792cae0158b2a98db0edc63649cb8046182c4e54cb38bfe17e2315c4550c552bd60128af4995f1a546834b85970a2e62656c76f0ccd32163b782150ccd320e3b78c28973344ec89787e1173206aa08bc1170935272e4e5822f0fca14140fb831d03be310a573c4cd05522b9c5514c6fa052191c8124c65841e2a3a627cffb1c3e30d47704c4d844e2d2a48ec4cd123a27ea625c4cd092d2e5e7c986471f05173e26685ce82272e5c64e8daf0afe044a5cbc215172d2cf63058b3c98731a5438e86cc985b072c0e04c238d2a3712610c6a10c0e087232dd1e10cb5306e21b81ae982b404c32290149823412432290468df71bec39b4c098ede197a603d0350c8a40c2602c77b0e892db65b686491fe92fee0bd81791f2d2fe602580431dd92f26323864921392f16109831103f11e8e29887a28b5f16bc3c546b58ec21c4435a4bbd83ee08a46144bb183fa2bee57d81f89733072c5d84b978852199a5cac215193a36bc21487510ccd2e4e30491008dbb1b744fd4b9186fa1e4a5c6c64522112e2610a84290cc5242e322890a8eeb1dd432f4b558c8a2d525c2c6850cfd1ede3db8e0e96ff1dbc36a429b853632ca5bbc2a91c1d2bde2978db715ee126a5bac20f1a112da62f58c5b11d214c40268b6896e701340248f7896e34454322910e96df3cc43228f2e96db191c3228fe096d7113422985450bc92da62638dc124b11a361c985d907360ca43464545884a151420a4651809619425b2c53120c92d8e5fc818496c329649008b5f83fa086c570465b839e196a5adc5af0f211f8e3f181f295e710c4692470395e61c0a5aad18f11ea36da58dc4f316352d3e1838d3e969b08346844b458e3a1c0a375c17b0dd52d063ec8086967b2cf40ed81a11972067a59accef00d12cce1b88792966330d410688ee9657272c1178570894b1fac2524b2383fa07ca590c5fb21bd2c460bc81cf16212c7e2f785ed09e61c2258ec37b18e92c6e4cc870c963316d4230442d82ea17641cd81730742177c2628d2c885710ac2164b158c8e2e82588c7b711792c3e22c84510bc92c36323843d182d2c2e32385ea9613155c20a4b078506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc05a80590b4e104c2d285ab0b52172c2e68323062e05e40bd8f3303aa24cc0fb8067105d07560bc817b1e6640045d78233073e094412781d5050a28c40ff86a1026e0b24383870d0526181c396428582f205ec800844100fa3fec4b0893903fd07564d889a10cde26aa0bec1f700ce0e0205ac1fb02fa07540bc817b057e0d2c3978f33175e0a14119837306f609ec35081ff193a3b3405a80a512c10a1614281fa86b321d446a8476869707ec0ea817902f60afc5d7805b200e48a460e837305d60cc60348a58857f2ebc120c1fb045a0902146cbaf050e0acc10841d5975e0754139837303f2081414641d5851e2eba0bec1fb03aa05f4145cbaf00b60a2c688802104450a2e5068bae84470ad417a80f082fb08a4118822f175e016c1398279183a490c15f81f9051a0ad40ff8d11136228441a7812702fa264a0ffc17902f607fa0eac1fb00b20a2c04c8093175e016c1988d1102b216ac11182b505ea0d740ea9229135203da19aca0d04e50cc604c8baf0b56056450682238672307411182d78aba0b0e2be8412855f0ad41448272851b2ebc02d8c8107560a1c15a8272851707ec1bc828b175e090602d82c5004e089c13d82730be633bc120428b83f60de41198285849607e211cc257044b05e42d385a9126627a47a04223867230740b341d586ba09ec3528166814f15ac1d54059814e01644948021232d041e0f88c8a814f2ebc05382c9175e088c1918317020e05e40bd81d52009088e08380a7175e05e40bd9001044a0dcc1bb82c30402088a112c107175e089413c8239014e016c175806903f108e60bc817b020e029c5d7920103aa0b248024107975e0b14053c059175e041c05380c105cd029e5d782392402029c0bc817b050a1a840fd9005062e0752142cbaf020e09da11dc6a704ed075636c817b02f2401c800878d03a908e608380a700b22ebc117823104ee08960bc817b20022ebc35086a5057e088e802900703ab1dec5264107844a041c02c8baf00b62834688417d82122fea0a9c31703f5041e0538059020e0bcc5d7805b03f60c5c622410793fa27941af8077175e05e40be817b138208e416c822310661d0c42581d5055e02bc1448baf05261b6430a817902f61c9c8018711148d02be01181c0814f2ebc14789fd00b201dc5d7805b051a084418b80a7020e25a40a98833015e279468881f105f20cca057c05b02f6088c05782350755054e4fe8211014e212c0a989fd042205f44fa82d7108a2ebc18b828d00b605e41d582050475041e4fe8211014e2ebc18b89f505ae0a3402c807700b605ec0b681071a220eac4f28235040a088c4e9833307820cd412d86d10f3a2912083c9fd0422029c4fa82d700b201dc0bc817d020e21344248835108602bc4f281f104770a144e940af873e05ec1118239047a08ec4e08a4512aa078c2478692814f2ebc191831706c60d8452689a70b6e1e4202ccbaf014e0cc402c828b051901660538baf051e0cc4108805900b62ebc18b83ab014e02bc0f882870c06453a199c19d0bde09da198c059015e0dcc02d8baf014e0b6c184c2b507550b6e1858c80851b0c2c139421184e62eba0f9c58d028d03062f98276814f2ebc0f982c503e6030405380af00b22ebc02d817902fa27f410889a706c20a3418581f10756274c16a8153109a2124411884305b627d4142c33505090b6e16a817902f60bd417b82f312d2291c4e081d5006a18644aa83f514890a360f98211134e2ebc2eb80c100b20a3215fc6a10d4a1e32146ca0b175e016c0bc827b04e61a84352878d149a08941d5834b069a262451681091f5508460608059175e016c1088273044a090614683aa844b0a245d74211975e03044fe80af00b2016c0bc8321061632245df89990756009c1ad8a350b9a16d452680f70d2628a437082fd148a1c1c337903883e7030405780590465055e15a8bae818302bc5d7817902f60e3418b837906e608b41bd8a0b0bae269c5fd8a4d021226249148331145a401a053c0af02f205ec0ab89550482274c0f980c1045a3ccc05382151d9903060ab8955048a2704057824113a607c40f980c100b22ebc02d817902f622a41d5821104e606c479980a71d9903065d782f3018107ce0ab89550482083c4e9415780b20fd45228243048e274c4e08157041a02d20abc0af03e22ebc02d8157036208b4454827282af02bc0f88059175e079440480c185da09ca057c9e5015e08f411d8a4506122552057c9e502ae01645d7805b02f602bc4aa8225134e01ec11188331096030418583170756054c4fe82ed05de270401a896882a70b54083c17d02f60ab2060c9e502f6055c0578955044a269c03d8223106221441e08baf0bae05bc02c805b02fa282c0a98989020e0cc4525879906661b4416a80c10755041e1a781f2818305f44f28157044a269c0bd80af12aa01ec111883110a2282c0a98989106a0f045d785d702de0e3415f89fd14160cc452587990666041c36889f505b603044b443318b1a32740a342bf93ca055c0578955044a269c03d8baf02f205ec15f81f51e6508964f28157015e25540fd815700b22ebc02d817d02f60c8418583170756059416a82b50b6a27f451482ad00fe213441a822282af2ebc1b3835906ca293450589a706422662057c15713ca05ec0578224861301646a6415780b2) (ReplayFast.packedGroup 6 0x75e6c1846282a72ebc05a81e102a617cc0f1827103ae009c0e441d7800a148490185ad014e2ebc05a81e102a617cc0f1827105ce0594185805b03ad078e5d782410169078618b922c82a7016c5d780050a4210540a992030b5a02d405381ff03c60bdc17582f504f6078463a81c32252059469741e3816a2ebc0f1805b0756089c622844a83ff21c45d741e3861625bc13c41e18a262ebc0028521240616b405a80a704ee09ec18b81c302ca055a0e1c22f044a02ba0bdc1c3115207da0abc02701e1054e3538152816b029c03080050a422ebc02d817902f62fec80385350a663ff405a8ffe82a7041c5d68d34814f00142908baf00b6175c053815303fe0dd40ab80691a61055e0c68bae82a72ebc14480a7975e0c840028521025a175c02d827306ea06340fc824b069e0c22030cbaf00b631040a98baf050e083c03082ed191501861078153014e01845d78287000a14840bd823b0666055c0f1920303ee30c495940a7814e0a32030cbaf02a60a1c1cb80610eee083c301821103b20672030cbaf02a61a6c143820f05ca078c0304153975e016c0a9820b24120c2c18b83ab040a15ac10887770d360a4403081e105c908460028521175e05ec2c48585082a041c0ab420b975e016c62041ff975e001429085d70642016c139818d03f20de40344153975e016c0ff820504160eac18b815306e60a3c108415382a62eba0ffcbaf05b62ebc02d92b303ee09441d5831703f1055e0ab90671f6a14d482e415782ae14cc2978fb282af2d947de41078d4e12aa05ac6a71a7501663f58d34800b2ebc02c80b506420c8c0ab8005020e07546498005175e02d418b830b00b607fc1d58205064601640908c9700c107fe0028157175e02d4191830b0642016414381ff0afe04842ae8605041e327c11d41ff975e001402c80b506420c8c0ab8107192607562be840f0abd041e0028157175e02d4191831706160c8402c805b04aa07541d5828704760bb40838baf016a0c5c185805b03aa0eac02c83210646055c12a8005050e08ec17781f7041a35dc069801f000907560ff8baf016a0014102805906460c2c0ea41ff979e00120eac24d04a2018409092b280c30a44302819c800b055c5d780b506460c5c190805902f205ec0ea80051e660594030825500e608e406481fe847326c45188ca9010221ac4f84061847200140ab80b500b22ebc039806108c6092635084f30c1a0b24386423980b202d45d783210646055c002831702ca17542ae80610193300427682c9019204da030c1d502f605e48028059016a0dfc2188baf062e0c840ab800502ca3ccc191900705fe17a480081ff136224ac3a4890711aa11dc10d807b12c2120c0fb8463105e00a40308010800b05ec0bc8baf016a0c8c0ea900705fe17a411c821b200209242188005200a07fc23b826f8e92025e48688d8800b08e41248097175e02d4185805b1a22001435082b7044609da124c059016a2ebc1908157064609545d78239016a0c2c02d8d11000a0a2c124425585ae059a11cc00502ae2ebc05a83230642016401088e50146120c11c8cd103ee01846b64239979a059c22d86a70fbd00160bd8179175e02d419181d5200e0c845fd82ff000a17a40a4811d0fee243c3a48239059207fa11cc0b505fe05ec0bc8baf0646075480385e906422fec0028149023a1fdc487874904aa09bc11c813703fd09be3bc8baf06460c2c02d8d1103fe1a8409b82f70e0909560bd8179175e02d419181d5200e0bfc2f4832117f600140a4811d0fee243c3a387610e9217cc13b823903e207fc3038bbc84732ebc05a83170616016c0fb8209124d08965d7831700b60bcc0c18c4483ab055c5d780b5062e0c8402d81d502ca0b1411780af05ce17cc0fb88a910e107565d780b5062e0c2c02d81d503af089c1d580c18566009c4628223018107565d780b5062e0c2c02d82c5004e03c422582f904dd055e5d780590b5616943988239016a01642d385a90b5616940ab81d70b962ebc191831700b607dc112818303a908960ab8baf044a092615a823a84732ebc0ab8225047602d402c85a70b5216ac0eb83170616016c0f882390492095c1844239816a07c45d78157044a08ec02c85a70b5216ac0eb83170616016c0c782b30756095411c4225816a01642d385a90b56055c0eb85cd175e0c5c185805b04d60a140f888a9057e063c0e1860b16f22e9c11242bf975e016c1248257124d0a165d78289016a01642d385a90b5616940ab81d70b962ebc19183170616016c1d581f70306089c0ea424982f205ec4f4900083af2ebc1478baf062e0c2c02d817b0476083c64582ed0756093412c825b014224cc4f481d71e99055e0ab820f02ae0a145d780b5050e092413b815700b62ebc05a8323064201640b383b70bde32548cb4285816a2ebc0ab8249062e0c2c02d83ab040a325c147833284932ebc18b830b00b609ac12482ed04df310c64b42498c062972053cbaf062e0c2c02d856b07560acc5d783170616016c2b583ab050e03045d783170616016c124800b014e17bc1378c95034207c40ec8c44814f016c5d7830b062e09dc14380a682fb1a84163860f0e19055e5d780590b5616943988baf016a0c8c190805902ce16942d585a90b4e016c0bc817b20020a140be81830042055c07c417d882602840be89e8850b)) (q (ReplayFast.packedGroup 6 0x7dc22488bb0fba0c22199c3a1073617e454c83328e4f035437fc6a30772182c90d4035873600b412f83930f0a03541948ab909da1c041c585d10bc600d42319202806b03541c587ab0bc6177c1f7839b005a097c1c9878506522ae42768701077217440b8817508ba1c9c01381570dfe05dc0b985e30bb206c40f880111a0a013c535842f00691c9e06a83930736097c016878506522ae42768701071617442f1845d0f56131c1e1886d23c21bfc10d8e71150a386a380c25f074205dc0b8839302ea00844978b168dff1eac2f185df07de0b946d243338bfe0cca35cc0d504be0e840b8839302ea002c6a180f109da0b4a346c087240a06aa20fc017039a082e1058186853b219400b87c281ab0a7406a43f78a160cc617487c50e310a7620f83bb04be177c2e8817102ea1a3414e817102e6049c19386ff0042349c20f8601001e03742ef83bb0bc60fdc34a85d1072617e419887910f561ae237fc29d0d2a05c40ba80f101e61c04300821d0e4d1b1e5fb845e8d73178c1d28693074207b41c9823305ca366c6de8db9154e07445ec866f17bd0a7612f841f0776177c2e8817102ea0a74346c6b91a5d0a7620f83bb0bbe17441d085e3074a0e4c14e83ef0d1a009c01087ab03da1a4c231823305ca366c6de8db903a22f645d2867317a91a36300817102ea097c34680f101e61c04683817102ea097c34680f101e61bfc34b85d10bb2156c661429d84be05c40ba86c701e20b4438e86070bfa107c1dd85df0742178c1d283f10c7e0a740f246c78c0e17f4346800f243d1ae62ef85d1074205c41c9817509ea3724169441f81aa397c12f817102e605d472883b50052232c07880f30c221ec415084c7083e12bc24b8895108234fc17f81270d1a1a5c35c8ada883f18441da829d04be17440b88173074a05d406b827d224e20fc62d849b0a4204a4346921f0d2e17f43638a7f083e1d5a06ac25f01a91f7e00a834c885b002444a40d58bbe1764262817302ea035400f842c8f870d3441f468d8ba21a323dcc00912251ece2e8817102e6176401681270ab51ebe0b881750f5d1ec6015817102ea13cc079403582ee05d45e98ad3006a2a923d5c7ab1ca100c60bb8175006200bc53047af859203c23d5c3e51cc91e9e47a837e8747086c1d1478582e205cc09446538fc2002443643098ede194c184474381e61cee24e80d48e4f17440b881730bb204a409383270ab1082e1a68810800b001410546f9800a2cba0ffc00503fd1bce00287b08ddb00145aa43ff800a0ffa365c00516d11b2600286ec8d8b001458a4689800a2c32336c005161519460028af08c8300145da4633800a1be2302c005156117ae0028d0a8bd3001433645c9800a1f0a1fec00507f9168e0028d588b170014319453b800a19420c9c0050325144e0028c1688cb0014232448f800a27e2132c00504c9117e00287aa88b700143d343d3800a1eba1e0c0050f650e760028ba086ff00148c74375800a32921b3c005226d0d7e00285ea869f00145e5434d800a1ee2004c00500110d2e0028d00866b09f445d4333853e22ea02ec00500b90cc62e885e307a6118a14ec01f053a22ea184c5df0742178c18442e582ee05c417243098c12181c1f8864085cb2dec1728a93010229ea172c17702e21b1216dc0050c921cea16bc029190d06de2f981b704ed0afe1f28625185e0f0a15ac28d03920de41d542918a3203d2146c1c7049a0722145c5130a3212a2143c6a111190a161ba80f684e30d343bb426f804203da120c24121ce14d47eb42418a6214bc7ef423990ba229c29d419f8c06067a032c0650b1504662988118844b123c6a8420b965e2c02100c2eb11d907fe1d987b883c70bac52c89192401070e3b78d4b0eb216a42bd855a82f711dc3bd826e82f30adc144827682a70b446c440d981a603642c38146816b1a6c13c40a78c1217e2030c017039a0e740c3405b80b601842988533216d018686085352159016e7ea8fcb0a5e3f22002c1e300c200142908baf06461a943af805b014e02d413a837703f233240fd40b580c208040538061000a14845d783230d4a1d7c02d837b0661029e0308baf06461a946864061800a2ebc02d817900c2029c05a81530422089411d835d062e070c0bd8baf044a05e40028061014e054c108835d062e0c2c11d80b500b6089c49341c3975e08940bc800500c2029c0a9821106ba1484083823b0d9202d430581c3044e07c461441c380c2029c0a98baf02f2001410886a70a420f7426381c3016a18440ff823908be08941ae83170c1e1e341058c6313d108e60bc8f251e8e3cec47e8f38844b2ebc16280b4842308447d58fa10a5e3e7a108d0370a6a14cc817420b816a2ebc1628baf014e02d40e1820b0b62016c108822d044e009c07b82250be6071c17c83ab06160cd2112cbaf00b621c413d82f50de508465d780a7016a070c10585cd02a608140bc800500c207fc4cc89e9004e112c0e4825b0c161a4a105c165177e0b1418b8d210595081622f8c490b6a2efc90941c3816a2ebc16282e70be6070c3f241ffa0763e9429a903082a702d45d781ff0be6054c3f282c50387070c4384153800a14849018baf016a07fc30881531aa6118c2da873083ff054c5d780b503c200142909203014e065c5c08730832f0edc3f28a9f032d078e5d7830b18d1) (q (ReplayFast.packedGroup 6 0x1a21c5c02d0b850cd60168ac4862b00b418a4309805a4982172c02d1151079601685e4833f00b41d541818096002208ac02d0bda49642d38d5f095204543a041778c2223dc466871102ee19a4310861f03960f7c3cf81910542131c55641778e2200ac30888f7119a1b8c37284c705420f6c3cf83df150505d6323851282e710dc22141718c0232b20a8c7a9155504de324888e826b0064320410d8d3a1c22084c3b50c1200da077c20f033d00ee141868a806f1a9490d40358d4a0c8c13d403186460d72016c0351016042470d802d006a30fc6e9402d805a03bc01a402d805a00d440583a102e60e940ba817f039a07940188151007600dc55f810d159500ee0a8817702e6299c0868a8a806300b40e683a5006a202c1d0817f03ca05dc01d8037126e00c201dc17512ca00c61a680350bbe17440b88175102220740d681ab0542086c0fb81fd030209f409b823b1a5d00b64bf83a5006a202c1d0897303ca00c461f8177026a01dc69b802d1ae6387c01d8dfd014a073449b82e4805b00d461f813500ee34dc4b9880b074205c41cd83a5072605d41c5802901e20a840168b591ace358c1d981cd002e1b1a172c03f034f1f2c22d402d826a029400a817102ea00d401480f1054203cc263838b05ca30fc03b8d3712e6202c01683091c4a0ecc1e08053237214840d3875686130734184402d82ea05c401a802901e6131c1c58e0500a61484299802d0646384a184d26b03590b9609a803512e600c44058c3f02e205d46e68dd71ac21e8c6e58029014a0734078803f05421f3c580413580620b947288021076a04d2172c03512e600c44058c3f02e205d46d48d371aba366c6cb838b005200540e68db301e207fc1508b00834f0c8c0164135826a00420c5c04903fd04d60b88175005203cc1c581770bc6176467e88e5078e341468a87b303e210bc35c403b9ae600646fe4031826a00ec0b8817500620a8407a84c7078621b43028109806a005c077c9731bed00ee0b8817500620a8407880211b4900c601a880b1c3605c40ba8031098e03cc0108da50062131c077886d0fc20eec2ef85e307e200d440583a1074a25cc0f2803b039a37da077c17502e200d407a8d4323c2062a018c3bb0bbe178c1e1886d23c244ac01880ef07e205dc0b88aa900f62df2077c1091b4900c60848da50bbe0eec2e8874309ea0f0c43691e12256086c1d48109026a0ebc01a85e3009200c407783f105ca22cc6688013001100c61d780310011062e895821b066a07ea09ac035187e05c40ba8135098e03d407982a10042364c0c5881d23d21eac3f0418b806a202c61f8dcd1c1e379209ac135006a30fc4058dcd0212364c0c58de4826b00d461f880b1b9a04246c983c30f0a219c3ec886323161f2c3d183091bbe05c40ba82a1047603c413e800b026a3584052803f034e021c3d5c4411bc904260b8817502111e1601a880b187e37340b881750f0a364c084c02119e604223c2c86d23c2218c8c58035101630fc6e6817702e601dc69b87ff0eca372a184c743077600d44058c3f0bbe17440bb817102e605d424884f51a5e03cc1508021061237346c987a31bd213345a383a910da07348f08dcb22561ffc53e8d371a110c260ba8171006a177c1dd85d10e86124427a80f30042202c3c284cd061238bc02487ab1a12110475647ab82ee05cc00a80171b0e1ffc708478582ea05c401a85df077617443a1849109ea03cc0108d2f0542202c1e1886910da46e447a91e10f0a1a94191920111ae086c8958e2e8e8705c401a80c90e8621b43d78021187e0e840bb817307360e941c987ab16ae36cc3028015002e2d643ff8e048f5705c401a80c902ea0b2407a84c70d4209ec191874310d246e43ab8863231644ec43687af0042002c09b827d075e30fc3c287a3026a34dc22f41358f4600d461f817702e61ffc4778dcb03fa04d23d1c035187e05dc0b98015002e35843ff8dca8f0b05dc0b98ceb1b8e181400a80171b1a1ffc7094757806a202c61f8dcd1c4a33ac7194743806a05c4164817515aa03d201ac0351c6d1c9e1d7833303551c0621e845d8c8e1e8a1d1c53100a50cd613588ba866744bc22f43099b8613346d44135839a0602029c3b300a50426010817702e223941d1809c81ab44ec1a74053885a126a01ac03501aa0e2c728403b82ee05c4544807d168500d601d83330e02009c0b88175006a131c07a82a100a620ec19a912680a744bc70d8acf1cc900d62f185df01aa0e2c01d83ef0e4e1744380802108ba009c1d083a503da1eac01a815102ee05c40b9817507861cec434917b061213b407a8bd7155233845948b7d054209140298135021234fa184c701004e0354199803504be0e840b88173072605d4184473b875e1ee2393c0d5066635041c9839b04be00d42a8855306520e943808027235d1c0606a8333006a05c40b981750e850cce06a833300691ae60bb817314d62c9c5528055182500ee06a803500760cce0b88175001603c46a1849d0542004c0a883af02e6035c13e834d14e100ee01a80d502e205cc0ba8743006a03540b8817302ea00ec01380d504be0e841c982d31802181c34f83b904be0e841cd84bf117632cc14f430985a600ee39d80f4806b03541dc825f07360e941c9802d0f0a0ca43518ab909da1c0401a87270d720ccc01d87570466) (ReplayFast.packedGroup 6 0x5c433084870a860ed41dc8511001e17d451484870ede1a5c07c81dd0eb209ac10041dd85ee0ddc378863103ba1e4a288c5110a9a27d43778a6e8a9b15f42d281e487df146c1f745438c021dbc33086970d9a150c313921a80ab01542dc454382e218043b78661090e2de20eec6010ede1a5c2e681dd0b521d6410082090cc209ae3478b7883bb0bdc30085cb13ea352c1bb878704d608045ee82d30d1e077431e45418b4e150c1e4c44d03c90356220864501aa0f121cbc60d09d20f5218cc54d03c90c36164879509da01cc1154259886e2a1c54b422b84761a9c0f58c3714161c3430383c882af00c40f18766827f00a46af41278a8212f4253409b858a009c0ac80c102ae049c0628319033e258411582590135031613980c5072d049e09f830d024d0b36298853a85271c6c279860900520b4409d8a6501f218dc1bc870682470b3415d819e816b0a4c05a83a7097e112406b877f024616045e840b993ce255c24480b882f719140bd44a58c1a1a7c2748c6b0e0624a429e84a49253114c22681e50a2e24a252fc69f07b929763018b30917f0f9445f89e8949b0c8413941c5805618440e24a4b804e178a523c13d00d91c1e49c84f30c1a043463a870682cf059c23b4a458ede2e7a51cc3af0b4528c62b78a30946b46843f34445877a11ac2224a3188e2106a516d01d03a23fe23cbc3af202d15a63cb85690ade2fca3cbcbe30ace2f822cdc59b0f2e0d8c3708e6f23fd28ae01386a7058a27c64f8827694531a5c3008b7e9443073c5644a118a2e0f245ee827694170d74039870693fb002c2d385ab014527e61d9837493eb1a5c66148e389e6183434f88e3180127c64f2835c93d30ebc1af41158bde04521b8c7090e0a0dc45ad49e5851a0724677883093a704f45f34123893a048c06b48a7914e29d24e0c5c910f9248e227841291c700a466c8c7d1abe207c3a588c90c56238c29e81d6918315ec0f2416b895e129a08cc16b02d20462371c6490dc51f6e0b6816f23662fbc01e46b18052465a161c48312450a7e1498cf68273133462883c502721ac43ed40bb81760a7a0b3c8c1078902662d589ab0aba059c04c82c29363012c3238c588faf191c3eb49ab8b562efa042c043014a021422f49a98d4a25524d3c14916a52686005899d8c1a13a44c9c3dd131312a492c8d5f0b4e15ec66c81e492ff19141af4201868208024b9c85b234213424b7c5a708fa07924b4c51b0e51029e1da80a6892f181c5a2442d885a125a4b0c22b03812556191893384f21ec413d47238d2e1c8c2608ab692571abc5c48c3117d924a634f84ab095214f426d81e4924f16d424c4923812222e23d8c2eb0f6207ea48fc2eb05a60e3414f426d84d609b456d42c185820c5c139479f8c221e7a48cc20f01de07e40fb81a3191e0934418491385522b3a47bc3e5123e2852477c99d007d23b65478b5f0e6d238601486fd01e6235e08083f88c5f18bc63e40eb81d604ba465cbb30aaa0c9c066812c918f07e40fb831b062222a245dc02907b122ce21b88bf0cd91fb62ab8c988c87409c14190e28ac3074c1f28187101a44ec3e688af07861f84020803f0c46189427e82e901fa19ac2b086430fd901662f7855300b20f72446c4eb111922a6113819e8d6f1adc453c89306e9045608a83dc913313b427590da911f12fc5d940598bde154c02c84aa911b17bc1ee802902291d8e3bf8cb0820f07ac02c810681931d8c67180c890e709cc17281f890e30b14909486b8d4a49e40f1873490cf093c65f47698b361da2068c34106d6034242ac5db0a22064423140b9849e02e23c6c2210ef62754500837b0f1921462d3846090970dac1d24347868e067a424c31d033d2116194836d0d5d0e9e34c83a68c6b096c31a8c8c8c6318c442a484387e21164557483b80424ae241bc1e50bb220d62788aae9067160c3c0c48503c90bf628f82fd0e511da6370878081c7038c3b4483186820db40cf448f8a5e123a3a3d17b2372243413391b50d661d1a417cad90aae0c9c6384825808a2b8a411c16102b20264405c1fb06860ca2404c6211aa613ac014845508a6129c3f581d6886b10d41bf48078a3611fc0f247ff82b203c23eeca79039a074c82247c581fe03c23e1c1cd002e1c9a142c28502c91ee645a84b7113222023d9ce030e6a0c840c682890f6307e41b980688f5f009c1dc82d109da453460047ab8b4e2aba3d1c6110712357c2d381e48f0b00840ac80f28eaf00a4606474b8c1200a440f88c909d60e2c41685a70e82357c2a081e48b6316ac2d881ea8e870b4427987428bbb19142ee47438c1a0e240c8802b03921e7c3a18c7d0c6e043458e87068e87172c28d810d116e1c1a1acc645087a0d642064741895228ac1ee44ad877212b21cbd24104f503661cb82f301b11b8e2978512826f012c21c81368d8f144c2638521094d1ae68e883c4801b00342fc402d805a2cd202cc02d00b119a601688c68c4300b469e41e3805a078a30fc02d14710806016820083af00b40eb42b5805a0ad22f2c02d14bd0a6e016829a885700b421545e3805a2cf22efc02d16d517660168b0e8ba300b43a54219805a08620c1c02d0305170e0168c9a896b00b425a4571805a344227ac02d17810eae0168c44875300b464b43a5805a310a1d0c02d18b90e6e0168570872700b45a44069805a)))) (q (q (ReplayFast.packedGroup 6 0x33542be88f8866b1a8c0f2833509ce0f723c0c8c909d617cc93146b38e6e319c45441f38c2212a40f983dc896718246af84b307b519662a98620828b05143604529945a14a40e990508caf09ec1a082768be3480c2c6c5490f45161e212842103c9161600a80171da114a60e68a2c8a1b074431144c59176498c278878089670fb40f244b18f3a1e643cd8d4885231434148441d899a239a1f3c97b0f610e560a38353042619921c1c3b3076242b21b8d0590a5e413a118c7eb0a2a0792034c229046201a441881f886d3012475e4325844e0c2c0cf415182a22ba20f9c02b06d105463968a650c2a18040a8838306e23baa0a8c3831dd629940e989c714ca3c0c3888a7914d6180430a872d02fe17b44ba81e91dbe13140a883df0dfa331427081f282a3005c2f783950c4a0a84467815104ed07ce25984b10e5a00a46b78d6b0c0229942f785ed07b22f6c1f3841d15fe14a413e86b304f2302c1a2858d0eee0c940f945298be236445db441d8b0a1ff43e091fb1106246c42e88b517ca195c2ad8c0b17fe14a420e45858fd20b74605833b0cb22e8a262c0290e22185453d8cc509c22fd426285650baa160c2c3858507f22f9457f8c0b17b61fa4238922a94f70f6c63e8d4519b22fd253cca6b1df529d6324839c948311345204a71897630da1b8c2c906e129ae446872d94d61cb2537c769077f0efc8d942bf899a0afa535c97514cd0afe0e982be94cf0e0c775472d8e5a3b7a520c42108251cb63968ef694370c2c5a5819e8e5b286c5328a410b3e2054448881d23d2073c1c189c71dd646cc3968f030e222d42396c4c7186e12ec2f786ab0c2a17b40bc872d05921c2250dca4114ca3bec2cf912f075e0d3c40e8c5b23d2286c1e2849b0862148420092031df1286e53283831dd63bec2668a1b05923c0a520ca4114cb17ec77e4a4194823b7a086c4c7021929863228ee4948f19147854a418542286e0e783830bde005c7758ef704f609dc1d7827d030e462c1ba832313cb279478243838706005c5744915922a07ea4f2c6451dfd0e0e2fd8efd138e2ba414189e515d2271c14185fb1dfa0e0c76f81cf030e2034407912f22f6219469981aa8707271c57485fb1dfa0e0c77b86d514362a7c7604a1b875e2044407918b0c6628a48bd83751d963be443282ff03f207ec77f8659045a29021c1c2a115d2271c141802b24261e7c1c181cb030e203c8c587a922f6219417f8a1b1d82291c1d9888d1df5291e5148ef9069a01247658eff045a07e432c8375148320bc3228f0494530ec4025834c943717b457a8eff0d8a3be2505cbb1197127d602584390ca527960e9868a870717b4456437185ae0e0c58f42bb85760dc24e8c4c7074d271e3008f00934313344f48c5b19d526465488ca124b106be21c81ae931b133455149878c92191c88d4983902220743b2497d803634724bac027058a1e1e2f785ed0f0e09da0d9c1b307aa009430488fb03d90d1e1b6834692e7008405145098a1203f2033c067164925be17a8068877b16641de84fb12e50bb617682f30475258603b81050092020c3ec83d3126a2efc49e495f8e7e1b524a9c31702f2067a3d3c7110f4e1b9248ccd53082a10940f2490585522b7a36ec45703c9024615486dc80e3024403841a7834e010246dcf27009a3d2a457c2f919e106060c086c4910f0a0c154890500061932419c2a91065217e10d839a90ab45ec582484b8a621a22421c8d50cfd20de3b485bb1021196e3d4865a8d970ecc365483398f629da3bfc2a90efd1f7e117904a8f2332ac3c847d783a222f23d1c53d03c91b5614187688d9f1b3c36a851717b90a1e14382c70f0f279413d433787ca074445783368eff005c568471f8a86204c012871e8ee30b446ba43698af633641b445238e3a17f430385230c7e122c1f8476983a61d7600b81868e3f17344214707804a20da329c3af0ca5070e0e180548de70ebc37946d389821b4a12cc64704b103561d780d48de3146c42a4085802a0212377c04b0fad0d660258358891f1924247463784a64a1a318c3af0fbd11162cc84448c4f19146024119809a04621b4c02b0f450a6e00f829a860b0da418245e98036291a24bc695092d16e630189188b6f0d8c3b444b5896a33420eac5a703a91606176884a8ac71a7c4d0455b8afa25ba2a1c515106514462bf88da892716dc5c843fd87620ff21ffc3af07fd10b61d885e8853715ac14d43ef999607121c3c4b500210df61d9842c86f72fb47754349849e2ee4119433d86f20dcc078430989820152136c76f0d9d09ae1bd836d0eb104962d5836f024a059212ec75d0b521d6212bc47d12de0c244fa41dd8a9e480a0b6c26d15b60dac16940e382da166444340559452015434b86010ede1b3417b80e2823f095c34940e3869208240cf831d0eb207ec1bd806880ab1a5c300876f0d9a05c433084870a860edc1dc81dd04d616dc1be80550eba1dc40f2871f10bd01560ee81710a860edc1dc826b06fa16dc300876f0cc20e1c34b86cd090e0ed4288800f14520bdc355872f06821d4c0cf868f04b6094412e83ef1722027c38f816503ca041408f856500aa156c4c6898312ea26444be84930a020cf4071455b8ac6286c4e3803912bd01564e88a4112a601544c3426b8ede1a5c3ac89f50afa16ac092855a83bb1a5c300876f0d9a) (ReplayFast.packedGroup 6 0x19743aa852903d208cc2588937138625c44de89bf1376265c4b2835508f615cc03e80e286c741dc7a88239014a0dea1a9c3530472347c8cd8f49014a2fb476f43539a46414a170c86f111102de0678bed016e121417083b3075e428406780ab0712413c1a98f650c5623e42f685f30c1a18242be90bf1af215e429083af0766428401283df2176179c689809f0b56086c0f2851b03a229cc40a8819112247c43128711217a015436690c10ec230121a9c4250766033c05583af21420e2482790bb1df602dc1ef80a506a642e430483ed09890d4e00187d703a249aa05bc3b3075e428485d80cf01560e2482783d507ae18240128d791eca0744110842108523bec05b80a5127a24dc0d9c24d03650b861d980cf01560ebc85092630052182490b83d6847325344ac866f12c5042e4a88a2700fa2692067c3530b6a16cc2c78239081e02ac1d790a5075e0ecc8508a5f2152033c635877b2155033e1d783b32142129c5278a431366033c4ca812902163f1a067c3b3075e033c06189f712d60b8427f87fb146a13421a9c239081e02ac1d983af21420d4c2c34239881e202411c43618c1a1a7c494870286a712ec25343458ef60d1452186df140108e622980ab06a6064411c8d79076611547b2885f07be00ac308847d0862001c0018c7d0de210a477d80b7014a24f4043895b18621f544ac87cb0c3200fa11cc3b308a602ac1a984551eca217c01582390e5e103c23e84b3084e16241b08efa86a7114c1a9858686c302dc05287a3127a257445b873312c50d4e22a8453076610c405585d321763d94827822108523bec1a98d79000e02940e8868c86a70ecc77d8f652176413c11080070966002c052868d03960734077901a868b296c51e86e113fd0cfe52d89ed0ce2294a11cc40f101208e2123d0cd1ede086c110839b20b108e623f8455076642ec8608f650472091c1108360848f174c20782470eaa0cfc0fc42478862001c22a83b31eca179c85d82470ef21a0c46e821f011205242078c54848f103c12383270eb619745474247881e0cfc3ad8353048d0cfe1a282479b5e051a11cc47f067e08e428b8246867f0ecc86087ed0156103c23f836f08aa266437e80290a3a03ca123c0ab081e11fc1b782390a36147c69c83da84730d8c055840f06de0ecc860923f048e42fc11c8481067d08e611c896c86c702ac207847f0ba60dbc1d990c108a6052437e8807247e091c85f8239067f26144ca86db131d091e5278a370766292491f86db217d08e622a83b31eca398472e90bb08fe13dc229847d086202ac1d880070006179c2b68247209e064442f83ed011235e410f88dd0d0619fc21485950d0e3bec05b8239014a2582123c56d0766398472e83b1000e179c110850301121f6410f881911ba06ac341867f05b216541b182470a6e22ac44586bd124a0cec19f85b7139e197451f436f88aa0ecc7b290c12176114c21885f30c22183482790bf04420ddc3af836f09ca137424e86fb02c912761108007093a26cc4d286e10a05137617f83b321763d948278221130a13744ca44e585fe0ecc85d8f65209e088451b8a4f09bb1b848cd832320e512761d990c10903042c62a8fca86df0ecc1b6836f06d612021bbc3b309261e4c65183770903266c4f389770a72275223fc4530b0d10462908449214d0ea6500826113ed0e96353893306170bb41858317074a0ea21e4c3c914a6286430d89c487930f244db861713850f2630e8619142d0f1e110904e872b006c66742ad8c122a62055c4dd093a0ab405584dd072a1274070c4130a821052055c4dd072a12741e480ab0c2a0e5424e84dd07660ab407083c709e642fa1e3c3b3217a430485d80ab09ba1b6424042ad884a10842a6866881c318042088413082a177c226855d16f21dd2055c395093a13741d883ad0766038435587b12176430485c860919ea16bc85f877b005213c41d08587123211341e38a23055a187c50e8a330a0202ac51840e1872a127426e80e1079313942c382fd88261054226858c81c30bf407080fb072a127436c85af09ba0ecc85d90c121721dec2fd8609005213c457a8587014e11fc354887106b60b1419e8d2f051a067c5e28bbe85fb0e5427982fc86c3217c82742fd893a0e5426e82fd0b0e0ecc85f90c70e4a16b217ec395076613bc27290be855b1274208839509ba15941e48413093903861ca849d09ba0ecc36c85af0f6242ec86090b9217a1dec2fd8609005213c44b582fd0b0e029c07380e10e261c5451186a9140226cc12f836108fe0694156884f10a61f0450e83c708251f061d7847107d111fe51183b315ea3d9485d904f044227cc1d08415022611345ce8a551df611fc4ca47b189d60e5217ec96b05fa296a392c4a3082916b630485fb075a17e224ec39509d60e0a240c5af0ef61854388872514b511fe02b8962882316942d68410872b0ebc1d990a107620ebc3d88e4f1ca61f042ea84671a9e10847e389231ec2104c20a8bbb08fe120424184a3093a42ac42b8ef7072a1fa43fe8cdf014a252449a894f128a24c42bb814d0a0221dc51847fd940a250c02b89788fd30ebc17f8307126641ba3e0c7b109ba16343e084250cd11f063d884dd0b1a10523d8c3af0762427a26ec4e109b91e8e1d983b1215a23e405b895689bb0ecc1d784dd214102ae055888089cf)) (q (ReplayFast.packedGroup 6 0xd0c1d98a231366258c03d8f651d82168402b8d77132904c601d821b03ee07f40998063082a07ec03982ff0a42104c21883b1000e0ecc1d780030bce393c72990a12152024c2d090ab1f8e1dec5118749120e243c48188d50fee462c33d811d023608f423983650aee083c357841b0f2e3bdc4428185031204c416f86bc836b136417e403b81560ec41d990ad075e427c099821b075a00ec0e2904d04423d8c0128239076204cc10d83af213e00ec0e2904d04423d8c01281b50926028c22c8236836b0ec485a813304360ebc84f803b038a41341108f63004a0ecc85683ad03b606ec83881eb186e055c008857b216e27f42af877b0966355419089c9215e06d40e790188377076c1d883af213e0ecc856874b076242d410d83af213e00ec0e2904d0552000c85781f703fa32e40dd41db876242d41d7909f076642b410d803b038a41342f386a70d3207dc83890b303fa089201dc3b1076642b4099821b007641341108f6304761a7c35390b503b641c211dc3b1075e427c012904d076642b41d6823b216a076c83881eb186e0bb40ab80110af627f4259855f1aaa18dc39a423b804a08e62b1801083b7072c5c382a903b508de59981fa83b7245440d403b87620ecc85683af213e0644115907103e604cc31a83b1075e427c10d9213054200ac3088abd03960ecc85680030d3e1a8c34c90b5132242cc4b4833f0e2242bc0ed803b203108ae35381f282670ec409990b0844b221c0ddc20f203106ce44680948267086c03183b3075e429485d808d0aa2154c66a80cf089a163426c81fb068604940998a7120ed04ce1d990bb075e429412f80e386520dac8ea40cf80c6104a05bc5150a1e30da049c06317750236031841480ff0aa43c6406380c60ec4046847d076642b4055807f085e0ebc84f8029075a4ae2046c093011a0ec403180ab075e427c1d990ad0052207c07983d70c12235a049c0ab00c60ec41d990ad075e427c014881f0f020f5c2f985ab0a8612a2046c3b100c602ac1d7909f090a00a41eb4081804219da03fc57d0b06129a03ec5f30952019628a871e80c702ac06780b7011a07ac61b806500c6024c24484bb0b19019e01283d680cb02dc055808d03d6152461b85430d4e018c06783af00ca3d841ea83970c1228440fd830b03ee3d9c32a83c880cb01f404680ab019e02dc24c8ce303d6152461b85430d4e0ecc1d7807f144e268c509859d02d20d9403d84fb129a1224033858d139a0a2c28b823712ce28bc3cd82e909a2228c35e832b067601944c0407f80fa023405580cf016e126467181eb0a9230dc2a1807f010212244d2899f0b1a145c4d780e3135a2fb411240e388d613ec1d883af0ce6185c22282e107d101f604680ab019e02dc24c8ce303d6152461b854300c62b741d983af13be278c4cd89d90b3a13ec23580e300fa24f4244858d0a2e27b426888a10dae0fa430b83f513d5038e1d78f611ede0e5c7b4878b1eda02e63bd89f2811b018c06780ab016e2b7424c83af011a02e40fd834303ee0ca40338cab06d6038c4ef89e313e6266c4ea893d0dc201f47b689391ec1038e05580cf00c6023405c80b709322b740fd834306520dac0fb8067075e038c4a689a300f6474c7b040e3819e02dc56e849900c6023405c81fb06860ca465581f700ce01fc32a80e31ed101fe040807f1269038e33c867314ad02e60468063019e07ec09292028127008404f408d80c6033c4b98063019e02dc56e849902c2202a031c3ad0172024c2448bab011a018c008409381720ebc07180cf015602dc56e90ab0932024c09986a703d614842a481b312660bfc150821b075e179c1178183214a412c15b912b215220643bd91f10e9106ce1d790ab06ba08ec0c190a5116e0bdc1158345215104ce1d790ab1f8e41bc18381bb054209ba049c093017201dc06780ab016e2b741d780e3215612647e383b1075a06cc8378133060e281c504859908de111c444889f03761f7c1d983af0552135a0ddc21b075e466c3ef41b3986e031c8a34133875e41bc11781f120962bec15490a9180200840638cd0812702e406780b715ba0ebc07190ab09323f1c0998093036641bc901822f03e2152485288b7209608e457d82a9090e0a848548bf10be106ce05b80e30156033c24c83af1f8e2b74855813301261a9c0f5828b0a92161a099c3af12860c1c83780d18d4e24ca049c0b9019e02ac4a8892d1a1e024c27f894d0b3202dc56e849907660ebc26880f7114603443f88593127d02e606780ab016e2b741d780e3215612647e3821b021602e4242881307e230dc901851d20de26ac18381331a3e466c4a080f30376412a099c0cf01c60ebc7b080a517da3bda05cc0cf016e02e42a492028173033c05b8499177e02e4085c489117102e60678bed0156033c07183af1ec2042c05b8add215612647e38e531c9e086c1d98ef7014a25144a6846b077a149c09980b9126235dc3aa8c7681c7033c05580b715ba480c2a488b701c6176c24284870912108c1ea83d7072e182401281b311f61cac1e490c31ece3bf4052823881c702dc05580cf01c618ac01285f30c120f5c90b84a881c702dc05580cf2406163407183d50be61e0a071c0cf01560e2405b92030a9212645df858d09ee2b7445b821b0a86179428d851d10ce30dc5bc836306a60bfc0fc820f0496) (q (ReplayFast.packedGroup 6 0x248402940b989d6129a056c0ad017243f421c90e88173110421e90d4816f000c56b40ab86e2413203fc6b90359018e55989e880af12bc216403b87ca345c539400780061d1c1bf4003800607f41d88057075e427c03f803b00c6179c00385ed0be6184430686092162413485a90af028e44ac40a8819112645d405b867d0ef642dc05584a9095e05c433386b5216502de2f6800303fa018c3428662800f02ac1d88057000e41c405b80f5216e02e482683af213e01fc1c4819103e610c434f8699216a0454150879f242642c41c28b1d0689045600181fd0762015c01d81f921620bfc23b8d3f1082237a07ac3b100ae0ebc84f807f0156045404a40b9828e0ec402b800720e22ec400140b7800607f41d88057075e427c015904d028e2bea003c3b100ae0ebc84f80290762015c1d7909f00fe02ac92c83db1abe30dc0f580b70171000e1d88057075e427c03f8169209a000c055822a80070ec402b907101560ec402b800720320ebc84f8169209a1844015807f00060e246af83a721662cac48482a116324752003c3b100ae05a482683af213e184403f803b000e13ac4469263012a03d421890b7216a2cac5988f631df20294043821f11ba11dc85841698762015c1d7909f005205a480c83ad232d05a601d8147157644aa0a3c3b100ae0ebc84f807f09d60a841d88057075e427c03f80f5216a0aa483891d50d4e30dc01881eb1c0616c45e641118b522f3207ac07f0762015c1d788e3213d02e62d388c080ff0e0c02bc05700fe0ebc1d990a080ff018c66a807e812700a4668407f81260ecc02b8063217639747308f652182104c20a843108a614843c8807f209e18441cd80b9054206c407a90730222054c85f41118076018c003877b08ee05ec51189c911ba237c46c83030602087c42088f5121a021c04491270dd21b94313824508ea0b7c2ce84fd0aea1cf207ac227045a0acc1928c69033d02e602b83b300fe413c30880932182018c20984530f2200a485d81c701560f6c05c90730f0e05f40f390bf0d360e141a240b980ae0ecc03f904f01264304031841308a61e4401484150a4210c485d80ab00760eb41d9874301ee42fc3bd817b25460ea203fc0570766024c8608063082600a420a8521086242ec01d80b920e601fc17f812502f6466c85f82a1019d01fe02b83b3017241cc0d280931eca42ec0fd81f9049608cc65380f50766430403f90be81eb07ec0d281f9049608cc65383790052033e27980f88173069402b83b301264304031841308a61e4401484150a4210c485d803b19a2092485f80b908ee05ec46982ff231607e41258233058207f41d98003032a09f40c4901a81730ecc86090bb007642fc3c580b88127018c2098029089a114c0558063107212cc5bc80e101262c24067839b045a089c0c88bbf0a3a03d415c80e398a6067a067c057076626a48398d7909ee018c20a872f0076413c06789db13c207ec4f5856f05fe1d4c0928473233627cc4cd82a90b89033e0318b09177e033c28e851f02060f2412681ec819f02ac07a82a1194e1fbc57d409380c62c240558057082610543f5844d08a61504118851701262efc01484b316f235e41e48ce50521024e02b80ab00c6104c3f5844d08a600ec11889d9082a150428b89ed00520ecc25981d7217200ec30b861d13d604444da408d8cce06ec332405780c6015c66a8bbb00c6105404980cf011a015c031854908260bf40a384b90a2207e2067c08d00c6015c20a82fd03f612e4288409380c6015c2d0803b036a024c59b89d7082a0d0c09280e2812700ec0da80570766018c2d0808d13de033c226845309d6278c4ed85750f3207ac671853d0b1a266c1b0823109ee145c0b4859d0f1627644f6809313e506d6031841300ae114c0468063082a051c25086650b5a30c20a3c06300ae16845df824b089a023417e81b5046206441198ca705210236031841300c602342a48057089a16342d08cd5028e076a10bc3990465076e26c86fd0be612a20a3c4d9079604ce28e8131850a03ca049c6db08e2134a02bc13300c6105429e85a1082600ec1d780030126144464987970262199432f81fd0426082410a81f10bf63bdc0a389db12ee428c02b8ae1127a412c54f82168263018c20a81330126144420981310cce07dc0ddc5fb186104c603180930b420ebc20a853d0076084c10a81f11dee051c4ed897700ae0e0449e409380c616841d78fc7012642ac20a853d082607ec0fc8c9d01a229541098ef7028e04c2099c0ab074d04c63fe830720dd01ee183826680e7113c36e403b8076086c03183ad000e0ecc1d785e7082610540fd81f70a420bfc039807b0db204c47278e532142024c2d0869f21563f1c0dd89230b1a13dc26d81db046e04cc5218a230e9226cc52b890f0b3a11cc3fb84cf023646842bb885a846f193c63985f8826704cc09883af00760ecc850809321561df433880630826105403d81bb03b6248c2c684db09ee01dc36c8a3b135a133c45182258f8e0c120edc30d104506ee09883af00f604cc10d8f61044204ec825413180f6018c01d84130266086c1d9839b19aa12940ed407b807604cc10d8063076604c41cd8cd5037601ec3bd82471776076e1e38f6480f7018c01d8cd500f506ee7b6822120ad01ee01d821b1696018c20986af042e07ec20a812500e6) (ReplayFast.packedGroup 6 0xa0c1f6420188122a5a0b5c16b1f95078e0258380836300ac1da86a503c60b820b5c16b1fa505f61bf839722f61ea444b416b866605f40188fc91f363f547e6864906be47a40b58fc714563efc100839305063ca4001804b0872239c25786c682d719240d88fbf16563ca4025816a84030ee47e88aed079905ae0da84eb103e1a642188fd10a261c44141852102d608020d8c02b045606c426382a1078e3f3a1c9c027045e0b2c1a1839286671a8c1dc817d00623f2465d85f9153e055c7df8f9b1f9a3f44794828300960fb20becfcb083e0ccc7cd80311f923f1c7e98fd50c920ee490d86990d4e3f447df8283069e23540138fcf086e11dc0be821b00321abc765442380960ec220fcfcb1fa60ccc7cd8fd5006200ac1da8fc91656486c794841f0d4e3f447df8fcf050610f400b817c883f1a640b4441b886e1b8a018c0311f5d105e36a840f8f520e5a204d13b069d0fd611080b684d30a841224111881a30641d440319f9209a408883f5081e00c47cd8fd51f9a3efc7e8864913f2462c36a4031822209a41fa80311f921a547cd8fd51f9a19240e789f9069e0dfc448912f2372037c26384091f8e167c15087090e1e2d42204c71b08120f7c563440f87ea09a4088849100623f247cd805b1faa3f34324837f23720d3c89786a10b3e037c15084c70e1a1de41ed82ff04f50fd6134811100623f247cd8fd50c920fd47df840f1fa20a0c1cb87a9039a1d72207c40f1fa90fd67ea864907ea3e6a207c64906be0d9c62d91f10d92037c25784c71872125c3b087790e89102649c84f30e05044613480311f923e6c7e58fd50d3e19242048fcd039e09141508c0109da0f74088870c88130f447e544038b2e1022200c9d1152d0fd6350833687a30ee468c4365869a20721b1c4bf180109a6018826906c90c2e00c830a84d33e6c7e483631f9a073c1e88fbf07ea3f4420080191d96327413486ae88030a0c1058187008e203c42a8eca87eb3e6c1b18fc91f9a015425780170cb62b0444a8397069a100c8da43d186463274765801916c10d8e34e8fc90bf6029c7e389a91f7e3f3c323843707ea3f440b6834f05fe0f441b143f589221a743b78115038632bc1ef82ff04fa2442001c003114d069e00181a68417000c10543f180061e9a1f6c003106d0606001818087d3000c4bf4085800602121edc00308690f5600185dc826b000c09a429d80060a72002c00300090f4e00186f88797000c37543c980061eda1e3c0030dd90f0e0018b108783000c32043bd800616fa1d9c00308c9099600182648763000c2dd43af8006117a1d6c00308b50ea600183d2873b000c1e0439780060e721bfc00306fd0dd6001837486cf000c1b3435f80060d7a1a7c003069d0d36001834c8013000c004405d800601721c3c00311a10e1600191da8707000c8d143659f960ccc7e4836506f63f321c0c0030b450dee7e383779f9e0dbe1f288b2847313b411c436580621a740da436391aa2e121b0cf9906a70aa40e88244868b306c7d2433f8006107a19bc003073a1ea40e6801705d223cc0c34273867e0862018cfc900623e6c7d7833700063f542978fd30c9227e453a918b23c2000c0e6801705d2061c5c382a104fa3efc13982ff04ca3f3a19bc0031fa63ebc0188fd51f9219247cd8fcb06a63f1c1a28fcd066e0d3a1a2cfaf1f963f4c7ea86491f360d141aac3b9082d0d4e7ea8fc90c9206ec1a2c2ed1f7d0d061ed830f898e037a186cfc905ef2db410c42319fd6000c53a91e10f521d9210cc00310c105b60018628827313ac0eb4031806204e47e98fcd1f363ebc0e7816d05ee3f420b6c6970ede18043678b3f02d904e601881391f363ebc7e982a11f9217ec10c8fd104620c0e3238fce85ef20cc17b8fbe8463000c1a7839d255a21043d08fbf0d4a029c7e384cd0dce08c209cc139060612b47da430380620c3425682191fce0c0c17bc6a503c70c8c0f18278843317ec256869700aa1dbc0e1836b167e0b4c187819f0d1e291432f85810432200c31e403180623f4a09cc4ad1fd100c617b8faf00623e6c0018fc91f8e133401a8fbf05520cec7e887a1050604e441f864d08022ea219fc6471f890cee248869700aa070c25782ff123900c61998fcd1f363f2c1dc81cf19763f4401888331f7d0cce2568fca8657000c14182a90c990c362568fa085ef0bdc7e98faf076a3f347cd81cf006a3efc4198cbb1fa10c2e95c8eca860b0aa414181cf0d150bde7e982f71fa23e6c7d783b50bf6483c0f68fbe860707b47e142f7876a2a62176c1cd05520912174c1cd04890b863c3920e85bf12bc02a42d781e2322407b42878d420a1a0a9c60f02a50ade1da8cf4838b000c0e2879f04360a8423286ed056710c450f429183060c5c50d428b803e0e1a142c3b5232d09261da86b0848f1834279802905ae31f428f8708848b000c540423d85522ec45b1423b803e292a11cc30d03d508de001864c81df007c0774231800627a41a791e9225e0f0c68d81ac8403000c35b41ed85061dfa0f3c5fd0d321ef20edc0030666383a0ebc6990052262444e41bb8d4e06d62758029132506c635389f0832b00a41dc919682fb000c32284650fa60e720b4c5fd014d051e54b84371d65045630384ad0bf6341c34e876f0e3a14ac0e18caf0c7e1a3c100834105e61c143c4819e81eb))))) (q (q (q (ReplayFast.packedGroup 6 0x9861818f5904823e3a105c04905da07fc41f83e70c1a117c1a281cd2136445c105829d04c229da22fc3b71aad0f9e024834521360ddc88c40e18b0e038217bc04905ed09a617f8268806f005c01b84b107ce1cb4022847287cf12c41f380451ded0f9e0f6845f1352341c1f344b19b5e10a45f68c9d0d5e08543a8808c88df1cfc0c4403788be00dc1db8a990226486a01bc3b708be1aec1db845f03da00dc77b804507cf07fc1f3445f88de117c256c0191ded129630390ec893b3d8417690a288bf11bc77b804508be11ce18190a288bf181c4d4906f048242a2212c1ff13050f9e837890521510f0e0e781ff0416207413e81ad0542303a1bbc049048107b60f685d108e626a4304860d0bda11bc00b83e719aa0f0c1bb849c8787425c84c83c31ead0f9e22f8105093a0ddc22a8025094210842128c530b0e15e404f84e1020215c41eb80f70e4614541f3876286ef0bb41bb8ec48943114c0ee449d9e2e4434243c0450481117e84b845f1ddd0f0e02483c288ff01240ed44738ba2428208fc11f0d22351a237c5ed172909061a6890483db0edc120846f153217442398d071a0611fc0f690e288ff2bd41db8d0315322e5423f83611f123b141418045067d11fe1b08f5688e717ec237c2410ba211bc86f83b71352420422f8f090dee018465d864288df2bd41b08f6488bf00641bbc04506050d860248345802e073417bc3651179033e58d80ce84830edc1208a990ba20bdc57a910f1f0e01242fd8d0321320c36141833e85ef0edc54c90e305ee341c68181eda1ca07b484042f78c2a2c82120c24105ee2bd42e88f87002e0bb217bc5d121c10bb602483028483174488542319f4a0846031816300623f241188211061a090460d834484830dbc7f742119f92018c13981630062084417b86d905da3f7c120861304ca1a2417f87e508dd0bb601882ed04233f2423d821084d3073c2f9826904f50d66110835884233f24323827300c6058c01885f31f4608441bd83611f563e8c323877b06ee0bfc132437784f62e6c15083f11f4d08c67e4864704e6058c7f18231086e22fa118c2731f4200c41bb8fc900c608c2185c30b1fe50bde17b8fdd0c223eea1bdcf9d0c1a3ea21bbcfb50c223f5a1a9cfb90c223f6a181c34d1581018e7e78fc90606018c1b78fc6868b3ebc3078fd280c70c341818fc90c8e09cc0b180311fc63f647db84370c1e3fb42668062861b0c347cd430380620bb4181830d88f63f22181c0310c2218347e486470606058c7d18f971f320d4c7d4430b8c1e3ee2181c345006109ce01882730c1e3ebc1818fc9006209cc5b6860d092e17d47cd834f225e0ddc0e78fdb117a3cac23f8021061509ce139849706f63f22139c27305da00c2139c303092e3e6c1868fc916da3f4c0e7834f225e2e1c139430d86063f240188b6d090e3e6a181c031048a0c347e4803102c63e6c24b824502ae11cc17686131f7e3f3c21b86470bea17cc7e9802725723b2c023851306061484141845e88e70bb47e34245892e3f240188f9b048a183424e8fc700023f3c3238472893b3f3c23fc65b0d890c0e23e8fd0848b3f2424b8f9b02ae073c7df847f0606091223fc2a908fd125e0b18fcc8913012c239430d8c1e3eba17bc60f0c1a3ec2176c6111f5d058e0188fc90c16181c304816305da3eec7dc8fb11f6a191c23a42ed9f9200c42f9860b0c0e18240b1830d05ee181c7e482ed08ff11ec7f942ed8c0e18241a2847f1f923f3c323835f23d22a5c26682ed1f8511fe7e48fdd1fb63f0432382ec868b17cc4aa430d9f2e3ea47d08f9d1f4a0d142668a9710d245ec8dc88f512aa3e6415488f113f5058e018860b1f5e058c23f830c890f17cc19b4481844211da0b1c47f00621824303860b0be63f247cb8fab1f523e747d2843707d20ecc8f4821b04422a5c79284c700421d0425483dd0146058c5e6447f8062182c7d7803108fe181c7e9445b8892116c1d3447f9f923e6c23d81571f8a11f40f68ff088fb12fc02a447b8c8e086223cc0471d9511d6266820088e710dc1af851323d22c4a237c46f1e550d161a28fa888df3cc47978c1b1e5911ae3248464868b3eac7ce83451f4106e60dc83c088cb012c204445f95f2000a22dc4c70a420962223c13b05a2009c49c80cf0b6a2f1a222c4cd00a510d614184af00050c3e187849a877f2ad44f4417d80260e020b5c3bf142900c60188fc902d612440be843500b63f542228fc71f920b441738fcf1e5210dc02586e2888b3f54324802b076a0e4c794804b06160aca21acf9b02fa00c47e48a951e52012c01382d102760b5c146822d115e3f3c0cf86470d5a3b2c00c838086170c2c7cd42c78d420b1c13d8657189a254a213c64905650c3e8dc837e82fb05ac0be8fd31f920c0c266835f23d22a5c7e7417d9f363f1c0b5849100623f247e9817d00b63f54324830f0002012c2138f28856704441598052884f08bc2828fcf0396109a187c649061d06c6141843482fb06c47df802b076a33341818fd105060c2c0be4435802e0ec4456430f8dc60d7c2188c5b061e0e22217c43d0dc5109e132837505fe462c3f1441f8a5e14ea204c3b106bd05ae0b58fca87db0a0c0be43cd8d3a486c0078c53189a11e40cf812311fd05ae0b587af00610f1e21c80d50a26131c2908a5e86670d2c566811085c3) (ReplayFast.packedGroup 6 0x21c2968525037d0b3e1338b7313ea0f7c839869d020a17ec08a82f70372443a0e1c14d000a00dc053826716e60e748bd81050e5e0b3c3e1822121320aa453b910f0d2e070a167c58b13ea13ec1d791d70b2e237c43e84392222088432384031362022434184710a4a17120e1c7c30442426415489fb14ee0bfc0e1910e829b00dc0538b730d4a0ebc897814c84cf2dcc167834d04cd0b3e5b989a921160e741d7917b225e024487c869d037243dc2fe82f721e9029e0028037014e3d8c167804d085a0ffc257864700aa3d6c0dc8f90859f0b3c7b1869d009a07fc40e814c859f3d8c0268531088a26a47ae842d095e0b3c02a8f94859f0134186411985420af41678afb040e067a053c005009218cc302881110fa0b7408c82df087214c438080a7080e0ff4257805520ee430c37a90c885bf18cc01b826786c22b0487e4119806e001416e80490c0a21f443682670b1610e420e89f50a621c0405384cb07be101c1fe84710ade432c0828115023206e483b426785ba01242fd826705be1a7417b908f0372440a17bc6070c66237402483af0882088423f834b17320a8426386850d021c3216fc633107e0d8426842678c6620fc02483bb020a1a5c0e1876f00aa0bfc16f8115195e0f7c13e865304ce277216fc605112a12bc62590b485bb18cc40e80490d4a0536191803504f20a8413e912b043612ca053c5310ca1001601b80a716e600147b9814d06063e120a6c3b516e60ab44d48f89061a3d5a002c0a7000a05340e682f705da442a0a6c1a50bf613548504117809a0e02053c117000a041401b80a7193a1abc33a82ff043605340268303009a3d640dc842d05be3e320a6cf711ef63d544af8a731efe206c8bd8486814f06942fd82dd014e3d8208cc39d0fea046429890791cd618ec21684f92469045e01b8005029a127402484d70cea0bb402b81170372431226bc3b5009207fc41f8675193a0bb417f908d10ca27ec87f8cf5220105360a681a50bf6135605382dd8bf6085464e86af17721d3c119868f0cc10536024800910fa0e743fa81ff107e013c33a909f0a621c0464e82ff023604740a690850c76099c4fd842d09f20a042b984d51146200416e436586ca244a268d08f220a1e8488143cb8d2e070a1e1c3b50559001601b8331000a42b485d81098c8e0e02002c0370662001477c8ec1001221f43808efe800b00dc19880051ec63d8429881091ece0f2c7b583c3061a3d421e5c055095e0f2c7b44109876a042415684cf9ea20c347b54005806e0cc4004887d099e001438084d100ae4324186907689a30cc4004887d000a1c043528109064600d413c82a104fa2884861400587a620fc082800520e213440dc90b289a30ed434b81c319ea0bfc4fd90b4800b042400290ae899f427c4d4906f085a12bc02a830d214d1316150827d15910fd632383f489672c8c1e04005839e0012243c3b50d2e070c65d82ff0c1a27ec7c043ad867e09f41d643cb8c8e064a002c005054200d21d6c3231839015e02b8054866301340248b02806f174401b40cf99820eb201bc037019e406a01bc12f006d07b60e6801716c500de2e88037019e3f2a09ac28300c1033e258812f019e3e6c09780cf1d9604d400c80cf135207b47e6865b10da233c1cb8fcf07ca143433587e083db0edc7df8ae7090d04d619880cf026a12cc7e34135819e0cc400c813507960cc466a842103d90f2e1e58fd91fba0aa45054135826a3f1a243c6c31fa50f2e4d48fc08663033c0978f291d96010c1a28fce825f155c5848327151e04bc32e815b105d033e25880ce81f30aa41e540cf8b0a121c01b8ed1019e008419880450b2e0d345518adf098e0a8407c80f702c203fc25fcc53033e15c45a54487819e121c0098d40890f033c1988037090e12cc80b4487806e408401b84871da112ce3068af4819f12c42c2803708e6033c0ff881d203e3cdc1d487d9117a110411083c98ca600e404340cf89620cc401b90171da2161401b8f37203e04141e482a105524084014869d0c1a033a239c04500923aea198c03713524022171c9e904eb316c8f484cd0ed504d63048af4806f12c401b4117a0ea0bb47a84037826a00dc2e88efa806f00dc2598135076e0b8c13a83b7022e3c0c2398efd039e2b0432d87cf119e2a8c8a384c907ca010460f880d0c4a1b54198447387760edc239427593523baa08bc241131a13341548905108234fc62d8116826b09d42e8804500320c0c85c8045003204d425f82410ba20edc2fd8c7f217d12fe2e89072826b0064352832314b248040fe821b069a207409a4275808a00642124135a2560a8413a827d026906e61a6883f050606e443244b393520edc2598f511d820064022830304823d9c3618f6c896712cc25f8efd0b0a0bb225fc01907a62b040248345218512ce4d483e71dd600dc2c283bb076e0ddc78184738e5a31fa1f3c01907a6260a14ec34d10210986607827d067d00de2588036847b0d240fb41ed95ea182430685f311f2115466a80250af2344c04f849304c2298c5de4037806e07b466a84e708aa1284082823d0b0d098632e875103f108f601285db0af2027c62984e1020215c41eb80f705d614543b141ed83da00dc105c4a101c107b601b89a903da1614416820b047a18346838425008a299a11ec261008a3afc76381cd0479)) (q (ReplayFast.packedGroup 6 0x11b67a580911e75099e6af826688b73fe400c8ede819b005476f40a7876a029c0664383802e4022122c0171ff1076e00b8f3683670c1c1c1412b90f609ca08bc3b50c12486a066c407019a04ac04881b31e82191c1fd80eb022e09120d9c12b02ae04ac0ed860d0365076e066812b0122402481080cd055204ac048804b03b6407a095c12b0d4e0fec3d986a709d600a44648c3707bf0ff45e6432b87f611ba095c12b060b13ac1d3412b82563d44236812b8256183430480cd060a0cac1ef84711e8a3d047a18f4707ea0aa422d4471a3c21ea406681cf030e0a0c5c38f9486573e3c79f8f8d130e0caa182c60d08e20c140f183f58c8e192481d43058096073c1fa83810c92448c182912088e318244c381e2825704ac34f81b488db2f240f143df8d8a0e5c3248f92825704ac06681a507f60ed42758029111a04fc3ab881f10a2118466b80b90b6a475407982ef05a60e341c8877719a6197c330846d100504ae06681a507f6207c218812b02c601341ef8bc90a2614d483e43df819a207c1fd84eb027e11842da91d5005203cc07d82a108621d5c1ef847108de0e141838f6e88e301340ed83bd10fa069c22181cd207511be3248b9688bb1a9c3d940038506000a216c61103650b7e29a8443060e21e48bd890d0d7d033621680cd05bd116e3bd83f085bf0fec30882df103d10b6216845d08de116c1c0446f87f603ac46d445d8302414a22dc6471e9910b610281e31e91109682c83e920a503360668407803e16e2066c6150716033217cc13f11c1036617c80d8880720243c043cd8c160f321ffc6090c710c96116832487fb16943d543d18d3e26721e5c60707a10a1e307828682f31a840bc409182fe02421bcc283017f0dd405f816c8607049c0f241d794520fa2087c04b0371033618180cd0c120fec2758029036a498c09f81d70d3e10c4095885108c2125c05c85b523aa03cc07f82a1123e030c169836b021e40fc1bc9007050641b21aac1b920a90816324864720d5033630483fb019a125c2759263086208141aa91d505420de47b7435589d6498c21881d700560fec10291d505420d54811844310fa0ef48044355809a0d541bcc44310f2459c8bd8b4f06c70fa483b4361869a0fa21aad07d067706c486840cd87f600ac1dc80110c1213ac931813f08c221440ae8129019a02e2181c30320a2184451543038c120d5216fc4eb027e00a4133c4610b9631f2095c74b0d3e13ac304813f103e00a44288461017205748ea80f305de030c169836b0255080602685310221024600b8201012200dc16f90ae8403001410083b9067600dc031800504ce08041dc837906050806100803704ce42b21a2c04707010cee2aa81c31765080600b820105bf099c048847b2185099e01b8266840300140488037034a42bc0e78201213e0b7c1818063008a3be441d81e907e60f944dc4201812200dc8578005072a080477c4267860623b40268062840300dc476836300c5024613380908387451c066926c826b191c1004091802e024208ac3b9228d024601b806301220cec4d49071039a0ee42fd847d18fe42cc41990b48123070c09a803700c626a48569073009a06e41a690bd103a20fc04890bf215a045485d83df086e34220e1c03700c6070c19dc04d055b0d344c141c3826a00dc30a8005038642b484f83b90d4607340128609132613a485a883315d617e20e1c135006e26a40e1908a826b005c09a803706c2018a09ac2ad068a00dc0318425008a3be4357833b043604d4859433b87760cec02a8c85216a204c08a43ad850611ba156c345006e018c002909f076a0ab485981b906f3011441d8ef886c701142124345802e00dc031834506c301342124345935241c219fc04b00863be2186c0ff033d0bde00d8739197a0bdc2908379236a25bc2578a0e85ef036c596873885db052467342df91da42ba16ec521022109ae19387371a562a3a12ec76f0d2e0c9c39b825d0eb209ac3c942cf864e1cdc54785130496148467f426b8d2e1dbc13540eb877215545c188cb064e03ac0084005806e001403182678e6e2a3c10d81fd18790986298804d02eb10dc0ba4095809a042201ac43708b9001601a8095000a099c02682cf04c2133a167c04d0759099e04a80371ec5098622d8f68837f10dc3238332806b02540028037006a1a8c1dc810500522324275854b0952452c09840359ee206fc01a8f52837f013419f8283037d00d600b81cd006906fe23e8f76812b005c04a40358ece131401a4095800a098404a8049001221b401b8345037e239c26383a7067e0a0c864409584c201240028095068a099c1d7912f039a2e1c1a68811059e1b54471847d223d0b3e471911884cf01241d7912f039a2e1c1a2834d102243a487686d506c643aa04ac2610092001430a82670c120252133c3af225e07345c383450c2a129404ac095067e0a0c561426180920ebc89781cd068a06b4150826120ed070e1c5907e837f0d14858414da3c221040484005802e0012053c013154100160828037000a029c5b981bf1ef205347ab839d22f6070c7c3859710da36c46da84370c8e100c54b8d09022213ec238852d0a4a134a0e1c9fb055229dc17f83cb1f1106fe4d481c3000a00dc053826716e60b3c4fa858b09f60ebc8eb859711be21f421c82ed2216088432389b10cfe) (q (ReplayFast.packedGroup 6 0x143202cc65900b20872114c3e50e7504fe09f802b004a10240258f48827f04fc2048047076a078e95c8ede827f1024023804b00ca18341da8163045e14141738a7f0542094c65b83848257183438d84f305a218ba032c02900ca024409590d30c92005c1da8381008e04fa0b1d2b91d8104ae03282a90122073c1744065805206cc12f824500ca1824051800303c641641b8864903e63d24324860907f61b2c1af816318b604ac06f41f3809603d607a811083c7091405183c320aa0a0c0f181eb8c8e414a0f1c60907f61b2c1cb81630f52077e67c8a8e838b089c1168bc506b6067a0d9c0650c1206cc3238393038906ce03280a3002e182401583ed03be0fec365835f02c628a45958bc5189a3dbc7b481b31ed9077e4e583c303c63daa09fd2b91e05019609f905720a2091400183b520a6191c33686c5082e28a43d490551e9228540fe8aef03f207dc17f822900ca41641b8826483ab01340ff413f953a161459580a3027e191c0e2cf690056184402581b10c8e073c66690c8827f00ac30883fb07761b2c1af8397027e316c51487a91ece285406481fd098e2a3c06f8f6e8147000c80d8003217611ec05141b38736071411681df033d0656023808505da0442051c003209e406c3088195014611920cac3931ec906461088fc482fb060483b413f806208441a9412b898e0cd2093c2111fc902f62b881fa817308447e740a38006191c85d40958096011c762407d971a4412032cc83243d017e0cf822d0595001632486472225000e002802509d6017c61b800308aa335403283d6800713ac02f8c37000a00941da812b00be13ac61b81eb0006001401283de80bf13ac002802500be11543158cd500fa0f5a02fc05f014602547e4405f89d600143c2805f0c220e240c8813f08b214741814095800a009414280a320e2001401283d10146025400190b7216a42c432281b2812b028c05c8095208502e618280a30006025483282691ffa02e483040a38006001401284eb07f6028c0f58c3707be13ac0518c37000a00941da812a8147049c0d2817d00bf001401283d109d60ed40ac91470f0a34a417782d307220dcc1b580a311ca017c22880bc82fb06541fd82730006001401283b5039e01340be8010839f192432390cc825705645b3412787f613ac09386a7045607ac61b874b000a13ac01283d1000609a4182905920a6415c82a83fd20a21dec1f881f31799049e09583fb0006001401283d109d60754134905920a6415c81f830520aa073c8288609105a04fc40f87070862049c43d8fae839f1dec1b383f123e20a846948faf060e073a0eac23b03a90cd63c28d2905de329c169412b800a13ac1fd8003012a09a401283d120b2414c82b903f066a4144304882d103e1764218812702550cd67fc8417042f0e9c82a41f3854234a20eac4eb000a00943088389032231f422c85d319b214743c288c2812b2cac0024003800a00941e884eb076a1a8c1c581d5170607cc0018fc90022004c4d490b5209a42bc838809120322f0c77c804506c9000e0028025076a465c1da8005004a13ac1e8838b0d4607cc25484af13520cd400180910022004c5c181d504e6025480f4003a07e414c82b905520a2191c0018216866b001401284eb0d4612a455c853f111a12e419a85d907ae122c2428c088287013423c412d828604b21bbc1d1016d0db61fa8c0685fb3b44023901884d3081482f864520c9099e82c864520a5085e8cb8ff883ab001422a8adc839f1dec61d41bb808a0e020dac1f703f20db410b86c08267010c1c04005880e0012064c02b0c22099c1c440c787620fa205cc30702d9029e2a98106800b001435380a70f66031a053c0a72032029c85880050d4e232429084eb04561d2c0dd80c9014e02e47c0846d1e963e0c7bd82650c8a09a205cc0050d4e1ecc0028ce323aa0a84275822b014e413404883d5216d001605388eb000a02e40ea8f548173001447580a70172075484740b9817223ac0da8659026506d605c80c791d604cc2f980c681730014475800b014e403405c86090c2242340da9043039e425409cc2210c8a02da063c6210a92002c063400591d6002c002813905fa17cc32c86210a92031e27580c685fb23ac00281330273029c8584005800a23ac0ea80a71ec50016475800502720bf42e8856300260eec1bb903d0c8a04cc1cb8659077a0dea1bbc5d100260aa41ea81330cb20ddc7d542fd85fa158c216900485fb1184322834f11aa11fc09986590c420bf47cb447f801618441cd8af3074111862e8842d200d04e60539018800b23ac2b1800b027200140ea8460818f031c25444618442029c230864507aa02dc15481cf172602e2230c0a7216d02e627583b5027e207c2308851017104e647581d502710bf6290830704c907562e8800b09d604cc2f986590c4212a42a481310a320bf42c681d5090a0f5a216c6110265100e1cd842d074104ce00584eb027e1d5c40f84530806154c099858c8273029c09c904c885b086c21883b2836b13ac475800b0d462e0c55c84a90a96031e0638130827323ac00580a7076a0eec3088139113206d409f881f08fe118405cc0b90b6a2d9a09cc0a70c2223ac009842d0c8a07141ba81cb2316061c1418139216510b6053842d216d11fe30884a30712357c428447195360e5a237c5530891) (ReplayFast.packedGroup 6 0x17cc3d9425b864224cc2f98af484ab0b74135423b805618441f7825b19a508e632c83928457111c76c41c3888e3d120c7c0a3205d05ce012845511f20ff412a41479da20f4c79b413385a20982092c159031d03de0158611115e138415c80f6822b086c083c431033103a6021836081a314bc0f940c18476318204bd01f018626a401980c30182041c04b80d107f61a9c1dc8239204603a4139853503b609141ac902081d3004c1908e03002203a465e858481a30fec35382c520460d747018cdf01a209ca04bc0c31352025a083c1150183030c4d480c081a31cc426388fc8183025c1fd80332046030413989c102e50306019845d0185025e0608125012e40d40a38f3b1ffa088401980c3047204ca04bc0330186034417f81070a42049406082392046408479b8ff905da025c4854125824a40620a7c3b9228e0c840ac81c2824b030c11580328183053c80c80330186041c1d280d1024a112c0608324829f0434061c0c3203d04560098115006504ce1d9903281b7013429a8174818700cc06181330ba2406432380db09123cda099c0c30066053c80c90230c8a004c00083b90266036c1e38f368267451c00881331e6d053e0098cd101b63cdc099814f04a616120a7c3cb0c0224ac2c24133a0464024810814f004e3fe206dc0130229030e01980c30ba2406421b864701d63e6c0268332818704cc06190230066191c06d83731e6d036e01981330186191c21b83fb01b60ce417e40c38266408c06181811e6d030e0619008831f063c49781bb890615e2061c3fb086e408443d8f9b004200cc32383b901864ae417e40c38696044426385210f0a49b406184a6826740641dd81bb20463cdc322882102663b420ddc033204619140a08f9b051a094c0dd8ed0851b0ee434c8c570c4214f42a4837104390a1e307845e850b18144c641678436059a0cbc21b032d098630780270ee203dc45782b484b3313402f41d188e6209476441c5842a10a4357834910ad06de0e2819786b6182c16583ab0bc104de626819e8233314c010873702b21f142b840e796b61c12019c033203d00ee02680e6806700ec80d9009026e046479b9019086e26a48118c1b0a5e40844d886a1058e0b2443a887d1c063fe489d912f042222f43f080330c09046680c8647086e26a48118c1b0a5e408401086a105921e5470182ff042223f408c8200826f00ec80489a9204619141dd81371e6e11040cb8ff903a2088430a81b706a5065e4d49023004e0a1c66883530026086c0c68196826f00ec80489a9204619141db83bb228e0084009813703a218540a98197036f29a46104197a046406c7cd8533076e4ae41694153864205640c68c67055e15c209bc1e1032e08bc16285f303ee112c17282768233269c3da4113898e05243b8410d8fca08bc1c9829108960bcc0db409d83c20b143d9818d1a62009c52685f30059017e1ad860b00bd01ae00a8ed2807701ac01d901b203210dc323809d1e6e012c08990230232084438082010a62043407341199e6e012c39b821b100a0bbc76841138096191c21b901b0a5e04dc4d88111021b21d489d912f0fc204347fc80331179043609d836504360524377409da03210dc04e810d04c20842086c3270e6e056459c8c670a4215c48ec82bd079d027680c8437204614bc8ec84c7021a407404e8a951ff234a4150850723a22b3a086c607203210dc811852f23b2131c010864701323b44086821104020b7c2fb82aa821b2a547fc81591a52319c08c409d8422013420d4099808e005408840818ba6172c2ac403b80d60edc01d8037025e09647fc8f9b0bda2a7c1688153004e3cdc1468cd10092004c1b5862d021900ee035902300763cdc2208645076e02647fc8221050a407430380dd2436044c04040999e6e11041dd813b04362084040c1991da100ee0358a9500420edc12f80810862113c41184570f2200ec30380dd24361c2c089857901fe0404472858703ca24642b8857f0426023201dcff9077640740f4852907e62de401d83e517d62f7a040c0210826480c5f684210af2020404f8099013908a61c6839904660d0a0ccc04305dd051e21b84411e7501ae1bb901b060a40841149019086e191c2de8f9b064e1cdc10d806b1ff2009c3f28f370332162c0a3852100261de4920875e845300dc0978ff91f36009c668801304523cdc024836a845300dc7fc802719a2004c0978f9b13964074114804509623b421c4c4370c8e08021bbd0232042406c60d837720310dee29983070b9d0dde13a83e884b300dc6638ff881cf14c412c40b5853e0e9c07380b486e7012c1e3414f96ee053c176437189721db219cc3b910750226674808883872e2c19c41418772154c0e1926d092a129c0a0866886d711041a54365898e1dc41824353860a059c8104305a036133481040db8d3e0444196834a8177036c50782f501750c0e15089a685df00540528817075d077603981dc85db110424042e988822e3a173c3211939094e1298c9c85a73b4481080450889094e5f684290d5e36bc10a85110119074680e901f202e3fe4129835f23d2141c2188bed1f3607447684285872e47843eb8f3684a73fe4804901d031a086c1bb423b975602020e8c045002a0742115c1070a7a152410e86a70f1d08760398587082507460e883e50b2e342439388cf0ce6)))) (q (q (ReplayFast.packedGroup 6 0x5740158611211e2f24068415d97f2031a09fc12500561844775907700860e6c1d080a50c8a086c2188b4106cd04de00c907d022b006408a813702ba3e4c7be8649027e058a0aec15d02c7000c0518f7882bb3dbc322813f80560ed47b181db0a5e058c02382b2826f3da400b8f6f0c2200ac32283ed1ed6100c22f8f6c825b0c1c2998ceb026e34fa095c04b0a5e109a08ac115025600ac308800300320ad40968017027e42c4297864903e504fe0158611076a42dc0d9804b01ba0cea096c12b003204b401583b5027e031a096c02b0c220ed485b81b3009606c46ab90d0822b04ac00c812d0229033e0e980ce822b433485881a5022904b601583b5002e04b43228381027f4ae419f412d830242da095c12b003204b4015861107360e8410d82c30862066467d8efe826f0c0c08e4107820e0e82096c0fb025a184401583a108620e6c161821b07660a4c67d8f02825b184401583a107360b0c67d8f04819f010c067412b803204aa07dc611005603ea095c12b0736086c308802b074210c40cc81251dfd04ae00b839b0436184401583a108620664092802b0c223c14095864507d904ae0158611076a05447828f011846100c78141259256180412940f7978a177c07b819e822b192409f40fb873604541d040d38c1e32ea067c0a5019d03260d890c8815f060484c4019803241bc00c8f51015e000c83940af815e0f3405783c301f600ac06481910e6e2a3c193822d044e0d6c416805f0d661ca40968351092605740f287590bde0ffa064c0490706002443e90710e0241da057c00320e6333407d8383015e03242638125032220146268bf920120a7406941258092002444a88e920e1034e06484ef09be08ec1da8cc70d3a314c091879f039618b40c2912903fa07e43a686651af631e461540af81f602bc0c890090e6e08b40158a8f03fa089c1c183b525722fe45e2819f05721e7c0e5818507622042057d0090706012406480af098e0e8a057d08d2122424c84783b102ee0e02044c0450371006600c90171e6e000c07d818f076a00ac07d92b90b0a02bc39b83270436406480f804b07521f6429d843d0a420222057c58504624064166901e805b182c0f34019815e006401683b500564ae476085850256019477c84a1073604bc5df8ecb037a01240dc8f00805b42847b08ef7002e006c013802d19a23f1c84f82cd214900b601392b90bea1ab400d8737151e04f41168227005a0c3406940e398a604da00cc1250032184410e84a1073604bc5df822d044e038a10ec02b0c223d8c02181b1199a42ca07dc4a1073604bc5df80fa837b31b41cd8227045a184401583a1118a0be40cf84e106261dcc2a08c7081f70e6c113822d0c22038e46280e2803300647b0909f00860edc0978027014a0ec41d781b910221f348538c6d0d2e428c0e98a15007a07f407d81f7122e06f416b419598a60962092c1250e860192095c2930255049605783fb003204947b0416b8e4205aa092d0a1214a191c21e82cd00c60c9c0ca40af815e049400183b90ba2251c78341ef81d617440314125815e013c00180eb0ba2018c19881250c16435423e82e121b104962e886a3004e000c1dc891703624362061c0031ec242a485290a30c8e1a242908449095610d485340af815e000c7b090a5002e14ec0dc8410815f000c025804d01d63caa011c12503de00cc00189cb045e07dc0fe8023015e402c84290830c8e103c50a40af8186008c0f78125045e07dc0fe89cb059641da011c1ef024a0b4c1fd8033045e07dc0fe83b9251e004c0fd82ff0006008c80b80af04390b4e0f78125018600cc1dc928f002608bc0fd82ff03ee07f41d680af05a6191c86442cb886e23dc83a4239886e191c00b833283df07bc838803303de049411c822f03f602bc0fb82ff03fa0ee49478013075a42ca11cc03303de000c16341ef8066174411c81ee858f030c8124033965600ca15ac0a321590a6614e8a14825b151c18a812c807743dc323910e806700ec01982cb045e4804163928f002602bc839822f03ee07f43f282ff075a42f201dc03b045e0b2c90082c703ee07f43f282ff152a4a3c05780130532421c81583ad21e10a661179201058e4a3c00980af03ee07f43f282ff152a025c83d83ad219d00ee165803b053208bc90082c703ee07f43f282ff00464a3c00980af202e41bc10ec3ad043a0ad214cc22f05964804163928f0026077401d906f045e07dc0fe87e505fe405c1d690a6843b436432390ea815f08bc3f2831d097e02bc1c985f3153e05aa01dc2cb099a0874117920100761cdc03182c7251e004c838853104db0134029403b858e4a3c117873700c6004c04b87e5063a12fc05783930be607dc0fe82ff153e272c01d816b853209b201dc3ad02d643fc01d9116843b0b2c2668097043a08bc90081f703fa272c0b59074843b0b2c0ee87e5045e0b1c9478013099a025c0fb81fd05fe0eb44e5822f03ee07f40b590c483bb015426084c303ba0872169c22f00461f940fb82ff03fa0ad20d9c1a5216e06cc83e42cb821a049609281ee859308447fa4125858e008c95c8124800b001487d864521e900ce0199026858f17d41c942b586ea0e148c582a1185a0612057c2fb05e202ba0f7c22f004607ec1c983430c160ca41c7839103de1642155c843069d080621e8200851b) (q (ReplayFast.packedGroup 6 0x216203cc04307761104322805f10423c7a02fc04303a60f9404287e103fa218c43488c703f21f2c8c5889122f60b5417f803f00821da431186251a7e05bc054850b05021e741018829104e48ec92582a70e31015e1db805701ba017c86086452175017e004898d21961914869405780120edc1dd80571042180461180c30882442c03d8f1880af00241db86ab131a015c5618c23223a191488c400d803200c4006802a8077074c1f2803f00f21f82006c12f001a017c2fe8a8f0e6e07f410d803a801b04bc006805f80862a3c0fe808500be0f3412e405f80be43f2042c8f7142a074c1f2807911dd017e54781fd088223dc4028f0e801b04bc0064057875e44ec2f588cd00ad00362f588110d2e0eec547873703fa086c1e0818504fa072c01d860b001a1b4c291825c807717ac4088185077600ec14c80ac80770ebc8eb83c88063017c01d803100563dac04a83790c92191c0428f92812b3dfc0428f8305063df432280be810b04140f7405f80be043c00c805f005600ec025810503de042451491210c9227a202fc05f010a06e4021802b007600c407580751e21021602f81b9008600ec018802b01d602540b6835f05fe327404240958c8a01d478a405f806242ca01dc03100763d8c7b5805f1f0e191c084816d1162025202fc019006200ec7b58f631ed20a0c0d2864706ea08dc0b6918b06ae06240c3823f065e0b640848475008e0ac4426882b040500ee00c8031005600ec087804b0212432201dc03b2166017c85681a521620a0c0648811107e2292064c28323d20ba485b864513f205b411b918b06ae0c040c48187047e0b6415888471cae3964368405f819242c48f484410fc20f9485786ad064e294402f403b80760cfc2f580c921620e04067c645216d0326141881103bd021619f834c807700ec5478213010900ee5e28c4d010a012c21c8a29075e1bcc89d80c9083a00ec09d821b045a06640cf835b1e3900ee1d7913b0076447a064cb7106bd0216789807b04b243fa018c02b00620212057c2e31ed902160978f6b160e3dbc0428f68806302bc064825300622c1c0dc8043010a3bfa018c0311e09032600c802b04a63c045e2807b04b24312057c12f0055021632283968063010c0dc402b802e00c47df802b00623d42015c085003200c4057860510fa0324015907d0872012437986ff20e903268478049021241c2057c031003241cc83b838920e102160428031003218cc2e8836320f9021600c803120e61814436804907762084775907708820ba41b58085022641ea03dc3e5019d015e1f281d3168e0f9431283f7034d00c601380170032015c018807b1e52010c1dd88211d9500c60d2806300623f2413982110616049c79781af1fe901ee03d80c916de0e0203dcfcf015e11040dc86f31faa3f346368fd080af015c03d8049009a3d8a03dc01900ae011402483bb10423b0202bc01900ae01ec069860510fa00ac05790b080f7015c00c807b01a70d847b4407b8c0a06e4436807b015e43241d3802d098e46cc861407b8bd620fc03d827f0372069405790bb060e17ac41f8d3f073a1fd4302889519ba14cc675898d0992046c08e857302960ac4427889b096d02be2f583e880af015c7b78057015e00640698f6904723d8a069cf691ec60e247b24057815e006402b90cd0bd619b485b405781a606e402b847d2191015e0dc90c92176015c85840d380320dac26381b901a60e9c0df90b281a717ac069866d2159034e1b584c70c0a21f4436803505d242d4629813280770e04323803b05d2441a057c019015e3dbc064c5d1076e00240dc8f6b01a63d944c68f6c815f006405790cd037218141b584c701920e9c86840c9888206e43798ac3076e43448608c23131a434a057c5d1015e183c30580c90c0a42ec4c690ca8193181422080c38de6431c4c690b8815f02bc1db8cbb019102be0dc8441032a0edc65d86f3218900ae21c8442803302bc80b80af0006030c8078019202a03dc806852f0c923cd4015861103e6005403a8ece81ef02bc0618f350056336c07d8ece8187006403a80c3015e0064015861101ee028c1fa852f0b0a07cc79b40f7818602bc095858501ee40c479d80e981d23b4a07bc39b044e08b4308802b01ee0e82095c0c3000602bc01581d1025a063c79d806b04620ef41a6812a825b00ac308800307360e8410d8431025a3cf47a08f250a660c1c0bd81c2825b184401583a108620e6c10d800301f63b5c76a8ec90a660c1c0bd822a818702bc00c9022815f02bc061906e81a3011c0dc40c3815e3d8409b846b026e03440578019009604b42f9860f0c16030a096c0170772315c0dc90f281a3006405780d1025a04dc00b813f03ae438209fc017083e429209bc019015e0344096813700eb006c6268215193a25f40a28074826f3c1c021801706c2435a096d0dd002e0604877412b8752225441f87f302590346057882101a104560138cda81a302bc00c90ab095a3bdc0218361214902be08a8f51015e04dc08a800301a2422c00b800303ae4262068c137015e045400b812b20e102be057802b0c220e6c1d082c319f502be09b80af022a00ac308839b0742086c21880d103323bc2068c61100560e84218839b0436100c14981991de502be09b8115000604fc068908b002e02ba068c019022a04dc09f8a9d002e) (ReplayFast.packedGroup 6 0x5fc22d804106a901d62e9812f11f214841af819318b612bc24d84c702021d8c03a826e801b02cc097800d03ba05fc22d808880bf05fc0118071018e414c059800d2096416482b84cd06f63ebc06081590862059c02f40f7818205642188d2500bd0036006905b05c641a2006c17f08b60034078c0f11dbd00368259057001a3d22063c17f004602cc03880c708aa23e4290905920a6415c3bd83db060e03047d740c782fe008c0598edf02fe008c03880c71e9a010c20440c782fe008c06380f180863d22063c17f0046031c82c407182fe008c038903e81671abc2148bed0586215a038c17f004601c413385d1209d01c60bf80230166006c25882150d5e10a45f6849f00e206d2059c0b302fe008c0bf845b04ce04bc07881dd01133b7c7d7808920a903c68258faf20ae0a147a440b382fe008c81f817f004602cc074c7c9038902ce05980f10df605fc0118edf1f5e011408b820b061203a2078c17f0046099a073c455018102ce0bf80230166099a070ca611dd102ce0bf8023025e3ebc0bf80230be617bc1db921f15ea02cc07384a1105a0382074c17f0046039e82a82e120a102ce02283688117022c05983190251038e1938b3904d5036602083808183104c21080c081ab127c2f4810b03ed034e676820d0bde17fc131819a8193007c14a80d9034103162b8819f02c2017a061cc330d2630942ea82711925017e4b981bb11c90106020805f1d8102fe00f8cd0815f007c25a40ad82b2008407840a982b632f204ec047076102560238630810b000c0b9407d8006063a031c063059101d6011891e80cb05fc032404f8036283a025c097205100ce0178ffe800b05fc002402380460062017c0330031002679b800900fa406a004c00900323fe2004c097202e012c01b8009203e013c03190190c8e00bc100404f856e0972025c02f00320024027804b203e0214110809d0c8a02a403580ad0c1201d404a40ad815a02bc2188029074102be11080af029a237c23b40af83323b6203ac35f01f201d2056c2211d9e00a408340a9856e002204ed01500d63b6c0218199048210c449c903c812b1f7409c4085a06a01ac074404b8096407c2179022809f0a7c150902307aa407a017c06b0b09002604b804f006e0024812804b2052088421e8085012a3e74380887523ae44bc0174095812e00240279029006e409421e86470032012c16740858012025c0278037204a40a421e86470096006410082551f39002602780372032013c01b804b00d61614004887d010a018c380901e810b006413585211362407a035c01b11d5013e03590230c92012c02785850701013e027806b204619241af8c5b0096123c371843308761b2406f856f09f237e46fa887e805f021c01788bc80d7025c0429025076a0db41af87bf00d502168118253203e19141af8585028d01ae769806b07a501f6001807b812e405a03ac3d31db10166324803880af031419e40198032027401382c503c2015c2f9893304ee01640fb82e50381015e16280270392071c16b88af03c2015a02fc0451e5101661628027064a0bd416b4057864a21ca00cc019000a025a01dc32b0075010602480431d9500c65e48030805707541af4005802e00147a8800502fa00ac020800500320eec838907700ae353c220849908c622fc493907518ce0962020c0050056015c00c907320ee11041af91e9078a2e3c263804120f5015e83890770c8a04bc83e404185a22f141304031a11e191484a400d899a0daa002c00d000a00c401580190082223c7b7864906be47a42008f68808301047b28f691ede0dbc60d81351ece3db4263860b0e3a1a54536404180820dfc8dc8f65151e1cdc193838105ee011c76040418c8e3da2006c031001a00ac002846f1ec500ee7c186451ef9003600680051ed100360068005006200ec1438f628077001400c803b1ec602bc7b2403b800a003e3228f6e801b00c4015873704ba08b434b860102d6038a002c03100560064002800f001900e621c804b077e0cb4289402d826a0cb40ba400f911e012c21c86990b16131c1ee8521039e0442006c031000a00ac00c800d0d32003c22080592161003e007869900b200e4355802d00be43f201cc653005a0f94857400f93a20352006c699111e016485b4005800a0064015800d009604241c086492199003602583af23ae28a44088439151e1cdc0fe821b030a021c01c89f4800b0064018802b001a01048568005001e42d41c0803b0d2a183c857871d216e42c406a84c714d9003e1af91e905d242c2002c6ab000a18045e28c4d00ae183c34a8c230246003c0e4822d033e1c84073870880af01f402b804300e901e63228f1080eb01d477c4057899a1cec31d836b06960df41f183e10ace3a34747843f246900ee1af91e90f9e00ea020c031003201041db838100f201ec06e90bf218242ec220805680f70d7c8f487cf007642e203cc043076e01e406e835f04ea0454781407980860edc355835f23d21f3c13a803b218e308c08a8ae480af065c1d94041805606dc00c802b0062015c02186ab077601e403d804110423c6203dc8211e350106021808503fa231c0fc82d5008201ec30786950e420aea03dc1251e4101060fe81f905fe0f940e98275131a133415f883f119a1f4453787db0f361c5c69f862300820a0415380fd0486))) (q (ReplayFast.packedGroup 6 0x640449052803300c400c8b3100e900660078031004e01d4064801f16ea178c2b5820f0032030c0d140318c0625d401140198ad60a6c06c822d03e9003603c80450559002e00584b5006202cc007858500aa024c005c00d001600ec018804b021a003c04282291482010c05980190b0e24640f28d7702421fac01e820900ae05940cf822301fe035a02bcca7062e015c0fd400d801600ec018804b001e021452080030086180434d816916f2003400c85868077003c01880130075015608680708077043402c8267080e00ea021c01300620434007804300aa0214038c267007601667ea86451f9d00ee01d82ad016601640228a471e1901660598097055a01144f24055801e004c02180090166001402082ac8097114c41a4043801602fa006c4151922003201ec1f7011a104a018c0df135200c4002803d041e3fe201ec031076e07e414580548063003c03a802701ba083c15c893b03ee08bc16b401982021384098400f806204bc02c800f03fa010c00b81851022085400c8645007a0f4c77f403d803219140258f688033012c7b7800f04122f140188059003207f40218017030a203489781ab043607ec18d819f05aa1f3410a83fb0442192c3f3803d1e4501867a480a51dbd016602181cd0033101c00c8266809700c4021800f03fa2f1410a820902a6151406280c100e6040c05682a103da0012021c031080e003c004812f042a030422a803b81f619140254031801e08240188043039a07f4501880d225e06ac10d82150222024401d8089117a42c2021c00f041208545e28031080e006400480c502220db404a80e3043626a408c807d0a420a8415e912b066a2cec40e403f9ffa191c80040318062101c00c886b04d100c6203801904d2101c00c80d1080e006432380a28033008c04d8018801f2a3c69881f703f20bfc18d8031001d00f6052803d0a1200fa018c39f0436101c03a82330062010c02c8545016603040398455020603ec05682a12336001202cc40700ea0162021c031080e01d4322804300b309a407f883d0159010e0ac8021080e01d42a280b3018201cc07e843108aa040c02580f3015a073426384e3054201fc8ca90ec80630564010840700ea00c46088c150a8a02cc06081cd00e610c422a81ab0206206407980ad22ea131c27182a100fe421c84480f72109003e0fc831b03ee086c6988a8f080e01d45e28571033e00241268251049e0164059800f1822260c0e6821f00c201c43228ef500860294043866b151901c60388ef080c33d6c3228f5e801f101c03a8bc503ee2a3c698821b0ae200240fc831b033e0164059823505fe038403083e7001e3da2070cd31000901860708061039a0a0413f81ab102a206c8c5917b1406080c41581150c8a363c6c58112822b35fc6c081138f760a9469f405984d200ec4c1808900e2016403cc0791e290446630894b063d043e3d680dc8107020c0a48c66821b01d4084c56b041e180c0fb81f909ea04241a381d9033a0a5c06141098c06083c6138c92820f097c01640fd800a400207dc097205903e612d8084817b03e41488213017903e60fb818303f103be14881fb00d209e2075c0dd03b203ba06ec56b01b9028e051900081bf101c01b40dd8b860366189884881a300147fe40c78c8e0344063900081a300bc0ab8022818f26a4051c0910009025604b8c6e80eb008c086801880bf01d4397808900be101c1fd80910012333c009839505fa0e02044c1cf0c8e101c048901e80eb0244032c407012d017e2039017012242aa02ac037064600147fc405184be0012006c98b082900160068051152a0012028d03f005b414c0068001076a00b43618051056e0154323904c80ab415420b9050805b0004028801702fe00b400680551e92416420f904c80b3327410a823d120217a44224055802e0adc1da802520aa413495c80d11dbd014600680010c1a02cc57a82b702fe116c0788354805b000c051905c80030004826802d001a0edc361904b005a02cc02880b302fe414422d805520aa0a0c2b0405580aa0c243f580590826480c2a7858680b3180412b8171023e3022028c17f08b604bc02881dd01b100b68258001209a099c05983b7001a00b406e817f08b60146238828320a900d60ad8232805b02cc82883970f521f441af817f08b63b7c1f281d3142a18c4028803e8003414c0068001209600b40bf864707f60d7c8b380350c8e0d7c8b3843702fe201439b80e308b6086c2908471055605d420282830d0a011c20c815118123b9a01ac211006a413a016c69d07f605fc0758273009a00b2000d053001a081402c904b20b20d7c21b8c5b069e44ec20d852f0d92037c000804705b6132423887e10ade0a0c3dc4059840a412c82c835f209e1a7c02c904b209e3d2404a83b90042078a006c00d02fe008c81f400d801a05fc011904d02fe008c0f5800d00be01940bf80232099017e0bf802320ae003402f835f02fe008c827904d077201d441d84231e9101d622d83451dbd017e0bf802320a605fc011800d20960d7c8f484cd078a10dc826400d82fe008c81f817f0046003402f8003209d01c602183b080bf05fc0119053001a02cc038817f0046116c827904b1dbe017c7a4804306d606e4263821680bf0e0402281411f5d00360bf8023016601c402f8c53025e0034105830900ea) (q (ReplayFast.packedGroup 6 0x1c20380051f36000c00084072036002400d8065002a0094005860d15ea406417e805f012a14bc8114005880e001c7cd801b00060004203901b001a408400990192012017c81182a90012407c0028af68027000c0068001080e402480d800915ce039c00a400d80060034008c4070041003600f806b003e00444d480f9003a0034020808a801b007c008801d080e26a407c80091a62003400c4011880e004400390188023004400b801f002618240128001080e012c03e91e10172008c1508d2d2255008e5268a0d051215c40c640138006007c1ca8025199e00044d48407034a14a401180310096316c8f08013051a0d041fc81ad01020a840138154802700c400f8ccf0026050c0ff40239352101c00390228023007c0148011000226a400f860d0be6101c14686090b9a1e2c01180890011008e0018001135200ec897803118b617542e6855d08ce007c20381a508a223e402d849b236a131c27c84af00ce1214245848d03d214a404f8be917fa300c2b4821b0cde166c0d44011803e000420381a5002211441ec83eb091a14a401e809e8023000c4d485cd0baa007c01185591abe131c1da8407002202e402d802d003a00aa016ca25003d00ae136805300923d8a008c0110bae0554076802781962932011c44d07410086003901a803f00540038064803b101c2c24019800206945268ca71a621fbc0c64017880e001c0044015880e001c80b400b80361612001c00700ca001c2038003202d001e0138000800b131c0034001880e01d40058005080e00cc00b800b000a101c0198001209a00c402585c91f6a027400e400b80d2005c0bf8001209a005439780190016018a00cc037002b05fc000904d20b214bc00580150032025c046401980024134011843720a500561088fb8801b09f40fe8070800b00048268003001a0014770806d00dd001600a8004801b0004826840720a6003400c827301b626a482c40198d4e00048268039029e3d22006c003080e010a002c04f00030014000800d209d00060068001003e11bc00c80b51f59006600680af000202cc22d80211dba011400180192081008605a801e8003000c010800d00010086057800d007d007e0069055015e3fe4129845b003e015481f401f801a02bc1298edf0046116c0538faf008a0062002c491000a00bc3018491005e0424248810f005d00160578ff9003e00840028d3106420634039804b03fa086c12582a30f5206240a9827d1e92006c15782c100c203c4041819e8043007c81f4005800a021c7d7401f80560014825801f076e004452e80311dbe00840788630803f007c015c0511ff1008e002904a803b006c771400f80ee0022003c02306690016001904f0056001c2909203082a23e421884191e92003c0028ff9003a07dc10d819901d23b7a00ec1fd041a017476f400f8a4226a482c85331f5e34c40c685d7049600d2003c003209e003c0169059000e3fe41228031000a03e47a4818b011d001e5a68cb5003a415417f8007207d00b64d4800514ba3fe2007c02d15ea003a016c5f30c1a415c1248ff9000a26a404890588057000c82783b5209a00ac306905320ae015c7d7828d207e00b43588ff8805701ac015903f020e09247fc402b800600ac826904f0a6202ac4358fae80574134001904f1dbe011c014802b13521092007c0f1001d00f610d803c811b006c76f40738036116a02bc073000a3fe436c805680e714c44258f491352008482c8c1b209601f413285f305fe09e413d82eb01dd015e9059057207e0134298809300e6131c26680570fe6412c150811d0052473a043d04b207e02344d480bd20b2021c0bc9056811b3d24024808d1ff1024649982ff04ca414a047c01b1f5d022e0ff803080db00747fd806d011901be8208a5d005a3fea036c04d00363ec201bcc65006e21ac011806c806f101c01b809100be4062036cc651ff221ac002400f819a003a034c4071ff1013e8268047001d006e027801b00da01a4037802f0b820a6a034c21513a617a424f86af021601a401082eb0ffd01be036813d003603fc0378311033e081c2f480b1047901be07f806d188e29440cf406d863602a2027c01b027a2d7402784bd0976023c045806f00da057c215406d803604f45ae804f097a12ec047808b00de01b465e81290ab607c4050408f842a0352027c01b16ba0b9c52e8339011e013c07283a6811f006c05d402ba2ce316c04780588017002c0154039801600e204bc00b0131025600580f48127002c187408d80161022003c00b000d02260058336810f002c4d0407f80160f6a03ec00b0d9501e6005840a80e7002c1b3407180160e1a02cc00b0819015e0058384803b007414780d280ab0a0c00584708097002c1cb400184be0002021c005007f025c7fd403d801602da01dc00b069d00c6005835e804f002c10c4019801628e2007c00b0701003608680eb00e9002e00c803b0122003c00580271f9200c42038585001900ee007800b004e3f240188019080e1614769804506da02544d483b500fa40340ff8adf04820a84819869d0d86091a00cc019001609a400c800b0076041c01e89a9208500f601d817f018d00ee00c800b080e00fa018c019001629740138031007619d4068403b801600641348031804e01ac52e800b0062033c85840318cea024416340278c8e) (ReplayFast.packedGroup 2 0x4003840700064062000c001080e001c0048005020a037c042807a8007000420380071bf237d400580030062316c8b3804b0ff2003c002805f009a14c403c805911d21e9481184690ade166427c83070b8e01fc112811c8017003420380072011000e0018010800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38304 : (runProg 6 (evenMask 217) (s38304,get4 s38304 0) p38304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h57 h68 h69 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s38304 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7497 u119 119),(R u1 Z4 1)⟩,⟨(R (R Z1117 u21 21) u54 54),Z4511,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1885,Z5410,Z1885,Z1885⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6370,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z320,Z3674,Z7698,Z320⟩,⟨Z1312,Z4780,Z1312,Z1312⟩,⟨(R u112 Z2064 112),Z5669,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2812 u51 51),Z6592,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3864,Z7806,(R u75 (R u74 Z595 74) 75)⟩,⟨Z1473,Z5091,Z1473,Z1473⟩,⟨(R u48 Z2253 48),Z5788,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3045,(R (R Z6998 u34 34) u98 98),Z3045,Z3045⟩⟩,⟨⟨Z904,Z4159,Z904,Z904⟩,⟨(R u32 Z1628 32),Z5274,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R Z6087 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,Z7150,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3510,(R (R Z7529 u34 34) u98 98),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1167,Z4601,Z1167,Z1167⟩,⟨(R u118 Z1953 118),Z5524,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6416,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z350 u69 69),Z3721,(R (R Z7734 u34 34) u98 98),(R Z350 u69 69)⟩,⟨Z1360,Z4848,Z1360,Z1360⟩,⟨Z2115,Z5700,Z2115,Z2115⟩,⟨(R u113 Z2934 113),Z6652,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z648,Z3881,(R Z7850 u119 119),Z648⟩,⟨(R u85 Z1509 85),Z5145,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2295,Z5834,Z2295,Z2295⟩,⟨Z3082,(R Z7032 u119 119),Z3082,Z3082⟩⟩,⟨⟨(R Z933 u81 81),Z4221,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1653 96),Z5312,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6126,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7404,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3561,Z7579,(R u4 (R Z165 u3 3) 4)⟩,⟨(R u32 Z1215 32),Z4688,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1996,Z5565,Z1996,Z1996⟩,⟨Z2679,Z6504,Z2679,Z2679⟩⟩,⟨⟨(R u74 Z497 74),Z3769,(R (R Z7753 u34 34) u98 98),(R u74 Z497 74)⟩,⟨(R u75 Z1398 75),Z4910,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u74 Z2178 74),Z5731,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2985,(R (R Z6891 u34 34) u98 98),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z704 74),Z4003,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1546 96),Z5197,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,Z5865,Z2328,Z2328⟩,⟨Z3121,(R Z7091 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R Z983 u81 81),Z4293,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5360,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2465 48),Z6160,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3333,Z7435,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z285,Z3620,Z7609,Z285⟩,⟨Z1255,Z4739,Z1255,Z1255⟩,⟨(R Z2027 u119 119),Z5586,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6543 u34 34) u98 98),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3826,(R Z7778 u119 119),(R u75 Z545 75)⟩,⟨(R u32 Z1425 32),Z5059,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2224 75),Z5762,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3018,Z6962,Z3018,Z3018⟩⟩,⟨⟨(R u75 Z767 75),Z4045,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1578 32),Z5242,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2346,Z6042,Z2346,Z2346⟩,⟨Z3158,(R (R Z7128 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z1028,Z4395,Z1028,Z1028⟩,⟨(R u4 Z1825 4),Z5383,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u112 Z2484 112),Z6324,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3393,Z7467,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3467,(R (R Z7512 u34 34) u98 98),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4531,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1894,Z5414,Z1894,Z1894⟩,⟨(R u113 Z2604 113),Z6380,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3683,Z7704,(R Z326 u3 3)⟩,⟨(R u74 Z1336 74),Z4789,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2071 112),Z5683,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2864 u54 54),Z6604,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z621,Z3868,Z7817,Z621⟩,⟨(R Z1487 u21 21),Z5104,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2260 48),Z5816,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3049,Z7002,Z3049,Z3049⟩⟩,⟨⟨(R Z908 u50 50),Z4169,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1638 32),Z5287,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),Z6096,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3250,Z7155,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3530,(R Z7535 u119 119),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1177 85),Z4629,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u118 Z1960 118),Z5530,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2661,Z6428,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z359 4),Z3739,(R (R Z7739 u34 34) u98 98),(R u4 Z359 4)⟩,⟨Z1375,Z4862,Z1375,Z1375⟩,⟨(R Z2133 u73 73),Z5706,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2942,Z6672,Z2942,Z2942⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3954,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1515,Z5151,Z1515,Z1515⟩,⟨Z2307,Z5852,Z2307,Z2307⟩,⟨Z3101,(R (R Z7072 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z958 u51 51),Z4236,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1657 96),Z5334,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z6134,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3318,Z7409,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3574,Z7587,(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z4699,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2001,Z5572,Z2001,Z2001⟩,⟨(R u49 Z2698 49),Z6524,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u74 Z501 74),Z3793,(R (R (R Z7763 u34 34) u98 98) u119 119),(R u74 Z501 74)⟩,⟨(R u75 Z1402 75),Z4932,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2191,Z5741,Z2191,Z2191⟩,⟨Z2991,Z6932,Z2991,Z2991⟩⟩,⟨⟨Z724,Z4015,Z724,Z724⟩,⟨(R u96 Z1556 96),Z5211,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,Z5869,Z2332,Z2332⟩,⟨(R Z3131 u57 57),(R (R Z7097 u34 34) u98 98),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z988 u81 81),Z4311,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1797,Z5368,Z1797,Z1797⟩,⟨(R u112 Z2472 112),Z6168,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3341,(R (R Z7445 u34 34) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z292,Z3647,(R Z7628 u119 119),Z292⟩,⟨(R (R Z1280 u9 9) u57 57),Z4757,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),Z5628,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2789,(R (R (R Z6556 u34 34) u98 98) u119 119),Z2789,Z2789⟩⟩,⟨⟨(R u75 Z555 75),Z3830,(R Z7783 u119 119),(R u75 Z555 75)⟩,⟨(R u32 Z1432 32),Z5063,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z5767,Z2229,Z2229⟩,⟨(R (R Z3025 u51 51) u57 57),Z6970,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4101,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5258,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z6058,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3181,(R (R (R Z7133 u34 34) u98 98) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R Z1038 u68 68),Z4405,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1839 u34 34),Z5392,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u49 Z2501 49),Z6342,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3433,Z7472,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3495,Z7516,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u85 Z1129 85),Z4549,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1919 u69 69),Z5459,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2617 113),Z6394,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z336,Z3703,Z7709,Z336⟩,⟨Z1342,Z4803,Z1342,Z1342⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨(R u118 Z2882 118),(R Z6616 u119 119),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z632,Z3873,(R Z7828 u119 119),Z632⟩,⟨(R u85 Z1500 85),Z5127,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2274 112),Z5826,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3054,(R Z7012 u119 119),Z3054,Z3054⟩⟩,⟨⟨Z923,Z4184,Z923,Z923⟩,⟨(R u96 Z1645 96),Z5293,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6100,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3261 u119 119),(R Z7167 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3538,(R Z7542 u119 119),(R u4 Z155 4)⟩,⟨(R u85 Z1188 85),Z4645,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1977,Z5547,Z1977,Z1977⟩,⟨Z2671,Z6444,Z2671,Z2671⟩⟩,⟨⟨Z382,Z3759,(R (R (R Z7744 u34 34) u98 98) u119 119),Z382⟩,⟨(R Z1385 u11 11),Z4877,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2139,Z5714,Z2139,Z2139⟩,⟨Z2962,(R Z6700 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z679,Z3979,Z679,Z679⟩,⟨(R u32 Z1522 32),Z5167,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,Z5856,Z2313,Z2313⟩,⟨Z3107,Z7081,Z3107,Z3107⟩⟩,⟨⟨Z967,Z4249,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5338,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2434 112),Z6141,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3322,Z7414,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z250,Z3591,(R (R Z7591 u34 34) u98 98),Z250⟩,⟨(R u96 Z1236 96),Z4708,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z5576,Z2010,Z2010⟩,⟨(R u118 Z2774 118),(R (R Z6534 u34 34) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z505 74),Z3801,(R (R Z7767 u34 34) u98 98),(R u74 Z505 74)⟩,⟨(R u75 Z1406 75),Z5007,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2211 u11 11),Z5745,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2995,(R (R Z6949 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R Z746 u11 11),Z4027,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1560 96),Z5227,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,Z5879,Z2338,Z2338⟩,⟨Z3141,(R (R Z7118 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨(R u4 Z999 4),Z4348,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1808,Z5372,Z1808,Z1808⟩,⟨(R u112 Z2476 112),Z6308,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3359,(R (R Z7450 u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3656,(R (R Z7689 u34 34) u98 98),(R Z296 u69 69)⟩,⟨Z1293,Z4768,Z1293,Z1293⟩,⟨(R u48 Z2041 48),Z5646,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,(R (R Z6562 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3852,Z7794,(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1446 96),Z5068,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2233 75),Z5778,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3032,(R Z6988 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4127,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5263,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),(R (R Z6064 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3190,Z7137,Z3190,Z3190⟩⟩,⟨⟨(R u85 Z1070 85),Z4417,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5396,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u113 Z2509 113),Z6358,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R Z7483 u119 119),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3501,(R (R Z7523 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R u118 Z1141 118),Z4579,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1924,Z5509,Z1924,Z1924⟩,⟨Z2646,Z6408,Z2646,Z2646⟩⟩,⟨⟨Z346,Z3710,(R Z7714 u119 119),Z346⟩,⟨(R u74 Z1349 74),Z4823,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5696,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2927 113),Z6632,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z640 u9 9),Z3877,(R Z7838 u119 119),(R Z640 u9 9)⟩,⟨Z1504,Z5138,Z1504,Z1504⟩,⟨(R u112 Z2281 112),Z5830,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3075,(R Z7018 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z929,Z4197,Z929,Z929⟩,⟨(R u96 Z1649 96),Z5305,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z6116,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7400,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3553,(R Z7562 u119 119),(R u4 Z160 4)⟩,⟨(R u32 Z1206 32),Z4676,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,Z5561,Z1990,Z1990⟩,⟨Z2675,(R (R Z6496 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z403,Z3763,(R (R Z7748 u34 34) u98 98),Z403⟩,⟨(R u75 Z1394 75),Z4902,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2165,Z5726,Z2165,Z2165⟩,⟨Z2978,Z6712,Z2978,Z2978⟩⟩,⟨⟨(R Z694 u10 10),Z3989,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1532 32),Z5186,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,Z5861,Z2318,Z2318⟩,⟨Z3114,Z7086,Z3114,Z3114⟩⟩,⟨⟨Z972,Z4276,Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5353,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2456 48),Z6146,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3326,(R Z7419 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z263,Z3616,(R (R Z7596 u34 34) u98 98),Z263⟩,⟨(R u96 Z1244 96),Z4720,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2021,Z5581,Z2021,Z2021⟩,⟨(R u118 Z2778 118),(R (R Z6539 u34 34) u98 98),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3822,Z7773,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1418 32),Z5055,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2217,Z5750,Z2217,Z2217⟩,⟨Z2999,Z6957,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z761 75),Z4035,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1574 32),Z5232,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2342,Z5942,Z2342,Z2342⟩,⟨(R Z3153 u117 117),Z7122,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z1017,Z4383,Z1017,Z1017⟩,⟨Z1814,Z5378,Z1814,Z1814⟩,⟨(R u112 Z2480 112),Z6316,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3385,Z7455,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z304,Z3666,(R (R Z7694 u34 34) u98 98),Z304⟩,⟨(R (R Z1305 u73 73) u81 81),Z4773,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z5652,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2807,Z6572,Z2807,Z2807⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3859,Z7801,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z5072,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z5782,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3041,(R (R Z6993 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4147,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1606 96),Z5267,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6074,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3211,Z7145,Z3211,Z3211⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4481,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5405,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6363 u34 34) u98 98),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3449,(R (R Z7491 u34 34) u98 98),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,Z7498,(R u1 Z7 1)⟩,⟨(R (R Z1119 u21 21) u54 54),Z4512,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1891,Z5411,Z1891,Z1891⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6372,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z321 u3 3),Z3675,Z7699,(R Z321 u3 3)⟩,⟨Z1316,Z4781,Z1316,Z1316⟩,⟨(R u112 Z2065 112),Z5671,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2813 u51 51),Z6596,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u75 Z601 75),Z3865,(R Z7812 u119 119),(R u75 Z601 75)⟩,⟨Z1479,Z5092,Z1479,Z1479⟩,⟨(R u48 Z2254 48),Z5801,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3046,(R (R Z6999 u34 34) u98 98),Z3046,Z3046⟩⟩,⟨⟨(R Z905 u50 50),Z4164,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1629 32),Z5276,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R Z6088 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3235,Z7151,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R (R Z7530 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R Z1169 u21 21),Z4619,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1954,Z5525,Z1954,Z1954⟩,⟨(R (R Z2651 u50 50) u51 51),Z6420,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z352 u69 69),Z3724,(R (R Z7735 u34 34) u98 98),(R Z352 u69 69)⟩,⟨Z1369,Z4854,Z1369,Z1369⟩,⟨Z2121,Z5702,Z2121,Z2121⟩,⟨(R u113 Z2936 113),(R Z6660 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z654,Z3884,(R Z7851 u119 119),Z654⟩,⟨(R u85 Z1510 85),Z5146,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2302,Z5836,Z2302,Z2302⟩,⟨Z3094,(R Z7033 u119 119),Z3094,Z3094⟩⟩,⟨⟨(R Z934 u81 81),Z4223,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1654 96),Z5324,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6128,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7405,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3564,Z7580,(R u1 Z195 1)⟩,⟨(R u32 Z1216 32),Z4691,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1997,Z5569,Z1997,Z1997⟩,⟨Z2680,Z6508,Z2680,Z2680⟩⟩,⟨⟨(R u74 Z498 74),Z3771,(R (R (R Z7755 u34 34) u98 98) u119 119),(R u74 Z498 74)⟩,⟨Z1399,Z4916,Z1399,Z1399⟩,⟨(R u74 Z2181 74),Z5733,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2988,Z6893,Z2988,Z2988⟩⟩,⟨⟨Z707,Z4007,Z707,Z707⟩,⟨(R u96 Z1547 96),Z5198,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2329,Z5866,Z2329,Z2329⟩,⟨Z3125,Z7092,Z3125,Z3125⟩⟩,⟨⟨(R Z984 u81 81),Z4299,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5362,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),Z6162,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3335,Z7437,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z286,Z3642,Z7610,Z286⟩,⟨(R Z1275 u9 9),Z4750,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2028 u119 119),Z5597,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z6544 u34 34) u98 98),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u75 Z546 75),Z3827,Z7779,(R u75 Z546 75)⟩,⟨(R u32 Z1426 32),Z5060,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2225 75),Z5764,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6964,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z768 75),Z4047,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1579 32),Z5247,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2347,Z6046,Z2347,Z2347⟩,⟨Z3165,(R (R Z7129 u34 34) u98 98),Z3165,Z3165⟩⟩,⟨⟨Z1030,Z4399,Z1030,Z1030⟩,⟨(R u4 Z1827 4),Z5385,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u112 Z2485 112),Z6328,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3395,Z7468,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z7513,(R u65 Z19 65)⟩,⟨(R u85 Z1126 85),Z4533,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1896,Z5415,Z1896,Z1896⟩,⟨(R u113 Z2605 113),(R Z6388 u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3686,Z7705,Z331⟩,⟨Z1338,Z4794,Z1338,Z1338⟩,⟨(R u112 Z2073 112),Z5684,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,Z6608,Z2865,Z2865⟩⟩,⟨⟨Z622,Z3869,(R Z7819 u119 119),Z622⟩,⟨(R u85 Z1497 85),Z5110,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2261 48),Z5823,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3050,(R Z7005 u119 119),Z3050,Z3050⟩⟩,⟨⟨Z920,Z4171,Z920,Z920⟩,⟨(R u32 Z1642 32),Z5288,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z6097,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3258 u119 119),(R Z7159 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,Z7537,(R u65 Z130 65)⟩,⟨Z1180,Z4632,Z1180,Z1180⟩,⟨(R u118 Z1966 118),Z5534,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2664,(R Z6436 u119 119),Z2664,Z2664⟩⟩,⟨⟨(R u4 Z360 4),Z3741,(R (R Z7740 u34 34) u98 98),(R u4 Z360 4)⟩,⟨Z1378,Z4863,Z1378,Z1378⟩,⟨(R Z2134 u73 73),Z5707,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2946,(R Z6692 u119 119),Z2946,Z2946⟩⟩,⟨⟨(R Z668 u69 69),Z3970,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1519,Z5152,Z1519,Z1519⟩,⟨Z2308,Z5853,Z2308,Z2308⟩,⟨Z3103,Z7073,Z3103,Z3103⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4237,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1658 96),Z5335,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6136,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3319,Z7410,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3575,(R (R Z7588 u34 34) u98 98),(R u1 Z207 1)⟩,⟨(R u96 Z1229 96),Z4701,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2002,Z5573,Z2002,Z2002⟩,⟨(R (R Z2705 u21 21) u54 54),Z6528,(R (R Z2705 u21 21) u54 54),(R (R Z2705 u21 21) u54 54)⟩⟩,⟨⟨(R u74 Z502 74),Z3794,(R (R (R Z7764 u34 34) u98 98) u119 119),(R u74 Z502 74)⟩,⟨(R u75 Z1403 75),Z4947,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2200,Z5742,Z2200,Z2200⟩,⟨Z2992,(R (R Z6936 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z738,Z4017,Z738,Z738⟩,⟨(R u96 Z1557 96),Z5217,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,Z5870,Z2333,Z2333⟩,⟨Z3132,Z7099,Z3132,Z3132⟩⟩,⟨⟨Z989,Z4333,Z989,Z989⟩,⟨Z1798,Z5369,Z1798,Z1798⟩,⟨(R u112 Z2473 112),Z6294,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3351,(R (R Z7446 u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z293,Z3649,(R Z7629 u119 119),Z293⟩,⟨Z1281,Z4758,Z1281,Z1281⟩,⟨(R u48 Z2035 48),Z5629,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2790,(R (R Z6559 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u75 Z556 75),Z3831,(R Z7791 u119 119),(R u75 Z556 75)⟩,⟨(R u96 Z1440 96),Z5064,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2230 75),Z5773,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3029,(R (R Z6982 u34 34) u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4119,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5259,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),(R (R Z6061 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3182 u54 54),(R (R Z7134 u34 34) u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z1039 u68 68),Z4407,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1850,Z5393,Z1850,Z1850⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6344,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3434,Z7473,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3496,(R Z7518 u119 119),Z35⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4559,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5464,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2626 u119 119),Z6398,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z343,Z3704,Z7710,Z343⟩,⟨(R u74 Z1343 74),Z4816,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2084,Z5692,Z2084,Z2084⟩,⟨(R Z2891 u119 119),Z6620,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z633,Z3874,(R Z7829 u119 119),Z633⟩,⟨(R u85 Z1501 85),Z5132,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2275 112),Z5827,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3055,Z7013,Z3055,Z3055⟩⟩,⟨⟨Z925,Z4185,Z925,Z925⟩,⟨(R u96 Z1646 96),Z5298,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6110,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3262 u119 119),(R Z7169 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3539,Z7544,(R u4 Z157 4)⟩,⟨(R Z1199 u119 119),Z4671,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1981,Z5548,Z1981,Z1981⟩,⟨Z2672,Z6446,Z2672,Z2672⟩⟩,⟨⟨Z383,Z3760,(R (R Z7745 u34 34) u98 98),Z383⟩,⟨Z1388,Z4880,Z1388,Z1388⟩,⟨Z2142,Z5715,Z2142,Z2142⟩,⟨Z2965,Z6704,Z2965,Z2965⟩⟩,⟨⟨Z680,Z3981,Z680,Z680⟩,⟨(R u32 Z1523 32),Z5183,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,Z5857,Z2314,Z2314⟩,⟨Z3108,Z7082,Z3108,Z3108⟩⟩,⟨⟨Z968,Z4251,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5339,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2435 112),Z6142,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3323,Z7415,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z258,Z3613,(R (R (R Z7593 u34 34) u98 98) u119 119),Z258⟩,⟨(R u96 Z1238 96),Z4711,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z5578,Z2014,Z2014⟩,⟨(R u118 Z2775 118),(R (R Z6535 u34 34) u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3818,(R (R Z7768 u34 34) u98 98),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1408,Z5012,Z1408,Z1408⟩,⟨(R Z2212 u11 11),Z5746,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2996,Z6951,Z2996,Z2996⟩⟩,⟨⟨(R Z747 u11 11),Z4028,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1561 96),Z5229,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2339,Z5882,Z2339,Z2339⟩,⟨Z3147,Z7119,Z3147,Z3147⟩⟩,⟨⟨(R u4 Z1005 4),Z4349,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1810,Z5373,Z1810,Z1810⟩,⟨(R u112 Z2477 112),(R (R Z6310 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3375,(R (R Z7451 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3658,(R (R Z7690 u34 34) u98 98),(R Z297 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4770,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),Z5647,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,(R (R Z6564 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3854,Z7795,(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1450 96),Z5069,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2235 75),Z5779,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3034,Z6990,Z3034,Z3034⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4129,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5264,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z6066,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3191,Z7138,Z3191,Z3191⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4419,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5398,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2512 113),Z6360,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3445,(R Z7484 u119 119),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3503,(R (R Z7524 u34 34) u98 98),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1148,Z4584,Z1148,Z1148⟩,⟨(R (R Z1945 u34 34) u54 54),Z5513,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2647,(R (R Z6410 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R Z347 u69 69),Z3713,(R Z7719 u119 119),(R Z347 u69 69)⟩,⟨(R u74 Z1350 74),Z4824,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5697,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 Z2928 113),(R Z6640 u119 119),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z643 u9 9),Z3878,(R Z7839 u119 119),(R Z643 u9 9)⟩,⟨(R u85 Z1506 85),Z5139,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2285 112),Z5831,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3078,(R Z7023 u119 119),Z3078,Z3078⟩⟩,⟨⟨(R Z930 u81 81),Z4199,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1650 96),Z5306,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6118,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7401 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3555,(R Z7563 u119 119),(R u4 Z161 4)⟩,⟨(R u32 Z1209 32),Z4679,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,Z5562,Z1992,Z1992⟩,⟨Z2676,Z6498,Z2676,Z2676⟩⟩,⟨⟨(R Z404 u68 68),Z3764,(R (R (R Z7750 u34 34) u98 98) u119 119),(R Z404 u68 68)⟩,⟨Z1395,Z4903,Z1395,Z1395⟩,⟨(R u74 Z2166 74),Z5727,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2979,Z6887,Z2979,Z2979⟩⟩,⟨⟨(R Z697 u10 10),Z3993,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1533 32),Z5189,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,Z5862,Z2319,Z2319⟩,⟨Z3115,Z7087,Z3115,Z3115⟩⟩,⟨⟨Z979,Z4283,Z979,Z979⟩,⟨Z1765,Z5357,Z1765,Z1765⟩,⟨(R u48 Z2457 48),Z6148,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3327,Z7421,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z267,Z3617,(R Z7601 u119 119),Z267⟩,⟨(R u96 Z1245 96),Z4727,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2024 u119 119),Z5582,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u118 Z2779 118),(R (R Z6540 u34 34) u98 98),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3823,Z7774,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5056,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,Z5751,Z2218,Z2218⟩,⟨Z3005,Z6958,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z762 75),Z4039,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1575 32),Z5233,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2343,Z5943,Z2343,Z2343⟩,⟨(R Z3155 u117 117),(R Z7124 u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1019,Z4387,Z1019,Z1019⟩,⟨Z1815,Z5379,Z1815,Z1815⟩,⟨(R u112 Z2481 112),Z6318,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3388,(R Z7457 u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z308,Z3668,(R (R Z7695 u34 34) u98 98),Z308⟩,⟨(R (R Z1306 u73 73) u81 81),Z4774,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5658,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2808 u51 51),Z6576,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z565,Z3860,Z7802,Z565⟩,⟨(R u96 Z1457 96),Z5077,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),Z5784,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3042,(R (R Z6994 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4148,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1607 96),Z5269,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z6076,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3222,Z7146,Z3222,Z3222⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4491,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1871,Z5407,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6364 u34 34) u98 98),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3452,Z7492,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3462,Z7499,(R u1 Z13 1)⟩,⟨(R u85 Z1122 85),Z4519,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1892,Z5412,Z1892,Z1892⟩,⟨(R u113 Z2557 113),Z6374,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3679,(R Z7701 u119 119),(R Z322 u3 3)⟩,⟨(R Z1328 u10 10),Z4782,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2067 112),Z5680,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,Z6600,Z2840,Z2840⟩⟩,⟨⟨Z618,Z3866,(R Z7813 u119 119),Z618⟩,⟨Z1482,Z5097,Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z5813,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3047,(R (R Z7000 u34 34) u98 98),Z3047,Z3047⟩⟩,⟨⟨(R Z906 u50 50),Z4167,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u32 Z1632 32),Z5280,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),Z6092,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3236,Z7152,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3527,Z7531,(R u65 Z127 65)⟩,⟨(R Z1170 u21 21),Z4625,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u118 Z1958 118),Z5526,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6422,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u4 Z354 4),Z3733,(R (R (R Z7737 u34 34) u98 98) u119 119),(R u4 Z354 4)⟩,⟨Z1371,Z4859,Z1371,Z1371⟩,⟨Z2130,Z5704,Z2130,Z2130⟩,⟨(R u113 Z2937 113),Z6664,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z660,Z3885,Z660,Z660⟩,⟨Z1511,Z5147,Z1511,Z1511⟩,⟨Z2304,Z5837,Z2304,Z2304⟩,⟨Z3099,Z7068,Z3099,Z3099⟩⟩,⟨⟨Z936,Z4231,Z936,Z936⟩,⟨(R u96 Z1655 96),Z5330,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),(R (R Z6130 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7407 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3566,Z7582,(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z4693,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1998,Z5570,Z1998,Z1998⟩,⟨(R u49 Z2692 49),Z6512,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u74 Z499 74),Z3773,(R (R Z7756 u34 34) u98 98),(R u74 Z499 74)⟩,⟨(R u75 Z1400 75),Z4920,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R Z2183 u98 98),Z5738,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2989,Z6894,Z2989,Z2989⟩⟩,⟨⟨(R u74 Z714 74),Z4011,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1548 96),Z5203,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2330,Z5867,Z2330,Z2330⟩,⟨(R Z3126 u57 57),Z7093,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z985 u81 81),Z4303,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5363,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2468 48),Z6164,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3337,(R Z7440 u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z288,Z3644,Z7611,Z288⟩,⟨(R (R Z1278 u9 9) u57 57),Z4751,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2029 u119 119),Z5603,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z6546 u34 34) u98 98),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u75 Z547 75),Z3828,Z7780,(R u75 Z547 75)⟩,⟨(R u32 Z1430 32),Z5061,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z5765,Z2226,Z2226⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6967 u119 119),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z774,Z4059,Z774,Z774⟩,⟨(R u32 Z1580 32),Z5253,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,Z6048,Z2348,Z2348⟩,⟨(R Z3179 u54 54),(R (R Z7130 u34 34) u98 98),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z1036 u68 68),Z4401,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u4 Z1828 4),Z5387,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u112 Z2487 112),(R Z6334 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3397,(R Z7470 u119 119),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7514,(R u65 Z23 65)⟩,⟨(R u85 Z1127 85),Z4535,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1897,Z5416,Z1897,Z1897⟩,⟨(R u113 Z2615 113),Z6390,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,Z3699,Z7706,Z332⟩,⟨(R u74 Z1339 74),Z4795,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2074 112),Z5685,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2866 u54 54),(R Z6613 u119 119),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z627,Z3870,Z7821,Z627⟩,⟨Z1498,Z5116,Z1498,Z1498⟩,⟨(R u112 Z2269 112),Z5824,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3051,Z7008,Z3051,Z3051⟩⟩,⟨⟨Z921,Z4172,Z921,Z921⟩,⟨(R u96 Z1643 96),Z5289,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z6098,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3259 u119 119),Z7160,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3534,Z7538,(R u4 Z152 4)⟩,⟨(R u85 Z1185 85),Z4633,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u118 Z1970 118),Z5537,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2669,Z6440,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z372 4),Z3756,(R (R Z7741 u34 34) u98 98),(R u4 Z372 4)⟩,⟨(R Z1381 u11 11),Z4865,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2135 u73 73),Z5712,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2958,(R Z6694 u119 119),Z2958,Z2958⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3975,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z5156,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2310,Z5854,Z2310,Z2310⟩,⟨Z3104,Z7075,Z3104,Z3104⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4239,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1659,Z5336,Z1659,Z1659⟩,⟨(R u112 Z2432 112),Z6138,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3320,Z7412,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3577,(R (R Z7589 u34 34) u98 98),(R u1 Z212 1)⟩,⟨(R u96 Z1232 96),Z4705,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,Z5574,Z2004,Z2004⟩,⟨(R u118 Z2771 118),Z6532,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u74 Z503 74),Z3799,(R (R (R Z7765 u34 34) u98 98) u119 119),(R u74 Z503 74)⟩,⟨Z1404,Z4971,Z1404,Z1404⟩,⟨Z2203,Z5743,Z2203,Z2203⟩,⟨Z2993,Z6946,Z2993,Z2993⟩⟩,⟨⟨Z739,Z4019,Z739,Z739⟩,⟨(R u96 Z1558 96),Z5224,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2334,Z5871,Z2334,Z2334⟩,⟨Z3135,(R Z7103 u119 119),Z3135,Z3135⟩⟩,⟨⟨(R u4 Z992 4),Z4339,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1799,Z5370,Z1799,Z1799⟩,⟨(R u112 Z2474 112),Z6298,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3352,(R (R Z7447 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3651,Z7631,(R Z294 u69 69)⟩,⟨Z1284,Z4763,Z1284,Z1284⟩,⟨(R u48 Z2038 48),Z5631,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2791,(R (R Z6560 u34 34) u98 98),Z2791,Z2791⟩⟩,⟨⟨(R u75 Z557 75),Z3832,(R Z7792 u119 119),(R u75 Z557 75)⟩,⟨(R u96 Z1444 96),Z5065,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2231 75),Z5775,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3030,Z6984,Z3030,Z3030⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4123,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5260,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3184 u54 54),(R (R Z7135 u34 34) u98 98),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z1040 u68 68),Z4411,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1852,Z5394,Z1852,Z1852⟩,⟨(R u113 Z2506 113),Z6348,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3436,Z7477,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3498,Z7521,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4572,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5505,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2628,Z6400,Z2628,Z2628⟩⟩,⟨⟨Z344,Z3706,Z7711,Z344⟩,⟨(R u74 Z1347 74),Z4820,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2105 u9 9),Z5694,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u113 Z2921 113),Z6624,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z634,Z3875,Z7831,Z634⟩,⟨Z1502,Z5133,Z1502,Z1502⟩,⟨(R u112 Z2279 112),Z5828,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3056,Z7015,Z3056,Z3056⟩⟩,⟨⟨Z926,Z4187,Z926,Z926⟩,⟨(R u96 Z1647 96),Z5303,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6112,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3264,Z7170,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3540,Z7545,(R u4 Z158 4)⟩,⟨Z1201,Z4673,Z1201,Z1201⟩,⟨Z1984,Z5550,Z1984,Z1984⟩,⟨Z2673,Z6448,Z2673,Z2673⟩⟩,⟨⟨(R Z400 u68 68),Z3761,(R (R Z7746 u34 34) u98 98),(R Z400 u68 68)⟩,⟨(R u75 Z1389 75),Z4882,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R Z2159 u10 10),Z5716,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6708,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z692 u10 10),Z3983,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1530 32),Z5184,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2315,Z5859,Z2315,Z2315⟩,⟨Z3109,Z7084,Z3109,Z3109⟩⟩,⟨⟨Z969,Z4259,Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5340,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),Z6143,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3324,Z7416,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z261,Z3614,(R (R Z7594 u34 34) u98 98),Z261⟩,⟨(R u96 Z1241 96),Z4717,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z5579,Z2016,Z2016⟩,⟨(R u118 Z2776 118),(R (R Z6536 u34 34) u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3820,Z7770,(R u74 (R Z507 u73 73) 74)⟩,⟨Z1413,Z5020,Z1413,Z1413⟩,⟨(R Z2214 u11 11),Z5747,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2997,Z6952,Z2997,Z2997⟩⟩,⟨⟨Z748,Z4029,Z748,Z748⟩,⟨Z1572,Z5230,Z1572,Z1572⟩,⟨Z2340,Z5930,Z2340,Z2340⟩,⟨Z3150,Z7120,Z3150,Z3150⟩⟩,⟨⟨Z1011,Z4375,Z1011,Z1011⟩,⟨Z1812,Z5374,Z1812,Z1812⟩,⟨(R u112 Z2478 112),(R (R Z6312 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3382,(R (R Z7452 u34 34) u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3663,(R (R Z7691 u34 34) u98 98),(R Z298 u69 69)⟩,⟨(R Z1302 u81 81),Z4771,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2045 48),Z5649,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2801,(R (R Z6566 u34 34) u98 98),Z2801,Z2801⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3855,(R Z7799 u119 119),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1451 96),Z5070,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,Z5780,Z2236,Z2236⟩,⟨Z3035,Z6991,Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4132,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5265,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z6068,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u118 Z3201 118),Z7139,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4449,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5400,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u113 Z2513 113),(R (R Z6361 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3446,(R Z7485 u119 119),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3505,(R (R Z7525 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z1154,Z4587,Z1154,Z1154⟩,⟨(R Z1948 u54 54),Z5518,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2648,(R (R Z6412 u34 34) u98 98),Z2648,Z2648⟩⟩,⟨⟨(R Z348 u69 69),Z3716,(R Z7729 u119 119),(R Z348 u69 69)⟩,⟨(R u74 Z1353 74),Z4825,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2110,Z5698,Z2110,Z2110⟩,⟨(R u113 Z2930 113),Z6644,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z644 u9 9),Z3879,Z7842,(R Z644 u9 9)⟩,⟨(R u85 Z1507 85),Z5143,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2286 112),Z5832,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3080,Z7024,Z3080,Z3080⟩⟩,⟨⟨(R Z931 u81 81),Z4212,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1651 96),Z5309,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6119,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7402,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3559,Z7566,(R u4 (R Z162 u3 3) 4)⟩,⟨(R u32 Z1210 32),Z4683,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1993,Z5563,Z1993,Z1993⟩,⟨Z2677,Z6500,Z2677,Z2677⟩⟩,⟨⟨(R Z405 u68 68),Z3765,(R (R Z7751 u34 34) u98 98),(R Z405 u68 68)⟩,⟨(R u75 Z1396 75),Z4904,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u74 Z2169 74),Z5729,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2982,Z6888,Z2982,Z2982⟩⟩,⟨⟨(R u74 Z702 74),Z3995,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1534 32),Z5191,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,Z5863,Z2326,Z2326⟩,⟨Z3119,Z7088,Z3119,Z3119⟩⟩,⟨⟨Z980,Z4287,Z980,Z980⟩,⟨Z1770,Z5358,Z1770,Z1770⟩,⟨(R u48 Z2461 48),(R Z6154 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3328,Z7422,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z270,Z3618,Z7605,Z270⟩,⟨(R u96 Z1247 96),Z4728,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,Z5584,Z2025,Z2025⟩,⟨(R u118 Z2780 118),(R (R Z6541 u34 34) u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u75 Z543 75),Z3824,Z7775,(R u75 Z543 75)⟩,⟨(R u32 Z1420 32),Z5057,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2219 75),Z5752,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3006,Z6960,Z3006,Z3006⟩⟩,⟨⟨(R u75 Z763 75),Z4043,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1576 32),Z5234,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2344,Z6030,Z2344,Z2344⟩,⟨(R Z3156 u117 117),Z7126,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z1022,Z4389,Z1022,Z1022⟩,⟨Z1817,Z5380,Z1817,Z1817⟩,⟨(R u112 Z2482 112),Z6320,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3390,Z7459,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z309,Z3670,(R (R Z7696 u34 34) u98 98),Z309⟩,⟨Z1307,Z4778,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5661,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2809 u51 51),Z6580,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3861,(R Z7804 u119 119),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1458 96),Z5083,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z5785,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3043,(R (R Z6995 u34 34) u98 98),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4152,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1608 96),Z5271,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6080,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3225,(R Z7148 u119 119),Z3225,Z3225⟩⟩,⟨⟨Z1095,Z4493,Z1095,Z1095⟩,⟨Z1879,Z5408,Z1879,Z1879⟩,⟨(R u113 Z2550 113),Z6366,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,Z7493,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3465,Z7500,(R u1 Z14 1)⟩,⟨(R u85 Z1124 85),Z4523,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1893,Z5413,Z1893,Z1893⟩,⟨(R u113 Z2603 113),Z6376,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3680,Z7703,(R Z323 u3 3)⟩,⟨Z1335,Z4783,Z1335,Z1335⟩,⟨(R u112 Z2070 112),Z5681,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2846,Z6602,Z2846,Z2846⟩⟩,⟨⟨Z620,Z3867,Z7815,Z620⟩,⟨Z1485,Z5100,Z1485,Z1485⟩,⟨(R u48 Z2259 48),Z5815,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3048,Z7001,Z3048,Z3048⟩⟩,⟨⟨(R Z907 u50 50),Z4168,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1636 32),Z5286,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),Z6094,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3249,(R Z7154 u119 119),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3528,Z7532,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1175 85),Z4627,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1959,Z5529,Z1959,Z1959⟩,⟨Z2659,Z6424,Z2659,Z2659⟩⟩,⟨⟨Z356,Z3735,(R (R Z7738 u34 34) u98 98),Z356⟩,⟨Z1373,Z4860,Z1373,Z1373⟩,⟨(R Z2131 u73 73),Z5705,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2939 113),Z6668,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3886,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u85 Z1512 85),Z5148,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2305,Z5849,Z2305,Z2305⟩,⟨Z3100,Z7069,Z3100,Z3100⟩⟩,⟨⟨Z941,Z4233,Z941,Z941⟩,⟨(R u96 Z1656 96),Z5332,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),(R (R Z6132 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3317,Z7408,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3572,(R Z7584 u119 119),(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z4697,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1999,Z5571,Z1999,Z1999⟩,⟨(R u49 Z2693 49),(R Z6520 u119 119),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u74 Z500 74),Z3774,(R (R Z7757 u34 34) u98 98),(R u74 Z500 74)⟩,⟨Z1401,Z4926,Z1401,Z1401⟩,⟨Z2189,Z5740,Z2189,Z2189⟩,⟨Z2990,Z6899,Z2990,Z2990⟩⟩,⟨⟨Z721,Z4013,Z721,Z721⟩,⟨(R u96 Z1549 96),Z5205,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2331,Z5868,Z2331,Z2331⟩,⟨(R Z3130 u57 57),Z7094,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z986 u81 81),Z4308,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1796,Z5365,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6166,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3339,(R (R Z7444 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z289,Z3645,Z7617,Z289⟩,⟨(R (R Z1279 u9 9) u57 57),Z4752,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2030,Z5616,Z2030,Z2030⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z6548 u34 34) u98 98),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u75 Z548 75),Z3829,Z7781,(R u75 Z548 75)⟩,⟨(R u32 Z1431 32),Z5062,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2228 75),Z5766,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6968,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z777,Z4091,Z777,Z777⟩,⟨(R u32 Z1581 32),Z5255,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z6050,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3180 u54 54),(R (R Z7131 u34 34) u98 98),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z1037,Z4403,Z1037,Z1037⟩,⟨(R u4 Z1837 4),Z5391,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u49 Z2500 49),(R Z6336 u119 119),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3432,Z7471,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7515,(R u65 Z27 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4536,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1899,Z5417,Z1899,Z1899⟩,⟨(R u113 Z2616 113),Z6392,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z3701,(R Z7708 u119 119),Z333⟩,⟨(R u74 Z1341 74),Z4796,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2076 112),Z5686,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 Z2879 118),(R Z6615 u119 119),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z628,Z3871,(R Z7827 u119 119),Z628⟩,⟨Z1499,Z5122,Z1499,Z1499⟩,⟨(R u112 Z2273 112),Z5825,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3052,Z7010,Z3052,Z3052⟩⟩,⟨⟨Z922,Z4179,Z922,Z922⟩,⟨(R u96 Z1644 96),Z5291,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6099,Z2401,Z2401⟩,⟨Z3260,Z7161,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3536,Z7539,(R u4 Z153 4)⟩,⟨(R u85 Z1186 85),Z4639,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1972 u98 98),Z5543,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2670,Z6442,Z2670,Z2670⟩⟩,⟨⟨Z377,Z3758,(R (R Z7742 u34 34) u98 98),Z377⟩,⟨Z1382,Z4867,Z1382,Z1382⟩,⟨Z2136,Z5713,Z2136,Z2136⟩,⟨Z2959,(R Z6696 u119 119),Z2959,Z2959⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3977,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z5160,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,Z5855,Z2312,Z2312⟩,⟨Z3105,(R Z7078 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4243,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5337,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2433 112),Z6140,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3321,(R (R Z7413 u34 34) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z247,Z3578,(R (R Z7590 u34 34) u98 98),Z247⟩,⟨(R u96 Z1235 96),Z4707,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z5575,Z2007,Z2007⟩,⟨(R u118 Z2773 118),(R (R Z6533 u34 34) u98 98),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3800,(R (R Z7766 u34 34) u98 98),(R u74 Z504 74)⟩,⟨(R u75 Z1405 75),Z5001,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2210,Z5744,Z2210,Z2210⟩,⟨Z2994,Z6948,Z2994,Z2994⟩⟩,⟨⟨Z740,Z4023,Z740,Z740⟩,⟨(R u96 Z1559 96),Z5225,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,Z5872,Z2335,Z2335⟩,⟨Z3138,Z7105,Z3138,Z3138⟩⟩,⟨⟨Z993,Z4347,Z993,Z993⟩,⟨Z1801,Z5371,Z1801,Z1801⟩,⟨(R u112 Z2475 112),Z6300,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3357,(R (R (R Z7449 u34 34) u98 98) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3654,(R (R Z7688 u34 34) u98 98),(R Z295 u69 69)⟩,⟨Z1287,Z4767,Z1287,Z1287⟩,⟨(R u48 Z2039 48),Z5644,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,(R (R Z6561 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u75 Z558 75),Z3842,(R Z7793 u119 119),(R u75 Z558 75)⟩,⟨(R u96 Z1445 96),Z5067,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,Z5776,Z2232,Z2232⟩,⟨Z3031,Z6985,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4124,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5262,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),(R (R Z6063 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u118 Z3189 118),(R (R Z7136 u34 34) u98 98),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z1041 u68 68),Z4415,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1865 u98 98),Z5395,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,Z7478,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3500,(R (R Z7522 u34 34) u98 98),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u118 Z1140 118),Z4575,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5507,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2645,Z6406,Z2645,Z2645⟩⟩,⟨⟨Z345,Z3708,Z7712,Z345⟩,⟨Z1348,Z4822,Z1348,Z1348⟩,⟨(R (R Z2107 u9 9) u57 57),Z5695,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2924 113),Z6628,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z638,Z3876,(R Z7837 u119 119),Z638⟩,⟨(R u85 Z1503 85),Z5137,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2280 112),Z5829,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3060,Z7016,Z3060,Z3060⟩⟩,⟨⟨Z928,Z4191,Z928,Z928⟩,⟨(R u96 Z1648 96),Z5304,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z6114,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7398,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3542,Z7551,(R u4 Z159 4)⟩,⟨(R u32 Z1203 32),Z4675,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1989,Z5560,Z1989,Z1989⟩,⟨Z2674,(R (R Z6494 u34 34) u98 98),Z2674,Z2674⟩⟩,⟨⟨(R Z401 u68 68),Z3762,(R (R Z7747 u34 34) u98 98),(R Z401 u68 68)⟩,⟨Z1390,Z4900,Z1390,Z1390⟩,⟨(R (R Z2162 u10 10) u34 34),Z5720,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6710,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z693 u10 10),Z3987,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1531 32),Z5185,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2316,Z5860,Z2316,Z2316⟩,⟨Z3113,(R (R Z7085 u34 34) u98 98),Z3113,Z3113⟩⟩,⟨⟨Z971,Z4275,Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5349,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),Z6144,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3325,Z7417,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z262,Z3615,(R (R Z7595 u34 34) u98 98),Z262⟩,⟨(R u96 Z1242 96),Z4719,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,Z5580,Z2018,Z2018⟩,⟨(R u118 Z2777 118),(R (R Z6537 u34 34) u98 98),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3821,(R Z7772 u119 119),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1414 32),Z5053,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2215 u11 11),Z5748,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z2998,(R Z6955 u119 119),Z2998,Z2998⟩⟩,⟨⟨(R Z749 u11 11),Z4031,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1573 32),Z5231,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,(R Z5938 u119 119),Z2341,Z2341⟩,⟨(R Z3152 u117 117),Z7121,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z1016,Z4379,Z1016,Z1016⟩,⟨Z1813,Z5376,Z1813,Z1813⟩,⟨(R u112 Z2479 112),Z6314,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3384,Z7454,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z300,Z3665,(R (R (R Z7693 u34 34) u98 98) u119 119),Z300⟩,⟨(R (R Z1304 u73 73) u81 81),Z4772,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z5651,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2802,(R (R Z6568 u34 34) u98 98),Z2802,Z2802⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3856,Z7800,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1452 96),Z5071,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z5781,Z2242,Z2242⟩,⟨Z3037,(R (R Z6992 u34 34) u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4135,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5266,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z6070,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3207,Z7142,Z3207,Z3207⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4467,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1869 u68 68),Z5404,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2518 113),(R (R Z6362 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3447,Z7490,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3506,(R (R (R Z7527 u34 34) u98 98) u119 119),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1165,Z4588,Z1165,Z1165⟩,⟨(R (R Z1950 u34 34) u54 54),Z5520,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6414,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z349 u69 69),Z3719,(R (R Z7733 u34 34) u98 98),(R Z349 u69 69)⟩,⟨Z1355,Z4846,Z1355,Z1355⟩,⟨Z2112,Z5699,Z2112,Z2112⟩,⟨(R u113 Z2933 113),Z6648,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z647,Z3880,(R Z7849 u119 119),Z647⟩,⟨Z1508,Z5144,Z1508,Z1508⟩,⟨(R u112 Z2287 112),Z5833,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3081,Z7026,Z3081,Z3081⟩⟩,⟨⟨(R Z932 u81 81),Z4215,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1652 96),Z5311,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6120,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7403,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3560,(R (R Z7578 u34 34) u98 98),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u32 Z1212 32),Z4687,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1995,Z5564,Z1995,Z1995⟩,⟨Z2678,Z6502,Z2678,Z2678⟩⟩,⟨⟨(R u74 Z496 74),Z3767,(R (R Z7752 u34 34) u98 98),(R u74 Z496 74)⟩,⟨Z1397,Z4905,Z1397,Z1397⟩,⟨(R u74 Z2172 74),Z5730,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2984,Z6890,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z703 74),Z3999,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1535 32),Z5192,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,Z5864,Z2327,Z2327⟩,⟨Z3120,Z7089,Z3120,Z3120⟩⟩,⟨⟨Z981,Z4291,Z981,Z981⟩,⟨(R Z1786 u51 51),Z5359,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2462 48),(R Z6156 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3331,(R (R Z7434 u34 34) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z284,Z3619,(R Z7608 u119 119),Z284⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨(R Z2026 u119 119),Z5585,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z6542 u34 34) u98 98),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3825,Z7776,(R u75 Z544 75)⟩,⟨(R u32 Z1424 32),Z5058,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2223,Z5760,Z2223,Z2223⟩,⟨Z3009,(R (R Z6961 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z765,Z4044,Z765,Z765⟩,⟨(R u32 Z1577 32),Z5236,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2345,Z6032,Z2345,Z2345⟩,⟨(R Z3157 u117 117),Z7127,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1024,Z4391,Z1024,Z1024⟩,⟨Z1818,Z5381,Z1818,Z1818⟩,⟨(R u112 Z2483 112),Z6322,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3392,Z7460,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z310,Z3672,Z7697,Z310⟩,⟨Z1309,Z4779,Z1309,Z1309⟩,⟨(R u112 Z2061 112),Z5668,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2810 u51 51),(R Z6588 u119 119),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3863,Z7805,(R u75 (R u74 Z594 74) 75)⟩,⟨Z1466,Z5085,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z5787,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3044,(R (R (R Z6997 u34 34) u98 98) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z883,Z4153,Z883,Z883⟩,⟨(R u32 Z1627 32),Z5272,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),(R Z6085 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3228,Z7149,Z3228,Z3228⟩⟩,⟨⟨(R Z1116 u21 21),Z4503,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1881,Z5409,Z1881,Z1881⟩,⟨(R u113 Z2552 113),Z6368,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,Z7494,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38304 ok38304)
