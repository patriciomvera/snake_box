import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s26777 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043744272225569259548) (lf 90117) (lf 90117)) (node (lf 1107989974287311014) (lf 1318948) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 106390194915959185433296928) (lf 11140382742) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326259)) (node (node (lf 43432789794827) (lf 954863182198259758) (lf 43432789794827) (lf 43432789794827)) (node (lf 127008023109831) (lf 1157560359734657128) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574799) (lf 9076689881661633511450) (lf 69826572574799) (lf 69826572574799)) (lf 3162487)) (node (node (lf 50029859659787) (lf 8043744296414825070664) (lf 50029859659787) (lf 50029859659787)) (node (lf 14027432081) (lf 9003056017858387312648) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968363702) (lf 9224480013630762303526) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 927828389891956766)) (node (node (lf 57727112224777) (lf 108862456250380) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564368585) (lf 1107963581577740302) (lf 14564368585) (lf 14564368585)) (lf 3195139) (lf 1144031961552699427))) (node (node (node (lf 13355786375) (lf 7896026205547059920926) (lf 13355786375) (lf 13355786375)) (node (lf 16711622837) (lf 1157552658723962918) (lf 16711622837) (lf 16711622837)) (node (lf 876611) (lf 16375513110) (lf 876611) (lf 876611)) (lf 3457353)) (node (node (lf 44533509398537) (lf 1117009263874179118) (lf 44533509398537) (lf 44533509398537)) (node (lf 128106595147913) (lf 1107960283042775048) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974385) (lf 11945787428) (lf 1974385) (lf 1974385)) (lf 3244411)) (node (node (lf 1302559) (lf 9298122896727891165262) (lf 1302559) (lf 1302559)) (node (lf 1089990970954113170) (lf 134148203397132) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9445854497302812360888) (lf 8781695112063214223410) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1116985074618228776)) (node (node (lf 61026049777679) (lf 1157522970298957838) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832853147) (lf 1107963581577854990) (lf 14832853147) (lf 14832853147)) (lf 3178761) (lf 6641539514444890226704))) (node (node (node (lf 110510650499207) (lf 1080956277062221864) (lf 110510650499207) (lf 110510650499207)) (node (lf 4228309023) (lf 1157562555134066738) (lf 4228309023) (lf 4228309023)) (node (lf 16577781959) (lf 1099009158747635734) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 12147957893) (lf 9371846808334429126708) (lf 12147957893) (lf 12147957893)) (node (lf 1695823) (lf 9126985736) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 1126008766681628708) (lf 16309182643) (lf 16309182643)) (lf 79169333870608)) (node (node (lf 270365) (lf 9372081014206750490710) (lf 270365) (lf 270365)) (node (lf 47834326425623) (lf 11945787404) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114816731) (lf 134155988795496) (lf 17114816731) (lf 17114816731)) (lf 981883680853491747)) (node (node (lf 12282405043) (lf 141298384551958) (lf 12282405043) (lf 12282405043)) (node (lf 6241755165) (lf 108861181181966) (lf 6241755165) (lf 6241755165)) (lf 3473689) (lf 1143993478645399568))) (node (node (node (lf 7379454317793767399556) (lf 9371873823335123632168) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1515681) (lf 17248993398) (lf 1515681) (lf 1515681)) (node (lf 8855486620552901755048) (lf 7305658335394219212826) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309923)) (node (node (lf 47832447049751) (lf 8043744286519220420662) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781650092566125265038) (lf 108860778528776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 115459861659686) (lf 2023543) (lf 2023543)) (lf 711654507528044572)) (node (node (lf 30239724216359) (lf 17248092168) (lf 30239724216359) (lf 30239724216359)) (node (lf 1108004270019068102) (lf 1126008766681628684) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445881521099734106334) (lf 9076897071433748742214) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 963883575726948419)) (node (node (lf 65424633258023) (lf 141304022384662) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054815) (lf 84664811470870) (lf 6376054815) (lf 6376054815)) (lf 3326245) (lf 7895963151853741735960)))) (node (node (node (node (lf 1161964990027087876) (lf 9372080982320913285148) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 8120639543) (lf 127554154201124) (lf 8120639543) (lf 8120639543)) (node (lf 2105567) (lf 1098969576328445974) (lf 2105567) (lf 2105567)) (lf 3350935)) (node (node (lf 9961593105863934074890) (lf 1135007169977434158) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 963883583378350214) (lf 1157562559160598638) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 69826438324271) (lf 9076870025646728658970) (lf 69826438324271) (lf 69826438324271)) (lf 3277175)) (node (node (lf 120407194837147) (lf 9371909869724328706120) (lf 120407194837147) (lf 120407194837147)) (node (lf 12470404365078758056002) (lf 9076897037348888281096) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9372058511608756486326) (lf 130853829984306) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 981871586225446942)) (node (node (lf 89464347826477860678565896) (lf 141303216979980) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14564270233) (lf 84671925010446) (lf 14564270233) (lf 14564270233)) (lf 3260675) (lf 1117012562409111619))) (node (node (node (lf 1122313) (lf 7896134291938117009438) (lf 1122313) (lf 1122313)) (node (lf 9150418326558640242840) (lf 1157560355305472038) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1990887) (lf 1044943972181000214) (lf 1990887) (lf 1990887)) (lf 3539277)) (node (node (lf 114359947894920) (lf 1080981565829988398) (lf 114359947894920) (lf 114359947894920)) (node (lf 1044953874296258696) (lf 639585916293333000) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194345) (lf 1125997771565187108) (lf 16175194345) (lf 16175194345)) (lf 3375485)) (node (node (lf 34636696870927) (lf 9372026966613175435342) (lf 34636696870927) (lf 34636696870927)) (node (lf 12544308438262711230546) (lf 10334978060) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056315) (lf 115462009143366) (lf 2056315) (lf 2056315)) (lf 113254932529187)) (node (node (lf 11142328850567662002190) (lf 1157533965415399438) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16846119123) (lf 7305658328797149446158) (lf 16846119123) (lf 16846119123)) (lf 3293453) (lf 7895918111459421437968))) (node (node (node (lf 92918464454789) (lf 7379517376979811090472) (lf 92918464454789) (lf 92918464454789)) (node (lf 8523341855) (lf 17248600134) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 1126034055449444374) (lf 1908841) (lf 1908841)) (lf 3490139)) (node (node (lf 14295474309) (lf 9372062981116543303732) (lf 14295474309) (lf 14295474309)) (node (lf 12322848423588720590862) (lf 8559982879317617229832) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727597867061) (lf 1126015363751493668) (lf 68727597867061) (lf 68727597867061)) (lf 927820693310562320)) (node (node (lf 1319069) (lf 9372063002007264231514) (lf 1319069) (lf 1319069)) (node (lf 103367511432038939215151174) (lf 1071954575231434764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852675792889672658288700) (lf 135255903092846) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963870381587218467)) (node (node (lf 16308920467) (lf 2105366) (lf 16308920467) (lf 16308920467)) (node (lf 16980353243) (lf 134149948997646) (lf 16980353243) (lf 16980353243)) (lf 3244315) (lf 9150404794865009737744))) (node (node (node (lf 15944059559947) (lf 9371909852132142661672) (lf 15944059559947) (lf 15944059559947)) (node (lf 581699) (lf 1157552660871446598) (lf 581699) (lf 581699)) (node (lf 8255299691) (lf 97866870046746) (lf 8255299691) (lf 8255299691)) (lf 3342697)) (node (node (lf 10330573015638421454856) (lf 9371909859828724056118) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 5436465169) (lf 134149546344456) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 135251071254566) (lf 69826975031351) (lf 69826975031351)) (lf 954848888547205148)) (node (node (lf 127005875314855) (lf 1157559253780561928) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973401673) (lf 1071984262045827084) (lf 5973401673) (lf 5973401673)) (node (lf 9445881518900173848766) (lf 9076843034835289964626) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 1117005965339246659)) (node (node (lf 93696104730989123407855654) (lf 17248239642) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967070935) (lf 1098962979258581014) (lf 14967070935) (lf 14967070935)) (lf 3260711) (lf 9371765728147973521432)))) (node (node (node (node (lf 9798992004) (lf 900806791724908574) (lf 9798992004) (lf 9798992004)) (node (lf 8120639529) (lf 801732003941990438) (lf 8120639529) (lf 8120639529)) (node (lf 2105565) (lf 891810587452260374) (lf 2105565) (lf 2105565)) (lf 3547567)) (node (node (lf 86871083442310) (lf 1080973869248479278) (lf 86871083442310) (lf 86871083442310)) (node (lf 1646665) (lf 639585914816921608) (lf 1646665) (lf 1646665)) (node (lf 13503584176538449985582) (lf 801731996492808228) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3424633)) (node (node (lf 14698111123) (lf 9372062992111659581512) (lf 14698111123) (lf 14698111123)) (node (lf 120410953392339) (lf 9529573388) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393785) (lf 8560181060790966075442) (lf 66528440393785) (lf 66528440393785)) (lf 1116979577059827742)) (node (node (lf 128105521160329) (lf 88520215674894) (lf 128105521160329) (lf 128105521160329)) (node (lf 67626341195803) (lf 9224065669270903930894) (lf 67626341195803) (lf 67626341195803)) (lf 3326211) (lf 1144046255204073507))) (node (node (node (lf 22541666230281) (lf 9298239963929923944478) (lf 22541666230281) (lf 22541666230281)) (node (lf 2056383) (lf 891810593559330866) (lf 2056383) (lf 2056383)) (node (lf 2007269) (lf 1126008766681628694) (lf 2007269) (lf 2007269)) (lf 3227987)) (node (node (lf 12013756563) (lf 1117012562409111598) (lf 12013756563) (lf 12013756563)) (node (lf 14631420108) (lf 7748272096877392019464) (lf 14631420108) (lf 14631420108)) (node (lf 16846332147) (lf 15972810788) (lf 16846332147) (lf 16846332147)) (lf 3506557)) (node (node (lf 86441664369572614550765582) (lf 9372081013107238862932) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14832804051) (lf 137447141048332) (lf 14832804051) (lf 14832804051)) (node (lf 69827243630683) (lf 135253218738246) (lf 69827243630683) (lf 69827243630683)) (lf 119852807602211)) (node (node (lf 3288670225) (lf 1157559254183215118) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956933029675162) (lf 9224119712466432475150) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440913) (lf 9371657637358869921808))) (node (node (node (lf 110511187435657) (lf 9371765736944066543656) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819292319) (lf 17248698450) (lf 12819292319) (lf 12819292319)) (node (lf 66527500509225) (lf 891797393312612378) (lf 66527500509225) (lf 66527500509225)) (lf 3408225)) (node (node (lf 954848893111255172) (lf 9150485880549023481910) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16040730831) (lf 9224119709167897591816) (lf 16040730831) (lf 16040730831)) (node (lf 136905641205941) (lf 1126035154961088548) (lf 136905641205941) (lf 136905641205941)) (lf 1143993478645309456)) (node (node (lf 319523) (lf 9372081032898448162936) (lf 319523) (lf 319523)) (node (lf 135804250415315) (lf 15972810764) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606975708) (lf 137455463252086) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1135007169977540662)) (node (node (lf 64324987412517) (lf 141301337702422) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832803997) (lf 9224263827654508593166) (lf 14832803997) (lf 14832803997)) (lf 3391773) (lf 8043744265628499492880))) (node (node (node (lf 81000833945388945089052676) (lf 9372026945722454507560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1468216364308684866) (lf 1157562556476244038) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16980418765) (lf 115459056353306) (lf 16980418765) (lf 16980418765)) (lf 3309935)) (node (node (lf 12416393353) (lf 9372026953419035902006) (lf 12416393353) (lf 12416393353)) (node (lf 7583965257) (lf 8781541966586139164680) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537855774774) (lf 9076689888258703278118) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1144000075715338268)) (node (node (lf 126456052383911) (lf 10804707340) (lf 126456052383911) (lf 126456052383911)) (node (lf 8120901717) (lf 1126035154961088524) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 9003083092232709718120) (lf 1056889) (lf 1056889)) (lf 1117009263874179139)) (node (node (lf 135802102669479) (lf 1157552657918656538) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038159) (lf 294934) (lf 14967038159) (lf 14967038159)) (lf 3457321) (lf 9372026936926361485336)))) (node (node (node (node (lf 2483134469) (lf 1116979577059917854) (lf 2483134469) (lf 2483134469)) (node (lf 12416639129) (lf 891803996489564198) (lf 12416639129) (lf 12416639129)) (node (lf 1777825) (lf 13288128534) (lf 1777825) (lf 1777825)) (lf 3260743)) (node (node (lf 113260302033030) (lf 1080977167783411758) (lf 113260302033030) (lf 113260302033030)) (node (lf 99135754527527676485877768) (lf 945830694041518088) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139654084813030) (lf 1071947978161569828) (lf 139654084813030) (lf 139654084813030)) (lf 3162491)) (node (node (lf 51129237069837) (lf 9372062994310682837068) (lf 51129237069837) (lf 51129237069837)) (node (lf 1089990970954121427) (lf 1098956382188716044) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775554793) (lf 8560235103986494619698) (lf 136905775554793) (lf 136905775554793)) (lf 1144001175226966046)) (node (node (lf 1044936279962468488) (lf 141296773922830) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 104576584825608357357961242) (lf 891790796242845710) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3482023) (lf 5829873768000938803216))) (node (node (node (lf 9740205152083120300036) (lf 900812289283047464) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 137451705614490) (lf 1157555958064201778) (lf 137451705614490) (lf 137451705614490)) (node (lf 15638257831) (lf 1071984262045827094) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 14295441555) (lf 1135043453861691438) (lf 14295441555) (lf 14295441555)) (node (lf 1679437) (lf 9076437670186895654920) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 945864778902454308) (lf 16577880275) (lf 16577880275)) (lf 702640711203520528)) (node (node (lf 999903581619609754) (lf 9150666042126304673878) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1098999269854716114) (lf 945847186716147724) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067229403) (lf 134154512400466) (lf 139105067229403) (lf 139105067229403)) (lf 136347495456814)) (node (node (lf 1378131176279400482) (lf 88521021014038) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 6241820749) (lf 8560090969007209201678) (lf 6241820749) (lf 6241820749)) (lf 3326231) (lf 963849490866225168))) (node (node (node (lf 7379382255801213173892) (lf 9371846801737359360040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96718788214909369626001440) (lf 17248927854) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 132506789388457) (lf 1107970178647621658) (lf 132506789388457) (lf 132506789388457)) (lf 3162467)) (node (node (lf 954862087519273092) (lf 9150512902146787754038) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 13893165199) (lf 8560090965708674318344) (lf 13893165199) (lf 13893165199)) (node (lf 9298276040563618382004) (lf 8781451911086266007590) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 981868287690563608)) (node (node (lf 1315073083908046852) (lf 141303619682337) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 135804653068487) (lf 945864778902454284) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186634616894) (lf 8781695123058330501190) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1117002666804314179)) (node (node (lf 16443187381) (lf 141303216979990) (lf 16443187381) (lf 16443187381)) (node (lf 8523604059) (lf 9076842997451894620174) (lf 8523604059) (lf 8523604059)) (lf 3178789) (lf 6715317487938654404632))) (node (node (node (lf 25840603766799) (lf 1116991671687872558) (lf 25840603766799) (lf 25840603766799)) (node (lf 127007486189767) (lf 1157560358258262098) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 135250265948186) (lf 1957999) (lf 1957999)) (lf 3441009)) (node (node (lf 972878685320454280) (lf 8855365006862502707272) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16174948559) (lf 8781596009781667708936) (lf 16174948559) (lf 16174948559)) (node (lf 140204310421687) (lf 9224317884044176670758) (lf 140204310421687) (lf 140204310421687)) (lf 819741998096760862)) (node (node (lf 1384489) (lf 97867339808780) (lf 1384489) (lf 1384489)) (node (lf 14564384981) (lf 9529638926) (lf 14564384981) (lf 14564384981)) (lf 2105593) (lf 1080981565829988387)) (node (node (lf 855785096552530086) (lf 1157560354500165658) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14966972575) (lf 130849265975318) (lf 14966972575) (lf 14966972575)) (lf 3162419) (lf 6715326497336932417564))))) (node (node (node (node (node (lf 548869) (lf 9298239962830412316700) (lf 548869) (lf 548869)) (node (lf 1107989974220161190) (lf 2105380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 891803990382395414) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 43433863536651) (lf 963870381587218478) (lf 43433863536651) (lf 43433863536651)) (node (lf 118211393151111) (lf 1157562558757945448) (lf 118211393151111) (lf 118211393151111)) (node (lf 69826572574767) (lf 9224263834251578359834) (lf 69826572574767) (lf 69826572574767)) (lf 3211639)) (node (node (lf 1270064574820999178) (lf 8855401035659521736776) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 16174948497) (lf 9076842994153359736840) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957968232630) (lf 108863597101106) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 954849988058832926)) (node (node (lf 89462576903014139050622984) (lf 141300532297740) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 16711885013) (lf 1125977980355657742) (lf 16711885013) (lf 16711885013)) (lf 3219847) (lf 1144031961552699459))) (node (node (node (lf 11208351879) (lf 9150404802561591132190) (lf 11208351879) (lf 11208351879)) (node (lf 12416524441) (lf 1157555957258895398) (lf 12416524441) (lf 12416524441)) (node (lf 194620672196642) (lf 16509747222) (lf 194620672196642) (lf 194620672196642)) (lf 3490121)) (node (node (lf 82209907429036952849072136) (lf 1135023662652096558) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1044953874766045382) (lf 1125974681820692488) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13577380161132323012656) (lf 891810587452260388) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3277179)) (node (node (lf 17044242358287) (lf 9371909873022863589454) (lf 17044242358287) (lf 17044242358287)) (node (lf 1744981) (lf 135247849242636) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 9076870038840868192306) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 100060054863918)) (node (node (lf 11142112670088899641358) (lf 10805690382) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14967070931) (lf 1125977980355772430) (lf 14967070931) (lf 14967070931)) (lf 3211529) (lf 6715326490739862650896))) (node (node (node (lf 92919001325703) (lf 1116985074618056744) (lf 92919001325703) (lf 92919001325703)) (node (lf 8523341879) (lf 13288128545) (lf 8523341879) (lf 8523341879)) (node (lf 16577781927) (lf 1108016358136594454) (lf 16577781927) (lf 16577781927)) (lf 3473751)) (node (node (lf 14295441541) (lf 8855419039062914973748) (lf 14295441541) (lf 14295441541)) (node (lf 44535523106831) (lf 693629111821877256) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224480056519836713138) (lf 1044950569250865188) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 900799095143686160)) (node (node (lf 270361) (lf 9150666044325327929434) (lf 270361) (lf 270361)) (node (lf 65426781003799) (lf 891810587452260364) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846315739) (lf 135255500439656) (lf 16846315739) (lf 16846315739)) (lf 1144013269854871604)) (node (node (lf 133602945179827) (lf 97867339808790) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369885) (lf 115458251046926) (lf 8389369885) (lf 8389369885)) (lf 3490073) (lf 7379517363785671557136))) (node (node (node (lf 1006739467) (lf 8043744278822639026216) (lf 1006739467) (lf 1006739467)) (node (lf 2105529) (lf 16778535034) (lf 2105529) (lf 2105529)) (node (lf 9150634525732254580904) (lf 7748380193164053757978) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342691)) (node (node (lf 1252047979033067543) (lf 8855401025763917086774) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1712209) (lf 115457848393736) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 127554489745446) (lf 69827109511255) (lf 69827109511255)) (lf 85766403637276)) (node (node (lf 1324083581899038754) (lf 1157533965012746248) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1108007568621101254) (lf 1044950569250865164) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445881521099734106302) (lf 9224480031222948347974) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 981897974504865827)) (node (node (lf 65424633258007) (lf 1157516374034399258) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523604047) (lf 10334978070) (lf 8523604047) (lf 8523604047)) (lf 3162407) (lf 7379517368183718068248)))) (node (node (node (node (lf 1106053) (lf 7379454321087469649950) (lf 1106053) (lf 1106053)) (node (lf 3825639465) (lf 141303216980004) (lf 3825639465) (lf 3825639465)) (node (lf 1826977) (lf 1107976775717404694) (lf 1826977) (lf 1826977)) (lf 3408193)) (node (node (lf 9961593105864873598986) (lf 1144014369366392878) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1035941177416278150) (lf 1157560360539963508) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438094895) (lf 9224443978236673507354) (lf 69826438094895) (lf 69826438094895)) (lf 3309943)) (node (node (lf 14698127515) (lf 8855419050058031251528) (lf 14698127515) (lf 14698127515)) (node (lf 1522263958689046594) (lf 78067741605900) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 2039929) (lf 135251876560946) (lf 2039929) (lf 2039929)) (lf 981871586225709086)) (node (node (lf 101716168335497) (lf 141303619682316) (lf 101716168335497) (lf 101716168335497)) (node (lf 16711884953) (lf 7748326143371455447054) (lf 16711884953) (lf 16711884953)) (lf 3285391) (lf 1144034160575987747))) (node (node (node (lf 13745036271621) (lf 8855364983772758523934) (lf 13745036271621) (lf 13745036271621)) (node (lf 1564851) (lf 1157562554328760358) (lf 1564851) (lf 1564851)) (node (lf 16242229476) (lf 1071965570347876374) (lf 16242229476) (lf 16242229476)) (lf 3359055)) (node (node (lf 1269907) (lf 1117010363385823278) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443769480) (lf 6567680476157833232392) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145169) (lf 13288128548) (lf 16175145169) (lf 16175145169)) (lf 3391869)) (node (node (lf 52228882915343) (lf 9372062995410194464846) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531287651155116117) (lf 1071941381091704844) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 69827377979499) (lf 127556637229126) (lf 69827377979499) (lf 69827377979499)) (lf 113254932701230)) (node (node (lf 3288719401) (lf 1157540562485264398) (lf 3288719401) (lf 3288719401)) (node (lf 14698569883) (lf 7748380186566983991310) (lf 14698569883) (lf 14698569883)) (lf 3211535) (lf 8855148803294062952464))) (node (node (node (lf 110510650499205) (lf 7896026211044618059816) (lf 110510650499205) (lf 110510650499205)) (node (lf 1564855) (lf 14093533217) (lf 1564855) (lf 1564855)) (node (lf 66528037642313) (lf 1126035154961088534) (lf 66528037642313) (lf 66528037642313)) (lf 3539291)) (node (node (lf 14295670941) (lf 9372080995515052818484) (lf 14295670941) (lf 14295670941)) (node (lf 12322920481182758518798) (lf 9127100424) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 66528305913909) (lf 1126027458379579428) (lf 66528305913909) (lf 66528305913909)) (lf 954842291477438480)) (node (node (lf 1319065) (lf 9298276037806919712880) (lf 1319065) (lf 1319065)) (node (lf 103366625961301253300994070) (lf 13288128524) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020102025499227422780) (lf 137454926381166) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 963870381587324982)) (node (node (lf 1089971177462849682) (lf 108862456250390) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14832853149) (lf 135249460641806) (lf 14832853149) (lf 14832853149)) (lf 3277083) (lf 9371765723749927010320))) (node (node (node (lf 42333143932939) (lf 8855419032465845207080) (lf 42333143932939) (lf 42333143932939)) (node (lf 680003) (lf 1157555959406379078) (lf 680003) (lf 680003)) (node (lf 1974501) (lf 7305712378589747757082) (lf 1974501) (lf 1974501)) (lf 3211631)) (node (node (lf 10330573028833030774806) (lf 9371927874227233570870) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 5436448841) (lf 135249057988616) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923154006) (lf 137450094542886) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 963856087936163868)) (node (node (lf 127004935774343) (lf 1157560353292206088) (lf 127004935774343) (lf 127004935774343)) (node (lf 8120901719) (lf 1108013059601661964) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 9003083080138081812562) (lf 2105473) (lf 2105473)) (lf 1144027563506122787)) (node (node (lf 93696104730989123407757334) (lf 891801247240732698) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967070927) (lf 1125984577425457174) (lf 14967070927) (lf 14967070927)) (lf 3309863) (lf 9371846792941266337816)))) (node (node (node (node (lf 1089541) (lf 927828389891784734) (lf 1089541) (lf 1089541)) (node (lf 8120639513) (lf 1157522971909570598) (lf 8120639513) (lf 8120639513)) (node (lf 1810593) (lf 945853783786012694) (lf 1810593) (lf 1810593)) (lf 3162439)) (node (node (lf 927828394321764486) (lf 1117002666804314158) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 57729259986953) (lf 693629111150673928) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058063) (lf 11140382756) (lf 132507192058063) (lf 132507192058063)) (lf 3449251)) (node (node (lf 981871590655615122) (lf 9372081006510169096264) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 133605092925651) (lf 945833992576417804) (lf 133605092925651) (lf 133605092925651)) (node (lf 113643749955258445950812216) (lf 8781541989675883348018) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1116979577060089886)) (node (node (lf 101166412513416) (lf 141296773808142) (lf 101166412513416) (lf 101166412513416)) (node (lf 67626072694811) (lf 747675606019506190) (lf 67626072694811) (lf 67626072694811)) (lf 3350935) (lf 1144046255204073539))) (node (node (node (lf 40133852274697) (lf 9372026940224896368670) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466523) (lf 1157533967831318578) (lf 1466523) (lf 1466523)) (node (lf 16040927463) (lf 1044950569250865174) (lf 16040927463) (lf 16040927463)) (lf 3277139)) (node (node (lf 14161240211) (lf 1135026961187029038) (lf 14161240211) (lf 14161240211)) (node (lf 1687756) (lf 8559928836122088685576) (lf 1687756) (lf 1687756)) (node (lf 16443662547) (lf 16375513124) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 105014032031887) (lf 8855419057754612645974) (lf 105014032031887) (lf 105014032031887)) (node (lf 16443416787) (lf 801731996492808204) (lf 16443416787) (lf 16443416787)) (node (lf 13946306041455445885018) (lf 137452242026566) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 119852807774254)) (node (node (lf 7583703081) (lf 1107974028549603342) (lf 7583703081) (lf 7583703081)) (node (lf 6241869909) (lf 97866064740366) (lf 6241869909) (lf 6241869909)) (lf 3211543) (lf 7379454313390888255504))) (node (node (node (lf 110512261177481) (lf 7600959370658021179432) (lf 110512261177481) (lf 110512261177481)) (node (lf 17114325175) (lf 15570575464) (lf 17114325175) (lf 17114325175)) (node (lf 1621357445551554600) (lf 945840589646364698) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3440993)) (node (node (lf 954862087519273106) (lf 9371846809433940754486) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 14027448463) (lf 97865662087176) (lf 14027448463) (lf 14027448463)) (node (lf 136905641074869) (lf 97867675353126) (lf 136905641074869) (lf 136905641074869)) (lf 1143993478645571600)) (node (node (lf 417827) (lf 2105377) (lf 417827) (lf 417827)) (node (lf 135804250415303) (lf 16375513100) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 8560235114981610897478) (lf 2089087) (lf 2089087)) (lf 1144014369366392867)) (node (node (lf 11363716797751741530148) (lf 127554154201110) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832738461) (lf 8560235084195285319694) (lf 14832738461) (lf 14832738461)) (lf 3440925) (lf 9372026932528314974224))) (node (node (node (lf 9887797105876965343236) (lf 9372062974519473537064) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1468220762355195970) (lf 1157552661676752978) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1876173) (lf 127553684439066) (lf 1876173) (lf 1876173)) (lf 3342703)) (node (node (lf 14563877001) (lf 9372062982216054931510) (lf 14563877001) (lf 14563877001)) (node (lf 7583965201) (lf 9076689871766028861448) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672243) (lf 8781596026274342125606) (lf 140204444672243) (lf 140204444672243)) (lf 86864505888798)) (node (node (lf 126455112851590) (lf 88521021014028) (lf 126455112851590) (lf 126455112851590)) (node (lf 5973385241) (lf 78067741671438) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 9076870068527682142312) (lf 1056881) (lf 1056881)) (lf 1144030862041055299)) (node (node (lf 105015642841255) (lf 1157555956453589018) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114587351) (lf 108856349065238) (lf 17114587351) (lf 17114587351)) (lf 3359023) (lf 9372062965723380514840)))) (node (node (node (node (lf 1122437) (lf 1134993975837835294) (lf 1122437) (lf 1122437)) (node (lf 16711622839) (lf 1157533967026012198) (lf 16711622839) (lf 16711622839)) (node (lf 2105553) (lf 14093533206) (lf 2105553) (lf 2105553)) (lf 3293511)) (node (node (lf 1187857) (lf 1117005965339246638) (lf 1187857) (lf 1187857)) (node (lf 128107132035271) (lf 1044909887320064008) (lf 128107132035271) (lf 128107132035271)) (node (lf 131957436235982) (lf 1098969576328445988) (lf 131957436235982) (lf 131957436235982)) (lf 3187075)) (node (node (lf 10478164998020239958042) (lf 9372081008709192351820) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 981902380739747986) (lf 1107963581577674764) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775456441) (lf 8781596032871411892274) (lf 136905775456441) (lf 136905775456441)) (lf 900812289283219496)) (node (node (lf 127555698237576) (lf 747686058359308302) (lf 127555698237576) (lf 127555698237576)) (node (lf 14832853203) (lf 945833992576598030) (lf 14832853203) (lf 14832853203)) (lf 3514795) (lf 6715317483540607893520))) (node (node (node (lf 9740205152083657170948) (lf 927833887449923624) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8389107765) (lf 1157559256599134258) (lf 8389107765) (lf 8389107765)) (node (lf 16577847527) (lf 1099005860212703254) (lf 16577847527) (lf 16577847527)) (lf 3424597)) (node (node (lf 14295670931) (lf 1144050653250650158) (lf 14295670931) (lf 14295670931)) (node (lf 182525104881741) (lf 9224011622776840503304) (lf 182525104881741) (lf 182525104881741)) (node (lf 16577880243) (lf 1044943972181000228) (lf 16577880243) (lf 16577880243)) (lf 711647908310794256)) (node (node (lf 8191210140627843104910) (lf 9372026971011221946454) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1761367) (lf 1071947978161569804) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 135254024044626) (lf 16980599027) (lf 16980599027)) (lf 138546787147822)) (node (node (lf 1378131176279400482) (lf 141297579147286) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8389369941) (lf 8781451897892126474254) (lf 8389369941) (lf 8389369941)) (lf 3375385) (lf 1080943082922688528))) (node (node (node (lf 7379454313395251101828) (lf 7896134297435675148328) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1564857) (lf 16375881844) (lf 1564857) (lf 1564857)) (node (lf 128108474212521) (lf 1125984577425539098) (lf 128108474212521) (lf 128108474212521)) (lf 3195235)) (node (node (lf 30238650343447) (lf 9371873831031705026614) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040845519) (lf 8781451894593591590920) (lf 16040845519) (lf 16040845519)) (node (lf 9150688575524852891828) (lf 9076599816266155704358) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1080947480969371672)) (node (node (lf 10773132748219717271556) (lf 141296371073032) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9076798002144061571270) (lf 1044943972181000204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186097745982) (lf 9003056051943247773766) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1144024264971190339)) (node (node (lf 134152768102578) (lf 141303619682326) (lf 134152768102578) (lf 134152768102578)) (node (lf 6376087583) (lf 9224416950041839468558) (lf 6376087583) (lf 6376087583)) (lf 3195173) (lf 7895909108658213191704))) (node (node (node (lf 43432789811215) (lf 1144013269854748718) (lf 43432789811215) (lf 43432789811215)) (node (lf 113812943986823) (lf 1157562557281550418) (lf 113812943986823) (lf 113812943986823)) (node (lf 69826572574827) (lf 137449289236506) (lf 69826572574827) (lf 69826572574827)) (lf 3457393)) (node (node (lf 1269787) (lf 9150512912042392404040) (lf 1269787) (lf 1269787)) (node (lf 14027448465) (lf 9002956938666584981512) (lf 14027448465) (lf 14027448465)) (node (lf 135805995245751) (lf 9003083055948826001446) (lf 135805995245751) (lf 135805995245751)) (lf 900806791725080606)) (node (node (lf 22542605918217) (lf 141299189956620) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564384969) (lf 945833992576483342) (lf 14564384969) (lf 14564384969)) (lf 2105585) (lf 1080981565829988419)) (node (node (lf 9076653869361651925158) (lf 91270269943844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587295) (lf 135247849357334) (lf 17114587295) (lf 17114587295)) (lf 3195187) (lf 7895918118056491204636))))) (node (node (node (node (node (lf 286731) (lf 9372026939125384740892) (lf 286731) (lf 286731)) (node (lf 1515577) (lf 141300532297764) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 945847186716147734) (lf 1827033) (lf 1827033)) (lf 3424567)) (node (node (lf 43433863667727) (lf 1080963973643681838) (lf 43433863667727) (lf 43433863667727)) (node (lf 127008023044231) (lf 1157559260625666158) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856700463) (lf 9224317877447106904090) (lf 62129856700463) (lf 62129856700463)) (lf 3228023)) (node (node (lf 1270064574955216906) (lf 9150548940839411433544) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1728595) (lf 9224416946743304585224) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 115460666966066) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963857187447529502)) (node (node (lf 89464347826477860678582308) (lf 141302814277644) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14564368537) (lf 693632410356760590) (lf 14564368537) (lf 14564368537)) (lf 3227907) (lf 1080983764853276707))) (node (node (node (lf 13355835527) (lf 9371765731446508404766) (lf 13355835527) (lf 13355835527)) (node (lf 16711622825) (lf 1157559255793827878) (lf 16711622825) (lf 16711622825)) (node (lf 1892581) (lf 16778215446) (lf 1892581) (lf 1892581)) (lf 3440973)) (node (node (lf 114359947894926) (lf 1144030862041055278) (lf 114359947894926) (lf 114359947894926)) (node (lf 972891882211819656) (lf 639585915353808904) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 111225898279995991730552880) (lf 1071954575231434788) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309947)) (node (node (lf 34636696870935) (lf 9150666037728258162766) (lf 34636696870935) (lf 34636696870935)) (node (lf 12544308438262711230546) (lf 84664811470860) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302006923448) (lf 9224443991430813040690) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 109955995164718)) (node (node (lf 11142328850567662002214) (lf 17248141326) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16846151899) (lf 6567788565847425204238) (lf 16846151899) (lf 16846151899)) (lf 3293449) (lf 7379409277394614468624))) (node (node (node (lf 110511187370119) (lf 1134999473395974184) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228243487) (lf 13288874054) (lf 4228243487) (lf 4228243487)) (node (lf 15503777959) (lf 1126030756914511894) (lf 15503777959) (lf 15503777959)) (lf 3539287)) (node (node (lf 14295670937) (lf 9371927873127721943092) (lf 14295670937) (lf 14295670937)) (node (lf 61028197523471) (lf 84671522357256) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 1071972167417741348) (lf 2007157) (lf 2007157)) (lf 918813493921603600)) (node (node (lf 270353) (lf 9298239996915272777818) (lf 270353) (lf 270353)) (node (lf 65427317907527) (lf 945853783786012684) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144052860663513306) (lf 137454523727976) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 927841584031490102)) (node (node (lf 12282388627) (lf 141299189956630) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 127552879132686) (lf 14832853205) (lf 14832853205)) (lf 3522841) (lf 7527091316375616405520))) (node (node (node (lf 1812045835) (lf 8855401018067335692328) (lf 1812045835) (lf 1812045835)) (node (lf 2105505) (lf 17249026170) (lf 2105505) (lf 2105505)) (node (lf 9150666052579047833768) (lf 8781397861293667696666) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211625)) (node (node (lf 1252047979033116695) (lf 9150548930943806783542) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 5436465225) (lf 127552476479496) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 130853024677926) (lf 69827109511223) (lf 69827109511223)) (lf 900805692213452828)) (node (node (lf 1324087979945549858) (lf 1157540562082611208) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1108007568553951430) (lf 1071972167417741324) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099733975230) (lf 8781695129655400267858) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1080977167783411747)) (node (node (lf 65424633159703) (lf 1157522971104264218) (lf 65424633159703) (lf 65424633159703)) (node (lf 6375989279) (lf 1044919782924828694) (lf 6375989279) (lf 6375989279)) (lf 3211559) (lf 7527091320773662916632)))) (node (node (node (node (lf 1204357) (lf 8855193846986918133790) (lf 1204357) (lf 1204357)) (node (lf 3825639449) (lf 137449758998564) (lf 3825639449) (lf 3825639449)) (node (lf 1810649) (lf 1125991174495322134) (lf 1810649) (lf 1810649)) (lf 3473729)) (node (node (lf 113809185431687) (lf 927851479636181038) (lf 113809185431687) (lf 113809185431687)) (node (lf 1035945575462789254) (lf 1157562559563251828) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13503584177088541573198) (lf 9076897047244492931098) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3342711)) (node (node (lf 120407194820755) (lf 9298239987019668127816) (lf 120407194820755) (lf 120407194820755)) (node (lf 1522266157712302146) (lf 747675606019325964) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 66528440393833) (lf 137450899849266) (lf 66528440393833) (lf 66528440393833)) (lf 1080950779503992862)) (node (node (lf 128105521160359) (lf 135250735710220) (lf 128105521160359) (lf 128105521160359)) (node (lf 9150562459341049888920) (lf 8559982882616152113166) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3293443) (lf 1144034160575987779))) (node (node (node (lf 40133315338245) (lf 9371873817837565493278) (lf 40133315338245) (lf 40133315338245)) (node (lf 16845889715) (lf 11946696754) (lf 16845889715) (lf 16845889715)) (node (lf 1908965) (lf 1098987168514752534) (lf 1908965) (lf 1908965)) (lf 3440975)) (node (node (lf 1466515) (lf 1135024762163740718) (lf 1466515) (lf 1466515)) (node (lf 1044953874766045320) (lf 78074452492296) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1153054011731804368) (lf 14093533220) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3416479)) (node (node (lf 52228882882575) (lf 9372081009808703979598) (lf 52228882882575) (lf 52228882882575)) (node (lf 134704738771155) (lf 294924) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979483) (lf 130855172161606) (lf 69827377979483) (lf 69827377979483)) (lf 117653515911203)) (node (node (lf 3288719377) (lf 1157552657113350158) (lf 3288719377) (lf 3288719377)) (node (lf 138003407855771) (lf 8781397854696597929998) (lf 138003407855771) (lf 138003407855771)) (lf 3244303) (lf 9150296708473952649232))) (node (node (node (lf 110512261111941) (lf 8855256902879259574312) (lf 110512261111941) (lf 110512261111941)) (node (lf 1564831) (lf 14094180434) (lf 1564831) (lf 1564831)) (node (lf 66528037642281) (lf 747682203089272858) (lf 66528037642281) (lf 66528037642281)) (lf 3318163)) (node (node (lf 14295670917) (lf 7896107283534492270646) (lf 14295670917) (lf 14295670917)) (node (lf 12322920488879339913230) (lf 1125974681820889096) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329169461) (lf 1108016358136594468) (lf 68727329169461) (lf 68727329169461)) (lf 963849490866135056)) (node (node (lf 1319057) (lf 9372063014101892137072) (lf 1319057) (lf 1319057)) (node (lf 103367511432038939215151126) (lf 14093533196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025498824769596) (lf 135256305746036) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 981884780365135907)) (node (node (lf 1482805) (lf 141300532297750) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 137448483930126) (lf 14832804045) (lf 14832804045)) (lf 3293467) (lf 9371846788543219826704))) (node (node (node (lf 15944059559941) (lf 9150666016837537234984) (lf 15944059559941) (lf 15944059559941)) (node (lf 1630279) (lf 1157559257941311558) (lf 1630279) (lf 1630279)) (node (lf 16980517069) (lf 8781451904489196240922) (lf 16980517069) (lf 16980517069)) (lf 3244399)) (node (node (lf 84628054252200188107210760) (lf 9150666024534118629430) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7583965261) (lf 137448081276936) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537923153974) (lf 7748524314949199642662) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 1080949679992627228)) (node (node (lf 127005875298439) (lf 88520215609356) (lf 127005875298439) (lf 127005875298439)) (node (lf 5973401625) (lf 1126027458379579404) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 9076897078030818508882) (lf 1056895) (lf 1056895)) (lf 1144027563506122819)) (node (node (lf 101717107957927) (lf 1157533966220705818) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587355) (lf 91262015537174) (lf 17114587355) (lf 17114587355)) (lf 3326247) (lf 8043744270026546003992)))) (node (node (node (node (lf 872488965) (lf 963857187447619614) (lf 872488965) (lf 872488965)) (node (lf 12416639157) (lf 11141390374) (lf 12416639157) (lf 12416639157)) (node (lf 1777873) (lf 1071954575231434774) (lf 1777873) (lf 1777873)) (lf 3211591)) (node (node (lf 113259362508934) (lf 1135017065582231598) (lf 113259362508934) (lf 113259362508934)) (node (lf 12101532535098593321030) (lf 9126903816) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 140203773452495) (lf 891803990382395428) (lf 140203773452495) (lf 140203773452495)) (lf 3473785)) (node (node (lf 1286173) (lf 9371900864724097204300) (lf 1286173) (lf 1286173)) (node (lf 133605361361107) (lf 1044913185854963724) (lf 133605361361107) (lf 133605361361107)) (node (lf 113643749955258445145505848) (lf 9076689894855773044786) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1134993975838007326)) (node (node (lf 127555698237606) (lf 725164211931660302) (lf 127555698237606) (lf 127555698237606)) (node (lf 12765696389844770185298) (lf 801718802353258510) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3416479) (lf 6715299469142098378768))) (node (node (node (lf 40134926016521) (lf 9372062969021915398174) (lf 40134926016521) (lf 40134926016521)) (node (lf 2056371) (lf 1157540564901183538) (lf 2056371) (lf 2056371)) (node (lf 16577798375) (lf 1098993765584617494) (lf 16577798375) (lf 16577798375)) (lf 3293523)) (node (node (lf 14161436819) (lf 1117024657037197358) (lf 14161436819) (lf 14161436819)) (node (lf 1786060) (lf 8781289765007005958152) (lf 1786060) (lf 1786060)) (node (lf 16443662515) (lf 16509747236) (lf 16443662515) (lf 16443662515)) (lf 3473791)) (node (node (lf 855771900802187406) (lf 9150566962934502342742) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16443449557) (lf 11140382732) (lf 16443449557) (lf 16443449557)) (node (lf 1702428837122228314) (lf 127557442535506) (lf 1702428837122228314) (lf 1702428837122228314)) (lf 131948911902755)) (node (node (lf 7583703057) (lf 1157560353694859278) (lf 7583703057) (lf 7583703057)) (node (lf 8389369947) (lf 7305712371992677990414) (lf 8389369947) (lf 8389369947)) (lf 3277079) (lf 8855193839290336739344))) (node (node (node (lf 110512261243017) (lf 7896107275837910876200) (lf 110512261243017) (lf 110512261243017)) (node (lf 17114325151) (lf 17248878696) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843598065704) (lf 1044919782924910618) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473761)) (node (node (lf 954862087250788484) (lf 7896134305132256542774) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 14966972615) (lf 7305712368694143107080) (lf 14966972615) (lf 14966972615)) (node (lf 9298276040563618513108) (lf 7305712385186817523750) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 711652308504789016)) (node (node (lf 29139809902597) (lf 141302814277665) (lf 29139809902597) (lf 29139809902597)) (node (lf 122609976631495) (lf 16509747212) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243729007) (lf 9002956972751445442630) (lf 69827243729007) (lf 69827243729007)) (lf 1144014369366499382)) (node (node (lf 12416622771) (lf 141302814277654) (lf 12416622771) (lf 12416622771)) (node (lf 16980353181) (lf 9002956941965119864846) (lf 16980353181) (lf 16980353181)) (lf 3490077) (lf 9372062961325334003728))) (node (node (node (lf 1171471) (lf 9372080988917983051816) (lf 1171471) (lf 1171471)) (node (lf 1468220762757849154) (lf 1157555960211685458) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2072781) (lf 130852219371546) (lf 2072781) (lf 2072781)) (lf 3375473)) (node (node (lf 14564139161) (lf 9372080996614564446262) (lf 14564139161) (lf 14564139161)) (node (lf 14027448525) (lf 9224263824355973709832) (lf 14027448525) (lf 14027448525)) (node (lf 136905775538359) (lf 9002956955159259398182) (lf 136905775538359) (lf 136905775538359)) (lf 86865915265054)) (node (node (lf 1035927981128999046) (lf 141297579147276) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8120901705) (lf 747675606019391502) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 9224480049914646020200) (lf 2105599) (lf 2105599)) (lf 981902372551442467)) (node (node (lf 135801968418983) (lf 1157559254988521498) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038111) (lf 115454224138262) (lf 14967038111) (lf 14967038111)) (lf 3440943) (lf 9372080980121890029592)))) (node (node (node (node (lf 9597689991) (lf 1144001175226794014) (lf 9597689991) (lf 9597689991)) (node (lf 12416622761) (lf 1157540564095877158) (lf 12416622761) (lf 12416622761)) (node (lf 1712289) (lf 15570108438) (lf 1712289) (lf 1712289)) (lf 3342663)) (node (node (lf 9346855575561) (lf 1135020364117164078) (lf 9346855575561) (lf 9346855575561)) (node (lf 128107668906183) (lf 1071931485486940168) (lf 128107668906183) (lf 128107668906183)) (node (lf 139654084813006) (lf 1107976775717404708) (lf 139654084813006) (lf 139654084813006)) (lf 3195259)) (node (node (lf 10478164998020239958028) (lf 8855401038958056620110) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1089988771796639890) (lf 180236) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775325369) (lf 9076743938051301589042) (lf 136905775325369) (lf 136905775325369)) (lf 981877083783626787)) (node (node (lf 26941189316623) (lf 1157516373229092878) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510733439131) (lf 1044913185855143950) (lf 121510733439131) (lf 121510733439131)) (lf 3547567) (lf 6198817656675055681552))) (node (node (node (lf 84122371432583) (lf 963862685005758504) (lf 84122371432583) (lf 84122371432583)) (node (lf 8389107741) (lf 1107983375673507890) (lf 8389107741) (lf 8389107741)) (node (lf 16040911047) (lf 1108013059601661974) (lf 16040911047) (lf 16040911047)) (lf 3490133)) (node (node (lf 12147990681) (lf 1144052852273938478) (lf 12147990681) (lf 12147990681)) (node (lf 1712333) (lf 74769206788104) (lf 1712333) (lf 1712333)) (node (lf 16846315731) (lf 1071965570347876388) (lf 16846315731) (lf 16846315731)) (lf 711647910458277904)) (node (node (lf 999903581619609742) (lf 9298276023513268551766) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 48934106587207) (lf 1098969576328445964) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599003) (lf 137453047332946) (lf 16980599003) (lf 16980599003)) (lf 139646432821283)) (node (node (lf 168228769128482) (lf 10804822038) (lf 168228769128482) (lf 168228769128482)) (node (lf 6241820701) (lf 9076599803072016171022) (lf 6241820701) (lf 6241820701)) (lf 3408153) (lf 1116971880478523408))) (node (node (node (lf 7379454317793297612932) (lf 8855364989270316662824) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564833) (lf 17248977012) (lf 1564833) (lf 1564833)) (node (lf 9150666052579048063176) (lf 6567788572444494970906) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3228003)) (node (node (lf 47830836387863) (lf 8855392018564662329398) (lf 47830836387863) (lf 47830836387863)) (node (lf 14966972559) (lf 9076599799773481287688) (lf 14966972559) (lf 14966972559)) (node (lf 9298262528114529304756) (lf 9224173768856100552742) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1116976278525206552)) (node (node (lf 1315079680977813508) (lf 1157503178686709768) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 999917878962176198) (lf 1071965570347876364) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578889967) (lf 9076843028238220197958) (lf 140204578889967) (lf 140204578889967)) (lf 1144026463994478659)) (node (node (lf 1499191) (lf 135250735710230) (lf 1499191) (lf 1499191)) (node (lf 6376054863) (lf 9076897040647423164430) (lf 6376054863) (lf 6376054863)) (lf 3260709) (lf 6715326495137909162008))) (node (node (node (lf 43433863553039) (lf 900819985864507438) (lf 43433863553039) (lf 43433863553039)) (node (lf 127008023060679) (lf 1157555961688080488) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929871) (lf 8560181047596826542106) (lf 62129856929871) (lf 62129856929871)) (lf 3482023)) (node (node (lf 17044376608779) (lf 9371873840927309676616) (lf 17044376608779) (lf 17044376608779)) (node (lf 14027432137) (lf 9076743914961557405704) (lf 14027432137) (lf 14027432137)) (node (lf 135805189939383) (lf 9076870032243798425638) (lf 135805189939383) (lf 135805189939383)) (lf 918821190502998046)) (node (node (lf 57727112241189) (lf 1318924) (lf 57727112241189) (lf 57727112241189)) (node (lf 16711885015) (lf 1071934784021905422) (lf 16711885015) (lf 16711885015)) (lf 3162371) (lf 1135024762163740707)) (node (node (lf 1107989974287311026) (lf 141298384551972) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 729169) (lf 137447141048342) (lf 729169) (lf 729169)) (lf 3277107) (lf 7896026204447548293148))))) (node (node (node (node (node (lf 548875) (lf 9372062967922403770396) (lf 548875) (lf 548875)) (node (lf 3825655849) (lf 141301337702436) (lf 3825655849) (lf 3825655849)) (node (lf 1827025) (lf 1071947978161569814) (lf 1827025) (lf 1827025)) (lf 3506487)) (node (node (lf 9961593097067841052682) (lf 1116992771199516718) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1035945575865450695) (lf 1157560360137310318) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 69826438324303) (lf 9003083049351756234778) (lf 69826438324303) (lf 69826438324303)) (lf 3252619)) (node (node (lf 10671595675) (lf 9298122893429356281928) (lf 10671595675) (lf 10671595675)) (node (lf 50033618231379) (lf 9003083039456151584776) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957162926262) (lf 127555295051826) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 963857187447791646)) (node (node (lf 89464347826477860678582280) (lf 130852689133580) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16711885001) (lf 6125012664882062114830) (lf 16711885001) (lf 16711885001)) (lf 3252619) (lf 1117012562409111587))) (node (node (node (lf 13356032135) (lf 7896107270340352737310) (lf 13356032135) (lf 13356032135)) (node (lf 16711622809) (lf 1107976778603741222) (lf 16711622809) (lf 16711622809)) (node (lf 1990885) (lf 945864778902454294) (lf 1990885) (lf 1990885)) (lf 3457357)) (node (node (lf 936836693155233928) (lf 981902372551442478) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1044949476249747592) (lf 5682236760618164142088) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13577380161131920359472) (lf 1107983372787269668) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3342715)) (node (node (lf 52228882915351) (lf 9298239990318203011150) (lf 52228882915351) (lf 52228882915351)) (node (lf 1531274456747122770) (lf 747682203089190924) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 9445854496202495295672) (lf 9224480020227832070194) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 112155286855726)) (node (node (lf 11142328842871013425166) (lf 891801246435426318) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14967070875) (lf 91268994875406) (lf 14967070875) (lf 14967070875)) (lf 3244301) (lf 7526983229984559317008))) (node (node (node (lf 110512261111943) (lf 1144006672784932904) (lf 110512261111943) (lf 110512261111943)) (node (lf 8523341871) (lf 13288611910) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266164902) (lf 1108019656671526934) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067)) (node (node (lf 12147990661) (lf 9372026952319524274228) (lf 12147990661) (lf 12147990661)) (node (lf 12322920488879407095878) (lf 7305604282303086018568) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 68727597867093) (lf 1108000964973576228) (lf 68727597867093) (lf 68727597867093)) (lf 927820693310300176)) (node (node (lf 1319071) (lf 9372026973210245202010) (lf 1319071) (lf 1319071)) (node (lf 65426780905495) (lf 1044932977064558604) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 134156391448686) (lf 2072701) (lf 2072701)) (lf 954863182198366262)) (node (node (lf 16308953267) (lf 1318934) (lf 16308953267) (lf 16308953267)) (node (lf 14832853197) (lf 130851414065166) (lf 14832853197) (lf 14832853197)) (lf 3195163) (lf 7896026197850478526480))) (node (node (node (lf 1812062219) (lf 9150548923247225389096) (lf 1812062219) (lf 1812062219)) (node (lf 140750240546976) (lf 1157540566243360838) (lf 140750240546976) (lf 140750240546976)) (node (lf 9150666052578913616040) (lf 9224119719063502241818) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309929)) (node (node (lf 1253401) (lf 9298122883533751631926) (lf 1253401) (lf 1253401)) (node (lf 7583965263) (lf 130851011411976) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 134151559610406) (lf 66528440148023) (lf 66528440148023)) (lf 918820090991370268)) (node (node (lf 1324087980348203042) (lf 1157552656710696968) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1777753) (lf 1126015363751493644) (lf 1777753) (lf 1777753)) (node (lf 9445881521099197104318) (lf 9003056058540317540434) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1080977167783411779)) (node (node (lf 93694038668630720082395158) (lf 10805788698) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523603999) (lf 1071941381091704854) (lf 8523603999) (lf 8523603999)) (lf 3227943) (lf 7896026202248525037592)))) (node (node (node (node (lf 1204359) (lf 9150341752166807830558) (lf 1204359) (lf 1204359)) (node (lf 8120639541) (lf 141304022384676) (lf 8120639541) (lf 8120639541)) (node (lf 1810641) (lf 11945787414) (lf 1810641) (lf 1810641)) (lf 3522881)) (node (node (lf 113810124955783) (lf 963880277192015918) (lf 113810124955783) (lf 113810124955783)) (node (lf 1035945575865442438) (lf 1157562559697469558) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13503521126143666798638) (lf 9224480007033692536858) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3408249)) (node (node (lf 14698143899) (lf 9372026963314640552008) (lf 14698143899) (lf 14698143899)) (node (lf 1522266157846519874) (lf 801718802353078284) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528440393817) (lf 7748524321546269409330) (lf 66528440393817) (lf 66528440393817)) (lf 1080950779504255006)) (node (node (lf 128104447402121) (lf 141303753916428) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794139) (lf 8781343811501069385742) (lf 1794139) (lf 1794139)) (lf 3318163) (lf 1117024657037197379))) (node (node (node (lf 40133852209157) (lf 8043744273325080887326) (lf 40133852209157) (lf 40133852209157)) (node (lf 1564827) (lf 17248436274) (lf 1564827) (lf 1564827)) (node (lf 16443580645) (lf 1107994367903711254) (lf 16443580645) (lf 16443580645)) (lf 3195219)) (node (node (lf 1728659) (lf 1144031961552699438) (lf 1728659) (lf 1728659)) (node (lf 14698537165) (lf 7305550239107557474312) (lf 14698537165) (lf 14698537165)) (node (lf 16577896691) (lf 15570108452) (lf 16577896691) (lf 16577896691)) (lf 3441021)) (node (node (lf 86441664369572614550798358) (lf 9372026969911710318676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14564368595) (lf 135247849357324) (lf 14564368595) (lf 14564368595)) (node (lf 68727732002907) (lf 134153707094086) (lf 68727732002907) (lf 68727732002907)) (lf 117653516083246)) (node (node (lf 7583703087) (lf 1157555955648282638) (lf 7583703087) (lf 7583703087)) (node (lf 16846119067) (lf 9076545759876487626766) (lf 16846119067) (lf 16846119067)) (lf 3293455) (lf 9297870661063897497616))) (node (node (node (lf 92919001391241) (lf 9150404808059149271080) (lf 92919001391241) (lf 92919001391241)) (node (lf 2089151) (lf 14093918290) (lf 2089151) (lf 2089151)) (node (lf 62129453998121) (lf 10335059994) (lf 62129453998121) (lf 62129453998121)) (lf 3375457)) (node (node (lf 810733705035399300) (lf 8855337975369133785142) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 14027448519) (lf 91268592222216) (lf 14027448519) (lf 14027448519)) (node (lf 134706483601589) (lf 1126030756914511908) (lf 134706483601589) (lf 134706483601589)) (lf 981863889644052496)) (node (node (lf 303139) (lf 9372081028500401651824) (lf 303139) (lf 303139)) (node (lf 119311441748167) (lf 15570108428) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599029) (lf 137455329034356) (lf 16980599029) (lf 16980599029)) (lf 1116992771199623222)) (node (node (lf 31339638579237) (lf 115459526115350) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980353237) (lf 8560181040999756775438) (lf 16980353237) (lf 16980353237)) (lf 3326235) (lf 7896134284241535614992))) (node (node (node (lf 42333143965709) (lf 9298239969427482083368) (lf 42333143965709) (lf 42333143965709)) (node (lf 47834058006599) (lf 1157560357452955718) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974477) (lf 108861986488346) (lf 1974477) (lf 1974477)) (lf 3285391)) (node (node (lf 10330573028833030774792) (lf 9298239977124063477814) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 5436448785) (lf 8560181037701221892104) (lf 5436448785) (lf 5436448785)) (node (lf 1684412239320891446) (lf 8781541983078813581350) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1116978477548462108)) (node (node (lf 100066833784966) (lf 141296773742604) (lf 100066833784966) (lf 100066833784966)) (node (lf 5973385289) (lf 1108016358136594444) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 9224471030620763357266) (lf 1056893) (lf 1056893)) (lf 1080980466318344259)) (node (node (lf 135802102669491) (lf 1157540563290570778) (lf 135802102669491) (lf 135802102669491)) (node (lf 14967070879) (lf 97859890610198) (lf 14967070879) (lf 14967070879)) (lf 3424553) (lf 9371909843336049639448)))) (node (node (node (node (lf 2483101701) (lf 1080950779504082974) (lf 2483101701) (lf 2483101701)) (node (lf 12416639145) (lf 17248337958) (lf 12416639145) (lf 12416639145)) (node (lf 2105561) (lf 1125997771565187094) (lf 2105561) (lf 2105561)) (lf 3227975)) (node (node (lf 113260302041231) (lf 963883575726948398) (lf 113260302041231) (lf 113260302041231)) (node (lf 12101460473106039095304) (lf 891787497707765768) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1144046262788341966) (lf 945847186716147748) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506553)) (node (node (lf 33537051025421) (lf 9372026965513663807564) (lf 33537051025421) (lf 33537051025421)) (node (lf 133605361377491) (lf 1071934784021839884) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955257345633878072) (lf 9224263847445717893170) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1144001175226703902)) (node (node (lf 127554691580040) (lf 1157509776159227918) (lf 127554691580040) (lf 127554691580040)) (node (lf 12765570287955625000986) (lf 9529753614) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3449251) (lf 7895891089861657165840))) (node (node (node (lf 40134926082057) (lf 9372080983420424912926) (lf 40134926082057) (lf 40134926082057)) (node (lf 2056347) (lf 1157552659529269298) (lf 2056347) (lf 2056347)) (node (lf 15638257863) (lf 1126015363751493654) (lf 15638257863) (lf 15638257863)) (lf 3342675)) (node (node (lf 12147957907) (lf 1135039055815114798) (lf 12147957907) (lf 12147957907)) (node (lf 1786062) (lf 9002650693891923230728) (lf 1786062) (lf 1786062)) (node (lf 16846348531) (lf 16778215460) (lf 16846348531) (lf 16846348531)) (lf 3506559)) (node (node (lf 999887088878043278) (lf 9371927891819419615318) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 16443482325) (lf 891803990382395404) (lf 16443482325) (lf 16443482325)) (node (lf 1702429936633856090) (lf 130855977467986) (lf 1702429936633856090) (lf 1702429936633856090)) (lf 131948912074798)) (node (node (lf 1466419) (lf 1157562552718147598) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 7748434229762512535566) (lf 6241869853) (lf 6241869853)) (lf 3293463) (lf 9150341744470226436112))) (node (node (node (lf 6198790635083801870468) (lf 8855337967672552390696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 466993) (lf 15973228654) (lf 466993) (lf 466993)) (node (lf 128108608430249) (lf 1071941381091786778) (lf 128108608430249) (lf 128108608430249)) (lf 3514795)) (node (node (lf 954862087519223940) (lf 8855364996966898057270) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16040714439) (lf 7748434226463977652232) (lf 16040714439) (lf 16040714439)) (node (lf 9298276040563618513076) (lf 7748434242956652068902) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 83567380381720)) (node (node (lf 1315079681179164706) (lf 141303216980001) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 135804116164807) (lf 16778215436) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243663455) (lf 9076743949046417866822) (lf 69827243663455) (lf 69827243663455)) (lf 1080973869248479299)) (node (node (lf 16443154611) (lf 130852689133590) (lf 16443154611) (lf 16443154611)) (node (lf 1826911) (lf 8781695092272004923406) (lf 1826911) (lf 1826911)) (lf 3522847) (lf 9372080975723843518480))) (node (node (node (lf 43431850270731) (lf 819754091852234798) (lf 43431850270731) (lf 43431850270731)) (node (lf 118211393167559) (lf 1108000967859552338) (lf 118211393167559) (lf 118211393167559)) (node (lf 138554573095116) (lf 134150754304026) (lf 138554573095116) (lf 138554573095116)) (lf 3408241)) (node (node (lf 119309428007049) (lf 9371864833728054919240) (lf 119309428007049) (lf 119309428007049)) (node (lf 14027448521) (lf 8560235080896750436360) (lf 14027448521) (lf 14027448521)) (node (lf 136905775440087) (lf 9076743931454231822374) (lf 136905775440087) (lf 136905775440087)) (lf 819741997224189982)) (node (node (lf 126456052375686) (lf 91270269943820) (lf 126456052375686) (lf 126456052375686)) (node (lf 8120901657) (lf 801718802353143822) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 9076897093423981297774) (lf 2105597) (lf 2105597)) (lf 981902372551442499)) (node (node (lf 135802505322663) (lf 1107974029354909722) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587343) (lf 127550328438806) (lf 17114587343) (lf 17114587343)) (lf 3457327) (lf 711654506118758428)))) (node (node (node (node (lf 11208302727) (lf 7379517371482252951582) (lf 11208302727) (lf 11208302727)) (node (lf 12416622745) (lf 1044926383820439590) (lf 12416622745) (lf 12416622745)) (node (lf 9445732885817342951584) (lf 15972810774) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424585)) (node (node (lf 44531361882121) (lf 1144027563506122798) (lf 44531361882121) (lf 44531361882121)) (node (lf 119310502125705) (lf 1098953083653816328) (lf 119310502125705) (lf 119310502125705)) (node (lf 139654017630414) (lf 1125991174495322148) (lf 139654017630414) (lf 139654017630414)) (lf 3219847)) (node (node (lf 120957017759898) (lf 9150548944137946316878) (lf 120957017759898) (lf 120957017759898)) (node (lf 1089990970819895442) (lf 127550328324108) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136904835801273) (lf 9224317890641246437426) (lf 136904835801273) (lf 136904835801273)) (lf 1080956277062393896)) (node (node (lf 34637770711055) (lf 801729253887852558) (lf 34637770711055) (lf 34637770711055)) (node (lf 16846135515) (lf 1071934784022020110) (lf 16846135515) (lf 16846135515)) (lf 3383707) (lf 711647909048991760))) (node (node (node (lf 92918464454791) (lf 981877083783675944) (lf 92918464454791) (lf 92918464454791)) (node (lf 4228309039) (lf 1157560356110778418) (lf 4228309039) (lf 4228309039)) (node (lf 16040911015) (lf 1126027458379579414) (lf 16040911015) (lf 16040911015)) (lf 3359063)) (node (node (lf 14295474329) (lf 9371765743541136310324) (lf 14295474329) (lf 14295474329)) (node (lf 1810637) (lf 801715503818260488) (lf 1810637) (lf 1810637)) (node (lf 16846315699) (lf 1107994367903711268) (lf 16846315699) (lf 16846315699)) (lf 79167924494352)) (node (node (lf 270367) (lf 9372062999808240975958) (lf 270367) (lf 270367)) (node (lf 65426781003847) (lf 1107976775717404684) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114816755) (lf 130857453863016) (lf 17114816755) (lf 17114816755)) (lf 139646432993326)) (node (node (lf 168228903346210) (lf 91270269943830) (lf 168228903346210) (lf 168228903346210)) (node (lf 8389369933) (lf 9224173755661961019406) (lf 8389369933) (lf 8389369933)) (lf 3424537) (lf 1134986279256440848))) (node (node (node (lf 7379454317793767399558) (lf 9150512894450206359592) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2105535) (lf 16510099574) (lf 2105535) (lf 2105535)) (node (lf 9150666052579048063144) (lf 91269800181786) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260771)) (node (node (lf 47832447000599) (lf 9371900852629469298742) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040714383) (lf 9224173752363426136072) (lf 16040714383) (lf 16040714383)) (node (lf 9298276040562678857908) (lf 108862791794726) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1143997876692082712)) (node (node (lf 1368103) (lf 10805641224) (lf 1368103) (lf 1368103)) (node (lf 1108007568621101266) (lf 1107994367903711244) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310388959) (lf 9076870049835984470086) (lf 140204310388959) (lf 140204310388959)) (lf 963883575726948387)) (node (node (lf 30239992635415) (lf 141303753916438) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604055) (lf 9224480000436622770190) (lf 8523604055) (lf 8523604055)) (lf 3309861) (lf 7379454317788934766616))) (node (node (node (lf 25840603750411) (lf 927841584031383598) (lf 25840603750411) (lf 25840603750411)) (node (lf 127007083520135) (lf 1157559260223012968) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129856929839) (lf 8781541976481743814682) (lf 62129856929839) (lf 62129856929839)) (lf 3506545)) (node (node (lf 50029859676187) (lf 9371900862525073948744) (lf 50029859676187) (lf 50029859676187)) (node (lf 16174948557) (lf 8781695088973470040072) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968363734) (lf 9224471006431507546150) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 927828389891694622)) (node (node (lf 57727112241161) (lf 2105356) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564384921) (lf 1098956382188781582) (lf 14564384921) (lf 14564384921)) (lf 3187075) (lf 1135024762163740739)) (node (node (lf 1107986675685277862) (lf 141299189956644) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 663585) (lf 801731996492808214) (lf 663585) (lf 663585)) (lf 3309875) (lf 9371765730346996776988))))))
set_option maxRecDepth 524288 in
private def p26777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x394608d85d50b361ac42a64e4f84be11fc11c4e4d861e0024319866f0b11392e21e828e8bc700e42f185a18d361682724cdd302cd391e2f6887790ee09ca722c1df124d390e17e82a49c6f10242ba8e369c83097c204813a9c631004718832a9c7f05241e583eb083d38f6204840b04cd38ee1e280d09c7309ec0084e3789320b82281c5030852141a71ac4b709fd38ce0a483d3023d38c63288e2f8d5a18e2716ccbf0682331a2d9c69f0b6538ae0cc8027055538a61258e1d804e3872318c1050c62172634385c8941f280c5008266941b283450782669c4f052c70c841704cd180e34986029c4b12dc2154e23896210aa710c42d0855387e01380109c3b11140bb4e1b897e10aa70cc14b01f104d60a3824d0269385e21d842a9c2b022c709c5e71c231a1c2d64e0f85820ada706c3570641382e05780109c131104147460d8ae6129412c867b0cfa1832703c6311c0b1a1c3504e03897610aa700c6b30c7d37fe25d85049bfb1acc3154dfb9ba6058a6fcc65b084537de2f48df58cde16d26f9c3931b6937c620d82650149370e25c8dc288ff08d423f4def8c9a186a2c2c585001137b66d785e2927315ec2bc89389bd702b4008458f801216362c7858c8b27164c2f64de98bda379e13a88778b26187223fc47f02be21dc25b843b1b85378e2c182690c2a09d26f0c26b1b2121de23f857b0aea21dc21284989b83048c082808b0b8f171c2d5c69f0b5521de23f857b0aea21dc24e492782a237040b3487788fe15ec2bb8575124e21da6ddc15103c236ec46b4dbf8c3619342f549278582249c0af825f04c607ec23f838f07520b5c6f08a6102a207846df8de29bcb0cfc5284de384d205442bd85790bca18540b2827504e205e419f82911bb2119c5394de194ce29bc0f081511b9e377e1a189cc9bbb36fc30a4dd98af615e4227845111d936d61358db49273113c2288938924f15dc2ba8927146a374625e8dc987521512493ca3f08fe3744493838f1b9137462bd85750939372613582c105ae28cc6dac33f1b2309d41878d8d8c2a1a7c317492788fe15ec2bb857510ef1514214849888ff15dc2ba847f0a8a12c425b84bd097e296443b8a2e8afb15f4004487794a2057c12f826303f6076c52e826b140605442ba8dc903a222fc43b84891b49236e00c815c91af05446da4635868627622f0c5930bc111fe11a847e861b09ac186447f88fe28ba2a1c0091b22057223fc3a9071e05442a18425085211fc493847d14a117f6245848311ad11f62148425036e057c0a885790aee15d4131825f04d618d4187830d06760c8c26a8d8d037e17ec2fe85830b16179432f8dcb136211f40fc850288fb09ac0af81510af615d4131825f03f62a2c19f8a6d05b2375c27188f111b611f42114dcb82a2372a6c6c5790aea07740f08503151518d6214842502a215e42bb86350b1e17fc0df81bd03be073426b89da924f15e42bb8a75150a09ac26a84d706460734493447f88fe2962503c26b0992131c493c1bd1b9a0c323a5c64d0c6911fe3a5826b084a0e3c2bd85790aee15d423f85fd0bfe162c2c7865f0c6a0c346c68927140e253423e8dd91255281e493857b0aee15d4263894f08fa3742493c57b0aee11ec2438a07098e37644934a078af615e42bb8dd9124911fe1c781510af615e42bb8575037a11fc6ee8a071296254424188b8940f09ac2658a069bbb09ac2668a0788460c3432f89c98cde18ca23fc5790aea2724503847d08fe22ec2bd85770aea13246e8cdd91259281e2bd85790aee15d44a684c9129d27262bd857708f612244e484c9116d27262bd857911691d2e53a874b086a29cc4e481df13a127260a881bf0bf6160c2f2816502fa281a3a5c1b702be05442bd857904c6097c0fd8a7903c206fc2fd85fd0b06162c2f286150d06197c3a58a730a1a1d3c2768dd111d91d2e21281510af615e42ba8417081210dc1ad8a670e9605940b3817908ce0a441388485091623c22a1c5431391376e2bd85771bb30abc23b4dd78af615e42ba88f311da120446c4dd5890223526e9c4230bca1a7c32d4dd188f6108a4e4c3a9071e27226e7c26b061e06fc6e6c6350c9a17fa6e5c1a102cd27260db815f02a215ec2bc8575082e1024131825f03f214046e4835f0e96372c0df85fb0bfe160c2c785e50c6a373c18789c90686059c6e68a869b9f05442bd857514ea059c6e6c48908fe23c23a5c5790aea09ac3a787550e96138c53c4dcb82a236926e4c1e11b6d371e0be81649b8b05440f08da5884636940df4dc38af215d4131825f03f214026e0c5e51b7f160c2fd81be9b7b10942bd85790836105c21b82a508cd06e60a881b91b77059c6dccd810bf536de0ef89de9b6b07840df4db38cbe108a6d8c5f91b5f1a6c2ec4dad9b5636942114dab83a206f26d4c57b0aee11da6d3c5790aee0ccc26a4da58cbe368e33785fc9b431a1c2c24d9f8082029a6cec435150d366e27488ba9b33139c4954d97940605f452a486d8af615e42ba887310da120c4214d958af215d41ab84fe9b27075c26b4d918bb21a6c2be4d8f803a00426c6c1510845362e21182751b13196c6c3c69f0c29161e2c38d858cba108a6c1c35d09fd360634f85e49aff15ec2ba84989afb05440b34d7b8af215dc2ba850309fe070421284d69af3110c28041bb82a606ea184c26b0611) (q (ReplayFast.packedGroup 6 0x15d44a68e71898e2972737c4f11cdb17ec735c69f0d0516262c480089cd3078c0264e678af215d422085009ccb006c0084e6384c6097c0fc4e61882e106c152857b0af210bc475c8eb08cd1ffe26b84d5019a1ffa469c5790aee234a72dc01101560ec272bc0a90fa538be06080109c5711444384db7889a21626c9c5790aee02fc05e83fc8fd7106c20b82ad0af615e42ba87f10fe624543f54a8d806a259a4a9c5770aea15e44a8857b129e106c20b82ad1226112c01989668fd315dc2ba857912a215ec4a7841b082e0a943f489151225246e273893a923315e42bb857512a2139c4a0491784c6097c00f8e26922b112c52a48f78af2105c20d82a50aea24443f98873006e2582479c57b0af2119c2ba894d0fe221c44878451006e259a478ca3f1b6e28a23f4c42f0af615e42bb825708ba032c3f448eb8af615e420d841704c6064c152843908b9237e131825f03f9236e2bd85790872063c22f48d3896a364a45fc1df0099012e024804b08cd222e018896690a3362421147ff817600423f4c42909ad1f2e1bb80ee8ea7106c20b8263008e38aa356c1e108fe2a3a33bc1e1009918e632c84228be3152c2bb857b0aea15e448c891b122e106c20b841114ba131c48a8da9084a109c216833914aa143422588f705463654530457f815600422a5c57b0aee10c423b450f8b3219ea26fc57b0af2117c02a845c88cf119c212846489b319f431043fd89be109c26c43b584c606521a2c0b70021095e2bd85790aee10bc26a842908b9062605c8010809b15d42bc88f30aee23d420d8417009a0624216843114fe131c26488df117e02ec066825712ce0d1446982a30723008400843458aee15d447a8189082e10c4208857911e610b40268a7f098e237c26488bf01961ffc1e1823d0ad6109c21285011502143c2888955018a1fa412b80ef0b7a1654355854b0ba2046c2e085990c4216fc2cb8653067215ec47882f1053210041a2839111d20c4447542578aea15dc47a857911e60624216804d086229fc26388df099222fc20b80c50fd2106c13180291cad06262ba857911e615dc20b84110812062412b836b06e20ddc47488df0fd20ce406284d7095e0d7a12bc1890aee15d42bc88f311ea105c2088257098a131c19c88de84af01342ba857911e615ec478857711ea15ac20d826507fa1ffc1e1823d076a153412b821104261aac42887e90b2a19dc25382f105e6234c3e5805501510ff62bd804d0aea15e447988f10ad60ff428b868f0d221a5c2ca85970b361aac33c85c30afe1fa40a180ef00520ffc3e5858b836a0bcc253457f8aee15d447a856b017e02f446f88bf077608ee11d854c87fb084c10787e9017a22fa1dac23d0786145c2a683138d1e1ab435541898aea15e447983b510a208441828577009a23d42b5858b11be15fc31c83130a2e132445f818907fa0ffc3e58031018a1fa21ffc41b04ca02a21fec57b0af2259c6de845e831315d42bd88f1036615e44798211009a15ac01481890bde17c42cb85990cf2170425383ff05e20bcc07788d30f9601443f443138ad615dc2ba88f50af223cc0268305076a2144108858b0afe237c2bd88f10366106c20b83fd06d60dd425388e911a619e41898597085617bc13e818900520a9231cc5750af623c40d9857911e60844026856b0836099434886950b2e166433c85f1094e0624179802901521f2a2c5c4c706e20eec28b83291c5e1a3a2bfc3b50af615dc23b804d14aa15d42bc88f310a208442bb88f50af6105c22f8439086a10cc21b84670852390c014857f039a132426b8a5c8aff15d446f87530af223cc2bb88f50eaa22fc50b8a5914c2254c6d380c5019611fc52e87e90ffe299428780ef078608f423485bd0846165432c85d10afe04742ec88da876b0ed42c1c4b31b4d0ed62ba857911e60ed446983750af623c417881790aee01343a988f504c618e445f81db098202d42158583098e237c06287e914aa15d42bc88f30426050c2bd804d11e215ac1318439032600a407785bf0b2e19e425381af1115160e53f8439086a10cc5128a8b150a11fc546816508d217942f485830b161a74344853709e20e3c19d83208c7315d42bc88f30aee396c47a43b58aee15d42bc88f311ea098c1da863908ae10ac26081db117e396e2648a5c8c7315d42bb83b5009a15e447988f504c629fc26488bf03b602d472d43b58836105c259842b08ae18e4151404d876a15d42bd88f10af223cc22588d3089a2144224841b082e0ab4023804d1c15396e131819b008e39621dac3b50aea15ec478857911e6112c469844d10a2112420d8417055a011c0268dea8b8b16742e243b5876a098c0ed8e5a9cbf1abc72ec5970c760caa72dc5750af223cc2bd88f10896234c22688510892106c20b841106720ab4026805501b2394c06a43b58aea15ec478857911e6112c469844d10a2112420d841708620a8c1da863984c610ac2228194876b15d42bc88f30af623c422588d3089a214420d8449082e0ab402a87e906ee084c02987cb028a00a4262857711ea15ac20882650c72133c45f823b01de16f42ca86ab0a9a0f0c1da87ff11d6042c08f46398aea15e4479837704260514262857711ea237c1dd80ef0b7a165431c832a9cb301340084e57855a066c469803710a1395634d86589ca7104413280ab023d) (ReplayFast.packedGroup 6 0x61c47942e98aee15d42bd894f078605043c987910af225342b5841b04ca02944b789990fa60064174800908020b242c8836b06ea21da11dc5750af6097c2048265027220cc08e85770aea15ec4a7823d078615e44a6856b04c608ec2a688c7098a076c0e087f3009a036c3f8411d8aee15d42bd894f047a0f0c0a08579129a15ac20b841111821654355811d0476153446384c5098e22fc49787f3019a1fc41bb821301d616ec2df859f0b2e18fc329801106720c1448d82af062224a449d83dd08020d2c17482e504da1f4c48780410181246e2bb85750af6253c11e88c10b2a1aac1e1856b0af2253411d88c70a9a1314263892f0282174408d80cd117e03ec0088265128e0adc07f8833122f023c720411d8be223042ca86ab0ba215dc2ba857b129e08f41e181410af225342b5841b04ca152c11d854d118e131c45f892f019a047403787d3014a363c05448f7806221c2475c5750af61aac2bb894f047a0f0c2bc894d0ad6131c2a648c18aea15ec0a08579129a16f446087f106ee084c07548c18aea15ec47588c70d1e15e44a6826304be389c05b87f3003603144ed892f03ae0dc4460821110e2010c00848c184c61fcc4ed854b04be15d42bc857b129a15ac28984e103fa013446084b308e6369a475c5bd0aea15ec2bc894d11d61fc447b837106ea24bc48780b904c6097c71380c31ce923de2ba85790af625341078577129e13242b5868f0a2613842de88eb11ee1fc248ac93b11ff139c02648f78aee15d42bd894f0af2253426481cd04c6097c71389db00360ff419980b9118210c4008804d11a6245c0fc48eb841e05041bb80ea919315e42ba844303ea12ec28048c18aea15e42bd894d082e10244ef835f123522fe13180ad03b51a4621984988363098c0138192830f06c401885750af215ec4a6821306ee050c2b5841b082e16fc2f7869101da222c1558449030e14540af84e1100d222e007800b0af615d4204826504be38e4012892912ba04f403d8832906b24bc06588c6900f15ec2ba84170812098c12f8363040218f649d80df0099166e2cd863c8fe715dc2ba857b129e15e44a684c7099224bc06288c68fdf0d0449d47eb8426144c3e6c0ef0d2e0dce32b85c28413379453040c18af615e420d8417054a0304074c42d11d5030620b841b054a03a4060857b0af215d41328209121e244447f87ef14fe132446080c50fd60dcc42c82e701521f323f7c4170aea106c15282090af22444131819b0d611f562278a8c8b330f0c20044df8046004208ec23d0239095e057831c8477132411d40e98af215d420d8417054a398410480e9122108264b08a4905262952074ce6104c6066c20b841b054a398410440c18836105c06084c701d20a9452e8e6106e608263588a5481d303a40608371098e0c8c20d841704120a8c12b8a5c868b28ec512826304be16644ed42578af215dc131843107fa234c26a8429095e095c0ca88df02ed095e00d834500b9082601485790aee15d42b584170812098c12f8449085a236c52e88d309aa10a425784b309be07ec1ad804d041223c428b84e70d2e1fbc2cd81430b8603ba074c0c1098e0c8c2bd857901d2007c3ea842d04ae201c21a87f308b9201e51289db04c6097c1008a8b03ca013212bc57b0af215dc26a825708521fce023845e8fab007c20d841704c6097c15187d50d6229fc4ea8a210862234c2cc8a368fab007c1da459983f222fa074c41b04ca03a40538417018239c413184731c321662358c57b0aea1ac42258e2a8d6315ec2ba8db7121d166620b841b054a15ec2bc88eb082e106c15285750fd60dcc47989150f9a0b9c42c437384c6066a173c44d111503a6060857b0af215d420d841704ca098c12f801d00460a9471380a9032623cc23389150f9a2164226896700621faa060ce7107760c8c2bc857512b203043f9837301d2002c00780d105ce1044132811f0d62166408582b68b3315d42bc857b129a15ac20d840904ca097c1578949011a1f540da82e108f2128c33d85990caa10041ed813d10691ac6131801d0046064c47b408d8836099404642e78aea15e42bd894d0836099417382f312561f54046c08d014903a64ac8e7107761ac4014801b0aea15e43f983730af62534204826504be004405580af1ce603a409c893f05ce20d406e892b13a20abc183894881d315e42ba856b0812099412f80ab1ce604e449f883501ba0f8407484010b7e1a4c32946b18aea15e43f9841b082e0994152891101521f542eac03312c103062bc85751ce239dc2ea84cd119202dc060801104c6097c71385750af239ec41a88071cf224ac15781130d6139ee20b840904ca098c12f8e1913d3007409e46b18af215d435888351cf624ac157894901fe27a273ec59d0c9539ee131825f1c4e39e62ba85790af6253401e801d008a010c3ea891110e6119c03d844f13591ac6204826504be04e22eac5790aea39dc403823d12b20eec19185770ad6097c2a686b10b36175408d80fb14ba10c446984d5096208e273bc5790aea364c05e88c9099a29724acc5790aea05040a188070fe6364c05e8959099a232273ac045002139ce20b8409015e0d72738ce730a9636a42168e710836105c15185790aea098c4888a4914ba295422784cd052621cc4648961032a076c00d801f1bd539ce2a5857b0af2))) (q (ReplayFast.packedGroup 6 0x15d401384411cc60a1406688f4899f0ccc061843111a615dc2ba82650812097c25784cf0653009408d8328899f133c2578333018610c446985770aea145c08d88368a2f003c00582650812097c73d80cf13d21fa2061c43111a615dc2ba857904ca102412f854d06661ffc257811b106e15242bb85790aea10c4469854d0ffe031c061801b0fea0ffc28b87d68a9b031c2bc84310aee13541fe84b111a615d412f80b70fea145c3eb83ff003600442a5c0ab047102de05b8e2e8a2f102425984af0aee15d4132825f023620dc28b8549802202ac09c4517803639844a943c3895e10bc1b8c43508550dae22b842a865304f441b4187811a15dc2ba841b082e098c0cd82ab10ea1f54489411b8aee15d42bc8951082e1024131825f06be07f44a0804d09ce03844ef40cd8aee15d448c811b1281031e21880cd0a9602ac00880c70036061a0d8ca3f1b9e29e20c3c417081206c415b83ab05d2061c1af827d062712bc21542e98836105c11dc28f051210dc15641b18812099412f82d9055e04f4089411d923225043fa811b81be277a066c25f019a08e4084c4b50192109446940cd896215e42bb84310ffd0326218842a81830b6415b40a18b3a175a047c161144102362bd8575011a201472980a100360e442ba857b011a2014050801b1ca600442ba85790af625340468805011e03046c987f102860284014856b06ee1fac27084170812098c12f801f04020d8c48a40c18142023c20882650aea15ec0468805023e030400f8233068903062ba857b011a2014050801b1ca60042050c08f018202844c540c18aea15ec0468805018e364c72980c1002215d42bd87f10836099405487d3036221c44798031111503062bd85750aee03044a740c78af215dc06380c907f902862ba857b0836099405487d3011e10440468805023e105c4b4809d136202843f88033121e033400582a505b20adc0848092819b15d42bd841b04ca02a43e9808f12d2023440280a10fe200c44388e5304c6004401181928143105c1318e18811f15d42bd808d100a15dc4a78579129a131c2648834811b023405585750af215ec4a6808f125e0dc42bb894f098e028404680fb047a0f0c0a081150ad6006c08d801101a2174402180450b2a21c4358868f0422145a047c08d0af615d40478947075603ec2bb894f047a0f0c0a0856b082e104419c84c51ca1028604680ab0af615d404680fb019a24bc12f82631c4e15e4050842708520474479845d033504762bd8575011a03ec066892f014215e44a6825f04c6047471387f104260ddc047894707560ebc2bb894f047a0f0c0a0856b082e102408d85d10b2a1a3c11d84490a2e145426284c909c2231c261835f038618f211dc41b082e0ab2066c5750af215ec4a6825f04c6389c3f883770aee253c11e83c30282131c08d8e5d0ba502862ba857b04be098c08e8e270fe2106c13280a90fa6023404789470756105c20480cd002208ec174803110e21d4c0d8845706ba028449d80dd10650ba62ba857b0836099405487d3082e256c445806f1c8617c211dc5750af6097c1318e270fe2106c13280a90fa6105c204890f11e600cc0d8896506ba1fbc4b140cd8aea15ec12f82631c4e1fc420d826501521f4c046808f128e0eac06685d5121d061e20b840906be0d74220828a819b15e42bb841b082e10441568339019a10bc26b408f871e023a050c40904be099409e857b0af215d420b8e7b004a008c3f8835d09fe201a047c08d022a15ec2ba8577129e1024132825f056e02ac089813d011e0b64008801b0181027e131825f03f2110c0fe408d8af615d4204826504be04e4419808d128e03fc1ed89750142027c3f840bb838208e204fc5750af215ec4a6821306ee15dc4a7823d078605042b5841b04ca046c2e885950b7a194407784010052027c72b40a18aea15ec12f840904ca04e441980ff0aee253c11e83c3028215ac05d408d8aee15d42bd894f047a0f0c0a0856b011a02843f880bb8fe63942050c11d0aea15ec12f840904ca04e441980db01ba15e44a68377011a0e3c2bb894f047a0f0c0a08791030e24bc26389f502360ff40eb85d313ca165c6e7863b0651023605d80a1011a00420c3c5750af6097c204811d04ca04e44198577129e15e44a6856b082e10441bb821301ba24ec188835f076213842948187098a0ce20c3c23d078615241898512817715d42bd825f081204741328139106615dc4a7823d078615e44a6856b082e02b411c85290752061c49780bb0172231c3f884c9041e0ddc06e854912761aac1af859509c21a3c28941878aee15d42bd894f047a0f0c2bc894d0ad6131c1b88e5f0a9102862ba857b04be102408e8265027220cc0938125030e24bc2ba85790af625341b88577129e08f41e181410ad6106c132826304be006c0548e2711d61f4c3f88595042616f4305865101de09640508400830f15d42bd825f0812099409c88330af215dc20b8411018603343f880dd12760c441d8835f067212dc21884d6811b15d42bd825f0812047413281391066048c13181870be20acc04687d300de25bc00e80231c4e256c0c988f70fe1061e2bd8575055e24a42ba857b04be102408e8265027220cc07e81270246106c131823b0d521aac357859f0b2a165c315865105d2007401180a91c4e064c3e987f110e2) (q (ReplayFast.packedGroup 6 0x2264225888c894f29f44ea8a370aaa39a21edc92309062472077c0ef07b61394271888287b715d42bc80ef009a139c45743998d3e19aa1a2cde902cd0ca6225886685cf198c21142a9867609d2153c94b10de114448642998836105c15142118aea1cfc211418f89021eec03d88168313122c242808c830f05446fd412f8af615d4416882b0906204a08ec4231b1209c208dc88d11fa120c47c40f18246022c0048da10b590186132891680bf0184005805e81df221c6cd88aa81d303c406a40d98606029a069c2a7082a0aa2066c2fd078e107a062c4bb018702d419040bd81b2003406940b986f60fc417b841e816f0dbc14b40a382820f6c07f80e1025e0e6473e85d680a30db406e80ea809f05042b78598808f12cc057804586660c7a01ec5750aee01143fa803d008e0074061857912a20994204825f003602dc00888cb015e02e405680ab126204e42658837068a046c2218173009e0242022c03d008e007401480750aee15d42bc8951011a15ac132840904be050c109837701de170c2df86570d261a5c2d8801b002202bc05680ab027220dc08d84e10a2a112c226891310ea011402987d705e6028a023c5750aee106c13280a90fae05142bc8951082e098c07c87f504260ddc02386930b7e0144489803301dd014620d8417054a00f4012841b04ca02a416c8094808f15d42bb841b04ca02a43eb8953089202342b586790b15010e723816480831104021403d934a15d42bb841b04ca010401e80510542029c3eb840904be011a028c03d0aee15d42bc8951011a0994204826304be014422688750336014c3eb8047827a011c41b4051807a15dc2ba8265082e098c05e87f500a203e205ec5770aea15e44a883770179014601e80410aee15d4132840904be006c02887d7027a275441b812300f627c449680ab1c7102f6062802905ce02f2062c5770aea15e44a8808d04ca106c13180a70336047205ec5770aea15e44a8821312aa02342b5896701de01142e186570cfe129a01ec04104da15dc2ba857912a2023448982f108960dd406682990c4219f42e080e912aa00f43fa821301dd00f62ba8577007a232c046857912a2244c22580cd01d225541788375008209b414c861f0d26194c2b582650812097c06280bd027a27544988809106e04b41de8400807b033404685770aea15e44a88913089603a44b3801b12aa030c53f82f106ea010413682990c4219f42e0803d041e132c077893103121fd2074c5790af6010421b845d084e00f42bb8575051a119c046891305e225441ba826d08960a64310867d0b82030c13284170812098c12f813d106e04fc07480af06ae061c4b480f912d61fd428880ee830f00f473240e9808200f420b840904c6097c1af89611cce006c0c78deb03f103362bb85751226099420d841704c600a405387d7006603e43fa4055936226b428689b4808712e46ca40418aea15dc20d82650082029c3eb841708360a942bd857901d2061a020c08d0aea15dc2bc89510082112c489841b082e112415140418aee15d42bc89510082033402082110aea15dc6f887d7028a00a419486570b8615e44a8804310ea01543e587f4808705e42bd8579008610cc216845e865315d42bb8df10fae01041738045011a15ac33f84a508f2010a173c5770aea0234132841b05e602943eb42118836105c1518040808b02342bb8575036606d443a80530fad010e20d8409008901062bb85750812097c132813d106e00f42bd857900360104233818f002215e42ba826304be02bc0568e7303f2140c08d40418aee15d4204825f04ca04f441b803d135a2754091857f13e100f62bb85750af22544046856b04ca106c20b840904be010448982f108960dd41948029004204f441b8517135a29a44ea85490fea00f402187d710ea06d403d8211125a0b8423c84a50cf619f434a82e70a29152609f85770aea15e44a88375011a112c2b584170812084c06e894106c613843e685148a2f15dc2ba840904be0994194813d106e04fc0108029011a15e44a880411226112c178857b0ad6106c01f84670fae010c0da87f50a2e129423c80448a2f15dc2ba857912a2084c1ba808d08960bc42b58417081219ec33f867d0cae1a542e086230a2a03b414c82e789c20d1c17343298aee15d4020891304ca106c20b840904c6097c05387d701f204f43fa883700662574023c0791179011617085770aea24b404688bd090a1532020c51704f6165428b804108f209ec04685750aee15243eb82f3036a05142bc89510ad6099420b840904be00a40238045027a21d43fa8837089a08441bb84a50cf619f434a85c10a2a03b427083288b2b106c20b82a48a9b15dc2ba854d1259145e2bb8575125a145c2a487d70a9b15ec132840904be04f441b807b093a26ba2a4c2650836367a28bc5770aea023424288bc8083106c204827b05c100fe2bd857904ca106c0538041007e119a267c265083602a400e80a486530374173c36312810a164ea834114e504763eb82e710e90336108821310ea01543fa40c38af215dc2ba82650812097c21888d30186033426a84b3095e0ca42bb8575082e1024131825f06b6046c0fe883711ea39ec08e40cd818610c446985770aea15e419984cf09ae10ac06287f5050a15e42bb8575082e10241ae809f11ea140c06642858aee) (ReplayFast.packedGroup 6 0xed41428a2b14f61abc1a089e08d5f10ec544843515060a6420b840906ba14542bc85750a0618fc0ee8623890612043eb4285882e10241ae82848c4315e431186210d4217c62f8860b0bad188651089f10c422612350c5150b2a120c32886a9143a0e4c4f14623944627cc4c4862182a201942ce4285886a0a641da82b7056a0b042ba85790a06077421a843b085207046bd86a10c461974142846902a2097c20482650272188471985790aea1abc3f68483007a14544a487e911891fb62bd85790aee251435488c312861fa62648a7e8d5f0a9c28a89f1072629ca153c57b0aee120c29682a71062200c07f89f08d4310d421d86a10faa1aba3ebc2691bd235f23eac57b0aea19cc4f88a730726229c49b848312651abe53a89f314fa0e4c49c8862823715ec2ba811a8d4315dc2ba8909120214b4483465d94ea0d044ec45838d0e19b2030c55507260d0c49b404b815a012c11986af00c229ac5388a6f1436299c4f684690aaa054413583930b05018602582330d5e102420883b1082e0d6c53280610d42102420883b1056e0b0432e46a18aea1fa4511465d82a203e4234865d1be6294232ec26913de0cfc6c540f994ea37cc4f94061856e09a4132841704c6097c54389f914f211a41c9865d003a0184100820913be03e441788e101b61fb232eca2902a2004400987d4809710a405a87d706421abc223865d084a00440258da88cbb1abc2238263003a064c6de45878aaa14da025c2af0af615e404a804b07fd15fe20d8409136e26744d4857f087610d44d782e1135a0adc1c78587087626bc2348435135a09a40a8857b0af215d428181dd0846196c32e869f0d0e18542f286a102ce059429b8189090609c4404c4511249161e19d846904d205442bd8579071e108c32d865d0d3e1a1c30a85e50d4209d413985370312120445a845102c515fe4d489b7068a15d420d8409136a1f5c2c389ab067e15fc4d782e10aaa0f6c0c488ae8aff26d44d5833f04d226740a889b70af615e42ba8411081210cc4d68233132e0ec41c98937126624d4272857e8b0f0d144db87d7136a26a4134899d02a210a405a8321071e161c4d7858b88d215542c14587933a098c12f8433135a08040a8858a8b0714dc2c386a0868b0d142c185d4900b054c6d247f188d2108a3e6c15104d2362a354c57b0af2242c4a1845110d517562bc8575082e10243544583886a160c50d8a691466027c1da82990b2a077c4e64583886a10ec2bc85750fe20ed414c809f0a060cec3fa8805100e17545108a130a2a1f342c185d78af615e42eb45839426054c1348425090209d430a869f0b0627f42fd8dab14491f360a98469067609a40c48d8a8bab201c19d8299076a175451b8515101214542bd85790f9a175a2eac80705320ed40ef89d50a2a20242bd8579075617542f8480987561942403ca231472077c4ec4805867609a42ca8a2114fa28dc0a88927037e06243ffcde70c011fd65158a8308fa16523f9c1670b1b00242c685ea8fe3097c11c47cd82a209a424082750c261a6c4ff897b0d5717640be801902b111f652081df13c10d162bd84170812098c12f81fb0d56170c13487cd06b61fbc2cb8209009a238c23e87490aaa12042418345145511f612f826303f6170c20b840906b61fbc5478a29147e29e4493804d02a215ec2bc8577090623bc476852d08f91fbe12f826303f615dc5448a23150e28e453a815103c20cfc02688e70fd714b46e747e9943a278c2aa833f072624da2e1c25f04c607ec5358a7114de286c2e18a328faf102420b83628fab263c03287d3884600242c686608f9b097c20b840904721f2e05983630ba51eee543834713b11aae35586af8af615d416f849c8cf3082433c8a6e8d57106c204899d0d5610ec17086ae8ea70e3c15b45fd8af617f2357c43b135e268404f86ae8d63120c49243db8af615d41ed88968d5f15ec4c981df0bfb249c2fe804c8d5726dc4ce826304be07ec2e8843302a2162c4d646a9813e0d7428146958af215d4046893f08962422347c8d50cff139448f467b9272219a33ccddf14cd19ce28a85b1090618fe2bd863e8b3f008c132840904be167a2cbc597138223c40f18a12854f15ec2bc8577054d19ae2f8860b091d19462bd857702c2120c437852d10d518fe4328939120514562bc8575011a1ac428a844f122118f629b8e07061d18ae2bc8a6b14fa2a1c53a8595067e16fc272886712722412311c9c106822872310c26902ce17ac2f6864d0c12186c3398271091e112c227886c8b6315ec2bc85b08bab182c2ea88b48c17113422788928be315dc2ba8847108a14b441f45d7916a21042eac4511121174e21483ab0641174612f826303f626bc4ce89b51342170e2aa86768b83129c54045bf8af215d4046893f089a21a22deca8f14e215ec20b840906c627841a381e311c511f6503847c8b6322ac41e844d115116b6132840904be0b64012859f827202622cec26904ea166600486150d3e16022cac57b0af216546ec88cf089a23422cbc8f103c207944e245958af615e4426884f089621222c5c9a904d226d42bd8579082e10244c9836303ca0d1c47288e30aff113422580428a9b374c0b2454991c6212c22688e48a2f217442f844b10a514562bc85750d6221ca288c17d141503be2bc857501dd132e2bd85791136)))) (q (q (ReplayFast.packedGroup 6 0x1abe7278a168423012c02a844504be16c419d8441086e098c31a86ad02a206842eb8a8101de07740fd8167046a17b4541860908d2155433182108d5b098c12f8a211452145427485550b2a28ac11a81fa8c6b015421e85b108822a1c31a8a748b630154222843704c6065402a8441082e10241af86ad0af615d42d881891152120445745b18d5a012c02a844504be10f4220843704c62a1c5118a7d0b62021435781fb147207842a446af80aa10f453a804b00ea09942088409046a08cc54483b11c8227cc1c9882e8d5b0154222843704c6065402a843d088210dc20b84090ca20d7c2bd857910b6247448f83db089a29f2328c04b088a097c21e8441086e15d413182790502023c5108a7d1502068407788af03f6155411a8a8280ab105c204805508860d6c025807504ca194411b8e410cf2102420d804b00ea10fc170843900a51aa653482c514f91a6e5438a3903c62762029c04b00ea014c6f88683105201e43e7468f8d1e248a328c055088619e43284285850a2a1a328c65104be08e420b840900aa110c1ad841b009601d421f82e1087219ec15b8df1021e014c341c07d010a1ea233dc5790aee15d4491875f123e24841ed8a87147229d454484e50fd5194611a840900aa106c0258075087e0b842eac4110411015632880550ba9175e2bc85d6823701d4204841b05c215ec2bc8a23144218fc08d85150a2e120c404466d8812106c025807508760b8421a81a114fa16540b0851700fa021415b8df1021e1e7228bc57b0af2145a2a4c57b0af215221a2ca71068a2a3a2ecc5d9145119ae3568a408ca3194402a825f04c607ec20b840906b6165c33c88828cb329a4540833f14e5194633c804b00ea1024132825f027a01542cb826303f6105c1ad841b014a167a31fca1b058a288a029c0750af615e42ba82650836225c45488af11562054240807b14fa1ee42d8844b014e014c44740558096015421d8409083601d417084110c1708d410445d78bae182c421844b1071082611983b1056d015602a8a6f0412015420b840906b618fc4ef804b00ea1024132825f027a2054119812313f118fe11a8a8f14f2105c204835b009601d4132841104660ec472089f9072637c441780790fa1185e0bf88388bb3286c19f8a1c811f15e404785d88c2707944e88df31375174650d81e51399167e3e3807910410d1619f8a7a865328ac0f289e080ab098c12f820100a90a16535833f14e9023e2bc863f12720ca202ac409082208d411983b1009601d420d805508660b8415b4055882e10241ad80ef0af615d4223849d05820a64131819500aa16545348a8313e237cc539405580aa0d142bc851509ca13a433d40558af215d402a8515011e216202ac4e509d22412025c4290aee15d402a8545075201542ba84290aee08d414289a10096110c4da8153088a26a42a2838f13560cfc6e781e3132513b60a981be899f09a4138428580aa08dc204826504be04e42ba84290aee0154267854480ab015412f804b0886098c0fe804b09da0a1401180110872098c0b7854b8036066a276c0550096111421f8429084a15e42bb89b7135226844d7846904d2054c4cc896f00320ffc0e681d109ae26c2142c05504be152a02ac04b0886111421f8439085210942bc8577050a02d42cf89b7135226bc4da846904d215544cc896f029e00641ff8423039a196c26b81cb0d3e01540ee868309d9167e02584250466167c6ed85d08bb318fc482844d10a917460258409088a0a1405a84430852105c1b183208aff09a452443ff82ba108c72a85d8850b10442048285054f08cc1d842858096110c222841708120d6c21f857508360a144db89a9135e0b844da89ab0ea6155419f8936850b012c204826504be008c11980ad002204e4048801b07fd012e025847f142d031650981530509012e0258441087a0a9c2bf85d10189170612f826303f61702174c27905d117c6220825f04c607ec21b843d04fa17062cb87f50b2a17022e8c025002210dc1da844104be098c0fd843d05b217442f88a87145217f651f85970bf917c6220825f04c607ec21b857b0be215545158a83148207842ca8dd704fa138c6ea88e28be3110412f826303f610dc21e8a23147229f40f0859504fa0ba22e8c4410b5b097c13181fb0b2e01322bfc04b134a08cc2d642e980360ba227ec555009a14541a2ca2103ca2752153c04b088210f405680c5018202bc007800d0822102472d40c58ba226da030c409082e0d7c2ba8a2b13c6288c51489c100c22872025c4290aee15d40258545046a03141d485d4850b165c0df40c58aea10a42bb823508fe284c5148153143615141c783a9143a0cfc2cb8dce80970d1411983450afe012c21a8285076a0a9c5388a1b018a0994204825f0c25031621a8a69087629ac14c80c509fa19442bc85f0854f29941a2857f04ca102412f82a70c2704e4267c4250af615dc23b82af0132133c04b41578c261a6c2ec815714150a9e0258435050a0a641da80c506760ad415b82c104be1024132813904d210d42bc8e330cb211a43578a2104ea185c343866d0cd6145424182a70d511abe23482b705821f32355c1511b15194628a86510b29196621d8a58850b012c21a843b050a29ac5388a1b14d2299c234815104d6108c32c8a0513061a6c3554285881210441d8804b086a) (q (ReplayFast.packedGroup 6 0x15421f804e82af11f45154055809601d40ab84090836013e17080550ba6013c154415788660672027c05300aa098c05a804f087205ac097c54b0021013e0298263009e027e21b8194809f04bc204841b009601d41708265046a08cc7208157013e0acc6f88e33009e067421a8161058a29ba027c04b0c7e0544029817902c617b430486630af615dc2ba84e1088e112422b804f00f61f0436087bf031e2a242958422809f15e40cf857b0aee15d42b5879f103a205c40d88110fee0bcc0da83e3031e0dd402784a50a1e19520cfc81900f61ef204fc157009601d4097840908360b8402981790af615d4395889f11321ca404f819d086a0584514847b1bf506761da8052813f055c097809e82af09940258075025e08cc720840908360b84029857b0af215dc2ba826302ae18fc03e808503120acc0cf819d12ae29ac6f88e3305861ebc3cc87ab0f621eb411e820f02c20652107c4e109ca111c3d184490382183410787a082af012c097805304c6055c10884350329084651481a1150d055e12f826309c208040258075025e102420d82e1046613846f882651c82105c1b180c50af215d42cf867f124504be0298263086610fc0ca40c58af215d40628d990099031627184e911b1027e204841b009601d4170826304be1384100827e80a7014c21c843f018a08442218a81025e08dc541809f094d04be21c84450812106c0258075087e0b843548a7d04ca3904097411d858a2962062c053088a102420d804b00ea10fc1708443087204740ab8a8114de2a1c16280c482af08d4029843f0872084453e8a830aaa012c2228439087e1aa4204841b00ea0b842ba8265046639044f8815710590846029811d04ca012c03a805500a61114204841b087e0b8406285d31c8215ec2eb8df100fa02143d587a5089e1e7208ec44508720a6208dc50d09dd03162bd8517018a114422688f8818b15ec2bc8925089e23ea047c515082e1024131825f06c60804357808e80a7015402580750af615e42ba826500a6031421e8437088228a45408a870342175c13c85b10ba637c4720818f04210316029804b00ea106c204811b018a28a421d843505c218fc2d88a20818b01540258075083610240628e4f016609f417085d2818b11fc02581510236014c2bd857904660314174843508ce05845378a8f052209a4162846902390ba6204841b009601d417082651c820a642eb8a7d0d5204be4f8812f02af048c4ea411b80a6012c03a841b0812055c50d8a2904d210ec21a82e1144618fc08d829104e2185434f865b0a22284c154815305d11446025807504ca08cc288415780a6012c0d0816102ae165404f804b034228e45358269088e393c0a885790aea19b42818291067609cc4038ddc8b2b015472780b304fb105c204843b0f9d05862198d9c82af012c0d0815714b2098c12f843b0401055e132804b00ea08cc7208055016a0684214857b0af215d40e581cd018a111c4f98a7d0a060cec4ec812302ae16540b0880f101a112c405415780960684535826902a20a4413986190cde16d40ab816101c903162bd8575082e102421d849d06c6015405a8429084a1eda029c053018a10dc30580ef0be209f423f85d71441182e270826304be08022f8c437087a03bc13e85d714fa13f454145d387560ada13fc27f10fd152626388a484ff15e42ba889f09ca226a062c05309c2098c12f820109c2105c204836301dd014e025857b0af2014c219843708ce0a44062827f1436288c31f8a1304d209c40a986150d3e196c15482e9846e1fc451542a984be1fa411c427f89c215e42bd8467052210dc219804b08fe068472785c3147209a413f833b0f9209ca13fc0550166174a062c053086e102420d804b00ea10cc1708265046639040628a230c7e0ba2062c04b00a610cc0d08a5880a71384025807504ca031421e805304fe288c0c482a90f7208dc288ce4105d3278c097812313810aa621e8a2304f21ab4328427f89c2097c13181fb087a0154025847f0342393c2f88a7d147202cc0f0859504fe0ba40084053818a10f4270804b046a014c5118a2114561ee42aa82790a29014e06284e104c6097c1008265009601d41198e41087a068453e82a90af214440298df10c6a138c47f4511887a09f42ca81e513b1014e132804b00ea08cc72080528553012c0d0843d00ea15e413c86510a2a138c6f885110c15031627080550af615d412f8447093a0b042a487cb143609a43f48239018a02cc15485d2818b138430a869f0bf603123e7c3630f9d1fa602a84290aee15d46e447cf80aa10a412f83210ba60ea411c47cb89c2015420b84090f96393a3e4c6150d3e17ec46b45498a92285a344c66f0d1115262a48a548d4719bc351454980aa02d42bd857509c2111c24e8429084a152419d87b79bb60c82357c4e90b2918d63058161104601e43e4460b901e01e43db45498812138420b836309c215e4131825f0b7e08042a4816109ca219a2d8c57b0af220ec44d844d1131084604688bb089a211a02ac055088a10dc131819500aa11143058211046e1aba108c0550882097c22282630c1607ec31a8211009616c419d84370f7203bc3e6ca29147e165c49347b98af215d40c481a1144228a45158555011a24ac22688608c17084420884090c15084602a8445086e098c13c81950421) (ReplayFast.packedGroup 6 0x1aac030408d85522a24543823301f101565248055011a15d425c85771b92023a097c0230131023e204841b05520154046808f0096370c09782e104be063e2e98238825f012c131825f004605cc11c80b3025d023e04688c9011e285a02ac08d009615e42ba84170812015425b8d82823b054c6e74055882e10241ae818f0812106c154811d05c209a415b838f00aa29ec4f089b706820ed202ac08d0af215d428181dd00aa09a4234880508d2071416289a0831f1024154808d00aa105c1ae85790aea140c0ee818e823b023402a82a90096105c204825f023a008c15381dd04720d740c7820f058206fa107c2b7021e02620dfc1dd04d2083c53d8a4113c2054c1a081be841f07741348469100a071613485770aea28d44e283411b2209d430a869f0cb6108c3be852d0f01063e1348a89147229d432e81531b9e3694298852f00790476046810980aa09f2046c5770aea02346e8810914c9023615481c5056e0e3c0c7811d011a2a0453989ad058a36d2046c2a9011a071415b838f031e047420b840906b609a414282c5134226ac4da8153067e083a142c08d038a0adc1c78409082e0d6c13482e914f219e46c8411d950e29d44d7811d1b69063e04682f3038a0adc1c7841708120d6c0468269011e0aa45118a211426176450e818f02a6083e18786330cde197c14c8423090e1a520e2c08d0812106c15482e105820bcc0c7c08d011e28841078a12811b042404782a90836105c2048235151e2a245418a2b038a02d40c782e1136e0b1414c8363011907160478109046a28ac1548a89083610240e282e1136e0b1414241c580960a9c0e2818e811b15ec2bc808d07b6132c27186b085d3098c12f81fd01890a1620b840906b60d141ed40c5818a15e42ba868e8213097c294810907c60ba41fe828504710ff61f182e902120aa420d8417081202d40c782e106c60a641fe8447058a26921feca8113aa15541a383fc888f02341bac55514c102362bc8575011a24ac22588fc831f012c01181730466063a174c08f0836105c1318a2105d228a2142c2a9083610242e982f305c1063e132840904c6097c0118011027201260cd80490121042633c8109050a0dd40c743fd8aea106c20b8923058a26b4151869486eb105c204835b04d20aa420d82f305c20adc1c783750aaa29e44da83b5858a36421bac46904d215d449182c50c7a26aa179c04b04c6097c0fe82a6850b042404782a9144629d4142826304be07f41548a3902a6012c20d8409054e0b8415b838f0d36373a084c04b021210ac2948411081208cc1d882c388e60ad2084c109031e14a4154804b083610442048233038e0ec415b82e1054f008c0bb418f882e10241ad808f04c6288451485d90aaa06542df4109882e10241ad82a914fa2a1c142818f0a1a0424542419f8862012c215418f8a5215e42bb85750822102449e893f0a5a0a9c49a4167804610ac0e38176811f0b0c047847f14e1023e161819f011e11fc21385790aea012c27f815104d214040ee833b05522a240b3869f0cb6057c54182f3031e0a641da8515090e108a179c2c3033e023c23f84270af215d402584ff02a209a428081dd06760aa45448a8304c6097c0c482750c3619342f5816502fa2832047c2c302be0aa4131825f011e07ec23f8a89148219ac0268a8f13c216f41a38622811f057c1618235151e0ed45418299011d0b0e2bc819f084e012c2ba82c305e614040ee8a6905520dd42f686090cc629ac23481510afe108a1bac15102ca05f4502416784d2054430a85e504ea06240b342c38af2067c213804b0aea0dd428084ff06760774134815107c611a41fe82c304e90ff6234826902a221421f1c2a914b10dd60af82a904c6097c1008299076a0dd453e84fd15010dd60478a6085e729a41548a6b02be106c20b826314de0ba62aa819505461452161c1891c9107260098010833f057c025819f0392370c13e41c9833e012c701419f833e057c154804b08fe10ac26083b5053217020cfc1c902be0aa47278237082e10241ad85c30fde097c13181fb033e0b0c0c480ef0bf90b0e0af85c3082e10241ad87ef033e19e433d419f82be097c13181fb082e10241ad857b0582165c33c819f04e3013424188e28393012c21582a90af215d42088409046a08cc25a83b1039229ac5378a6914e227b45338a6d0aaa14341c9894883931024208823504660ec4025842b038e072402782a902be0b0c34f8615056e0b041388275076a0a441428659068a1a842eb42c38812104411a83b10096105c1ad82a902be15ec20d865b056e0b0471b83b505862a245418345053219ca161c04f0552057c0a882c30fe20a12161c3b5082e10241ad82a908360b0c008801d05561f5431542c380260a6431042a9809635fa0dfc7ff037d09fe6c385fa80ab012c2bc8575082e102402a427d809615e42ba84170812098c12f81f906ba141a107ca2902a6286c134841708120d6c50e85d904ea185434f85fb0c5e0c2c0de83230af215dc0e683fd144a1434266893c836b38546be419f8b2e19e43eb419d809638820c7c04b0af215d428084ff03ba0cec3eb416b8c9a16ba0b0c04b0af615e420d841704c6064c1528464813f0d1c13a40558976360a029c7d70c260ca2027c26904d6299a025c04b04c6111404f80528097102420d804b00ea))) (q (q (ReplayFast.packedGroup 6 0x1ed20abc0670b1d050e0108e64818f02ac029403d809600fc01e802702e605e42e681dd018e25fc5018517038e17745178da30ac100f601e83e3007e106c20b84110812097c50b81a10b8611fc16c80250baa083c11c40c787c629740a184af096a031c2d64143809600fc2e684af096a237a01ec03f0096050c2e681dd004e05cc1f1857b0aee109c23b8579082e104401e80c714ba070c530855502ae299445c84bd097e0ce410488a1099a21e20e1ca5d009615dc20b8411008212dc25d84fb14a20ce45328a2f051e0abc2f7852d115a0c1c4514157818e2974213804b0af615e42aa850d14ca295425f845d054228bc501852312c1031e25884af06ea299201ec04b007e050c01381730b9a15e42ba803d1176055c0638a5c82af1314264887b038608220a1c03f0af215d420b8411028600f445d8157008212bc0fd415794c2050c2bc8575117600f420b841102ae12d426081fb94ba0ce42a44157942e098c12f81fb0cee28ba0a1c3e30af615e42bb84170822098c12f8143096212f425b84bf03f6285c5178a61067229740f085f7110e131c444414394ca0f8c0a184bb06e9050e131825f03f20f8c21385770af611dc01f85790aea17f402084af0a06180423d8157061222dc45a8143145d0c260ab833b009615ec2bc857709020c2445c889d04ee117444a844b144227540ef8a36861312042bc852d061222c4157889a88f728ec4ed81df14490c2629684c7028628d4509826b061205443a5847a828714b40a189d103be2872300c04b0af615e42bb8887110a2224240887f04ee117443e844b150629cc53f8a370a5a050a2fec7cd0aaa29922fbc8dd090622022f9c1df100901ce03180728bab130420484bf0ba911ee23d82e88be3373418645ef8af215dc4588143116517b62ed8d8102c917962c681648bb3007c0b945d1843606722e7c3d1023d173601381768b970e041bc82868b87268c4d2841e8b83166426745bf852211822dec21503f916e64ea89d304cd16de0ee81748b6b07940b245b1886610aa2d7c1e309d9168e1a385a28b5310f414545a78d1217a22d2c0ad182515ae1a1856a8b4707942784597867e09ca2cac3010149080e6d1858883ff080c12d81fe8b2305fc0b24331815e0cc418f4581815e0c7a2bfc4bd064115ce258842f085515c60f185608adb0c8c186456b83ca0392295c17b0a5515a600b858e8acf07946be452383a2005c2914565871e09c202ec01b00b9158e00b8ace8ac307440dd455b82f6061a2acc29304e5144e28982e88aa7363413a4551842e07f22a5c38b01a914c619f834317e514be0c0852b802e0562293c2c1051d0c3e3a585de80e7027400a8585061e01ca292c1d10a4706ec290cdb102b9145e00c81588a271d2c13a44eb8aa613aa1ffc14f07fd1446135863c81470edc051414382a6281a074c01b01d102de17580b680a3050c028450f843a099a283c56d0ab113f62b6855a899715c42894159829e0562139c26904e505760a7815c82b7053c0ad40eb828603aa076c14301d9128e2b984a2895b195c32440098c120022253c6090c01129630485ce890f18242dc447d8c9a1732232c64d0b6d115e32685a8888f19342d244238cfa189a200c67d0bed0ff6349864087b71a4c31d43b58d26187a1adc6930c090d163598646865319bc2e5430f8d0e169a185c69f0cc90bce34f85a285d3198421142a98caa100214cc65308010a16327840080131644004427d8b02002213ac26b061509c6135830e84cb054c6d541bd82a606f20b2c15102c9058e0a8816284b309a413a4131827e04c2108c3811c85082610e81da8153053405440a7829a029a052c14d0149047e0a4811e827b051c09e4139828e04e20e2c57b095906fe2bc8526836315d42b4419d8af214920c7c5790a4506262bc8520826f051c09b413b828e04ea0b0c5750acd04262ba856481f315d42b140f18aea1582077c5770aa103660a680d8818b1a4c2f7408f84b21844307405582a2371a026c06701e100fe026803f009612e47108054807f013402a804b007e018625e8e20807f0154030804d00aa0aa4025803f0b861304710403f809a0aa420d840904be00fc04782e1031d023e12f803f009a023c1d58238811f013415a803f00aa012c2bd8579082e097c11c80b3085a117422f8e43003a396201fc04d00aa0aa4132841b082e1024131825f016a0584119801b00220d8c1008139003a0b8401f808f018a26d44fc89df04220b140918812818b03140c480ee811f2a1c4d787bb018a1a0c077408d8d6617ca029c01d1cc9013602a8053009a12dc0ce404d811a0132027cd870bb50136029823504be098c0fd841708120d6c02782a90af619e42cb804d0e92238c11a847f1446284c23d8da480a70154030810900aa0184154805314e229ac537855514de098c12f82010ba20132029c053011b018402a4053821201540298061809615ec2bc841b082e10b422e88db0549014e20b840906b60aa42bd826304be014c3f781fb00c228ac5208a8f068a0784026862311c5018602982a9082e10241ad87ef04be098c0fd841708120d6c2bb85970cf201343a488e70aaa14b40d8405388121044104841708120d6c160808d046601841a28a2b151e15ec131825f04020ca4138805280c302342048411076211a402782a90cf2) (ReplayFast.packedGroup 6 0x1b4417347b78c3e0ada3dac37f050d11ee0a9847a82d305340b4451384d6144a3d8c1531c9919260a78dac8ad3009432442ef82a61bfa0a2c14505dd09060a7856881470904051445f8866117a368c2690da11ab621e86ac8c23184470e409f84d2027a3d7c02302e5030e26080c28c1f183c3234541849e1502269c38309a518fe222863e8cf310dc33c413d84aa04f2184c44506111eb618180a88bcb02d42f24657849e195a3d5c2fb01491ea6222842a88bf12a422f47a7858a06843eb47a5868e09ca29dc53b01dd15062a083ed02c11e8621a84b71c411e7e2578e168f3b36e40b24799888610aa348c4a90d211e5e21d80c88f2312e4706477d85be0ada1fec55509e10dce00780d081d70dcc075434d85ae0ada14cc29907fa0d323b5c6d10c3a133a3b2c00f075215d418c83cd0e9319cc20f473584d62b8a394c26b1a690f2e1e5811e89a7088426981be8dff019c00446f39c96187c2d446d182a20022358c28d05ee0a3a356c2d70d570acc237849a819312bc06446318cf60e4c318469b856a0bd415b457f857a0dd211dc405080e08ea2bdc2f5097a033425e857f0af60c7a2e1cde30c5d140e25384ec800b170c00282c10d560e3c2f889c6800b1aac002806b0de608cc35686b1088a009c182841904c20524209814b071e02ac008801b0a0602f41918339061a18dc25384ed03ba05d40cd83c30d3626342d789708a071bcc11986ad0832098420e81cd03b606f42ff874b04e20cec14682ad07861a6c4c6834312e101ae0a681470c0100162e182af0e5219bc36885c3055e19bc12e82d70d5609840a681470292052c002838f0de608cc35681f90dfe25b44c881df1b9e1cd428180dd00d601a43d347358292052c3f2806b0fb11bfe03186ff130d1ca650c85c3055e1aac130814d028e052412e814b000a0e3c4c0806513d608cc51881f91396077c6e7850300d601a43e246ff80c6068449381df12e11bce379806300ce25ca379c96d00ca2652368c99b00c625da2e1c5c3029a051c04b46c78036016235fc43f09351a6e031869a882311a4208469b80ca2654119899f13660c1420c840b04c205340a4825d06be26440fe834303c61a6a35dc33f06822772359c1db0179170e4be80630832102c20e84130b851ac64c08063134d1abe1a081df02391ab64bc8063133d1aae4be8a4d00ca0eac4f346a989723882151c19505451a866df84ce854710640a6841d02960a8c02f469f829a051c16f80968bdf05340a385ee8d371f1c03487fc8d2b37b40ac46938002148629081bc8d1f10ec25c842a8d0f12d40e54203840613b2341c1470296202c06d87de8cff05340a588490fc600c43e1467d843a08540ba467b872609c233cc2a100420a2a2d8c7a901b61e5a1b2c42d0b610d861b2840506c10bbe17783b9053104f61fd813c8cef0e4c186467387020de4146466f85b20aca336c4431c4919ae16f82b28ccb168401c4663868209d2330c25507f604ea32fc25302c1193632f86ff0c9a1aea32fc65f0d7e0214363465f80f21934394465d823e02f232dc3c908ed196621a8e248cab10ec21a81c489031954240873509161d92240c48309021ca232bc3ed0a82042232ac76b0f22121439e465384a60422328c3f7049e0422327c2b3056e0a2c147861f87d2187a326c07d00f61bca324c00f0afe0c7c1bc83628bab009c2ea46478046190621f81768c7f009c147463d8a0214241be81be8c770fdc0b0462186fe386230ac027088a0a3c30a86208c6b01e43684633803e062c0b7416982d21814133460f804610fc307462b887215ca313c3a90afd127e21f849e8c470c0c0524621856e009c15985d50c3f0dec01e461b8966032230ac3e907e20ada27ac21b0ba206fc27a80c88c27054c0a78ca08c231114013860f82e6183610b824b04cd182e126813c8c130fe41fd849e8c0b092c0b74601804602422fec14d028e02422fbc14f140117c61a08de08bdf009416c80928bcb130418e404384d2010a2ebcdef0ccd1756222828a8b9b0fd409b45ad81ca0964243861c8af70de42bcc3f1083d15de12683ef021e04e222dc15103be1792107c17f08aa083c0b2436b88b60daa2bac3a90569159625b8e168aa710cc254849a819b0f1c1e6831e807b00f406640b9807a02e22a6c03d1c7d143e01e850e883f00f420f4267807a099a2a4c03d02e605dc10b82668a470e3c707451580c6163a288c7fb01b61f6a281c7f901ba1f621d6c0b3075a044a27dc1510a9913260bf8162808705441a381e5008511fe0ef81ba8083019c020447b9b66106e6d181ba882f05446e98dca882315542884409803e00421f1c0671b810dd61d582b486170ccc18e4309804e0a32183c4bd085500fe010803e84ef02bc70f426382fa058a12fc5f10379083e2c9866883f707740e681ca8387007c732419f8aa60962025c565056d0106091808a807f006c705403d84c6097c507803d033e29741f1841b007e00f4025842b08e60acc16c80a5056a0e3c21684170822102452a85c312fe00640e18021041e05642ed8d81061639ac0e381fb142e0a342e6833b03ba046c530804103ea294408e8a2e841f012c0bc8d970bb2285a0fdc04b0af215d4148827708aa13fc2868a60838f06840b141c394aa15ec20d841704c6066c15689610a2a175c0c0809d0906)) (q (ReplayFast.packedGroup 6 0xf141bc83e9083d152e2a584da82db0544031858c82d305b40b447658eca189a426c15110992226134858e8ed709a43b54569897a15a240bc443102d1f8e22088888f7f12e43f1445f885a117a307c4370f7d01ae035860e8f6b0e243da48d5853a00f23d7c4410191039e07180e70375154615387af0bfa092c2a848d385b60ada468c46b09311fce0a987f2918b10c4711482b85ae16a22fec443004617f441588c4919f05f42f648cb85ae392a306c0230c19039e0e680e701a913f60a984fc8987130c21548c5918a099a443c12303be21522dfc025110d128625085be88bb12a422e45bf9b0e360426785bf02c5232671982b48a070cfc0f085031041231e73684ee918b07dc0bb48c387863122208c33f0821151e6d186a30a8e06f2460c17902dd151e2a385348f3312bc3cc48bf888603221b8c4bb06e122f666e846919b122ee6d7888c8a67155429948b982a2053c62648b7824618c245ac3f301e1118625484608d4f1a9c29b45bf82f216fa12ac2550361161e2348586914711a445144a18942123a2c6c58d1b9522762a7889c91670a7c14448b18a9e1372457c1e11b9522b66b784691ad522ae09181048407054c10148a9972211a45c748a780c62caa452c2cf05aa107c1d0c2bf07420ad22f6c5ed02b1225e0d88544911b05f40ac488187e6058235ac0af112d15ae0338123114a162227ec3930803019c091888d0b1106a644084fe824b0d0c2b5856703ca19ec27881250246049c0b284fd03561ad420081a8914b37d407248a39b661a241fe4275868609d42d74519895e1462450c06500ce2c5a28cc51909b5227e09185550e2d22762a2889b849e06c2421c151108522663e783188a8f151c0e684dc912f02ac64247f383be1fca44ac14f02fa2252359c14b08260524130841906721aca101c1df040522562c681c68ecb003c212828f0d62109c16a876490ab21542764893875e0ad2448c1ed04cd149e19d85270115223e212800f110d2236194810491170b04045488986a60a7c14647b78bde1eda443c2d90bde193a442c3430a25220e0ef8dca91031414129863a90ff0abc2ea861f0c7d21f60f183fc8f6f19bc16c85d50f6e18fa43dc0ad181d21e610d81be90ef093409c40b18162303a2d2c0af0b49108e0918b968553108c154487588623082439c0af183521c60558be290df10c4673486d886231da435c85f015e338241fc0af107d21a60578d3490cf36e42764813815e02ac631459984d21664409485b8682054c13481df0a0620b431b84650b1e09c408080e4858702bc161484b815a184a411c12310950b0e1618cad015e208c1618c1a904702bc161882310b521061fc8138904702bc433886910be21ac00c81d1029e0b0c13488410b1e0194031882290d70b0c5a64869858610b469a4867858620fe2188d38904702bc0558b8b107e318a161c0ad10460b0c6074865815a3282411c0ad104520de0318b8490470b0c65082c30c2620dc00c8823015631a2411c34104d2208a41bc2c31681208e03288228d2b05f434a82629053048c07245238f560162161c52310c602ac2918c4f17e2324c4148341024620dc65882c50be20e3c1614837884a11ac41b486397e22186419884783be20b62ff84ec9053324c41f8b968a47148c00c8431105220cc58e48298bfe09945a9452390c2054c13485231066163c0328b1c8a4717fc4238523107610c427681df1059148e218882900ca148c610482990c62c841a088288a47054c1a0852290c72cf441f8b1890c302ac2188be31066211c63b485f88fe36e43d845ab8b56021a42ec0af10b702b4682485983be306a42ac10508fa17fa428c3a9056d213e1a381e30b59213613482c503420132425c34701c921262f58d7c908f07444204845875e0ada421c0670fa521062ef815c907f003c306415784d2055a41ec431085a3502058c0b117c520ee0be85df02b120e63e485ea906f003c35f82c102ee07742d647b182fa1ec241ac177042e05ca419c3411bde1d2c02588148c5f077c3174831902a03940428d7c8c5f03946fa85b30c3218bc3e2482f84d21bfa416c42d18751ec60ef81648a4709a42ce85230f6120ae0f88176905309a4177882090470024410c61d0c6e1f12306c5fd084a0a9c30687ae903b15dc04c481b885a32ba40cc1e31cdd1a9e25386a6902f07d41534815868209622e1c3410b86198a409c34104e520461338e3d08320d72407c2d70565203615b82b307d20f1c1d84809844206fa10fc21f0c41201e08a81029007111c2ef418d831a05c23ffc1f502e11ff602784ce84eb373413a47fb8c3a09ca3fcc1770aa205ca3fbc427084a1fda29ec53d01dd1fde1a7867306391fd61a38ba08af30adc34d85788fe3007c0ba455f87de04da27ac42d084e1094202855f0a1213d427f47ef8296052406747ed869e0a7418447eb89da1fa60bc81dd02e1106e0ad841b0bb91f8e05a87e28fcb177c2ff85b782b605e42db81ba8fc707d40e546f385ae0adc37982b28fb7053c17385e10a551f5605a81ca8cbf197c28247cf878a0f3415a47cd82fa07940b285a702351f2e1c782b48f9337bc3a587c584b2012e160804a8f870fa41b1457b875215d42bd82b68f830f1420f45f99b5e17e413247bf80420a8414647bd8b66038a23fc1d108fd1eee0ef84ec8f73) (ReplayFast.packedGroup 6 0x136046804c893b02342ce4495839a1482200c08d080112060c0817f13f501ce0468072880f08d420384b1097a1aca203c2b70816107412e842b0a8a12540d8844105c1100e25984190816135418e84f706c50fb6013882a87ab12ec0e543cf852611542eb8272831f0e0c0c7435b88861ffa193c0c3040a0de41f88362848f0b14248423f87b60c9a0f9c17102ee007c0cd41ef9c0a1a120d3c1ed034d07a61bf83850639074e25d8d7903ce07061be880883570de41e7841e833b07042de4189884a11da0c2c2190c4105d6135858e82d307bc0ea81ca82cf10bc19987a509660c7428c83e90a960d8a067c0cf0b9e03520a8c437085503e603388aa811b128c0a8823f011a0e3c30982b70d3608ac07c82dd02ce04e430041678c2617dc0548267029f07b431940f9811a0e3c15b861302a208ac0b3843f0c76111422184390852062434d823f05c210141fc80f9015a05d207cc61303120544046838f056e059c21f84450d360b841fc8439038a08ac31d8443018608fc0a781ed02d207cc07c8e2d17f505d630981cb033a06120b3c61302a2059c425817503a606aa0b3c60d02cd074e3098151045617dc08484bb03ea074c0e541ab811a0e3c15a81ab08de12620d5c1510bee02341c782b70d3607a40bac84b011a0e3c309818902a208ac15b823f0bee100c20283f907ee0b7416d82d504ce184c0f3838f018607b40c28221044e072c25a817500160ce406a4185871e184c061814f06b606ac1238c5317c206141a08780848f053c12343038e920b820d5cc51072632e20bac22502e9062630980ad0c260544115808d071e0ad42fb81ab031212ec181424787262fd4663824717350d6e0a78cd118b62ff45d182478246091a0c4c5f70c2602341c782b503560adc1f8815107aa0624110821506b6074c6bc835e87ab184c2fb889103950d6e1be85f70c2602341c782b503560adc1f88151039608ac0e98d79060718441b041d383a60422123c6f70e22139438b41ab8982091a0a8c23f011a0e3c30985f7029e054445c8c9f072606ac64b4247840a033446c423f8466184a102c4c1016a0c7a0d5c4c1016a236a0d2c7cf11b1068e235842a811b069404685770c2608ac2fb88910356068c300812f05f6184c11585f704ce18cc05441ab8c2608ac04685f70a82195c21f84bb03ea05c40bb800f04ce08740e541a783aa06b20d1c1a30c2608d41158233011a17dc0d3843f11c2002c007826703da05c4111821d035a0ec41e58e3a834f17dc30881ab034e068c309822b0bee0d741b181f50f7e074e221850f02e106ae0d1814f082a0b84159846f0902074c5cf41a78346184c11a82330bee053c0f381ab058207a417c82fb05ee0c240f981a701f22e845fd8c5907c6048c38b84830e1907ce0a787050f021cb43bc86cd090601e45cf40f9829e069c0f98b7301f22ff20f9c14f068e3144660889f173107a630882e08357184c0f3814f0c7e06aa0d1c08d0746068a0d5c1ab034e1204311864d17321fd45b941a797f233341a38cbc834702341f483ed0c26069c0d181e7897607d422185088347184c04683ef034e0fac1f6849f0bee08d41198615025e053c0d18b9b18a6331c6648cc5113e2fd20d1c08d07de0fac1f6849f025e053c0f38ba1199a2fec0d18cbe83cf02341f783e907d60fb424f812f029e14c40d5c14f0e0a1d7c3c0872d091602145cf41a7811a0fbc1f683eb029e05440d38c9903ce026404b81ab0901079e04683eb07de101c0a781511726074e052864c834f05440a78613046a08cc45c808d07d20fbc1f683eb17da074c5c98123034e13d447141d38132025c24e81ab803a1eb20d3c151029e325c5f685f7193a0d0c3828361101a0a0c37941a3858a17c20c2cc590aaa315a0a9c3b1078e0aca07cc5550e7a18d438b40c58122210404a408d8c2603e411585f7011a07bc133408d8e62184c07c81c10e8208d411581e7011a01d40a78151193a068c23c8201029e054c0a882050436085c3c3871d0356069c2fa80c50c06061428681d283cf184c07c81ed03e606262fb826681f3023430985f7029e1d340c48235035a069403588171c3a05bc115826706c203e411187750f161b6427480df17f506b626087d4834713840a8814f193e326407c81a2834b053c0a88c92834715543c54189811a062410e86130bee08ac13341898e9a1cc411f80750c26053c0a981510e3a06ac10381a30bea03141ad818503d205bc0ea861303ae1384224814f02a2062464d850d0f0d05be011816e83070f5408f408d8e6202340d781ad0f0a188c367408d8e62069430985f7029e054404686cf048e1c2403c81a30bea03141ad822b04ce08140f3874d042e086438e86d90062060a0f3c2050c26054c0a881e703d2038406d84e10eea1b64113878709ca1e2c1f988de848f184c1198134834b184c12382450f161c241198660811b0c0c3988151011a0692181c4a306061cc2251c2350c2502363988613046a0234181c3030c461e12181c479090612143c58763049e18ea046c08d0cea0294171830309461e12471c4bb1c2d2386309822b0bee224432048df845608d408447a589660c7a0ddc1bb0bf6361c3d2419d8442067222ec42d08b903be21684a908ee0f3c07748dd8852236e15a831f06420f3446cc3790af1170614985c08b1b))))) (q (q (q (ReplayFast.packedGroup 6 0x244104069897a0c6202bc675102900d621a86a8805702ac0a14005805601a4002402b805601b44f3402b80ca25f2002c02b05821d4c002402b92fa00ac135820100ae2932015c0090c3a00141c789c704ba01b401a85ef148a127440a833b149a030c015406d800a0e3c2fa40359346280428c8e110a4236bc4be8005071e271c4f38123010e02744af801b00da29341c98a6302ba073401a84310a9e101a036c97d029602bc15280ce800b25f41308005149a05245228057938e015c4f385ef1346048c0a6814700da1af404e825e80db01b42f789a3057201cc12fc0af0286257a0a4c0050292293207ec0fd056d0526036805713ce0194134826d08ea11cc0578149145a280412f8a5b066612cc201842a84bf0744049414980da015c4f3806504d202bc239827d1b02127c2608a01085608d4531809305d2073423481ad0fde295c0ee801b087e10cc32b403189820ccc0eb84dc800b271c4be80310bde29141a0800513ce019431d806984c225f2002c00500260522002c9c700da25f401885ef148a0d04205830508320d7403482b7000a18ea0a4c0ab04bd00c61b580310026097a018c14900da00c415789a306c6002c19c436b815605264be826b06d500c64be826104d617d40184069938e0d040a68149055e18ec40080690fa10d8e03685f5055e0ce4007825e867325f403189c70c760cec1a1834114be3824522425f860a10640a4841302961fbc06881cd06460ce412f81d7145901b64be87cb138e01b444989e706c6268c091814706e209ac38583a914990dc61b1806d11260dae130803086c701b44e385ef05660ad42ba8a4505820e3c2f88a4c85570d0424e42a5839a024a150c42d06e101b603689c7029a051c0a48a630466279c4be82b5071e0a8410085ef13460a8e09186fd0dc201bc35e42a18466279c032826100621a7c28a8a5684c30064500420184d229120fcc1230333155438c411d85820d1c24e40fd85821272036ca2d138e0664130814d028e052412e814b056a0acc1d5838f000a0b04526826b03f2268c07e8111040228541508811148a0d0431d811d0a2216c4036897c8543009c70e801103ba004c31c84ec8403271c35781a1148a0b5c52b40fd938e28b407e8e45142903f61598199138e298c15a83ab071e293407e82d714ae097420581610832098422282010d6603240fe835f14be0d0c2aa88e884030acc0cc89c7145a0ad41d5838f01fa11140f18a5f01921aca07ec9c7149a0b0407e41f9938e17bc07e419984ba08e20c9c0131c1503f62f88a44812700642a1403588320524209814b006a02f202bc0b30756173a015c02b047100d619c80af0fdd00c64f389a30802271a015c5ef029a051c01580310c0209841514031806200d4015801d012612fc5164031805600740188419081612f40308057086a00341b18626806b00ac00e80350852024e00d8057829a052c02c836b00ad00d62b981b70d6500c60a6802b003a052c15086c6805f074420d402b8bde00aa016cd81094500ae04989bd12be291412e8261012600c42dc8293029a00b401781470c0206644df817f0f66107401a81c510ae052c3ef802b13ae20ec6f784cf090a1a52049c0310c06257c0a681470c0200c4017826104ba024c11a81f8812709840cc82ab09021a0a01ac55d0aca10ec46840318f4200b2017c419083a0a92016c95f148a05340a386010832102c1b1802d0bd617fc0178031046a184c50881e3144d00c60178235029a051c300826104ba080401884ed147900c60a6814b068e16bc3e387e7142200c40b2402f829a051c30089dd137e08d446b89c2805b05340a3860112be37bc016809304e600d411a802e806b09840a68147029616c4019803503261f82049c235005e0d1c2fb8a26805f27744df81e1138500b66f7814d028e1804130825d040200b40a6814b0f8e1f9c0198272805b37bc0a681470c02098412e820104d2102c0a480fd075a00bc01684cf0582024c2b48005093e1b341a389c681fb1aec31089ce805f26e41a389f6805b09a40a681470292052c01787950fb21f7401680fd093d00be134814d028e05240178033093e1e6c07e87a28dff127c42446f7868220822d0c5a10a411b662f181648d9f019c1c9863a8d9b00544c6469784d2058c33fcd8104f9120633f8481143d19fe0bd817f141118ee135863a8ceb361c251463b8c7609c2155c41904c2107415581990cfd195e50a8a530b22257a31ac2690c69173e0a38149022502260448e1302c5132e00b817b0b9e056a1bbc265002e18e2075c3770426132c07586968c9b01940ba463b801218da31cc49f0bfd18d600487fa8c6718cc46680dd103d18ce06f80db104d18861a0834714ed180e3018a448c27077c0f28a3c841f1434107460394a60a4c4af45f783be28f22fac147029202ac08945d7899e002430e45cf893e177a28ac4690af90236046851482eb02340ba45c1811a17022dec08d1145167604687b88b330234442456b811a15aa2c7c08d0dfd150e046854282af02340ab458b811a20ba2c4c08d0b31161604688888afb02343e94513811a144a2a5c08d0b1509f6046827c8a4302342be4519811a1612287c08d0b110b9e04682e689eb02346d944e5811a18e225ac08d1b090ba604682e8894702346fc449f811a163a004c08d0011) (q (ReplayFast.packedGroup 6 0x1bfa03fc5930da201fc6be467d884a07d40d5c0270126109c0d5867d03951dd634d82b5057e08023a9c1e110591d2616e820084ff04bc160827e8b3311a42cc473d85b608022d0c5a100750b0e2e6813707f20a3a12ec50d0686078c463857081271cf43a9874904ba0b0c66f800f01260a94672474985861d24655878118311d2604987311962024c60f885f0ee91d060f087408a4f0d0c0f180e48127149c049883e8a4f02bc29380931959149e39e809310ba1d24293809310d51d2605787488ec700645a6474981260b0c12f8d288a4f024c4394267802a2b2a049c25d0ea609ac055852704ce317c64981d101251cb600c8b348127324c3c2876301262cd2133c74904d61e143b1826717c610b4033872d17e222543c5c0191639099e3c2876303421cf4441885f0bd6313c0b5826700ce048c445452781561d243c28763084a003c43781a110ea21b40ef884700ce048c20c816b0a4d1d2616184311a5e02b43a48c190e7a097466f885f19550976212800f04ba05da3c2c88f05861e146554787815e34a23c2c7530586306439e82c30c1a337c3c0c85f086234ba3bcc01715811dd62188d468ecb0064588476385862f045cb825f111e2e9c056842d0e5a223c2188bc90e92217c5bc4753815a1d2642e874917660b0c681800f0ea6097c66981a1054a34223a9c87b015631a4650874917661d4c160826b009a1d7e00c8b408127019c04947538586099c681474d8bc222323a4c2c3111e340a3a0c79d0ac115960ef85648e7b10b4396c8690e7a34fc1618d2b111e2f1439681a104be338a396cc1d058634ac4478bc5015631cc135872c8e7b0b0c6958731801e0a92396c2c31a56206c13382c1009a0a2e00c8b4e82c3093c0b04267884a003c1458425001e0a3c15b8267056504be15b8577025d1c760bf81c6843f087c06b4331815e052c1aa842504c20cc416786bb8736080233ac1d109a118e6220802703ea05da09cc251027105060a083bd050909261e28673049113460c0801702b5070626881c08baf09a42eb4167815e059a2e0c2690b8116ae134867484af0e1c12b4533802a16aa0a3c2d9028d074e0fa81d289fb09ac27e43dd85ae1aea137c3dd04dd120623485328493009c2404131849204c2308c4330c71042e057810a8af712f42bd43df84860f7a0cec24b033905a6056816888bb10cc22e43e7887e0f9a2d8c4b90c2115e605985b08a7b0e042bc43fb879214f212ac3fb04a91c5e01087e28b3b09a42ce44bf89622272116c4bf045a225a2b2c1e319d1038e6c380e304e50f9e007856481c736042d980e3006e0592098c3e7026116361bc858c816f0dbc05b454f866a174226bc54f09ad137626e871719e20d0467b471786860d1c676410f87de0934087813a87e70fcc44d4711803a0262386c3a5056d17462e884b10862153c26a82210e1308c40a64705878e0fa410046f38cae2b940be8ace873f0fac1cf82cf040119d616284690cea0962185c44106ae0a1a0fbc1f5088605da0f8c1f703e2053210fc21f0639042e0eb830b0666011c05e810b07951a9e35385ae8d9b0ea415846bb888212e41ab842b06ba06a4359839b11311ace1ab82d5059e1104100851507060a3400786008d53009415246a389720c820b9c027088a05ca34fc34703ca1e9a341c2690af916ee1dc8682858f38042dd426f84de0b941634687861207fa341c2eb0575195e5658caf02fe324a327c269195519061dc82a88c730dec1be845c8ba312c421888b089a70e0c26985d10395015e13580568c6309a417444978866125a0a5c427029514062828501049e2202085c311021602f2310c4250852136a30fc2d30565185616180108c27075c34341bb83c606ea2d5c063013a16ac13e4611801a002c220835706420c7414786b107d60f1433982008c0711a417441838216060a073cdf51b46039a13fc09f04fe16ba300c4b9063e0c741cd8351040117de0338123068218c22fac3f90ba517be14987fd0a5d173e401803883b7076c06a4331884e0cc420345b98c16044a107c1e1041d16c621383ab0b620c820a5c14b0641034608f80d0843f087c06845b1884e0eac0d2831e8b1b0dfc068457b87520c7a185c4b30615081606181a50409133604f83470c321a2443e43df87be133205dc24b0175095e20a837d06120b82113c4b30666095a0a2c2270716386205bc145076a02da2bcc3cd05fa0802283c301015113362748506861b368c4e486a3037a0c3426685348ad310fc2b2c64104bb092c12e44978952125a2aec2fb0151152603288368a8720642d74461886610b42304515870e0bdc10045119a0e0a4c68144dd9806302c19f8c0484770fac11d4481888a18fc35883eb0401107e161842a883b077c20ccd7d1bee039220bc469082d06e60f081b88317062c0a64413843a033a205cdbf04b106ae714814c800b00140d541a5800a0692203c0050af1100e00288dc8607001418143ad800a23521b8c00511490dae002887e86c7001430a435d800a1d9219cc0050af50a9600286f284cf001430f4261800a193a12fc0050c2109760028548807b001401e40b9800a02e2100c005083d0536002826682970014212828f07d61ac418e87f70f8105260ee833b0235051e00280250512163415b40fd871e03f2036c26900d901ce2218e0280db) (ReplayFast.packedGroup 6 0x1d6c36f842505ca068411f403384d6048463881231786009404c402f86fe0de41be837b06ce10141358269067634a41a88c191a6200bc05d82b7071e0c5c1d4819900ea0acc16484790c2234ac43b832500661d642868d2f086211d426a403384d231bc09382b91696291c00380030232143436e87710ed2036c16682e509de18b46fe868b076a050422b8297006601c208cc269169631bc5238a431a5e10c426a846d0796046422582f10ee21da437782cb1bfa050208cc6ed0ece1dbc08c82e51c610c9613487130df614342258d2f0e1e10c423684d4859309a4699826b1a520d446988c19148e290c1bf837906f60d9c202833b1a5a22d42aa876d0ee61d6c36f82e5047e21dc38c423f84d20f9406d82c907fa37f434282851c0a0eec240419984d209ac69480bb056e0ea4699802f18de0d446988c190abe2f04091823f1a5a22d40cc423f81760adc017826904d634a42af8c6f18322f04091837b0df60df4389831706a234c41bc86111a5614342258d2f0e1e10c426a846d056502ee134802f18de09ac69483511a6230641bc837d06f60d9c20280bb064e08fc30882df1a56157c5e081230e061bf438986fb077216ec286862507b60c9211fc26904d634a41bc85751a660d44698837b06ce34b445a85550eba1dcc3ad85bb077208fc3124327880a00bc05d82b4805f09a41358d2906a234c460c837906fa0dec19d857901660eac10287a50806340c69781e3005e34ac08d868d0643129c2d7402f84d2000c2318179005e32aa05dc26904d634a460c83511a620abc1938d0303c60de41be832105be02ec697834d03fe1d3c3a384c708ea1d421a6c379069a10a42a8434d84d209ac2c08d28817709a4696826b1a5230641a88d3103c60de41be8431097e12cc69988b509b6155405d8754864309a4637826b1a5230641a88d311a06078c1be841517820b8409b81230c221c4c37c8d2b03fe143421f861b1a5d0bfe33783c7018104f6222831d027a0c82124c4370d62092414642d78756100a152c1d119cd09ce3798657079e0604671420f89f2194a08ac11504e6134416b843d041e0bfc159420f854a0d3410783ed053a30721f6c3a30d750a9616b843d050e0d3c15b87050565083e14882d70e620e8c1cd86010402308c1a7829f0c7e179418e8ac11802303c259820f184109ce60d811585ae10f4354827309e2203c15e8bc3169a34d408a863f11960a1c670802105222b8c1568015013a05fc1c386d903ba07940ef8d3b1bfe341208ac80f05ae0af408a8705056d045635484f1101e2f0c16b8b4d00c609cc69a82b90e620a941bd835307da16a469d8ce1004207945718591002a02742f5845700e204542c6449b857e126a278c4d105ae174c39882a5087a0adc15983a307360af410087b501a1134616b843d0b960adc15987cf0746126e15e820085ff0bfc24d442583ca10942b3445383ca16d4212c5a709e1099e212801904cd1096596801715290f3e0bd8656878b05fc22942a580160a92139c2d70aa5092614e8200842f087411180bc83a71f3c1c082008357019c586414987ee042209ec0270491040659680e581ca1f4409e8675168219f40808b3502fa109c00b8169029207742f6414988621f02072c67501ca2d02080c7b91529039609e87b90f4e052413587d1027a10945aa8a95163a0d0c3e68b350356077408d868b08ca1d2c12080e504e204043ea4149969a04f43dc81d3067605245aa87a70fa21f3458e414996aa1e9c3e8813d166a05243408daf0a5e2a520e9c13d0126109c19085e5078a0e8c0e58201059e1f1a0e5c32f0bc904f63e8813d0dfe074c5a58b4d0fa62c741a081cb03ea2d520e5c7d30126109c10b81cb003e073454a84d1009f013c2ac41d3969604f437f87a7169a143419f81d2827b04f437f87a7163a2d545a5842d169e0d1c28681d383a6176454a41d383020f3a09ecb4b0dfe1f4c0fb8023003e1efc3d384c5163a07340fa842d01a6074c5a78a95027a06042688293002e176c6c382f304e600ec19d86328fa719d45a046ff8dfe2cd23e3c2bd05651bfe5a587d30fa21f1c02a85eb08ca37bc33a8b410dfe05f402a833b0126109c19085eb08fa111c2248b1d0fb22a540cb80d30526005c01d80dd0aee202a3ecc01b0676109c58e80930642004400e8b11071e03e43eac23316511bfe2ac8a95163a1bfc588857910522ca23e9c7c70fa22d3402a85eb0e9637bc3e28b4d06822c723e3c7c70fa310b45a747c7966a077458e81e50f4e131433a8093084e2d045aa81cb03aa1f062138449084a18f4127814c8ceb10b45a78675165a1e9c59a885f163919d633a801301262cb400b8409152919d63d38b2d0a4a2cb43d381d1085a2d3c33a8b3502fa17e40ad467583ba1e9c596842d169e17e40e884250cea056c54a81790fe11ee604981428f4f10c45a947a3867e1e76318874b0cf50d6e471809303ea0d6c1ea821d0f3708ac0a6479581660ce23c2c33f104101060d088831c2601023c0c5df0a551bfe04980528bb3024c0e14217884a05da0a4c093084a009c0d58149029506b610b821d035916b618080a68a0f019c12044198efa19ac16f85770a0e025a0c5c18b0bb1020e11581690299020615b838f01f101fe134807f083203942d68df50106143a03fc26900fe187412c80850102))) (q (ReplayFast.packedGroup 6 0xbc31f8ce10512008401287351786068415e808a817f0adc034c26b04d234a4017805100420a3c2208d3b022a34dc210838f074a050c69e8c1b10ba1554353405181b60fe41fb82db07ae01a4157802f04d234b4134826b1a5202bc3518d3100a2189c2aa8d3280a309a41358d29015e0c6c3c687830e320144378811301fe31ba028c26b04d2032c05f87430dbe083406e836d00a20b1c1a540db80d20abc017826b04d234a424d813b04d209ac3c340898db61b7c24186d680d30abc044802f018601a429482d905aa09ac08a82f501b60484206815101e204dc60f8c1d181e308c14e87ed0aaa1a1c60081e10ea9054622084b90d6606a209bc40d026e0924007813b865e0c6a09bc52901e2030c2068d3f1a0e350c2aa81e30eaa04dc0ff4121855e022416a82f5005e048206dc08905aa0abc17a802f0892036c09d8201055a0f3418d8319001e10a4146413b855e0224017832f052d04de222802706060a5a06dc089005e036a090c201079a0a5a06dc02105b20b54157849b053e0a342148403063200341c285228113097c044408b81162d32044c2d50112126a045c0a7013a1b02044c0690a520b6416a826b022a0b040178d37178633840d08b4d01161ca40448ae30e2e34ec2aa80f10e7d0226003809d02fe0222045c26b169a2f0c69b8ce10342001c3078735013a02240bd8cac80d30b6416a826b022a0abc17a802f0552022c061812100d234346128e4519d6111401387ed04ae19cc6a2831b063202cc25c84b318f604dc06d406980d20e041c180c306ba0c1c22084bd0f5207fc0a8826b022a0714392872f0e721c8c39b844b09ce350a090c2d905aa0abc05184bd06ba0c1c2208231036211d42a240a39a962f340d0825f19d5022e154826b1a7a022c2068237023d022e154808b02420e0c051408b84d634f411b826b05b22f0c63886610116048c60d408b855e022c38540a3805e0abc15480a302420e1c1c5828d00160dca090c121005e0abc051826b1a7a38d409d8d3b011609540b5408b81161b82090c02f055e0aa420680a304d634f416c82d50242058c28a8e35027634ec045816b8dd61bc427186ee82c70a3400785b9026d04ee3c6877704d61e2471a84e31a75022e16c826b1786045469b82c1005e04ac1db826b149e292c0038421034206d40458e1102d6179c33881630922123c10383d9048606cc1ca864b095a023c35b823d07be11d43bf40a385b209ac5e18d3d022a34dc16a82c1088a11046708d3b0342094c05182c9057e0ae411b813a8573068400382b90e321c1c27481b4857f09ac69b8bc319c2068437582bf0de10b261358d37178633840d087770f1a0afe2748927046a341215cc26b1a7a095607f823718e1028e135824d0496028a129c26b04aa06c412980a38dea1ccc371872f01461c8a154c2d509350a8e049842a852f02bc18d423f8282119c69541f984d209ac69481790006066468181df0bda32aa0d6c0b305ad06660d6879a828305043c78759089e1c820a0c1410e36112c38f414188a211343ab412787e6151205bc1a119c100ce0548094805f00bc0a080b7005e00cc072c2b3073e0ad205bc02f0066049c05b40db9aa2353c6128bcd0a1a048c38940b781b6112401986ad005e09ac0a080b705660ad41b882cf0a9a0ec43378c71038a0f245e18477195a029460d85cd054603920a0c2bf057a1c14203412786aa126c08cc2b3056a0b3c1f640db823200cc356802f04d6049c24d866f01b611041ab8d371a6a306c5e1842d1c06341415982c106e231c4020812b84be338206dc033005e049c24d826b1a76350c06d80ba824f00cc135835906aa34ea08cc12b024e00cc60e8119017504b668685551a11049e093812b80661ab427088b5005e09ac69b8d3d1a6a0d7c2aa843705aa0fd405b87190b7e19e43b685ad178601ec369412780661ab427088b5005e0d5424d866f06ea173408c80bb1a7e35145e281f918e50466017803306aa126c06dc317056902ee21b8e2080c310dc03040b787d20fc4158403384d209ac69482691486291c019840f05c615fc15e8c6f0c3e2f0415982b505ee0bec1888b4b023e04d405b86c50d7a1b2c36186b9078204ac1b782a90b7502de1348a47013a02ec37386e90dc21b9409580b6817709a403786fd00e3048c60c4033805e0fb401982bf080d00ce01783ed056900be135802f069e0d4c69d86ad1a6e00cc03880bb075e34f445a85550aee1c6205dc071006609ac017834f06a634ec1bc837d080a10341d8887704d6174469c87030e2614342638d350e2a10b429c815080e300cc017834f06fe0dec2028415056e0304141860b04d62f0c05d80a50d7900ce135802f069e0dfc1bd841500660adc0608283178602ec03880a50d8501c6017834f04d61ab40198c1b01822f0c0918c71056e04b41608353046e01c205dc26b169a026c04e86c70e6901c61358d371496293c69d837f06f20d9c210833b1a7a22d42aa87730f1a1b7c1d980db072e0ff41a28685050a160c178848c806709ac017834f0d5a34dc60d8a4b149e0d4c69d837906f60d9c01982d9055e2f0c091812d18e20ebc69e88b50aaa1d743b9875b05d619042dd4033871e09ac017834f0d5a34dc60d8a4b149e0d4c69d837f06f20dec1b3833b0baa338401988451a7a22d42aa876d0ee6) (q (ReplayFast.packedGroup 6 0x142c27540a190ce059204dc003030d02561fb80f0811f102c0b2408789720c7c0d286a280f70a4c35084c880a30fdc107402f80060c3427a400789fe21e428440038006001c134826b1a51001e028866f04d6000c095800304d6001c0178d0510b2249a017c00304d62f0c60d8051056a0e3c15982c104d6000c003823307c631c2001c051000619bc2ba802f00f6014400182b502320cb41fd402f80a2000c1ba826b022a001c04382d5005e0ad40b083dd04be0e3c04a873e805f001c001826b022a01441ba807b0e76021c16782d5011e1cbc39383bf0ade030c09a839b07da1bd40a881d306ce0e0c1c2813f07c203c439287390dae00bc39f408f800e0d5c188828105061734078873306061bd439f83d10a5a1b8c07f8c7a80f7014415980510aea01ec1d1826b000604541cd82cf07da0d3c0a880f106ea19bc1c7808f0136001c39f409b869e0c242f28095800e025409680bf0aaa33ac5e68c7b01b6309204acd0b179631e461180db19d1023e1a7827904f60a7404d81c5085612cc028853b08ed022625c860107460c7a037c2d10e7900be27180dd05d60a62001c02f00a20ad41cd83750566001c134800307f6193c0448477085a2d2c08f87270dc634ac03786950d82337c30687aa8113014415982f906ea09a415a839b000e2d2c08f87270dc601bc36080af0f5a014c052402f805e089a034c2d30e91001e034847900a2001c135826908420acc15a838f0a82023c27080a31486291c69480cb06ea12e46998c6f016e187c1f6836706a203b404a80890f061d7429b87190f261a941f082ed08fa0d240818e0107820a1204ac46b0caa10aa044c069014609a41358d29019634cc2ab848308f2014415982b5011e0dd405b80ed0c3e0fb41a883670bfa337c03a84e10a821dec38783490c8a028409881f901ba02241c4838b012903b61f58876816f028c134805104d634a41ba8c6f00d211e415a854105660fac0878bc105c20be460c81230e32120c38740a3811e0144159806904d6097c33783dd016d023e034847900a209ac047825f0cde044c0768555014615d405bc0b7178503b6028866f01d9044e5e581a119d103b602882b30f560ad4087806908f21504135875d0e321b4c03c8bc316220dd403783cb0de1023e034847900a20ad42a0838f05660b04003826b04d2000c2108a43148e34a469880cb06ea34cc63785550eba14dc34e86a50d320e6423e8daf091a041408181af05da09141e082bb0c9e2d2c314815902ba045c105808e81b30d3c08c409b8126052a038c4c1016a04f2034c05104d609a40388d2d1a6e01ec1c7839b07520eac3378bc7010e0b3c1f6834f02a2352403481cb1a1101a663a8069183d021e02882b280e301443e5826b022a09a4694805106ea021c68180d918de19ac5e080ed000e09a421f801f02ee07740388854810f0364134826b022a34a405a84c100a20dd4637866b17820acc15a8199012e0b041c781e901c2017c04d8c19000e048c07c85c7010d03861c0837b0bc90366135811504d234a402880d901c213041598199012e0e041c180950926068a070c0d9005e09ac08a826901c2337c21f826904d6045468180511a520dd433582b504d22f046378c19024609ac6948007071e0c542af806910aa1c1c69881dd01be14140a286d481c309ac08a82691a5201441ba8d0318de19ac5e082b5071e038206cc02f04d6045413480511a520dd4637866b1782179468182b3056a0fac168838f01b203b666f80e19832036e003888681b309ac08a826900a234a41ba8c6f0cd62f041f38601183201a469840cb80a215d204bc2b3056a0b441f6407b80a20ad2034c0070246078c42a4051805e014403480cb01860e8c2f2807b0ba6025c180832f07d9025e43b8096812b09a411f407d804a0a2203dc069005e032c06183a30bca14f405a84c100a209a403d8bc1050e0c2c21b84d303322f14237814080f701ec02880690ba604d403e870100f21654364407d80f6032c017805100d2174c09a80c30746179429e807d010a0c0438386fb07da0e0c38980950c461c3a04ac2e506d209a4242844b04de025414a407b819600bc02880690ba604d406183a30bca14f405a84c110a209ac134872b0e5e1bd439283e106d20b9406d807b0d820c041f681e907061b5c39c80dd04260d2c32286430b8a136407682950052112c06c873681b709ac1348bc1179a04541858bc701e22f2c2aa873e81970144017806910a2174c06580db0472165412581130e561cbc37a87230d82038403d8b78822700bc02880cb01b601a42e988510472092c2ca81130ec21b24380874500f203845bc411380a201a442885d30196036c11c824f0b2a09ac134807d178204542378113178d01f6042807d0d79044e24584850f25032e02881130196025a089c0510602036c04c801d0151036e02880cb8aee0ada05fcce5124e077c60f4095876a18b2045c021051101a604582fd04d6014405f8bc3012a02a413582691a52022c05f8bc301820a7c034849a812b09a41358d29004a025205fc26b00a209a4694808b01962b8c14f80bf0935032e1358051005e09a4694863f19c2045469b8075169a022c17e82910052027405382b7019634d41d683ef074e306c35e812318e1032e001871d02fe178a045c26b04d234a408a8d3700a2) (ReplayFast.packedGroup 6 0x20c2020c04100fa313a06ec0dd02aa03c203ec23700822ca403e8041046a03946348c7305ca2f8a072cc690a060bba03ec04100fa0b1c637807d01820e941c7866f004a0b6400c82f502fa05642ef874b04e20cec14482fd041e039217ac04118e50bc60f088ce858f0854637407d846e0104594823700fa0b1c020801905e2018c5c442f18a060aa41018be505df1e8463c42c7846e0b1a174c06304050b1e03e8041171231bc5948be30d5a00640ef816d18e901f611b8041046a31a202ec0630011010602082e900b2218a020c059060a010403e80fb19560174133407d80820ba402c8cab053e0b1a02ec0c1074a0a7c16c866f041e01f402e835e858f016465a805905922cb214fc4410b7d083e14f803c80830104174805917e20b1c5cb408b8676022a020c2e900b20bac5cb8cab041e099c0108bf10d5a32c40d0812300821074160834304c2110465a420f80b22e5c3568cb10342083c5f842ed97321ab45cf42eb80ca019c58542e980b208d465042cd8c620aee3a58def067e1f1210ac4370b7d023e0f28347011d065657d83c315f901660ca805904c62d3202cc059032a08544308b1c842b08d45a04195832a098c0328019055234d40328019046a085415782ba832b01640328019055208d40ca82cd1a0d0656032801900121e1411a819510b610b432c8c2285cf02b402942e5868220e43d842d782c217fc13242cd90b63072163c341024618ba15dc7a104c634ea10ac2631a0906564108341181d04de0b085de823f01940338b1481db079441140e585b2009401940598576039433782d900b20b3424d8025082a00ca02dc2cd00b5039615d823500b204dc133811f032a03b42208e2501ca01943e940ed842a01945488b0f163605ec076421585522ee41578bd8832b1ab403382b9032a110406482c715fe348410a8d70858f0954572419580ce065412a8d21037635ca0cacad903762c0a08fc4370ae6047c5888bb316f2051e0328202823f1ab4033811f02ea17fc6a38d0908fe307a08fc06704aa2b041018ad281cb0aa40ba87811565016615d82cd01f60164337849b00bb0bfc16c8021082a0a7c0a3828906fe047c384821700b9016615d82cd00b2016e24d80e480b30aec0af82350042105414f80a505ae016400982e516220b1c5e2405980b2016c07b819485cb019c15c8d0705c7080c60e42d7853e0084307837f0d8d05762fc815c85770aec165c01916950aee5a58065046a340c1018c18840f019c12a41bb80ce0aba09bc13704c606ec11a8437087a11043b182bb0cde081c17182ca840f346468d8207176d0aee15d82cb05ae0b8c16c8025057a00ca171c2b9058e2c4a16bcb4d00ca080c4398142859b0b5438642cb96c635a4164c065055d0aee68c82c91689081e03382068377098c0dd82351a1d02de03380b68377098c09b8b590032019415d8d5302fa06ec61342bb80ca006421a8d57055f05843a9426b8c4e0d541a7849a84c702bc19c41378576098c157826b1c3604dc6878b59003201941018c26826f386c71285bf026e0b2c5e18b4d1a7600640f0816c85972edc5a28d1d003205b40f285a4826f16fc70d8e250ae60b2c1668bd516260744032813702862ac2166c06704aa0b342f588af02862bf2165cbb700ce050c12a8ad684d710b4131c2bb055e34a42df826b0856386c258826317a62edc5ea885f16f5098e7128e1b085612c40d082cb04c617ac03382cd8ec60582165cd691a32359c0f088af1b721582135c5bf04d62f0a164c019058f01941544255802e05ec12a81c684d706840338093058e098c2f5826b0366050c54c42c78342019c5b18019046a34641078c32845b0c1c049862706aa0ea43c8857b045a001423882cf0d990aee15d86ad055e34da15fc1e503f50aee1578d288573019c15442af860e024c19c42ad98de10f463a429d853a31942228c7e8553058441d429d887e10f463041fd906a092c0fe42998aa61944348429583c60512147c33f0c750a36009813e809f013c29742859392061a13ec1d1002e06cc3f2426f83a209ba13dc1610bfd09e60fa835b04d208ac28d814c84df061c0d18da30bc216da04fcdef013d09ae00c808c84d312ec2804257939215b42a3425582c217aa129c8bb02d509260ef85ec8007000c2d042458006141a121c0030ab500b6001802c8483000c301423f800614ca11ec003082d08560018376811b000c046421380061002107c0030fe5083600185f282db000c0b6420b800616f2101c0030405081e001889483f7000c2b541f98006210a0e5c0030b1d071600182ee8377000c22d41b58006152a0d9c003048106c6001827c835f000c29041a9800614620d2c0030a1d068e00182e6830f000c27a416b800613920b3c0030969059600182e882c7000c25141618006127a004c00300110136001804c8297000c1ff4145800620120a0c0031b8904fe001857c82770e6425041378006132a098c00305ce17840bd801701fe04ae0fd815a8243000c3ed41178006192208ac1e501e1044e0be80f0821f14fc34840ff82f603c2051c689014503c600184fa81db07842f64037802e07440f183470ae206ec20d85fb006e1ef2074c4c106c90376001847a81b702bc0e140cb842a03a2061c42f096610aa05fc1d70036059a05bc0030cfe372a051c45d092e)))) (q (q (ReplayFast.packedGroup 6 0x307c0da8c24807f0e3c0da402d801a1ab400280b5005a08cc102838f042631ec0da8c74805b1ab41368013002e00b400881af06aa0d32016c14306cd003600280b50c4e08b4140826b0d9900163568005001a00fc02a8b9516ee2eec19c8bbf005a097c5d2405580aa00fc6074095834211a404d4055807e00142d8801304da02546528d23016e015407281ad06ea0eac006800b01b2098205bc25f19b10256002800d007e16c404a80b706aa342a05bc3391a190256006800b012a334c0d680fa812b003419c8013012a097c093409584be337201fc03f178e00fc00285b1001a002c0098095199a2fe413d80cd18ad025601f80050026025405b80ff086e06b461c82b917cd03fe00685b10016004c62181bb04c22f9c16782d5027902de01f8095016e111460340b7800a00fc04a800b001a301c05b80fb87560dd41b180d98d360b5407d40b780262f9c03381a51b46099406c8c40812b00fc0028095001a004c0ef800b050e02dc066c3ab06ea174c34d82d50b720f4c100834f063606b418140b7802620b40468b2a812b00fc00280950b62002c0098cfd088a02dc6448119096635dc192816100c62dba05bc067034a368c132836e812b001401f801304da09ec04a81ad05390256009809518ca15e421584b319f60b5c0318b3a812b0034005801306c60b3c16a813d06c60b5416780cd0966321c45382d6807f001401f809516e616c45d0800d067202dc5d14095807e001404a815b0b622e040f081bf08d203fc00d8aa482b706fc5ba846902d636bc0058013088a05cc0bc815b03a22dfc2598331085506fe00683391705025601f8005001a0ce404a81df028a11a40068013028617b40bd8aba812b00fc00285b1001a0ce404a8baf17be11a422285b10016004c1378bdd01b3011c113836b01b102560f18095001a0ce40b6c25f176100fe002803f02da06fc2d88bfb001a0ce40f0823d17f906fe12f8bec82db00340098339037e077c0b682b1166106fe00685b1037e02dc12f8c9c837f0ce412f8c9e807f001401f804103f616c40df823d03c211a40b28013011a2c8a0dfc5b118960034005801303762fac1d581ad0ba606fc1b841fb807e001402081df002606840b685b1056236ec5b8403f800a00fc12f85b1181607ec23481871b4606d4132838f008e30220fdc00d0672303201fc0050b62003412f81ff067200fc6808469051a018c59f41bf869e19cc18d403f83c600fc04ac469028900fe0f1800d0672004c01f81ad18ce019c0fd82d70676089c67f403f801a0ce42d8800b04c20b0416782d5012a00fc633813d87560dd407dc5b907a60c0c100834f063500fe0f1800b002603ec0338123009a0b0c01f8489104904662bc87a8819b04f41a78119019a080205bc4690529001605b80051a11015603381610bd6079415f85b500aa0cec0bd8d210c1e2b6a002c0b704ee00141038bbf172a2e945bb802d805a2ef422084b9054600f2016c469005a06fa103c0b704ee00141038ca919222fbc057803d06aa329a103c0b704ee00146868cd3181e0d54103428385360fb2103c3051a1621741038791075631a2103c06704aa0e445694127824e317205bc277000a02dc658828317262e8c1038b7284f7019c13d428399260c345f840b784ee02dc0578283178d0a1e0338202850733941418c75075606b42bc80110f2200846a48ae702f61d0421584b31a8d0a0e60f826d05ca005c0d740b7815e02da103c469041902de13b8005016e2f3423480110042081c0b581a31b5e00f429582ef1571081e2348b75007a0a545d7403d88820d5c25c879107ba0c741d182b3050e172c01e40b7850602dc13b8377002200841bc8c0117c6081c560437988d20b9462f812115890b96033820304f6084c1728ce886ef0ddc008802106d10dde008834d061b068472240b784ee001405b42838756004415b869b05060b5418d832f061902de6758c25110617a46d1847f1a9e02dc63d83738756011a05bc1df016e0e441b3436f842616bc1c780471aed0d560f2823c8563077c11e427b84f616ba093c4690396068a002c0af097a0ea42bd86270f220d54093800504d60b3c158436d8e5a324a1b4c77917e10d9e65b801715d90d7e650801715a50d762b18c9286b31d945cb4353955a005c5cb40dd83c203721a8c02719250d3601380210ac50d2e00c8b54837f079410580ff00aa0cec555860f1771001e2f284c102d2089c19781bf0cbe001a1a4c1e303f50d16013807102ee0cec0ee81fa82a31ab40a8415580c6055213cc43904f10cc61a283308447088c209422d8d5a08b211dc3e9047500c62188030868b024c3fb4327815a184a0b4c4bb02d1087e057821e807f05940d9803f15a10c960e887e4863f0b5c67343198482342218bcb81036a2df218ac16104810c465d181fb17f90c3610080b3073a0c6c1e885b8861302bc0294307815a3422180c1610f0105760e8815c85ff0cfc1a08c2285f7077c17d42fd83ca0bee1a0807e85f305e43a042f7868e1f3217ac36515690bbe25388d685cb0e3c3c842c7871e084a144c123109d06be57381431a5904ee16281a102750106131804082ab005404e829302fe016633281ae808301640208cac80b308dc1318059008231c2072cc6b0d5a31b2020c237008101f61a081df104220b424385931bde) (q (ReplayFast.packedGroup 6 0x2f2034c127025e0e84160806901ea0e34191833502a230b413a8d6082a3170c0cf833f188d001e23c8061198232fc5f98531000d053e01181770ff209440484127844a086c0b740f181e207640a640f1866a02f407a814c8123008c04c855d0121012601184df0aa210e411c825b0c0a093402440e3835a154203ac02505b2030411d815280e732c403a823500e6018403a81b704da03c400880e300c201d41028233071e049c01a806100ea08141c781b51969049e5d18bfd193e316c16281a107c503c600980b50812099a071c07300c201d405a80131b1e099a039c075046a09b403a81b700e60044030803501c6018403a820507560e3c093807302a203c2093c14f18b5038e1368075036e01cc0088061006a018403a8205071e0eac03980e301e201945978205071e06d465b40e380c201d465a8205071e15dc0da8bfd193e0d1c0f2849d03620b040718711159903c65f08c59189a316c1a381e50b0e07bc1fe407381e2018403a820507560e3c2a08127088609e40fa87bf03ce01cc0e08268824f049c0a78151836a2e841098bfa829f2e8c1098bfc824f31640da8c5a81e302a403a409f813e1d4a06fc38f010d01d603a8cb081bb0d1c43e407580c203c406f8061015e328465b8469024e2e5c06e8135010e01d462740dd858a0372093c0131b1e137c5f8820d06b9037e03080df01e332843ca8c4f07520ce402082b701262fc464982c101e232d413f8289172d037e03080df026a053c65b8b97189e11a4093414f81be17f46508cb7192604f6234820d17e104d605983ab010d037e6508cb7196a037c5f8412782ae18c2062c58b0f0902a61158023025e08cc06282d30152053c0a640a785d6152459240619962029c6508cad046a32dc5f8834108d232841198061189d00f61a3803c823714b412b411983c6208a053c0a717e204646568b97058a0d0412c861d0b26220c64984430c32368c6f0838f04da0adc34d82e107e20fdc2d58cb7096e14240ee84ec82332fc40538cad068220842fe84a70f76324a053cbf1014e010411b8119068220842438cb51926313c293827f084504666638c9718a609fc5cd82c50511029e5f88cad014e32d465b887d05761a2a07fc393082103c6020866d1925037e1a3800681bb2fc46508cb7099a32d206cc5850bfe16ba067c2c50939029e656833f1969025e034870c80af0b1403182aa802332ac64980111942037402b8095012e32b43cb823301b20e4c056832703ae092c0a68219019e004c05340d98466313a053cb2d196a0194147409780ae0254115814d195e05a46568cb3196a0cfc15d868b023607945f84095805a08141cd83a300f608ac0a68089898202d40f4832f03aa197203dc49b012d015e02b8c91193211a411a8c9e80af0104658801588d232da008ccab002200545f8804b82ca1d2c1a0804b00ad00566508015198601ec5ce808585ce106203dc02d18aa059423e8205071e03e45fb4015802a324a03cc3ed00770cbc044401584660054656803b189e081403ac38f02ca11f407c8bf080770b9c5cb40158466065c00a8419172d005603a813500ea034c565829302fe202c00a807b10a601e416880a70f650056042803a8023004464980d9002a32ec0208ccb18aa02545fb4015994203646498011002a32f40208ccf18ae2fe404ac3410f3900566558c9301b2004400a82e701ba313c5cb8393058a025206ec041196d00566278acb002a2cb206cc233194102562f88bf080770a4c30b4011802232b40168ca0802332ac0088cac802b019400a80d88023324c65080dd007632c400880f118a9004600880b51cc9004602080111746037c5664011812a00445b980df157902565618b8502fe0252008c0b50022004c4268aa905d6036201dccb1007632ba07dc06909360aca01dc2e701ba02d40088013159600ec06c40dd81ba03ea078cb9d058a06840788bf681f732c46278bf1172e0b140d080f1840a0e3c1f140df858a068403d40dd995e32c400e8acb003a00ec13380d982fe0a4c368876b0d2e19a406c403b82fe0a4c000816301e2361c17985590076037c5f840d9890a0f12066c2930c6902de16b8cf481370d0c229407182fa0252030c2850cf5015606e82ae807f08c40c5403d83ca082a006c1fd054d0016002802505b20032010cceb08d23392006c2b301820af41f68033069e22ca003c5550a8500160068005016a001c01e8bca801b0014003826d001a0bb402a8041174600fc102400d89c2001405a800700421ab42608055001a08141c78317036a018405d8bd6801b001c0068055000a130405a80211706018405d8bda80c307944674055800a001c006816d0d5a081412f838f036a2eb2010c14306a5001e03080410042001435680b500e232d422083570f220154003407180c200845f88041196e1ab41aa8cb080c300846498005004208d403086ad09821114013807102ee046419d81dd013602dc1058445004e07dc5fd834518b102de2228c57068a2fe204dc31118b5018605a801306a20042010c005098202ec010405580c210dc05a83570f2217941cd81510616172c141402d87560812010c00d000a02d40168021007a308c05a8233007a08141638c7880431ab405a8013002e00440108aeb08820d5c3c880078746001a016c02d001a1ab40028205071e) (ReplayFast.packedGroup 6 0x166001806300b203ac06c8b6881d7018c23480d916d9016655184691539000e2c280b100060f0c02c8d3d08d234da02cc0090f0a20841a08c4308d23542001c5850162002400184310f32048c1628d6516ca016457c4003801213143c280eb000620f43cc8d7508d235ca075c0eb160a11a457f40eb95ce0b14234812e80ef0604149803900ee133a06cc5ef0a5e060414980770b9d000e0d88d870b0a199c0014037801e003407580d917922ab409a8bcb006e2de206cc15d026a35345a9806301b23082075c0eb01e904161668bca81d7057400680eb1a7103fe2c280b081d72d4c03185851842015c0588d46817b08dc007c00f06be02f203cc079010d02f60078c69017a003c5d940df9a16031468240bd817a003c0068ad302ae098c6868b4100b2341c01a8299063102f6006800f1a0a2b4c5a080591a0e10e471080bd1a12303c08785f71a1902f602b8c0e80b30a4c02c4003852606042cb8002809f046469d400385261154001858901d5003e133800f1712037c007800d01ea089c05e833b155a013c5e240fb88d22f3207ac15d1791037e006800f01032f0c5bc8341104200240328b10801f03d400781050102037c19c8c75087e08e412d824f049612640b881790336116405e868f02b217746d1815d09da2fa40f18c8c81bf0034040810501ea31d4007800b01f602c4349874b039a2f8c63883410cc609c4191838f1192035a040c10501ea00340938067001e002c16b808100ce0694194804701fe0e3c403408180ce06941948df502ae17fc2ef80811882046407c80df1aed049e006810502ae07140588c1f0dee34da082c0f5001e003408281270672049c0948227067616ac63d412998ee31ec2348116824f0b140818c7105562f8a082c00f00ce033c19d82d7020a089c19c83151a9d041603382c505ae0414033813f08d210c40e280670f3204cc3158126820b34e41558c2081f7058405840f584ce003407a80fb1712040e0318b2881f715a408180fb115204fa081c56918ea04dc56282c505ae170463d8c730c5631da07ac0f500ca019c58840f581ea00342b48103062a2f1a081c5690b160b5c30e8103026e2b9c6a38227017a0cec2ac8d3e820716142ff81bd039e0b5c2b4815f026e34dc2c285ff09da0694194858b0c6e19dc1c984fd0cf61e1419e8103020a0ef409481eb0c0e166c19541378b0a090207ac00d01ea2f3407dc26300120b5c5e480fb17861e145e540f5801a03d42b48d4b05ae162c067833b026e089c6a74137858a0b5c097883d0267353c69e87990f0a3542097c5c115d903d6131856901ea110c21c81270b1604b669b87851a91049e2c582c50247048c6a187851a69048e2e081270f0a2baa07ac5690246231407a412385ae0b1409180ce824f1704571412384c6048c224862b107a389417f8d38824723146a085c115d102ae00f80ab1cc9003600680e2821b0eac022400d84be340c12f800d178103fe2598333043d02c62ef85ff010310fc3f58158808b12cc022406983c601a2006c25f1696003412f80810596007c07f400d8162097c006806301a610e40b085df0bfe13b43f485168103097c0408d32801b097c0408d330596003400f8b4b01ff15a407f400d85962b845a58063001a34aa083cb4b01ff018c18a8d2c80b30604031805881f7110c4624059813a016207acae704fa351a040c08104be340a040c0e30102098c12f8bc10596024c336825f046e34c46948c6f18320d0c1a440f180ca0b5a040c08101c7097c65540bd8872030a01fc43f007d020604080b184be2d2a040c25f003230645e08063046e06a40e18c6f0b922b84091823f0582020204bc01916ad012600380af0672038c02440078f6e001a006c1370a5d001e003806b046a025c00680b10ec634142fe815d1ada355413f8c34812f001c11a8551085208c42fe860d029a049c04b8d0b196a2d5400c815d017a353204bc007046a025c6558d03169600640ae80911a5d034e00c8017152d02c6118814d024e08d42a884290c1a02f204bc06b00e6001c11a8237016231a45a0801900ca04bc04b8c0e816301ac039800704fe2c740488019016102f60ec84d68163057413f8c20812f0b0415540918ba20cd419b809701f5008e0048784800f001c05687b7012234f4682806b1a6e11a4006802301a62d32048c7b7012102660968d0a8123001c05680070122008c04c80bd01622d2c6818d2d003211a407a40b18bfa02440788d091a1611a402587a3016103c62fe8091004602ac11c860502f203c463a8b511a920cfc28b830f0cf503c623480f101fe034c5aa40f19652034e00c80f4817b343469985fd1aa209fc6124099800e02440308caa8123008c21f86470efa0b7c04c810d0c1204e2003c0a9009208cc00340698686082a003c25f000e01ac006805300460724097822f05ba0b4c04883a1020e08040788d0501ea0574456400d80c232e2003c7b700a617f40358007012204cc083814d017a0c8c0068d151a26345c2cc8c10801b34246868c0f08d2012a003c5fd00a6008c0e4806b000e02440068361026610e4083814d017a0c8c0348d5f04ea30aa034c0d300d601a4039414580322d42003c0530bfa137c0098361029e10e4069822f029a001c034c15d00d103d60b581451b5e07744608158817b085c0b7819d0432))) (q (q (ReplayFast.packedGroup 6 0x2bc00d8227008e043400987c28067012405b8069046e024402d854f00660db401f831e8067105401282d902ca1d2c0458032812308dc05d809106da037a05dc0bb19de0b3467e40bb86da0c1426e80cf01761f240b240cf99be033c5d340f1966a018c5d340bb966e018c5d44069809233ac6728ce900d2300205bc049016e02ec66a8cdb117a2ccc11b801918ba01940788cd707522ffc08e82b681e32ccc11b8c5d00ca00640368bfe8177012405b80bb06da0084131823719da33cc59c8c6300ca13740678bab05ae024467a40bb816e01241b68021046e02ec04880df966a317c0788ce68177337c62f8ce9018a2e9a05bc04919a6001402480bb19e611a467c8005167208dc63180650032016c2a780b68177037c07e80bb00b601246718ce90a9e03d467340fd8092008206fc04901be008207dcc6708d2319206fc049046e317c02484290b7e037c2138e2306da0c7a07ac25d1801038e06f8b8700c62c9a06fc0650355035e01f82a880630c9c018810b044e006c0c2403183ae02b40188333008e060c06b40db95360d9454e40a3907a1a3c583408f82fa04ac0894043868e16d4021808f0bd20a4416080a281b32d342818b5481a3228459540a18746234a045c2d9018219bc1c783a5041e022c138401381e602bc206801280f302bc03c407783be028201fc077007e2c42066c503184502fe17f8270817b15542d140b1803201942ce40ab811a20ea053c55307ee1a4203ac00500e9025e0028c18810f0a2c6574083812e32da040c005017d01f625d808280b301cc65e40498092002a003c0070015003e5cb800b1926010402c800f195601f400ac0150d5a32c203ecb2d02ca023413388650285016665b800f19561ab409e8cb0801f002c6498041001e32b40058c9300b201f45f8406180c201fe160855280c3175c148845d09e61a4202cc05904da002c00882a119410166005826d00220a64039402785b612a4216845f08c20e1c28a849b0cb61dd2007c005195601cc007843b0972002c70b841f1926206c09a8087165a0e8c1cd815500f62b2c0f4801b00270cbc068400f801e004c6508027196900de0f0834700fd009e0138c4f0ba60b0404f8bf0804f1d4c23280ed17e1004e0db800b000a00440748072801f324c005c00b006d003616382048017003c006800b00e6004c656401f97ea00145f9400f801a002c007830506b6018431c8caa801f00345cb8027001a002c007801f00b231645fd82350bee334202cc2330015007e3568cbe801f00dc006800b0466007c19f800e806f003401386ad1955009e006807301c50036006800b0456069c0a64013887e06640b8822b03da0532006c00d0016004c5e18763006e0d6c3b18027006f34ec1198c1b18e20d1c109806701f9004e006800b00260d6402c803717950166005833f104208cc5888009007f01945c4403786b6009a009c00b00260d6c0058013001a009e11a81f50976110c115841f04d20f54110814c8027003400580130032005c5aa833f046a02b400081c304660da457688b71589004e006800b04660bfc007c82100ee0022006c00d0596003401380131bd6002a006c00d04be2f02006c0371a52003c005835b006e00340058d311a6630641a182330d9e31ba01bc6ad001f097c00681071a65003611a800b800632840058003172d002e006800300e6003c005843f007e08e41278691006d00fe21f8058806f096c12581f2801f000c656800d0006002c007801f80e615a400f8266801f32dc0078caf17e213f46278073087e08bc01f8037196900fe1908784801f01cc2b4801f17e22b2c1a080cd00c62cb2005c00d000601cc21f8569007e08dc1f3800b04620534133800f0b0a17fc27681dd044605c2007c003046e029a001c00306b2003a001c00f00061d7a027c3410cf5000e0078003009e007c0c9404f809e003c001800d0032025c3b180ab165217dc3c5404f8006007c0078013001a18543368569046e00645a88b5516520b14144878a801f003c006804f010202ac001408181022e22027c00f000602ac027800d000631a406f844303e2007c0bb404f8006007c2b4800301b60034001801f003602ac0e18615009e01de0338102809f002416b804f025a22fc6a3404f836216cc00480cf027e11a4099866d05fe31c40278872801f036c001c26700062ecc0078077016210fc3ca8059826a01641ba40b1801e01dc001800d1a121e5409a8d0d1a1616ac1a38c0e80ef00340018d051682018c607806d868201b202cc46f09321afc1178148806f07c40c6814c800700dc02c8077000600dc5e188bf000600345e38bcb057602c203bc0bd006e22fc001800d00ee04145e1407781f6000e01b800300b30dcc0074003817a00dc006800300ee03fc031805901b203d40878b6281eb003401b807701fe03d4087c3c3053103d6087805980c6016454c4077827e03d408c8077078634ec69e81631cd634dc06e8c1a80ef05946f7844700ee34d208cc10f0786059402582bb1845043e0b2804b1bde111c03b8c1c81eb2b8c02cc04b1581000e00680370006018c02c83c3053203ae5a8846916ad016600680370006018c02c80b11bde111c075807701ea350c15d8d3481eb131407a40eb953237bc00682bb01d503d641e879e81d70034550879f08d61afc16088151581) (ReplayFast.packedGroup 6 0x74007814d0496093c31e8499097211bc15a815d071e356c6b386af1875010e013801d001a0134356804900860184050807b014601fc14c8b5a80ff007400686ad009a009c0218061014201ec0518415014a01e4024807f05322d1a03fc01d001a1ab4026802700860184050807b0146012403f829916d501fe00e800d0d5a0134013804300c2028403d80a3017600dc04f807f162902ee00e800d0d5a0134013804300c2028403d80a300920a6458f40a3882a029403c80a316222d545a080371639028e20a80a500f2003c5af82f1168501e62608199016a03840f4805e80c30074006802700861ab45a58b11169a2d5406c80c50faa2d02021c1010d5a238c34780431639013e03782b280872d2c5888b4105f62d32013c01d001a0134356800f00320b2c0808b1d004e2d3c02188e30d1e013a021c17d00322c741658b5505ee16d45a985eb00b60aec3b1402780322c742a986ad05960064168802702f2010c5aa807911c6013e3b188610ebd0136133801d001e0184026800d009e028c04a8af68147013457180e90019013e027804d001a012456b8ad900d300d414c404f809a0074006800f009e2ac4559842d0d1e10cc2a98ab90186009c17c8ab6809f013c026800d08f2007400780631532040406d868f09662a8454f81e10a49013e026801d001a11e400782d7055e20f40278433032a030c0518b08809f2bdc3478b02809b007400686ad001e0134027826700d22bbc5598ad91536140c0318b0305ae1e5c5804069803a003c13380619076058455680631529013e119801d009a099c007804f15662a44553864d1075013e00e804d001e013c54980ab1591013e026801d001e019c1548ae4809b0034024804d05420a62026c04d001a1ab41b28ae104ce2b4c54a850300c60184575404d803a2ab2015c06316ad003600e800f009a0514026804f1a6e00740158057009a2f1c60f8287001a3422027c04d003a2f1c026801d001e0514015806700ae01a4026801d001e0aa45738067072618ec19d81a51392013c05d860f1a7d02ee03381a5139206c42d981750d1617ac6158d59050e049468982a11abd013e0278c1e80d301340248d4a809b11a40248c2500ae11a405d802b003a01245e681a1009a0b0416382b680af029c02480208057007400780a7005606dc034802b00ae11a400e800f028a307c1018b5100c62f1a015c05708d22b9c066805708d2007400780a7019e2eec6368b490ebe018c0158c151a2601b468d81350ba615fc69181ff0582029417081e5068e1f5c2fa83f10b3d033e02b8469046631d2066c05708d2029c6724057814e012402b80fb019a08cc45e40cd814e007400780c7836e01a202bc049003a015c06380631799031e0248b5680af02ec02480571916311410182331a49015e05d801d0092015c06380cd115200b45df82031705033600e80bb00ae031c02486b5001e06840668beb005a04d40868c17189631240e881b8819b01241018c7b000a00b409a8d170d3e349a063c049190a30dc10182331a3d015e00e80bb0092031c5768c7b16ae00ac6128057019d031e02488a9157600ac5e8806d170502ee024808281231a44127814d0322117c28d8090803b033400e80ed01ba033405d80a7018e03d40018c9881eb32c45a88c75183e00640a340ed81ba02ec68440dd819a031c23480bb014e012406e8003193d037623480bb0092343402480cd08d232dc06e808308d2012407680fd042a03d40f088cf1a8903f65b08c830592358a076c469009203b418480f50a060abc0328b6681eb11a40248d5081db012464785030612321206ec04901060a7c06f80dd18f5037e0398cc081bb012406e806516ad03760248203055230fc16b804911850336066846900922bb205dc0bb05ce033620c8ae680eb08cc03a40bb88d201241738aec80930124020823504c60db411b80bb001e038c001805d118a0c7c66940bb816e02a60018c92809308d4024406b80d6002a053c0490152002a048c0a702121a42043c2db074e0ada02ec09100ba021c65680b717862d343b180aa8123024421d80bb18f2017465a8087016e2f2c033834b055102ee21d805d012210f469882331a162184066409180ba10f404880cf017608cc02085031a19033e0208d3281770cfc048805d008231ec05b8821179a121c0768c248123037419f80cf036e021c02e80bb02fa20843e485930f0216d404840dd88f210f402e808701ba02ec15680b71782019c16582a881bb08cc067c43d00ba021c05b800f019e2ecc5a0875f0155033e0f085030596233a043c05d087a10ec2198d351a8634ac0208d45010e31cc11985031a0d021e69a833f016e021c3678bc481931bdc61e40bb816e003a02ec05d087a10fc66f405d817610ec21f8ce9016e2e9c3c28b3506da017205dc43f19c102de20c801d85be1df400e881c812321ec19f8ac1181e014c1198b7917c61e2c36740338d5a000e01980910bfa000a048ccd300d300cc03484410b7e1ebc1b680f1063d01a666f806904c608dc1b68ce1166a317c032808b80da3002034ccdf004201a4670804b180101a61b68069054a052a034c03301920db40a581cd044e0ccc27b8620806701246698049006601a40028ce080d301246728033009202dc674804919c2337c1318ceb030e1a2406e8c0080b7)) (q (ReplayFast.packedGroup 6 0x4d41d58003016e003c00280470072178429580a1008201ec1658053003a223402a80910c2200ca02ac0051851014e00180b7001e01040028ad501222234688400d800602dc0078479000a003402680e516860064030400d816e000c0078005001a034c01c85e10a562abc0e28ac6801b0284006807a809f0214651404d800a00045da404596aa2d440da8b56806f2d3400b8b1c80430084001403381160a5a017c0b7006d00b60178052805300bc0374007805e039a001c003009a00bc0538029005a0434003803118b9001e053802906da001c5998065000a005466a4029805e001401480a7067233ac01684b3008a10c41c783a3018e01ec196806a8053029c00780b7005100b60538ce719260db4003815d19a5001e0538b3500660db40168c5f00ca0052001c305000e000c66f8017180100ce0018cde802700bc0a1400d8036004a001c00519c21ab400180a9046a33ac1c9823318bd000e00185bf01e20db400640038d5a11046748c93000608d40478cea805f013c01780a70066324a017c055060a001c027802f19bd013e02780ad1942017c6698025005e340c02b802115a619e416c8bb316821d7c046402f804a00bc419805480af015c0568d0680bf027402a405780ae015418280ad000e334a02bc02f00aa005c0568d03005e02b4356886502fa009c03b8d811a160c1c14f81c717650156057885d009a013e00e802e809b001c6704033815a00ca017c871009a00bc0568c0f18023064027829f0096308a027c0ad181e01346008bf1005e306402f8c2101262de4033805518461104189404d805e097c60c402f90e602b40498c0f013a30040208c2500ae009402d83931c0a1d2c01780bf009a013c61084af00fd02761828006811f1ab40da8ce4811703bc108845d08c208940c7408982ea009202ec34100b901ae035805a810f018c00a40098012094a040c009048d01fe004811a80f3002409d40558012015203bc009022900be004802e80df0024098406d8012090a035c0090a8d018600481f880bf002408b405d8012144a02dc009030d015e0048166809f002429a404d801214da025c0090281010e00482cc807700240a540398012068a015c063001900a60398c94804f00240b1402580120592010c0090241002e00480b08003000401a80010042002c011c42d098210ac102804307f612ac15e81888043002c04080008017002c5d38009001e130405a81311572098c55d8001098208141c781b505e90006000800b174d00060008009000a003c05a84c102d636bc1ac808f002a2f3a000c009001e130405a800102d636bc0478233023e2e3200ec0090419005e004804a802b0024341400d827e002600b8235014e002400a80208013005c3cd8009040a00b4050802700f5002635680090052029c20c8267002a005c3cd8169003a038c00a800c803b08cc00bc017014e00546494017802a029c6008017002a000c05380090052106407840178012029c00b80150052007400181b105ae1ab420c85b3004610c43cf856519be2e9c674882300da317c409810d19c1008e00a8ce6803b029c6698015801200540208017005200746128469183e1064028804c803b008c004801502f601dc3c08447003a010400b80291a1a11a4684841917662d04122809d18d200e41d0822f010e0a44288814d0076147c22e40238012005400e8041002e00a4119804d009e106401f401d80461ab4004801502f601043c0802500562df40d980771142007411988a88057009400a80090d5a008c0bd8017005601dc026806301a208cc5a4402b804a1ab460f4025804611a4012801500121e04020802b036500960208bcc8047009416c881d0181005602080150082003c00480290832008a028cb7900c62c72027c0a70042013c63d846918e9013e011804d009e01945b0846916b9013e039804d00ca03aa026c3010011003666f800d19c101260468b4a8077126c027402381be11a402c401d977611a45df400d804633a2004c04900760024670800d0d5a0124004836d003a337c5d38b3500c6022a024c007007700340358009159e007400680a100f610542068049000a029400d80af007603cc197801300b603542e983ab03b6087418d80b900bd0126004809500ad010e10280a500f20fb2013c39b01110026026800d003a003c02480270086024400480511a0e02ac5d940518d5a003c01b80510466035a028cd2b1a6a2f14031806d183900de050807b082a029403c4009803a003c0048027107605f40218249011a2de2004c049001a01340488043004e1ab400e8051001201bc2bc83ab0166011401b400980ba01840318753001235740648d6880c32f3c5ec850317a501760468bcf17b20aec5e9403780a206dc0068049006e01742614037803a0034050807b082a029402881b7009201340488043004e1ab403082c9006e0eac059801b01e60cbc06a831b04120dec02f406f80c20b2401bcb8d18fa00dc5f2406197b20ba461e4051801a1e5c21d8049009a0244013801d001e1aac028817902b217746d182651a8101460db804900c2096c11c83a1001a021c21d804d0122009c00e800f05a21eac03780f70a3a017c0e9807f056a11cc2378e170932014411481cd0d260b8a03fc00f0222032c24a822880c300343cb843b0092013404880270d5a) (ReplayFast.packedGroup 5 0x1000600340028d05003a306a002c0030016003c00380090046001400986ad04ce05745748bc91a8e2d4c0318254800b001400a80098016003c00481d1002e1e2c01d4009802e3084003c0050786004401180190016003c00d8007183a1e2c0044019801600840058ae504ce0022008c7af0009003e00680030016003c01c875f0e99003e0068d07085a001421a800d0006002c020802700422b4c008801301222ecc01180791a11002e002800f0016005614f8022800b001465a8001001a000c6508cad001e057c0208503016e00b465b8023196208542aa827301362fc2002c001001a000c00a80191a0a1d7c00f8bb3000a008c17e8c0e800b00340098004803f003401080108033000c025801586962d5400a802b17950056016802115d5003600686ad0002006400a8cad0042007a00cc001001a00540018cad1a6e2f0c0d0806d00262b8a00ac00d002608d403a8267046600fc044400d80460034119803f002a0004006800f0046006401b400d801a008c05b8024801b01f400640078006001c02d4025804201ca003c34100ba077c1918006804732ac012802115c200b45e08cab05960122006c00d003e010c0168ae0803f00040168ae2802300b4569400d805a2baa002c02115a5000600280010017003c05b807280030004001804100d20034005875f000600e43a68d0680170254000c011000201f400540018006010400880210072020c3a6801f15da000c0208083000a0b9c0438000803f00c4001804116da007c551400b800600140208011046608141c78031004200e402280190e9a002c0da8aeb1a86007e17380228017002c63a40118006003402080050022007c001802115ba2b6c55f803d15bd007e008800d00060104002802d004e007c7358bbf17762ddc05e8bbc803f0034684802707320044001800d008200140d0809901010046001800d008200846868d0915a600b401a8bb300e2341a006c00d00060014012801d00a21e2c2c2400d804200b4001801d158100260048002800b00440068233000a007c04280010072008401782cb03962b1a00fc003040a0e3c1198041003e000403e8003000a009c01c8d81094a00cc0148c8101f230ba019c00518fe03e46154029834206d42b38c30803f08141c7800300821304002802d00fa00a45788af5036a2bca008c00d040a0e3c0018041036e057c002800f002233040278059036a00d465f400d800a003400f82cb0066344c5a1804700422b52023c003000a010468b802d009a304403183551a2a00d41548d108067000c00e8096803f00146518003060a007400f400d801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26777 : (runProg 6 (evenMask 217) (s26777,get4 s26777 0) p26777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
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
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h34 h37 h50 h51 h57 h69 h74 h75 h85 h87 h98 h101 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R (R (R u85 (R (R Z1091 u69 69) u81 81) 85) u87 87) u117 117)
  have u93 := (R (R (R u85 (R (R Z1094 u69 69) u81 81) 85) u87 87) u117 117)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u118 (R u86 (R u85 Z1125 85) 86) 118)
  have u82 := (R u118 (R u86 (R u85 Z1128 85) 86) 118)
  have u94 := (R u118 (R u86 (R u85 Z1130 85) 86) 118)
  have u70 := (R u118 (R u86 (R u85 Z1131 85) 86) 118)
  have u29 := (R u93 Z1466 93)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s26777 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5178,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1411 u75 75),(R (R (R Z6362 u34 34) u82 82) u98 98),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2471 48),(R (R (R Z7322 u34 34) u75 75) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3561⟩,⟨⟨Z315,(R Z5525 u87 87),Z315,Z315⟩,⟨Z1808,Z6668,Z1808,Z1808⟩,⟨Z2795,Z7459,Z2795,Z2795⟩,Z3850⟩,⟨⟨Z633,Z5774,Z633,Z633⟩,⟨(R u112 Z2071 112),Z6871,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3047,Z7632,Z3047,Z3047⟩,Z4223⟩,⟨⟨Z1005,(R Z6066 u70 70),Z1005,Z1005⟩,⟨(R u112 Z2279 112),(R Z7066 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3319,Z4689⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5252,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1452 96),Z6428,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u49 Z2500 49),(R (R (R Z7359 u34 34) u75 75) u98 98),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3656⟩,⟨⟨Z372,(R Z5569 u87 87),Z372,Z372⟩,⟨Z1854,(R Z6729 u70 70),Z1854,Z1854⟩,⟨Z2840,(R (R (R Z7512 u34 34) u82 82) u98 98),Z2840,Z2840⟩,Z3869⟩,⟨⟨Z724,Z5826,Z724,Z724⟩,⟨(R Z2135 u97 97),(R (R Z6929 u70 70) u75 75),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3100,Z7719,Z3100,Z3100⟩,Z4303⟩,⟨⟨Z1167,Z6128,Z1167,Z1167⟩,⟨(R u101 Z2330 101),(R Z7093 u82 82),(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3351,Z4771⟩⟩,⟨⟨⟨Z174,(R Z5336 u87 87),Z174,Z174⟩,⟨(R u32 Z1578 32),Z6532,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2615 113),(R Z7392 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3719⟩,⟨⟨(R u74 Z499 74),Z5616,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1977,(R (R (R Z6769 u34 34) u75 75) u98 98),Z1977,Z1977⟩,⟨(R u113 Z2939 113),(R Z7538 u82 82),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z3995 u87 87)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5862,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2204,(R (R (R Z6982 u34 34) u70 70) u98 98),Z2204,Z2204⟩,⟨(R u93 Z3147 93),(R (R Z7756 u34 34) u98 98),(R u93 Z3147 93),(R u93 Z3147 93)⟩,Z4449⟩,⟨⟨(R u93 Z1281 93),(R Z6244 u75 75),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u48 Z2363 48),(R (R Z7128 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3436,(R Z4825 u87 87)⟩⟩,⟨⟨⟨Z193,Z5396,Z193,Z193⟩,⟨(R u96 Z1653 96),(R (R Z6564 u34 34) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2677,Z7414,Z2677,Z2677⟩,Z3773⟩,⟨⟨Z531,Z5693,Z531,Z531⟩,⟨Z2028,(R (R Z6839 u34 34) u98 98),Z2028,Z2028⟩,⟨Z2999,(R (R Z7590 u34 34) u98 98),Z2999,Z2999⟩,Z4123⟩,⟨⟨Z941,(R (R Z5992 u34 34) u98 98),Z941,Z941⟩,⟨(R Z2239 u75 75),(R Z7008 u70 70),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3258,Z7794,Z3258,Z3258⟩,Z4627⟩,⟨⟨Z1375,(R Z6292 u75 75),Z1375,Z1375⟩,⟨(R u48 Z2408 48),(R (R Z7293 u75 75) u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3496,Z4946⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z5192,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u32 Z1420 32),(R Z6378 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2475 112),(R Z7329 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3613⟩,⟨⟨(R Z323 u3 3),(R Z5530 u87 87),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1813 u97 97),Z6700,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2802,Z7484,Z2802,Z2802⟩,Z3855⟩,⟨⟨Z648,Z5778,Z648,Z648⟩,⟨(R Z2105 u9 9),Z6881,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3051,(R (R Z7693 u34 34) u98 98),Z3051,Z3051⟩,Z4233⟩,⟨⟨Z1015,(R Z6088 u70 70),Z1015,Z1015⟩,⟨(R u112 Z2286 112),(R (R Z7072 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3323,Z4699⟩⟩,⟨⟨⟨Z141,Z5286,Z141,Z141⟩,⟨Z1463,Z6444,Z1463,Z1463⟩,⟨(R u113 Z2512 113),(R Z7364 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3679⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5573 u87 87),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1868 u98 98),(R Z6734 u82 82),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u118 Z2867 118),(R Z7521 u82 82),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3873⟩,⟨⟨Z738,Z5834,Z738,Z738⟩,⟨(R Z2159 u10 10),(R (R (R Z6936 u34 34) u70 70) u98 98),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3105,(R (R Z7734 u34 34) u98 98),Z3105,Z3105⟩,(R Z4389 u87 87)⟩,⟨⟨(R Z1172 u21 21),Z6136,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z2338 101),Z7098,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3378,Z4778⟩⟩,⟨⟨⟨Z179,Z5353,Z179,Z179⟩,⟨(R u32 Z1582 32),(R (R Z6536 u34 34) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2628,(R Z7396 u75 75),Z2628,Z2628⟩,Z3739⟩,⟨⟨(R u74 Z503 74),Z5651,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1999 u37 37),Z6787,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2959,(R Z7551 u82 82),Z2959,Z2959⟩,Z4019⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5867,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2210,(R Z6988 u70 70),Z2210,Z2210⟩,⟨Z3181,(R (R Z7764 u34 34) u98 98),Z3181,Z3181⟩,Z4489⟩,⟨⟨(R u93 Z1299 93),(R (R (R Z6256 u34 34) u75 75) u98 98),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u112 Z2377 112),(R (R Z7134 u34 34) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3445,Z4846⟩⟩,⟨⟨⟨Z249,Z5407,Z249,Z249⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2692 49),(R (R Z7434 u34 34) u98 98),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3800⟩,⟨⟨(R Z587 u10 10),Z5697,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u48 Z2039 48),(R (R Z6845 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,(R (R Z7595 u34 34) u98 98),Z3018,Z3018⟩,Z4163⟩,⟨⟨Z971,Z6020,Z971,Z971⟩,⟨(R u48 Z2247 48),(R Z7023 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3262,Z7821,Z3262,Z3262⟩,Z4639⟩,⟨⟨Z1382,(R (R Z6312 u34 34) u98 98),Z1382,Z1382⟩,⟨(R u112 Z2428 112),(R Z7304 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3503,Z5001⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z5225 u87 87),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1431 32),Z6406,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2479 112),(R Z7344 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3620⟩,⟨⟨(R (R Z347 u69 69) u87 87),(R Z5547 u87 87),(R (R Z347 u69 69) u87 87),(R (R Z347 u69 69) u87 87)⟩,⟨Z1818,(R Z6713 u70 70),Z1818,Z1818⟩,⟨(R Z2813 u51 51),(R Z7490 u82 82),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3860⟩,⟨⟨(R u93 Z663 93),Z5787,(R u93 Z663 93),(R u93 Z663 93)⟩,⟨Z2110,(R (R (R Z6891 u34 34) u70 70) u98 98),Z2110,Z2110⟩,⟨Z3056,Z7699,Z3056,Z3056⟩,Z4241⟩,⟨⟨Z1035,(R Z6106 u75 75),Z1035,Z1035⟩,⟨Z2311,Z7081,Z2311,Z2311⟩,Z3327,Z4717⟩⟩,⟨⟨⟨Z158,Z5308,Z158,Z158⟩,⟨(R u93 (R u85 Z1507 85) 93),Z6498,(R u93 (R u85 Z1507 85) 93),(R u93 (R u85 Z1507 85) 93)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7369 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3701⟩,⟨⟨(R u65 Z449 65),(R Z5578 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6741,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u113 Z2924 113),(R (R (R Z7527 u34 34) u82 82) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3878⟩,⟨⟨Z749,Z5852,Z749,Z749⟩,⟨(R u74 Z2169 74),(R (R Z6958 u70 70) u82 82),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3119,(R (R Z7739 u34 34) u98 98),Z3119,Z3119⟩,(R Z4401 u87 87)⟩,⟨⟨(R u32 Z1218 32),Z6160,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2344,Z7106,Z2344,Z2344⟩,Z3394,Z4783⟩⟩,⟨⟨⟨Z185,Z5362,Z185,Z185⟩,⟨(R u96 Z1604 96),(R (R Z6544 u34 34) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2648,(R Z7402 u82 82),Z2648,Z2648⟩,Z3759⟩,⟨⟨(R u74 Z507 74),Z5669,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u101 Z2006 101),Z6817,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2987,(R Z7566 u82 82),Z2987,Z2987⟩,Z4045⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5872,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2218,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2218,Z2218⟩,⟨(R Z3207 u94 94),(R (R Z7768 u34 34) u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩,Z4507⟩,⟨⟨Z1316,(R Z6268 u75 75),Z1316,Z1316⟩,⟨(R u112 Z2387 112),Z7144,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3452,Z4889⟩⟩,⟨⟨⟨Z269,Z5414,Z269,Z269⟩,⟨(R (R Z1788 u3 3) u51 51),Z6600,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u118 Z2777 118),(R (R Z7446 u34 34) u98 98),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3824⟩,⟨⟨(R u74 Z605 74),Z5704,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u48 Z2047 48),Z6852,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7603,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4187⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z6038 u70 70) u75 75),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u48 Z2254 48),(R Z7036 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7837,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4663⟩,⟨⟨Z1395,Z6328,Z1395,Z1395⟩,⟨(R u112 Z2432 112),(R (R (R (R Z7310 u34 34) u75 75) u82 82) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3512,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5232 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1445 96),Z6414,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3647⟩,⟨⟨(R (R Z352 u69 69) u87 87),(R Z5562 u87 87),(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,⟨Z1843,(R Z6724 u70 70),Z1843,Z1843⟩,⟨(R (R Z2835 u87 87) u117 117),(R Z7497 u82 82),(R (R Z2835 u87 87) u117 117),(R (R Z2835 u87 87) u117 117)⟩,Z3865⟩,⟨⟨Z680,Z5815,Z680,Z680⟩,⟨(R Z2130 u97 97),(R Z6898 u70 70),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3080,Z7712,Z3080,Z3080⟩,Z4251⟩,⟨⟨(R Z1040 u88 88),(R Z6116 u82 82),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2318,(R Z7086 u82 82),Z2318,Z2318⟩,Z3335,Z4751⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z5330 u87 87),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R u93 Z1515 93) u94 94),Z6520,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u113 Z2605 113),(R Z7384 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨(R u74 Z489 74),(R Z5584 u87 87),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1924,Z6746,Z1924,Z1924⟩,⟨(R u113 Z2933 113),(R Z7532 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3979⟩,⟨⟨(R Z773 u75 75),Z5857,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z2183 u98 98),(R Z6964 u70 70),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3137,(R (R Z7751 u34 34) u98 98),Z3137,Z3137⟩,(R Z4411 u87 87)⟩,⟨⟨(R (R Z1275 u9 9) u29 29),(R Z6234 u75 75),(R (R Z1275 u9 9) u29 29),(R (R Z1275 u9 9) u29 29)⟩,⟨(R u48 Z2359 48),Z7122,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3430,(R Z4820 u87 87)⟩⟩,⟨⟨⟨Z189,Z5381,Z189,Z189⟩,⟨(R u32 Z1642 32),(R (R Z6556 u34 34) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2667,(R Z7409 u82 82),Z2667,Z2667⟩,Z3765⟩,⟨⟨(R u74 Z511 74),Z5684,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u101 Z2016 101),Z6833,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2995,Z7584,Z2995,Z2995⟩,Z4101⟩,⟨⟨(R (R Z906 u22 22) u50 50),Z5942,(R (R Z906 u22 22) u50 50),(R (R Z906 u22 22) u50 50)⟩,⟨Z2232,(R Z7002 u70 70),Z2232,Z2232⟩,⟨Z3234,Z7783,Z3234,Z3234⟩,Z4579⟩,⟨⟨(R u74 Z1349 74),(R Z6280 u75 75),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2404 48),Z7161,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3488,Z4909⟩⟩,⟨⟨⟨Z308,(R Z5518 u87 87),Z308,Z308⟩,⟨Z1797,Z6648,Z1797,Z1797⟩,⟨Z2787,(R (R Z7451 u34 34) u98 98),Z2787,Z2787⟩,Z3828⟩,⟨⟨(R Z616 u75 75),Z5764,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u112 Z2064 112),Z6865,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3038,Z7617,Z3038,Z3038⟩,Z4207⟩,⟨⟨Z989,(R Z6058 u70 70),Z989,Z989⟩,⟨(R u112 Z2269 112),(R (R (R Z7058 u34 34) u75 75) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112),Z4677⟩,⟨⟨(R Z1407 u75 75),Z6344,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2436 112),(R (R Z7316 u75 75) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3553,Z5061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5188,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1412 u75 75),(R (R (R Z6364 u34 34) u82 82) u98 98),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u112 Z2472 112),(R Z7323 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3566⟩,⟨⟨Z316,(R Z5526 u87 87),Z316,Z316⟩,⟨Z1809,Z6672,Z1809,Z1809⟩,⟨Z2796,Z7460,Z2796,Z2796⟩,Z3852⟩,⟨⟨(R (R Z643 u9 9) u29 29),Z5775,(R (R Z643 u9 9) u29 29),(R (R Z643 u9 9) u29 29)⟩,⟨(R u112 Z2076 112),Z6872,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3048,(R (R Z7688 u34 34) u98 98),Z3048,Z3048⟩,Z4227⟩,⟨⟨Z1010,(R Z6068 u70 70),Z1010,Z1010⟩,⟨(R u112 Z2280 112),(R Z7067 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3320,Z4691⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5255,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1456 96),Z6436,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z7360 u34 34) u75 75) u98 98),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3658⟩,⟨⟨Z378,(R Z5570 u87 87),Z378,Z378⟩,⟨(R Z1865 u98 98),(R Z6730 u70 70),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2864 u54 54),(R Z7513 u82 82),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3870⟩,⟨⟨Z735,Z5827,Z735,Z735⟩,⟨Z2136,(R (R Z6930 u70 70) u75 75),Z2136,Z2136⟩,⟨Z3101,Z7728,Z3101,Z3101⟩,(R Z4375 u87 87)⟩,⟨⟨(R Z1169 u21 21),(R (R Z6130 u34 34) u98 98),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2332 101),(R Z7094 u82 82),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3352,Z4772⟩⟩,⟨⟨⟨Z175,(R Z5337 u87 87),Z175,Z175⟩,⟨(R u32 Z1579 32),(R (R Z6533 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2616 113),(R Z7393 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3721⟩,⟨⟨(R u74 Z500 74),Z5643,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1984,(R Z6779 u82 82),Z1984,Z1984⟩,⟨Z2942,(R Z7546 u82 82),Z2942,Z2942⟩,Z4011⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5863,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2205,(R Z6983 u70 70),Z2205,Z2205⟩,⟨(R u93 Z3150 93),(R (R Z7757 u34 34) u98 98),(R u93 Z3150 93),(R u93 Z3150 93)⟩,Z4467⟩,⟨⟨Z1284,(R Z6250 u75 75),Z1284,Z1284⟩,⟨(R u48 Z2364 48),(R (R Z7130 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437,Z4839⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5403,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1654 96),(R (R Z6566 u34 34) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2678,Z7416,Z2678,Z2678⟩,Z3774⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5694,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z2030,(R (R Z6841 u34 34) u98 98),Z2030,Z2030⟩,⟨Z3005,(R (R Z7591 u34 34) u98 98),Z3005,Z3005⟩,(R Z4135 u87 87)⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5996,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z2240 u75 75),(R Z7016 u70 70),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3259,Z7796,Z3259,Z3259⟩,Z4629⟩,⟨⟨Z1376,Z6300,Z1376,Z1376⟩,⟨(R u48 Z2409 48),(R (R (R Z7297 u34 34) u75 75) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3498,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5198,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1424 32),(R Z6388 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2476 112),(R Z7330 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3615⟩,⟨⟨(R Z326 u3 3),(R Z5531 u87 87),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1814 u97 97),Z6704,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2807,Z7485,Z2807,Z2807⟩,Z3856⟩,⟨⟨(R u93 Z654 93),Z5779,(R u93 Z654 93),(R u93 Z654 93)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6887 u70 70) u82 82),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3052,(R (R Z7695 u34 34) u98 98),Z3052,Z3052⟩,Z4235⟩,⟨⟨Z1023,(R Z6092 u70 70),Z1023,Z1023⟩,⟨(R u112 Z2287 112),Z7075,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3324,Z4705⟩⟩,⟨⟨⟨Z152,Z5288,Z152,Z152⟩,⟨(R u93 (R u85 Z1503 85) 93),Z6448,(R u93 (R u85 Z1503 85) 93),(R u93 (R u85 Z1503 85) 93)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7366 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3680⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5574 u87 87),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1869,Z6737,Z1869,Z1869⟩,⟨(R u118 Z2878 118),(R (R (R Z7522 u34 34) u82 82) u98 98),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3874⟩,⟨⟨Z739,Z5836,Z739,Z739⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z6942 u70 70),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3107,(R (R Z7735 u34 34) u98 98),Z3107,Z3107⟩,(R Z4391 u87 87)⟩,⟨⟨(R u32 Z1206 32),Z6144,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u101 Z2339 101),Z7100,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3384,Z4780⟩⟩,⟨⟨⟨Z180,Z5357,Z180,Z180⟩,⟨(R u96 (R u93 Z1599 93) 96),(R (R Z6541 u34 34) u98 98),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨Z2645,(R Z7397 u75 75),Z2645,Z2645⟩,Z3741⟩,⟨⟨(R u74 Z504 74),Z5652,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z2000 u37 37),(R (R (R Z6796 u34 34) u82 82) u98 98),(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z2962,(R Z7556 u82 82),Z2962,Z2962⟩,Z4023⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5869,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2211,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2211,Z2211⟩,⟨(R Z3182 u54 54),(R (R Z7765 u34 34) u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4491⟩,⟨⟨(R Z1304 u81 81),(R Z6258 u75 75),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2378 112),(R (R Z7135 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3446,Z4848⟩⟩,⟨⟨⟨Z256,Z5408,Z256,Z256⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6588,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u86 Z2773 86) 118),Z7435,(R u118 (R u86 Z2773 86) 118),(R u118 (R u86 Z2773 86) 118)⟩,Z3820⟩,⟨⟨(R Z588 u10 10),Z5701,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u48 Z2041 48),(R (R Z6846 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7596 u34 34) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4167⟩,⟨⟨Z972,Z6024,Z972,Z972⟩,⟨(R u48 Z2248 48),(R Z7025 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,Z7827,Z3264,Z3264⟩,Z4645⟩,⟨⟨Z1385,Z6314,Z1385,Z1385⟩,⟨(R u112 Z2429 112),(R Z7306 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3505,Z5020⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5227 u87 87),Z35,Z35⟩,⟨(R u32 Z1432 32),Z6408,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2480 112),(R Z7346 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3642⟩,⟨⟨(R Z348 u69 69),(R Z5548 u87 87),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1828,(R Z6716 u70 70),Z1828,Z1828⟩,⟨Z2819,(R (R (R Z7491 u34 34) u82 82) u98 98),Z2819,Z2819⟩,Z3861⟩,⟨⟨(R Z666 u69 69),Z5788,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z2112,(R Z6894 u70 70),Z2112,Z2112⟩,⟨Z3075,Z7701,Z3075,Z3075⟩,Z4243⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R Z6108 u75 75),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z2314,(R Z7082 u82 82),Z2314,Z2314⟩,Z3328,Z4719⟩⟩,⟨⟨⟨Z159,Z5309,Z159,Z159⟩,⟨(R u93 (R u85 Z1509 85) 93),Z6500,(R u93 (R u85 Z1509 85) 93),(R u93 (R u85 Z1509 85) 93)⟩,⟨(R u113 Z2602 113),(R Z7377 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3703⟩,⟨⟨(R u65 Z450 65),(R Z5579 u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6742,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u113 Z2927 113),(R (R (R Z7528 u34 34) u82 82) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3881⟩,⟨⟨Z764,Z5853,Z764,Z764⟩,⟨(R u74 Z2172 74),(R Z6960 u70 70),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3126 u57 57),(R (R Z7740 u34 34) u98 98),(R Z3126 u57 57),(R Z3126 u57 57)⟩,(R Z4403 u87 87)⟩,⟨⟨(R u32 Z1219 32),Z6162,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2349 48),(R (R Z7118 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3424,Z4789⟩⟩,⟨⟨⟨Z186,Z5374,Z186,Z186⟩,⟨(R u96 Z1605 96),(R (R Z6546 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7404 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3760⟩,⟨⟨(R u74 Z508 74),Z5671,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u101 Z2007 101),(R (R Z6829 u34 34) u98 98),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2988,(R (R Z7578 u34 34) u98 98),Z2988,Z2988⟩,Z4047⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5914 u34 34) u98 98),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2223,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2223,Z2223⟩,⟨Z3211,Z7776,Z3211,Z3211⟩,Z4509⟩,⟨⟨(R Z1331 u10 10),(R Z6270 u75 75),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2389 112),Z7152,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454,Z4900⟩⟩,⟨⟨⟨(R Z270 u22 22),Z5416,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6632,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u118 (R u86 Z2779 86) 118),(R (R Z7447 u34 34) u98 98),(R u118 (R u86 Z2779 86) 118),(R u118 (R u86 Z2779 86) 118)⟩,Z3825⟩,⟨⟨(R u74 Z606 74),Z5706,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u48 Z2050 48),Z6854,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3026,Z7614,Z3026,Z3026⟩,(R Z4197 u87 87)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R Z6042 u70 70),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u48 Z2255 48),(R (R Z7054 u75 75) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7838,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4671⟩,⟨⟨Z1397,Z6336,Z1397,Z1397⟩,⟨(R u112 Z2433 112),(R (R Z7311 u75 75) u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3536,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5233 u87 87),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u96 Z1446 96),Z6416,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7355 u34 34) u75 75) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3649⟩,⟨⟨Z353,(R Z5563 u87 87),Z353,Z353⟩,⟨Z1850,(R Z6725 u70 70),Z1850,Z1850⟩,⟨(R (R Z2836 u87 87) u117 117),(R Z7498 u82 82),(R (R Z2836 u87 87) u117 117),(R (R Z2836 u87 87) u117 117)⟩,Z3866⟩,⟨⟨(R Z694 u10 10),Z5816,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z2131 u97 97),(R Z6899 u70 70),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3087,Z7714,Z3087,Z3087⟩,Z4275⟩,⟨⟨(R (R Z1041 u82 82) u88 88),Z6118,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R u101 Z2326 101),(R Z7088 u82 82),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3337,Z4756⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z5332 u87 87),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1532 32),Z6524,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2612 113),(R Z7385 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3710⟩,⟨⟨(R u74 Z495 74),(R Z5585 u87 87),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),Z6747,(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨(R u113 Z2934 113),(R Z7533 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3981⟩,⟨⟨Z774,Z5859,Z774,Z774⟩,⟨Z2189,(R Z6967 u70 70),Z2189,Z2189⟩,⟨(R u93 Z3138 93),(R (R Z7752 u34 34) u98 98),(R u93 Z3138 93),(R u93 Z3138 93)⟩,(R Z4415 u87 87)⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z6236 u75 75),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2360 48),Z7124,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3432,(R Z4822 u87 87)⟩⟩,⟨⟨⟨Z190,Z5391,Z190,Z190⟩,⟨(R u96 Z1644 96),(R (R Z6558 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2670,(R Z7410 u82 82),Z2670,Z2670⟩,Z3767⟩,⟨⟨Z518,Z5686,Z518,Z518⟩,⟨(R u101 Z2017 101),Z6835,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2996,Z7586,Z2996,Z2996⟩,Z4107⟩,⟨⟨(R Z907 u50 50),(R Z5956 u70 70),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z2236,(R Z7003 u70 70),Z2236,Z2236⟩,⟨Z3235,Z7784,Z3235,Z3235⟩,Z4587⟩,⟨⟨(R (R Z1355 u82 82) u94 94),(R Z6284 u75 75),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨(R u48 Z2405 48),Z7162,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3489,Z4915⟩⟩,⟨⟨⟨Z309,(R Z5520 u87 87),Z309,Z309⟩,⟨Z1798,Z6652,Z1798,Z1798⟩,⟨Z2789,(R (R Z7452 u34 34) u98 98),Z2789,Z2789⟩,Z3829⟩,⟨⟨Z618,Z5765,Z618,Z618⟩,⟨(R u112 Z2065 112),Z6866,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3041,Z7627,Z3041,Z3041⟩,Z4215⟩,⟨⟨Z992,(R Z6060 u70 70),Z992,Z992⟩,⟨(R u112 Z2273 112),(R Z7061 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112),Z4679⟩,⟨⟨Z1408,(R Z6350 u82 82),Z1408,Z1408⟩,⟨(R u112 Z2437 112),(R (R Z7318 u75 75) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3555,Z5067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5189,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1413,(R Z6368 u82 82),Z1413,Z1413⟩,⟨(R u112 Z2473 112),(R Z7325 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3575⟩,⟨⟨Z320,(R Z5528 u87 87),Z320,Z320⟩,⟨Z1811,Z6692,Z1811,Z1811⟩,⟨Z2797,Z7473,Z2797,Z2797⟩,Z3853⟩,⟨⟨(R (R Z644 u9 9) u29 29),Z5776,(R (R Z644 u9 9) u29 29),(R (R Z644 u9 9) u29 29)⟩,⟨Z2083,Z6873,Z2083,Z2083⟩,⟨Z3049,(R (R Z7690 u34 34) u98 98),Z3049,Z3049⟩,Z4229⟩,⟨⟨Z1011,(R Z6080 u70 70),Z1011,Z1011⟩,⟨(R u112 Z2281 112),(R Z7068 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3321,Z4693⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5257,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1457 96),Z6440,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2506 113),(R (R (R Z7361 u34 34) u75 75) u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3674⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z5571 u87 87),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1866 u98 98),(R Z6732 u75 75),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2865,(R Z7518 u82 82),Z2865,Z2865⟩,Z3871⟩,⟨⟨Z736,Z5832,Z736,Z736⟩,⟨(R Z2157 u34 34),(R (R Z6932 u70 70) u82 82),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3103,Z7729,Z3103,Z3103⟩,(R Z4383 u87 87)⟩,⟨⟨(R Z1170 u21 21),(R (R Z6132 u34 34) u98 98),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2335 101),Z7096,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3357,Z4774⟩⟩,⟨⟨⟨Z176,(R Z5338 u87 87),Z176,Z176⟩,⟨(R u32 Z1580 32),(R (R Z6534 u34 34) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2617 113),(R Z7394 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3724⟩,⟨⟨(R u74 Z501 74),Z5646,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1996,(R (R Z6783 u34 34) u98 98),Z1996,Z1996⟩,⟨Z2946,(R Z7548 u82 82),Z2946,Z2946⟩,Z4015⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5864,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2206,(R Z6985 u70 70),Z2206,Z2206⟩,⟨(R Z3152 u117 117),(R (R Z7758 u34 34) u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4483⟩,⟨⟨(R u93 Z1292 93),(R Z6252 u75 75),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u112 Z2375 112),(R (R Z7131 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439,Z4840⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5404,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1657 96),(R (R Z6568 u34 34) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2679,Z7419,Z2679,Z2679⟩,Z3794⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5695,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u48 Z2035 48),(R (R Z6842 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,(R (R Z7593 u34 34) u98 98),Z3006,Z3006⟩,Z4151⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6004,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z2241 u75 75),(R Z7018 u70 70),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3260,Z7819,Z3260,Z3260⟩,Z4633⟩,⟨⟨Z1380,Z6308,Z1380,Z1380⟩,⟨(R u48 Z2410 48),(R Z7301 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1425 32),(R Z6398 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2477 112),(R Z7331 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩,⟨⟨Z333,(R Z5543 u87 87),Z333,Z333⟩,⟨(R Z1815 u97 97),Z6708,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2808 u51 51),Z7486,(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3857⟩,⟨⟨Z657,Z5784,Z657,Z657⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6888 u70 70),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3054,(R (R Z7696 u34 34) u98 98),Z3054,Z3054⟩,Z4237⟩,⟨⟨Z1024,(R Z6094 u70 70),Z1024,Z1024⟩,⟨Z2292,Z7076,Z2292,Z2292⟩,Z3325,Z4707⟩⟩,⟨⟨⟨Z154,Z5291,Z154,Z154⟩,⟨(R u93 Z1505 93),(R (R Z6494 u34 34) u98 98),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7367 u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3683⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z5575 u87 87),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1870 u98 98),(R (R Z6738 u34 34) u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2891 u88 88),(R (R (R Z7524 u34 34) u82 82) u98 98),(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z3875⟩,⟨⟨Z742,Z5837,Z742,Z742⟩,⟨Z2165,(R (R (R (R Z6949 u34 34) u70 70) u82 82) u98 98),Z2165,Z2165⟩,⟨Z3108,(R (R Z7737 u34 34) u98 98),Z3108,Z3108⟩,(R Z4397 u87 87)⟩,⟨⟨(R u32 Z1209 32),Z6148,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2340,Z7103,Z2340,Z2340⟩,Z3385,Z4781⟩⟩,⟨⟨⟨Z183,Z5359,Z183,Z183⟩,⟨(R u96 (R u93 Z1601 93) 96),(R (R Z6542 u34 34) u98 98),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨Z2646,(R Z7398 u82 82),Z2646,Z2646⟩,Z3756⟩,⟨⟨(R u74 Z505 74),Z5666,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z2003 u37 37),(R Z6805 u82 82),(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨Z2965,(R Z7562 u82 82),Z2965,Z2965⟩,Z4025⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5870,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2212,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2212,Z2212⟩,⟨(R Z3184 u54 54),(R (R Z7766 u34 34) u98 98),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4493⟩,⟨⟨Z1307,(R Z6260 u75 75),Z1307,Z1307⟩,⟨(R u112 Z2385 112),(R (R Z7136 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3447,Z4867⟩⟩,⟨⟨⟨Z258,Z5412,Z258,Z258⟩,⟨Z1765,Z6592,Z1765,Z1765⟩,⟨(R u118 Z2774 118),Z7440,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3821⟩,⟨⟨Z590,Z5702,Z590,Z590⟩,⟨(R u48 Z2044 48),(R (R Z6847 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7598,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4175⟩,⟨⟨Z982,(R Z6030 u70 70),Z982,Z982⟩,⟨(R u48 Z2249 48),(R Z7026 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7830,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4647⟩,⟨⟨Z1388,Z6316,Z1388,Z1388⟩,⟨(R u112 Z2430 112),(R (R Z7307 u75 75) u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3506,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5229 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1440 96),(R (R Z6410 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2481 112),(R Z7349 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3644⟩,⟨⟨(R (R Z349 u69 69) u87 87),(R Z5549 u87 87),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨(R Z1839 u34 34),(R (R (R Z6721 u34 34) u70 70) u98 98),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2830,(R Z7492 u82 82),Z2830,Z2830⟩,Z3862⟩,⟨⟨Z671,Z5801,Z671,Z671⟩,⟨Z2115,(R Z6895 u70 70),Z2115,Z2115⟩,⟨Z3077,Z7703,Z3077,Z3077⟩,Z4247⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z6110,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R Z2316 u37 37),(R Z7084 u82 82),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3331,Z4739⟩⟩,⟨⟨⟨Z160,Z5311,Z160,Z160⟩,⟨(R u93 (R u85 Z1510 85) 93),Z6508,(R u93 (R u85 Z1510 85) 93),(R u93 (R u85 Z1510 85) 93)⟩,⟨(R u113 Z2603 113),(R Z7380 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3704⟩,⟨⟨(R u65 Z452 65),(R Z5581 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6744,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u113 Z2928 113),(R (R (R Z7529 u34 34) u82 82) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3884⟩,⟨⟨(R Z771 u75 75),Z5854,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u74 Z2178 74),(R (R (R Z6961 u34 34) u70 70) u98 98),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3130 u29 29) u57 57),(R (R Z7748 u34 34) u98 98),(R (R Z3130 u29 29) u57 57),(R (R Z3130 u29 29) u57 57)⟩,(R Z4405 u87 87)⟩,⟨⟨(R u32 Z1221 32),Z6164,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2351 48),Z7119,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3427,Z4795⟩⟩,⟨⟨⟨Z187,Z5376,Z187,Z187⟩,⟨(R u96 Z1608 96),(R (R Z6548 u34 34) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7405 u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3761⟩,⟨⟨(R u74 Z509 74),Z5681,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u101 Z2014 101),Z6830,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2993,Z7579,Z2993,Z2993⟩,Z4055⟩,⟨⟨Z897,Z5930,Z897,Z897⟩,⟨Z2226,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2226,Z2226⟩,⟨Z3222,Z7779,Z3222,Z3222⟩,Z4511⟩,⟨⟨(R u74 Z1336 74),(R Z6272 u75 75),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2390 112),Z7155,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456,Z4902⟩⟩,⟨⟨⟨Z300,Z5417,Z300,Z300⟩,⟨(R (R Z1791 u3 3) u51 51),Z6640,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u118 (R u86 Z2780 86) 118),(R (R Z7449 u34 34) u98 98),(R u118 (R u86 Z2780 86) 118),(R u118 (R u86 Z2780 86) 118)⟩,Z3826⟩,⟨⟨(R u74 Z607 74),Z5707,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u112 Z2058 112),Z6855,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3029,Z7615,Z3029,Z3029⟩,(R Z4199 u87 87)⟩,⟨⟨(R Z986 u81 81),(R Z6044 u70 70),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u48 Z2259 48),(R Z7055 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7842,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4673⟩,⟨⟨Z1401,Z6340,Z1401,Z1401⟩,⟨(R u112 Z2434 112),(R (R Z7313 u75 75) u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3539,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z5234 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1450 96),Z6424,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7356 u34 34) u75 75) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3651⟩,⟨⟨Z354,(R Z5564 u87 87),Z354,Z354⟩,⟨Z1852,(R Z6727 u70 70),Z1852,Z1852⟩,⟨(R (R Z2837 u87 87) u117 117),(R Z7499 u82 82),(R (R Z2837 u87 87) u117 117),(R (R Z2837 u87 87) u117 117)⟩,Z3867⟩,⟨⟨(R Z697 u10 10),Z5824,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z2133 u97 97),(R (R (R (R Z6922 u34 34) u70 70) u75 75) u98 98),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3088,Z7716,Z3088,Z3088⟩,Z4293⟩,⟨⟨Z1154,Z6120,Z1154,Z1154⟩,⟨Z2328,(R Z7089 u82 82),Z2328,Z2328⟩,Z3339,Z4768⟩⟩,⟨⟨⟨Z172,(R Z5334 u87 87),Z172,Z172⟩,⟨(R u32 Z1535 32),Z6526,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2613 113),(R Z7386 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3713⟩,⟨⟨(R u74 Z497 74),(R Z5586 u87 87),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u118 (R u101 Z1953 101) 118),(R (R Z6765 u75 75) u82 82),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u113 Z2936 113),(R Z7535 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3983⟩,⟨⟨(R Z775 u75 75),Z5860,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z2191,(R Z6968 u70 70),Z2191,Z2191⟩,⟨(R u93 Z3141 93),(R (R Z7753 u34 34) u98 98),(R u93 Z3141 93),(R u93 Z3141 93)⟩,(R Z4417 u87 87)⟩,⟨⟨(R (R (R Z1279 u9 9) u29 29) u57 57),(R (R Z6238 u75 75) u82 82),(R (R (R Z1279 u9 9) u29 29) u57 57),(R (R (R Z1279 u9 9) u29 29) u57 57)⟩,⟨(R u48 Z2361 48),Z7126,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433,(R Z4823 u87 87)⟩⟩,⟨⟨⟨Z191,Z5393,Z191,Z191⟩,⟨(R u96 Z1646 96),(R (R Z6560 u34 34) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2675,Z7412,Z2675,Z2675⟩,Z3769⟩,⟨⟨Z519,Z5689,Z519,Z519⟩,⟨(R u101 Z2018 101),Z6837,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2997,Z7587,Z2997,Z2997⟩,Z4111⟩,⟨⟨(R (R Z908 u22 22) u50 50),Z5960,(R (R Z908 u22 22) u50 50),(R (R Z908 u22 22) u50 50)⟩,⟨(R Z2237 u75 75),(R Z7005 u70 70),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3248,Z7785,Z3248,Z3248⟩,Z4619⟩,⟨⟨Z1360,(R Z6286 u75 75),Z1360,Z1360⟩,⟨(R u48 Z2406 48),Z7170,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3493,Z4925⟩⟩,⟨⟨⟨Z310,(R Z5522 u87 87),Z310,Z310⟩,⟨Z1799,Z6660,Z1799,Z1799⟩,⟨Z2790,Z7455,Z2790,Z2790⟩,Z3830⟩,⟨⟨Z620,Z5767,Z620,Z620⟩,⟨(R u112 Z2067 112),Z6867,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3045,Z7628,Z3045,Z3045⟩,Z4219⟩,⟨⟨Z993,(R (R (R Z6062 u34 34) u70 70) u98 98),Z993,Z993⟩,⟨(R u112 Z2274 112),(R Z7064 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3317,Z4685⟩,⟨⟨(R Z1409 u75 75),(R Z6352 u82 82),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u48 Z2465 48),(R (R Z7319 u75 75) u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3559,Z5132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5191,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1418 32),(R Z6376 u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2474 112),(R Z7328 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3578⟩,⟨⟨(R Z322 u3 3),(R Z5529 u87 87),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1812 u97 97),Z6696,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2801,Z7483,Z2801,Z2801⟩,Z3854⟩,⟨⟨(R u93 Z647 93),Z5777,(R u93 Z647 93),(R u93 Z647 93)⟩,⟨Z2084,Z6878,Z2084,Z2084⟩,⟨Z3050,(R (R Z7691 u34 34) u98 98),Z3050,Z3050⟩,Z4231⟩,⟨⟨Z1014,(R Z6086 u70 70),Z1014,Z1014⟩,⟨(R u112 Z2285 112),Z7069,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3322,Z4697⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5271,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1458 96),Z6442,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2508 113),(R Z7363 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3675⟩,⟨⟨(R Z404 u88 88),(R Z5572 u87 87),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1867 u98 98),Z6733,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2866 u54 54),(R Z7520 u82 82),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3872⟩,⟨⟨Z737,Z5833,Z737,Z737⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6933 u70 70),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3104,Z7732,Z3104,Z3104⟩,(R Z4387 u87 87)⟩,⟨⟨(R Z1171 u21 21),Z6134,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨(R u101 Z2336 101),(R (R Z7097 u34 34) u98 98),(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3375,Z4775⟩⟩,⟨⟨⟨Z177,(R Z5339 u87 87),Z177,Z177⟩,⟨(R u32 Z1581 32),(R (R Z6535 u34 34) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2626,(R Z7395 u75 75),Z2626,Z2626⟩,Z3733⟩,⟨⟨(R u74 Z502 74),Z5649,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1998 u37 37),Z6784,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2958,(R Z7550 u82 82),Z2958,Z2958⟩,Z4017⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5865,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2209,(R Z6986 u70 70),Z2209,Z2209⟩,⟨Z3158,(R (R Z7763 u34 34) u98 98),Z3158,Z3158⟩,Z4487⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u112 Z2376 112),(R (R Z7133 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3443,Z4843⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5405,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z6576,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨Z2680,Z7422,Z2680,Z2680⟩,Z3799⟩,⟨⟨Z565,Z5696,Z565,Z565⟩,⟨(R u48 Z2038 48),(R (R Z6844 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,(R (R Z7594 u34 34) u98 98),Z3009,Z3009⟩,Z4155⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6008,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2242,(R Z7021 u70 70),Z2242,Z2242⟩,⟨Z3261,Z7820,Z3261,Z3261⟩,Z4635⟩,⟨⟨Z1381,(R (R Z6310 u34 34) u98 98),Z1381,Z1381⟩,⟨(R u48 Z2411 48),(R Z7303 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5205,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1426 32),(R Z6400 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2478 112),(R (R (R Z7343 u34 34) u75 75) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3619⟩,⟨⟨Z344,(R Z5545 u87 87),Z344,Z344⟩,⟨(R Z1817 u97 97),Z6712,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2810 u51 51),Z7488,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3859⟩,⟨⟨(R u93 Z660 93),Z5785,(R u93 Z660 93),(R u93 Z660 93)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6890 u70 70),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3055,Z7698,Z3055,Z3055⟩,Z4239⟩,⟨⟨Z1025,(R Z6096 u70 70),Z1025,Z1025⟩,⟨Z2295,Z7078,Z2295,Z2295⟩,Z3326,Z4711⟩⟩,⟨⟨⟨Z156,Z5298,Z156,Z156⟩,⟨(R u93 (R u85 Z1506 85) 93),(R (R Z6496 u34 34) u98 98),(R u93 (R u85 Z1506 85) 93),(R u93 (R u85 Z1506 85) 93)⟩,⟨(R u113 Z2550 113),(R Z7368 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3699⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5576 u87 87),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u101 Z1899 101),Z6739,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 Z2921 113),(R (R (R Z7525 u34 34) u82 82) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3876⟩,⟨⟨Z747,Z5849,Z747,Z747⟩,⟨(R u74 Z2166 74),(R (R Z6957 u70 70) u82 82),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3113,(R (R Z7738 u34 34) u98 98),Z3113,Z3113⟩,(R Z4399 u87 87)⟩,⟨⟨(R u32 Z1210 32),Z6156,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u101 Z2341 101),Z7105,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3388,Z4782⟩⟩,⟨⟨⟨Z184,Z5360,Z184,Z184⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (R Z6543 u34 34) u98 98),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨Z2647,(R (R (R Z7401 u34 34) u82 82) u98 98),Z2647,Z2647⟩,Z3758⟩,⟨⟨(R u74 Z506 74),Z5668,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u101 Z2004 101),(R (R Z6808 u34 34) u98 98),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2982,(R Z7563 u82 82),Z2982,Z2982⟩,Z4029⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5871,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2217,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2217,Z2217⟩,⟨(R u118 Z3189 118),(R (R Z7767 u34 34) u98 98),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4503⟩,⟨⟨Z1309,(R Z6266 u75 75),Z1309,Z1309⟩,⟨(R u112 Z2386 112),Z7139,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3449,Z4877⟩⟩,⟨⟨⟨Z262,Z5413,Z262,Z262⟩,⟨Z1770,Z6596,Z1770,Z1770⟩,⟨(R u118 (R u86 Z2776 86) 118),(R (R Z7444 u34 34) u98 98),(R u118 (R u86 Z2776 86) 118),(R u118 (R u86 Z2776 86) 118)⟩,Z3823⟩,⟨⟨(R Z591 u10 10),Z5703,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u48 Z2045 48),Z6850,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7601,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4179⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z6032 u70 70),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u48 Z2253 48),(R Z7032 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7831,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4659⟩,⟨⟨Z1390,Z6324,Z1390,Z1390⟩,⟨(R u112 Z2431 112),(R (R Z7309 u75 75) u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3510,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5231 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1444 96),(R (R Z6412 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2482 112),(R Z7352 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3645⟩,⟨⟨(R (R Z350 u69 69) u87 87),(R Z5560 u87 87),(R (R Z350 u69 69) u87 87),(R (R Z350 u69 69) u87 87)⟩,⟨(R Z1840 u34 34),(R Z6722 u70 70),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R Z2834 u117 117),(R Z7494 u82 82),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z3863⟩,⟨⟨Z679,Z5813,Z679,Z679⟩,⟨Z2121,(R Z6897 u70 70),Z2121,Z2121⟩,⟨Z3078,Z7704,Z3078,Z3078⟩,Z4249⟩,⟨⟨(R (R Z1038 u82 82) u88 88),Z6112,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R Z2317 u37 37),(R (R (R Z7085 u34 34) u82 82) u98 98),(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3333,Z4745⟩⟩,⟨⟨⟨Z161,Z5312,Z161,Z161⟩,⟨(R u93 (R u85 Z1512 85) 93),Z6512,(R u93 (R u85 Z1512 85) 93),(R u93 (R u85 Z1512 85) 93)⟩,⟨(R u113 Z2604 113),(R Z7382 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3706⟩,⟨⟨(R u74 Z488 74),(R Z5582 u87 87),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6745,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u113 Z2930 113),(R (R (R Z7530 u34 34) u82 82) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3885⟩,⟨⟨(R Z772 u75 75),Z5856,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u74 Z2181 74),(R Z6962 u70 70),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z3131 u29 29) u57 57),(R (R Z7750 u34 34) u98 98),(R (R Z3131 u29 29) u57 57),(R (R Z3131 u29 29) u57 57)⟩,(R Z4407 u87 87)⟩,⟨⟨Z1254,Z6168,Z1254,Z1254⟩,⟨(R u48 Z2352 48),Z7121,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3428,Z4796⟩⟩,⟨⟨⟨Z188,Z5378,Z188,Z188⟩,⟨(R u32 Z1636 32),(R (R Z6554 u34 34) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2664,(R Z7407 u82 82),Z2664,Z2664⟩,Z3763⟩,⟨⟨(R u74 Z510 74),Z5683,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u101 Z2015 101),Z6832,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2994,Z7581,Z2994,Z2994⟩,(R Z4067 u87 87)⟩,⟨⟨(R (R Z905 u22 22) u50 50),Z5938,(R (R Z905 u22 22) u50 50),(R (R Z905 u22 22) u50 50)⟩,⟨Z2229,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2229,Z2229⟩,⟨Z3225,Z7780,Z3225,Z3225⟩,Z4575⟩,⟨⟨(R u74 Z1343 74),(R Z6278 u75 75),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2401,Z7159,Z2401,Z2401⟩,Z3467,Z4903⟩⟩,⟨⟨⟨Z304,(R Z5509 u87 87),Z304,Z304⟩,⟨Z1796,Z6646,Z1796,Z1796⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7450 u34 34) u98 98),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3827⟩,⟨⟨Z611,Z5760,Z611,Z611⟩,⟨(R u112 Z2061 112),Z6863,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3033,Z7616,Z3033,Z3033⟩,Z4205⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z6050 u70 70),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u48 Z2261 48),(R Z7057 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7849,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4675⟩,⟨⟨Z1404,Z6342,Z1404,Z1404⟩,⟨(R u112 Z2435 112),(R (R Z7314 u75 75) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3540,(R Z5059 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5248,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1451 96),Z6426,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7358 u34 34) u75 75) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3654⟩,⟨⟨Z366,(R Z5565 u87 87),Z366,Z366⟩,⟨Z1853,(R Z6728 u70 70),Z1853,Z1853⟩,⟨(R (R Z2839 u87 87) u117 117),(R Z7500 u82 82),(R (R Z2839 u87 87) u117 117),(R (R Z2839 u87 87) u117 117)⟩,Z3868⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5825,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z2134 u97 97),(R (R Z6926 u70 70) u75 75),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3098,Z7717,Z3098,Z3098⟩,Z4299⟩,⟨⟨Z1165,Z6126,Z1165,Z1165⟩,⟨(R u101 Z2329 101),(R Z7091 u82 82),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3341,(R Z4770 u87 87)⟩⟩,⟨⟨⟨Z173,(R Z5335 u87 87),Z173,Z173⟩,⟨(R u32 Z1577 32),Z6528,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2614 113),(R Z7387 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩,⟨⟨(R u74 Z498 74),Z5597,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u118 (R u101 Z1958 101) 118),(R Z6768 u75 75),(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u113 Z2937 113),(R Z7537 u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z3993 u87 87)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5861,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2203,(R Z6969 u70 70),Z2203,Z2203⟩,⟨(R u93 Z3144 93),(R (R Z7755 u34 34) u98 98),(R u93 Z3144 93),(R u93 Z3144 93)⟩,(R Z4419 u87 87)⟩,⟨⟨(R (R (R Z1280 u9 9) u29 29) u57 57),(R Z6242 u75 75),(R (R (R Z1280 u9 9) u29 29) u57 57),(R (R (R Z1280 u9 9) u29 29) u57 57)⟩,⟨(R u48 Z2362 48),Z7127,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434,(R Z4824 u87 87)⟩⟩,⟨⟨⟨Z192,Z5394,Z192,Z192⟩,⟨(R u96 Z1647 96),(R (R Z6562 u34 34) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2676,(R (R Z7413 u34 34) u98 98),Z2676,Z2676⟩,Z3771⟩,⟨⟨Z522,Z5692,Z522,Z522⟩,⟨(R u101 Z2019 101),Z6838,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2998,(R (R Z7588 u34 34) u98 98),Z2998,Z2998⟩,Z4119⟩,⟨⟨Z936,(R (R Z5990 u34 34) u98 98),Z936,Z936⟩,⟨(R Z2238 u75 75),(R Z7007 u70 70),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3254,Z7792,Z3254,Z3254⟩,Z4625⟩,⟨⟨Z1374,(R Z6288 u75 75),Z1374,Z1374⟩,⟨(R u48 Z2407 48),Z7172,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3495,Z4942⟩⟩,⟨⟨⟨Z314,(R Z5524 u87 87),Z314,Z314⟩,⟨Z1801,Z6664,Z1801,Z1801⟩,⟨Z2791,Z7457,Z2791,Z2791⟩,Z3831⟩,⟨⟨Z622,Z5773,Z622,Z622⟩,⟨(R u112 Z2070 112),Z6870,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3046,Z7631,Z3046,Z3046⟩,Z4221⟩,⟨⟨Z999,(R (R (R Z6064 u34 34) u70 70) u98 98),Z999,Z999⟩,⟨(R u112 Z2275 112),(R Z7065 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3318,Z4687⟩,⟨⟨(R Z1410 u75 75),(R Z6360 u82 82),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u48 Z2469 48),(R Z7321 u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3560,Z5137⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26777 ok26777)
