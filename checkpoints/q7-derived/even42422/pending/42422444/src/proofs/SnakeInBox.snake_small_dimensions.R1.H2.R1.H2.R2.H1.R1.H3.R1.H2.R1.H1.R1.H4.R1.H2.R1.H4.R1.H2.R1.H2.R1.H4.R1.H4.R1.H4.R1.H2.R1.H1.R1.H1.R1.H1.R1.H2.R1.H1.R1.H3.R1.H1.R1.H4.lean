import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32105 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 97318121824421) (lf 9150422815860589019164) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738507) (lf 9395404812) (lf 14832738507) (lf 14832738507)) (node (lf 13429788193594314408012) (lf 7453376408669798318116) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 112711552868493) (lf 810731500307120152) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 9150548930943806783542) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262711230546) (lf 7305604285601620901902) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440393817) (lf 9002920943954426413126) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1252047977422454807) (lf 837768491234181172) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16845856923) (lf 10805755926) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 1044926379994693652) (lf 67626341195803) (lf 67626341195803)) (lf 3227913)) (node (node (lf 990895282853224588) (lf 6862891440528599253016) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 116561924391044) (lf 78074452492296) (lf 116561924391044) (lf 116561924391044)) (node (lf 1827037) (lf 9002920917566147346454) (lf 1827037) (lf 1827037)) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 6862972508620426952734) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 122609439695047) (lf 7748380185467472363532) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175145169) (lf 134151559610406) (lf 16175145169) (lf 16175145169))) (node (node (lf 9961448981879765196810) (lf 918820090991370268) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134153036562613) (lf 725157614459142152) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003799) (lf 9224119712466432475150) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727731871803) (lf 1044946171472969802) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210760) (lf 1135009369000796218) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 11007172644) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1044946171204288532) (lf 122610245001371) (lf 122610245001371)) (lf 3522833)) (node (node (lf 8191210140627843072142) (lf 7822194189957278826520) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 963883583378350214) (lf 9224047651573859532808) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1990887) (lf 7453223280784909303834) (lf 1990887) (lf 1990887)) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 684626312694005776) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992653) (lf 7896044219945569435678) (lf 12684992653) (lf 12684992653)) (node (lf 7583965257) (lf 891789699281633292) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768852) (lf 9224471006431507546150) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 44533509398537) (lf 1116979577060089886) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107989974287311014) (lf 725164211797442572) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609976533143) (lf 8560199055398266290190) (lf 122609976533143) (lf 122609976533143)) (lf 114852675792889672658419772)) (node (node (lf 50029725442059) (lf 1135023662652096579) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819292335) (lf 14093533217) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 9002704744784033169430) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 1315079681179164706) (lf 6420178592157042720796) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 15638077641) (lf 111059801817096) (lf 15638077641) (lf 15638077641)) (node (lf 16577781927) (lf 135250265948186) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 5033287691) (lf 963849490866397200) (lf 5033287691) (lf 5033287691)) (node (lf 1433743) (lf 8043618178033072422952) (lf 1433743) (lf 1433743)) (node (lf 1522266157712302146) (lf 9529622542) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2023543) (lf 134154512400466) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 900814488306475052) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 945844441963970574) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 945838390622994452) (lf 8120901657) (lf 8120901657)) (lf 3162371)) (node (node (lf 837756402579759250) (lf 6862900443329807499280) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548449) (lf 1044946175029739594) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 9002758787979561713686) (lf 6376087631) (lf 6376087631)) (lf 3326247)) (node (node (lf 96218610196615) (lf 6641602571436743295004) (lf 96218610196615) (lf 96218610196615)) (node (lf 99739700883462732043010058) (lf 945830695786921992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855486620552901755048) (lf 7305658340891777351716) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 8043708243428550230044) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 82472767504396) (lf 14832738445) (lf 14832738445)) (node (lf 1974503) (lf 8560199067492894195748) (lf 1974503) (lf 1974503))) (node (node (lf 774704907479523460) (lf 918817891968114712) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686377) (lf 8043735281518988918842) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 9224065669270903930894) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445145505848) (lf 945864780647383110) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118208171532435) (lf 1116991671687995444) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 1107974029086474262) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 14093533204) (lf 67626072629275) (lf 67626072629275)) (lf 3195149)) (node (node (lf 52228882915351) (lf 6420178589958019465240) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630279) (lf 9076437670186895654920) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 945838392368316438) (lf 1810649) (lf 1810649)) (lf 3227975))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 12483674284) (lf 6862999530218191224862) (lf 12483674284) (lf 12483674284)) (node (lf 122609439694991) (lf 9224119711366920847372) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 7748524314949199642662) (lf 16577896691) (lf 16577896691))) (node (node (lf 113809185431687) (lf 1134992876326379548) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 738678858701897736) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 127552879132686) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 1107996566927278154) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119309428007063) (lf 1135017065582231619) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091053) (lf 11140382753) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 1126010965704917012) (lf 138003407790235) (lf 138003407790235)) (lf 3326229)) (node (node (lf 270361) (lf 7896017195049270280216) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 9076491713382424199176) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 9224110711864247484442) (lf 15638241445) (lf 15638241445)) (lf 3162451))) (node (node (node (lf 110512261177481) (lf 711647910458277904) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770711055) (lf 9297996769550045495326) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448521) (lf 9002920912068589207564) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 13288439878) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 900812289283219496) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220062870) (lf 945844441829752844) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 9224281842053018107918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139105067245757)) (node (node (lf 50031738707979) (lf 1135039055815114819) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564847) (lf 1319020) (lf 1564847) (lf 1564847)) (node (lf 14832853197) (lf 7305649325995941199894) (lf 14832853197) (lf 14832853197)) (lf 3490079)) (node (node (lf 99517413499013) (lf 7379409283991684235292) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012041) (lf 134149546344456) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642281) (lf 8560181047596826542106) (lf 66528037642281) (lf 66528037642281)) (lf 3375457))) (node (node (node (lf 24740957888523) (lf 1116971880478433296) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288719401) (lf 8043618181331607306286) (lf 3288719401) (lf 3288719401)) (node (lf 118211795902611) (lf 78072573493262) (lf 118211795902611) (lf 118211795902611)) (node (lf 205616661053494) (lf 134155988795496) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 46732801155093) (lf 1080958476085649452) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 1107974028549603342) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 10334978068) (lf 14564384921) (lf 14564384921)) (lf 3252619)) (node (node (lf 981886983952621714) (lf 8043564121643404345360) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855787295642878112) (lf 1108000967859552338) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6375989279) (lf 115458787917846) (lf 6375989279) (lf 6375989279)) (lf 3457325)) (node (node (lf 1035927981531660455) (lf 6862972507520915324956) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410416455883) (lf 1125974681821478920) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255283307) (lf 747687705345048612) (lf 8255283307) (lf 8255283307)) (lf 3309929)))) (node (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 9150566931048665137180) (lf 97318121808009) (lf 97318121808009)) (node (lf 12322848423588720623686) (lf 84671790792716) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1892559) (lf 9224281854147646013476) (lf 1892559) (lf 1892559))) (node (node (lf 1171471) (lf 1134990677303123992) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 9298140900131284402234) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482325) (lf 7748371179367729233934) (lf 16443482325) (lf 16443482325)) (node (lf 136905775456441) (lf 1044943972449714246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7896026205551489900690) (lf 927841584031383587) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074909) (lf 10805788698) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 16509747220) (lf 138003542139091) (lf 138003542139091)) (lf 3326221)) (node (node (lf 86441664369572614550765582) (lf 7600770210677578252312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762757849154) (lf 738665108095533064) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777825) (lf 1044917584170647574) (lf 1777825) (lf 1777825)) (lf 3424585))) (node (node (node (lf 1122313) (lf 3309947) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 6863008537417445982238) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 127552744914956) (lf 13893165199) (lf 13893165199)) (node (lf 16577880275) (lf 909818391442309158) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198828687) (lf 810734798842003486) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633159703) (lf 9127862280) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 137448483930126) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135045111048782010) (lf 1098993765584830546) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 972878685320454294) (lf 1117004865827602467) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341791) (lf 1044926383820439590) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 1108000964973576212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326231)) (node (node (lf 1319065) (lf 9150404799263056248856) (lf 1319065) (lf 1319065)) (node (lf 12101532535098593320968) (lf 9076536749378697986056) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908967) (lf 747682207786909722) (lf 1908967) (lf 1908967)) (lf 3293523))) (node (node (node (lf 7379454313395251101828) (lf 774698305241579536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702671) (lf 8043735266125826129950) (lf 11879702671) (lf 11879702671)) (node (lf 16174948557) (lf 1044912086612508684) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 115462277578826) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697043081) (lf 963862685005930536) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639449) (lf 725162012908371982) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 9076743918260092289038) (lf 5973401685) (lf 5973401685)) (lf 139104597278908)) (node (node (lf 10404369013426501148682) (lf 7600743184681767469072) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1056831) (lf 909835987185123398) (lf 1056831) (lf 1056831)) (node (lf 16980353237) (lf 738672809508896790) (lf 16980353237) (lf 16980353237)) (lf 3260709)) (node (node (lf 1026919682362613892) (lf 8043492070646436053020) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 43435877294091) (lf 7748524298456525225992) (lf 43435877294091) (lf 43435877294091)) (node (lf 1621361843598065704) (lf 9076707896060143026202) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490145))) (node (node (node (lf 42334217805837) (lf 702645107102547992) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 8043618184630142189620) (lf 7583703085) (lf 7583703085)) (node (lf 120410953375891) (lf 6051207674188580175886) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 16509747308) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243039680132481045) (lf 918829986596020270) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1531963) (lf 90170758299668) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 747687700647411732) (lf 16711885001) (lf 16711885001)) (lf 3326211)) (node (node (lf 51129237069845) (lf 8043600150440423374864) (lf 51129237069845) (lf 51129237069845)) (node (lf 14295867593) (lf 135250735710316) (lf 14295867593) (lf 14295867593)) (node (lf 14967070879) (lf 135249997512726) (lf 14967070879) (lf 14967070879)) (lf 3359031)) (node (node (lf 1384489) (lf 7896026204447548293148) (lf 1384489) (lf 1384489)) (node (lf 14631420107) (lf 78074720927756) (lf 14631420107) (lf 14631420107)) (node (lf 68727060930667) (lf 108862657576996) (lf 68727060930667) (lf 68727060930667)) (lf 3244397)))) (node (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 128104447385737) (lf 7895963155152276619294) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300559) (lf 7453223273088327909388) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 111061815083046) (lf 1974385) (lf 1974385))) (node (node (lf 25840603750411) (lf 783712101566103580) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 88520216551438) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 7453232281387094294542) (lf 65426915254343) (lf 65426915254343)) (node (lf 1121531562716496056) (lf 945866979670638666) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1253401) (lf 1116992771199623222) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 88521021685786) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 1044943972181000212) (lf 122610245066955) (lf 122610245066955)) (lf 3326223)) (node (node (lf 122606218043535) (lf 6641584554839210524696) (lf 122606218043535) (lf 122606218043535)) (node (lf 127008023060679) (lf 909801896485748744) (lf 127008023060679) (lf 127008023060679)) (node (lf 876579) (lf 1125982378402873366) (lf 876579) (lf 876579)) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 7379535385880762466334) (lf 11879686309) (lf 11879686309)) (node (lf 5436465229) (lf 137448349712396) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 9076843010646034153510) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837191354318991) (lf 954849988058832926) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015642742935) (lf 1044923633363648520) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 891790798793261070) (lf 135804116164807) (lf 135804116164807)) (lf 68727732084797)) (node (node (lf 17044376608779) (lf 1117005965339246659) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325111) (lf 13288611910) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 1108019656671526932) (lf 6241869909) (lf 6241869909)) (lf 3490073)) (node (node (lf 1351717) (lf 8043708241229526974488) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 747672312182259720) (lf 13490512009) (lf 13490512009)) (node (lf 2023655) (lf 115459056353306) (lf 2023655) (lf 2023655)) (lf 3539285))) (node (node (node (lf 1006739467) (lf 900799095143686160) (lf 1006739467) (lf 1006739467)) (node (lf 11745419407) (lf 9298140884738121613342) (lf 11745419407) (lf 11745419407)) (node (lf 16174948497) (lf 9224470992137856385036) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618513108) (lf 135253487173706) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674638256168252850312) (lf 1134999473396146216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 9529729038) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 9076897040647423164430) (lf 8120901717) (lf 8120901717)) (lf 137455464071358)) (node (node (lf 102815008776339) (lf 6715317483540607893520) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 1126008769299300422) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 91269531746326) (lf 16980353181) (lf 16980353181)) (lf 3211559)) (node (node (lf 1324083581899038754) (lf 6641584557038233780252) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 50033081278475) (lf 909801898767892488) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789159081) (lf 1044919783193903130) (lf 132506789159081) (lf 132506789159081)) (lf 3195235))) (node (node (node (lf 9887797121271134789642) (lf 756688304778575896) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879702701) (lf 8043744285419708792884) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970819895442) (lf 9076473702282449567758) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16577650871) (lf 137455463252086) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836387863) (lf 1080959575597277230) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107355) (lf 135250735710228) (lf 12685107355) (lf 12685107355)) (node (lf 67626206978131) (lf 1107975676205760532) (lf 67626206978131) (lf 67626206978131)) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 5829873772398985314328) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369674957) (lf 9076428662987640897544) (lf 15369674957) (lf 15369674957)) (node (lf 1827023) (lf 9002902903167637831702) (lf 1827023) (lf 1827023)) (lf 3408193)) (node (node (lf 57727112241189) (lf 7822257242551085383708) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 639588120148426764) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 11006738468) (lf 68727060930637) (lf 68727060930637)) (lf 3408241))))) (node (node (node (node (node (lf 548875) (lf 3178869) (lf 548875) (lf 548875)) (node (lf 101716168335525) (lf 9297996768450533867548) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980237) (lf 891789696731086860) (lf 13758980237) (lf 13758980237)) (node (lf 13429788193594314407980) (lf 7748524313849688014884) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95118293049477) (lf 819738699561877528) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 8043681238323460374586) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731860) (lf 7453178238191565750286) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66528440393785) (lf 9076707920249398837318) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1252047979033067543) (lf 918833285130903604) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1126004373065261210) (lf 945844442500841494) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694859) (lf 1107976775717404692) (lf 67626072694859) (lf 67626072694859)) (lf 3293449)) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 125358017413252) (lf 7453124191697502322696) (lf 125358017413252) (lf 125358017413252)) (node (lf 1827033) (lf 9076707893861119770646) (lf 1827033) (lf 1827033)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 7895990176750040891422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893198023) (lf 8560036924712169029644) (lf 13893198023) (lf 13893198023)) (node (lf 16175145137) (lf 135251071254566) (lf 16175145137) (lf 16175145137))) (node (node (lf 9961593097067841052682) (lf 981870486714081308) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134152768102564) (lf 88519813005320) (lf 134152768102564) (lf 134152768102564)) (node (lf 65427317907527) (lf 108861181181966) (lf 65427317907527) (lf 65427317907527)) (node (lf 1702428837122228282) (lf 9003056054142271029322) (lf 1702428837122228282) (lf 1702428837122228282))) (node (node (lf 84628054252200188107194376) (lf 954873077803057219) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 1044925284308811812) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 111057922768916) (lf 138003407855819) (lf 138003407855819)) (lf 3178773)) (node (node (lf 1318945) (lf 7600842268271616311320) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 84671522357256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16242229476) (lf 7748371185964799000602) (lf 16242229476) (lf 16242229476)) (lf 3440973))) (node (node (node (lf 92919001325703) (lf 702640709056036880) (lf 92919001325703) (lf 92919001325703)) (node (lf 846773498580074636) (lf 8043618172535514284062) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416017) (lf 9224263826554996965388) (lf 5436416017) (lf 5436416017)) (node (lf 1675407239156768820) (lf 111063962566726) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 82209907429036952849072140) (lf 1134993975838007326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287310998) (lf 747686058225090572) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116066455) (lf 909805197302775822) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672658288700)) (node (node (lf 50031738724379) (lf 981902372551442499) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 14094180434) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 9076491721079005593622) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 1315079681447600162) (lf 6641539521041959993372) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14027399305) (lf 115457848393736) (lf 14027399305) (lf 14027399305)) (node (lf 15503777959) (lf 137449289236506) (lf 15503777959) (lf 15503777959)) (lf 3440987))) (node (node (node (lf 5033385995) (lf 981863889644314640) (lf 5033385995) (lf 5033385995)) (node (lf 105015105872015) (lf 7822230229749414133804) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522266157846519874) (lf 891790796242714638) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528440148023) (lf 135254024044626) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 115459056910483) (lf 918828887084392492) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416622761) (lf 1044923633766301710) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 82470620020756) (lf 14564384981) (lf 14564384981)) (lf 3195139)) (node (node (lf 981871590655615122) (lf 7895918111459421437968) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515697) (lf 1098989370558283850) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 9076545764274534137878) (lf 6376087583) (lf 6376087583)) (lf 3424553)) (node (node (lf 127005338443943) (lf 7822194192156302082076) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 9076743914961557405704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150634525732254580904) (lf 7453232293481722200100) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 8043735265026314502172) (lf 101716168335497) (lf 101716168335497)) (node (lf 990906280989769868) (lf 7748308127873434304524) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974479) (lf 909817291930681380) (lf 1974479) (lf 1974479))) (node (node (lf 918820095555379332) (lf 981868287690825752) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686353) (lf 8043744288718243676218) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206611) (lf 6125057700878335901710) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955257345633878072) (lf 9002956972751445442630) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118208171532423) (lf 1135006070465912884) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094124061) (lf 1125988427595989014) (lf 4094124061) (lf 4094124061)) (node (lf 104575551798932480008470554) (lf 15570108436) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3244301)) (node (node (lf 34636696870927) (lf 6641539518842936737816) (lf 34636696870927) (lf 34636696870927)) (node (lf 12027664488512367419458) (lf 9224011622776840503304) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810641) (lf 9002956946363166375958) (lf 1810641) (lf 1810641)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 1425580) (lf 7896017198347805163550) (lf 1425580) (lf 1425580)) (node (lf 13893197967) (lf 108861046964236) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 891803992932794406) (lf 16846332147) (lf 16846332147))) (node (node (lf 113811198713999) (lf 756691603313459230) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339772698647) (lf 747686057956655112) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 9530343438) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 9076897073632771997770) (lf 16846315739) (lf 16846315739))) (node (node (lf 119309428007049) (lf 927853678659469347) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091037) (lf 11141390374) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 1044950569250865172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211543)) (node (node (lf 270353) (lf 7379517368183718068248) (lf 270353) (lf 270353)) (node (lf 57730333745223) (lf 6125057697579801018376) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007269) (lf 91269800181786) (lf 2007269) (lf 2007269)) (lf 3195219))) (node (node (node (lf 110512261243017) (lf 756683904920084496) (lf 110512261243017) (lf 110512261243017)) (node (lf 1360121175547961358) (lf 8043681222930297585694) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 16174948559) (lf 9076707888363561631756) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 134153707094086) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 97316511015049) (lf 918826688061136936) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515577) (lf 1044923633632083980) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 8560235084195285319694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139105000128732)) (node (node (lf 10404224882845128286218) (lf 1135043453861691459) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564831) (lf 16375881844) (lf 1564831) (lf 1564831)) (node (lf 16980353243) (lf 7453223278585886048278) (lf 16980353243) (lf 16980353243)) (lf 3178789)) (node (node (lf 810742502202318980) (lf 7600770212876601507868) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8560262142083443769480) (lf 135249057988616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 9002902905366661087258) (lf 62129453998121) (lf 62129453998121)) (lf 3408225))) (node (node (node (lf 24740957921293) (lf 1116971880478695440) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 8043708253324154880046) (lf 3288719377) (lf 3288719377)) (node (lf 133605361361107) (lf 1098956382188765198) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 135255500439656) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801187861) (lf 1116987273641484332) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 1125988427059118094) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 891797393312530452) (lf 14564368585) (lf 14564368585)) (lf 3260675)) (node (node (lf 1286173) (lf 9297969740255699828752) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 1099005863232700520) (lf 581699) (lf 581699)) (node (lf 14967070935) (lf 127553416003606) (lf 14967070935) (lf 14967070935)) (lf 3359023)) (node (node (lf 1035923583082487942) (lf 8043564128240474112028) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119860593524939) (lf 9076897037348888281096) (lf 119860593524939) (lf 119860593524939)) (node (lf 7315742795) (lf 9002758795676143108132) (lf 7315742795) (lf 7315742795)) (lf 3342697)))) (node (node (node (node (lf 1122437) (lf 3277175) (lf 1122437) (lf 1122437)) (node (lf 128104984289445) (lf 9298140883638609985564) (lf 128104984289445) (lf 128104984289445)) (node (lf 12322848423588720590862) (lf 9224065668171392303116) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1892527) (lf 9224317882944665042980) (lf 1892527) (lf 1892527))) (node (node (lf 25840603766799) (lf 711654505380560924) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299813) (lf 9150539936938691559502) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269854716114) (lf 9002749776382260445198) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641238745) (lf 9003056051943247773766) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7896026202252887867526) (lf 927841584031490102) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 891801247240732698) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 16778215444) (lf 121510733439131) (lf 121510733439131)) (lf 3162383)) (node (node (lf 87421577519247) (lf 7822131139562495524888) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393167559) (lf 747672307484491784) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 9003056025554968707094) (lf 1712289) (lf 1712289)) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723173) (lf 7896026205547059920926) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972559) (lf 9396125708) (lf 14966972559) (lf 14966972559)) (node (lf 16846315731) (lf 9002920926362240368678) (lf 16846315731) (lf 16846315731))) (node (node (lf 783713206245908614) (lf 837756396606275614) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11437512784544570728470) (lf 909801896485855240) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 122609976631495) (lf 7453376396575170412558) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 1108000964973789266) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576584) (lf 1117004865827602499) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 1125991177113255974) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 1126015363751493652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375385)) (node (node (lf 1319057) (lf 8043618169236979400728) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 91268592222216) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 9076545766473557393434) (lf 16577798375) (lf 16577798375)) (lf 3342675))) (node (node (node (lf 7379454317793297612932) (lf 783705503086960656) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450159) (lf 8043744273325080887326) (lf 1450159) (lf 1450159)) (node (lf 14027432081) (lf 9076842996352382992396) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461525) (lf 127556905664586) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6493974569610265067656) (lf 1080956277062393896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 725164211931660302) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 9224317870850037137422) (lf 5973401673) (lf 5973401673)) (lf 2056439)) (node (node (lf 102814874558611) (lf 7895891089861657165840) (lf 102814874558611) (lf 102814874558611)) (node (lf 96718788214909369626001440) (lf 945864784204152902) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 9002749780780306956310) (lf 14832803997) (lf 14832803997)) (lf 3309861)) (node (node (lf 1026919682631049348) (lf 8855148809891132719132) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979623499) (lf 891787500258377736) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404873) (lf 945840591391571994) (lf 132506789404873) (lf 132506789404873)) (lf 3514795))) (node (node (node (lf 9887652997286160605194) (lf 702645109250031640) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288670225) (lf 7822347327737772490804) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954121427) (lf 82472901722126) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577880247) (lf 16778215532) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243039680132513813) (lf 927837185984806947) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 67624059232283) (lf 91270269943828) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564270233) (lf 11006148628) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 33537051025421) (lf 8043618164838932889616) (lf 33537051025421) (lf 33537051025421)) (node (lf 15369609417) (lf 137449758998636) (lf 15369609417) (lf 15369609417)) (node (lf 14967038159) (lf 137449020801046) (lf 14967038159) (lf 14967038159)) (lf 3359035)) (node (node (lf 26940786663461) (lf 8043600157037493141532) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 7305550241306580729868) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 111061680865316) (lf 62129722712141) (lf 62129722712141)) (lf 3260781)))) (node (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 8043537107742221467678) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448519) (lf 91268860657676) (lf 14027448519) (lf 14027448519)) (node (lf 62129722695761) (lf 115459861659686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43432789794827) (lf 810733699330375708) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702859460773) (lf 10805583892) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641470535) (lf 8560036925811680657422) (lf 52232641470535) (lf 52232641470535)) (node (lf 1121530463204868280) (lf 9002956974950468698186) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 13745439023113) (lf 1135007169977540662) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 1098966830100152346) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 1098987168514752532) (lf 138003676356819) (lf 138003676356819)) (lf 3440913)) (node (node (lf 8191075032088930599054) (lf 6715371531134182948888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118210990497927) (lf 1044909887320129544) (lf 118210990497927) (lf 118210990497927)) (node (lf 194620672196642) (lf 9224470997635414523926) (lf 194620672196642) (lf 194620672196642)) (lf 3244363))) (node (node (node (lf 1188972293469110281) (lf 3539325) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879686285) (lf 7527109338470707314718) (lf 11879686285) (lf 11879686285)) (node (lf 5436465225) (lf 7453376395475658784780) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 9224416963235979001894) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354310790) (lf 963857187447529502) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802505322663) (lf 725157614727577612) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 9002902898769591320590) (lf 118211661586583) (lf 118211661586583)) (lf 68727732019293)) (node (node (lf 32437673631771) (lf 1135020364117164099) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 13556596769) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 84672461881366) (lf 8389369947) (lf 8389369947)) (lf 3522841)) (node (node (lf 29140078370853) (lf 8043744270026546003992) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 9076545756577952743432) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892551) (lf 127553684439066) (lf 1892551) (lf 1892551)) (lf 3359063))) (node (node (node (lf 1812045835) (lf 918813493921603600) (lf 1812045835) (lf 1812045835)) (node (lf 1433767) (lf 7822230227550390878248) (lf 1433767) (lf 1433767)) (node (lf 1728595) (lf 675618010907705358) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 137452510462026) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7674638256168252833928) (lf 783720897659125804) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 10805690382) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 747680004065902612) (lf 5973385241) (lf 5973385241)) (lf 1056893)) (node (node (lf 120407194820755) (lf 6862891436130552741904) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564833) (lf 945866977925742625) (lf 1564833) (lf 1564833)) (node (lf 9298154428528259072156) (lf 7453232285785140805654) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3227943)) (node (node (lf 1324087979945549858) (lf 6862945485923151052828) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829174300683) (lf 9002920909869565952008) (lf 58829174300683) (lf 58829174300683)) (node (lf 136904835670185) (lf 9224416956638909235226) (lf 136904835670185) (lf 136904835670185)) (lf 3228003))) (node (node (node (lf 95117487743109) (lf 774702703288090648) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702697) (lf 8043618185729653817398) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954113170) (lf 9224047654872394416142) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9150697582724241866934) (lf 7748542346939895201862) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47832447000599) (lf 1116988373153112110) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845873339) (lf 725164212468531222) (lf 16845873339) (lf 16845873339)) (node (lf 51133398278171) (lf 11140382740) (lf 51133398278171) (lf 51133398278171)) (lf 3547567)) (node (node (lf 121506572230797) (lf 6198808653873847435288) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867525) (lf 9224002615577585745928) (lf 14295867525) (lf 14295867525)) (node (lf 14966972575) (lf 7748542320551616135190) (lf 14966972575) (lf 14966972575)) (lf 3440961)) (node (node (lf 57727112241161) (lf 7896044218846057807900) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285802504266) (lf 9224011624975863758860) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930605) (lf 134151425392676) (lf 68727060930605) (lf 68727060930605)) (lf 3457393))))) (node (node (node (node (node (lf 141841429446666) (lf 3277173) (lf 141841429446666) (lf 141841429446666)) (node (lf 92919941079177) (lf 8043681221830785957916) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 909804095509004300) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429734148749316948012) (lf 8560181053094384680996) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 112710479093893) (lf 837753098071392280) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686381) (lf 8043699252721969889338) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230484) (lf 693632415188598798) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528306077753) (lf 9224281872839343685702) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1252047979033116695) (lf 954862082686738484) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548349) (lf 88520753250326) (lf 1548349) (lf 1548349)) (node (lf 50033349713947) (lf 13288128532) (lf 50033349713947) (lf 50033349713947)) (lf 3326217)) (node (node (lf 17044242358287) (lf 8043483061248158040088) (lf 17044242358287) (lf 17044242358287)) (node (lf 125358554284164) (lf 7748272096877392019464) (lf 125358554284164) (lf 125358554284164)) (node (lf 1827025) (lf 9224281846451064619030) (lf 1827025) (lf 1827025)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 8043564129339985739806) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113813078204559) (lf 747674511205515276) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174948529) (lf 137450094542886) (lf 16174948529) (lf 16174948529))) (node (node (lf 9961593105863934074890) (lf 1080949679992627228) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134153036538020) (lf 725162012505718792) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426780905495) (lf 111060204470286) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946297033705294348346) (lf 9076843030437243453514) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 101715094462601) (lf 1080973869248479299) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 1098968479837356068) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 1098989367538040852) (lf 120410684874907) (lf 120410684874907)) (lf 3277077)) (node (node (lf 270367) (lf 8043564126041450856472) (lf 270367) (lf 270367)) (node (lf 1035945575462789254) (lf 7305604282303086018568) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443580645) (lf 9002749782979330211866) (lf 16443580645) (lf 16443580645)) (lf 3359055))) (node (node (node (lf 110512261111943) (lf 702640711203520528) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 8855274911780210950174) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 7748542315054057996300) (lf 7583965201) (lf 7583965201)) (node (lf 1675405039931916340) (lf 115462009143366) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907429036952849072136) (lf 774711499381112872) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107986675685179542) (lf 10805673996) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061571270) (lf 9002920913168100835342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672121417788)) (node (node (lf 50029859659787) (lf 1117010363385823299) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564855) (lf 14093918290) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 6125057705276382412822) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 99517413531813) (lf 6715326497336932417564) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143177) (lf 127552476479496) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 7453376403172240179226) (lf 1908841) (lf 1908841)) (lf 3539291))) (node (node (node (lf 1155085) (lf 1080943082922598416) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9297969755648862617644) (lf 12819226791) (lf 12819226791)) (node (lf 120410953392339) (lf 909805195020632078) (lf 120410953392339) (lf 120410953392339)) (node (lf 205616728432726) (lf 137453047332946) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 29139004497941) (lf 927836086473351212) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 88520216379406) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 1125982378402168852) (lf 14564384969) (lf 14564384969)) (lf 3219847)) (node (node (lf 981886983952629915) (lf 8043492064049366286352) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515681) (lf 1107996569813041226) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 108861718052886) (lf 6376054863) (lf 6376054863)) (lf 3457321)) (node (node (lf 127005875314855) (lf 8043555121041219354652) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233316286277107722) (lf 9224317867551502254088) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9150666052579047833768) (lf 7748380198661611896868) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211625)))) (node (node (node (node (lf 9798992004) (lf 3211639) (lf 9798992004) (lf 9798992004)) (node (lf 128105521160359) (lf 8043744272225569259548) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 675616917167456268) (lf 1695823) (lf 1695823)) (node (lf 1974447) (lf 9002920925262728740900) (lf 1974447) (lf 1974447))) (node (node (lf 918828891648401540) (lf 1080947480969371672) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 8855419042361449857082) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 90169483231246) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554793) (lf 9076743949046417866822) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6715326495144419672198) (lf 837769590745808950) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389107771) (lf 738678859909857306) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 884756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260685)) (node (node (lf 52228882915343) (lf 6715326495137909162008) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468216364308684866) (lf 675614712372822024) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1810593) (lf 9076743922658138800150) (lf 1810593) (lf 1810593)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 3244411) (lf 13356032135) (lf 13356032135)) (node (lf 1523884) (lf 8043591150937750011934) (lf 1523884) (lf 1523884)) (node (lf 14966972615) (lf 111060070252556) (lf 14966972615) (lf 14966972615)) (node (lf 16443662547) (lf 7748542329347709157414) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911367) (lf 783713199668355102) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638307581975) (lf 9127075848) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 134149948997646) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 9224480033421971603530) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302635278472) (lf 963882476215304227) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341815) (lf 11141128230) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 115455969345556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277079)) (node (node (lf 1319071) (lf 7896026202248525037592) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 90169080578056) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 7748380193164053757978) (lf 16443547813) (lf 16443547813)) (lf 3227987))) (node (node (node (lf 6198790635083801870468) (lf 756683906732064784) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11142112670088899641358) (lf 8043699237328807100446) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448465) (lf 9002956940865608237068) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 135253218738246) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059465) (lf 927833887450095656) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655849) (lf 1107974028415385612) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061472918) (lf 945833994321805326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139105000128700)) (node (node (lf 10404368998033204142090) (lf 5829855753602429288464) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516153) (lf 16510099574) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 7748371183765775745046) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 1026919682631073957) (lf 7822131141761518780444) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1663051) (lf 137448081276936) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 8560199061995336056858) (lf 66527500509225) (lf 66527500509225)) (lf 3440993))) (node (node (node (lf 42333143965709) (lf 1134986279256350736) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288703017) (lf 7896026217641687826484) (lf 3288703017) (lf 3288703017)) (node (lf 120410819158163) (lf 1107963581577723918) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130775) (lf 137454523727976) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243022086335823893) (lf 1135001672419401772) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622809) (lf 88520752545812) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 909811792090447892) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 15944730714125) (lf 7379517363785671557136) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 1126027460996972648) (lf 614467) (lf 614467)) (node (lf 14967070927) (lf 10067214358) (lf 14967070927) (lf 14967070927)) (lf 3506479)) (node (node (lf 1035927981128999046) (lf 8043591149838238384156) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13826097355) (lf 5682236762817187397644) (lf 13826097355) (lf 13826097355)) (node (lf 8255266891) (lf 9076545771971115532324) (lf 8255266891) (lf 8255266891)) (lf 3457387)))) (node (node (node (node (lf 11074117765) (lf 3309943) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 6715371534432717832222) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300615) (lf 6125057699778824273932) (lf 114912858300615) (lf 114912858300615)) (node (lf 1695919) (lf 1125990074984267812) (lf 1695919) (lf 1695919))) (node (node (lf 43432789811215) (lf 711654507528044572) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987297813) (lf 9298113889528636407886) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 91268994875406) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933528) (lf 9224416980828165046342) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7896026205551489900678) (lf 954863182198366262) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107757) (lf 909815645750247450) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 909835981346619412) (lf 138003542139083) (lf 138003542139083)) (lf 3211535)) (node (node (lf 122606218076303) (lf 7895918115857467949080) (lf 122606218076303) (lf 122606218076303)) (node (lf 127007486189767) (lf 9126969352) (lf 127007486189767) (lf 127007486189767)) (node (lf 999920078052524192) (lf 9224416954439885979670) (lf 999920078052524192) (lf 999920078052524192)) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 8043600158137004769310) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 134149814779916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1126035163149394130) (lf 945847188461338662) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 927828394321764486) (lf 918821190502735902) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101717107859607) (lf 909815644542287880) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068499) (lf 7748524301755060109326) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732084845) (lf 1126015363751706706) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972878685320454280) (lf 1135019264605519939) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 13288128545) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 127550597431316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424537)) (node (node (lf 303139) (lf 7822347312344609701912) (lf 303139) (lf 303139)) (node (lf 14564270279) (lf 7453232278088559411208) (lf 14564270279) (lf 14564270279)) (node (lf 15638257863) (lf 108861986488346) (lf 15638257863) (lf 15638257863)) (lf 3391829))) (node (node (node (lf 7379454317793767399558) (lf 783705504496336912) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702695) (lf 8855419026968287068190) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 9224416948942327840780) (lf 16174948553) (lf 16174948553)) (node (lf 139104664461493) (lf 13556875338) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7674566190327676371080) (lf 1116985074618007587) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 738678859104550926) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 9076842997451894620174) (lf 5973401625) (lf 5973401625)) (lf 2056415)) (node (node (lf 120407060603027) (lf 8043465042451602014224) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564861) (lf 108862456561734) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 9076536757075279380502) (lf 16980353229) (lf 16980353229)) (lf 3326245)) (node (node (lf 1368103) (lf 9150296715071022415900) (lf 1368103) (lf 1368103)) (node (lf 58829040082955) (lf 7748542312855034740744) (lf 58829040082955) (lf 58829040082955)) (node (lf 136905372803273) (lf 9002956948562189631514) (lf 136905372803273) (lf 136905372803273)) (lf 3539297))) (node (node (node (lf 9887797112474236461066) (lf 711652306357305368) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7583703081) (lf 9150512901047276126260) (lf 7583703081) (lf 7583703081)) (node (lf 981902380739747986) (lf 7453160223793056235534) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 135805995245751) (lf 135256305746036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237015) (lf 954858784151855150) (lf 1237015) (lf 1237015)) (node (lf 67624193450011) (lf 1318932) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 909817289648668692) (lf 16711884953) (lf 16711884953)) (lf 3449251)) (node (node (lf 51129237069837) (lf 8043708236831480463376) (lf 51129237069837) (lf 51129237069837)) (node (lf 13758963845) (lf 6124949611188743929864) (lf 13758963845) (lf 13758963845)) (node (lf 1827031) (lf 7453376400973216923670) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 31338833174565) (lf 7379535384781250838556) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921869) (lf 7453124193896525578252) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792478797) (lf 115459727441956) (lf 68726792478797) (lf 68726792478797)) (lf 3309933)))) (node (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 6862963501421172195358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858267791) (lf 7305658327697637818380) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132188794928) (lf 127554489745446) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 43433863536651) (lf 819740898585133084) (lf 43433863536651) (lf 43433863536651)) (node (lf 103366442524836) (lf 137449759055994) (lf 103366442524836) (lf 103366442524836)) (node (lf 65426781003847) (lf 747675610717143054) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 9076743951245441122378) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301653) (lf 954865381221621818) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107357) (lf 1107974029354909722) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 1126008766681628692) (lf 122610245066907) (lf 122610245066907)) (lf 3457297)) (node (node (lf 8191210140627843104918) (lf 7895963151853741735960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118211393151111) (lf 82472499068936) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892581) (lf 6125057707475405668378) (lf 1892581) (lf 1892581)) (lf 3260747))) (node (node (node (lf 1188989886728896521) (lf 3383707) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992677) (lf 7600896314765679738910) (lf 12684992677) (lf 12684992677)) (node (lf 5436465169) (lf 7748524300655548481548) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 1107976775717978150) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 981871586225446942) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 88520081440780) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 9224263827654508593166) (lf 135804116164759) (lf 135804116164759)) (lf 68727732019261)) (node (node (lf 50029859676187) (lf 1080980466318344259) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 13557309514) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 7748326147769501958166) (lf 6241869853) (lf 6241869853)) (lf 3244315)) (node (node (lf 10773132750418941878306) (lf 6198817663272125448220) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 128107668906183) (lf 9224119709167897591816) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892519) (lf 10335649818) (lf 1892519) (lf 1892519)) (lf 3424599))) (node (node (node (lf 5033271307) (lf 954842291477438480) (lf 5033271307) (lf 5033271307)) (node (lf 12819226767) (lf 7379517376979811090472) (lf 12819226767) (lf 12819226767)) (node (lf 12470404365078758056002) (lf 738668406630416398) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9150688575524852891828) (lf 127557442535506) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10403111059) (lf 810742495423397932) (lf 10403111059) (lf 10403111059)) (node (lf 12416639145) (lf 891801246435426318) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 10066509844) (lf 8120901705) (lf 8120901705)) (lf 1056889)) (node (node (lf 120409073901723) (lf 8043483056850111528976) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548473) (lf 945866983227408458) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 8560036930209727168534) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 1324087980348203042) (lf 7379454319987958022172) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829979607051) (lf 9076707886164538376200) (lf 58829979607051) (lf 58829979607051)) (node (lf 9150666052579048063176) (lf 9076897047244492931098) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260771))) (node (node (node (lf 95118293082253) (lf 783709901133471768) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702673) (lf 8043681236124437119030) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 6125012664882062114830) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8560199086184591867974) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 1135002771931029550) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325083) (lf 738678859641421846) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978123) (lf 891803990382395412) (lf 67626206978123) (lf 67626206978123)) (lf 3178761)) (node (node (lf 990879889489084556) (lf 6346382606463792283672) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369609349) (lf 639585915219591176) (lf 15369609349) (lf 15369609349)) (node (lf 1826975) (lf 8560199059796312801302) (lf 1826975) (lf 1826975)) (lf 3473729)) (node (node (lf 57727112224777) (lf 8043618171436002656284) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432139) (lf 693631310173995020) (lf 14027432139) (lf 14027432139)) (node (lf 62129722466349) (lf 135250937036836) (lf 62129722466349) (lf 62129722466349)) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 8043699236229295472668) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432077) (lf 6124994649384040972300) (lf 14027432077) (lf 14027432077)) (node (lf 13429788191944845393964) (lf 7748542328248197529636) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 112711552966797) (lf 900803493190197272) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653521) (lf 8043708259921224646714) (lf 11879653521) (lf 11879653521)) (node (lf 14564368595) (lf 9076491716680959082510) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445950812216) (lf 8560235114981610897478) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118207768879251) (lf 1080962874132160564) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124085) (lf 1098966829831716886) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 13556596756) (lf 67626072694811) (lf 67626072694811)) (lf 3178765)) (node (node (lf 34636696870935) (lf 6198817661073102192664) (lf 34636696870935) (lf 34636696870935)) (node (lf 125358554316932) (lf 8559928836122088685576) (lf 125358554316932) (lf 125358554316932)) (node (lf 1826977) (lf 8560235088593331830806) (lf 1826977) (lf 1826977)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 3162491) (lf 13355835527) (lf 13355835527)) (node (lf 12550791341) (lf 6715425577628246376478) (lf 12550791341) (lf 12550791341)) (node (lf 14966972619) (lf 9076545758776975998988) (lf 14966972619) (lf 14966972619)) (node (lf 132506722107568) (lf 7453376409769309945894) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 9961593105864873598986) (lf 1116978477548462108) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1098981675520925860) (lf 725164211529007112) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151126) (lf 115458251046926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1702428286225432634) (lf 9224416983027188301898) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 119307280507017) (lf 1117002666804314179) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 1107975679092113444) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 1107996566926999572) (lf 138003407855771) (lf 138003407855771)) (lf 3293461)) (node (node (lf 270365) (lf 6715425574329711493144) (lf 270365) (lf 270365)) (node (lf 1035945575865442438) (lf 7453178234893030866952) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908965) (lf 9076536759274302636058) (lf 1908965) (lf 1908965)) (lf 3490127))) (node (node (node (lf 110510650499205) (lf 711647908310794256) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189316623) (lf 9150422816960100646942) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 8560199054298754662412) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 127556637229126) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907429036952849055752) (lf 783718698635870248) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 891801246301208588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9076707889463073259534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105067245789)) (node (node (lf 50031738740763) (lf 1117024657037197379) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 15570575464) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 90170020102166) (lf 14832853205) (lf 14832853205)) (lf 3359007)) (node (node (lf 125905692598437) (lf 6862900449926877265948) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270217) (lf 9127690248) (lf 14564270217) (lf 14564270217)) (node (lf 66528037642313) (lf 7748524308352129875994) (lf 66528037642313) (lf 66528037642313)) (lf 3318163))) (node (node (node (lf 15944059559947) (lf 1080943082922860560) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745419407) (lf 8043618180232095678508) (lf 11745419407) (lf 11745419407)) (node (lf 133605092925651) (lf 1044913185855012878) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684412239320891446) (lf 15570141288) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46731190542357) (lf 954857684640227372) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 1098966829294845966) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 738675003700232212) (lf 16711885015) (lf 16711885015)) (lf 3227907)) (node (node (lf 981886983818403986) (lf 6715371526736136437776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1450145) (lf 1126010968322555978) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 111060741341206) (lf 6376054815) (lf 6376054815)) (lf 3506473)) (node (node (lf 819750800968704134) (lf 6715398554930970476572) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99740291233317385788735498) (lf 9076842994153359736840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052578913616040) (lf 8560036937906308562980) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260777)))) (node (node (node (node (lf 9463472261) (lf 3228023) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 8855419025868775440412) (lf 128104447402121) (lf 128104447402121)) (node (lf 43435743043599) (lf 6125012663782550487052) (lf 43435743043599) (lf 43435743043599)) (node (lf 16174932143) (lf 9076707901557701165092) (lf 16174932143) (lf 16174932143))) (node (node (lf 918828892453707908) (lf 1116976278525206552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339638464533) (lf 9150566947541339553850) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449557) (lf 7305649321597894688782) (lf 16443449557) (lf 16443449557)) (node (lf 136905775456473) (lf 9224317901636362715206) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7895918115861830975622) (lf 918834384642424867) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 747686059164614682) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439179) (lf 16375513108) (lf 121510733439179) (lf 121510733439179)) (lf 3293453)) (node (node (lf 52231030431771) (lf 6862900447727854010392) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762355195970) (lf 693629111150739464) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1777873) (lf 9224317875248083648534) (lf 1777873) (lf 1777873)) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 3277179) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1523886) (lf 9297969747952281223198) (lf 1523886) (lf 1523886)) (node (lf 122609439662223) (lf 115458116829196) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846348531) (lf 8560199068592405823526) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198697607) (lf 783713201077731358) (lf 113811198697607) (lf 113811198697607)) (node (lf 65425170161687) (lf 10805641224) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804250415303) (lf 135249460641806) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 1044950569519480914) (lf 16846119099) (lf 16846119099))) (node (node (lf 972865490711134344) (lf 1080976068271767619) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341807) (lf 909818394999078950) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 1098993765584617492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293463)) (node (node (lf 1319069) (lf 8043600154838469885976) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485877768) (lf 7453223270889304653832) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876133) (lf 8560036932408750424090) (lf 1876133) (lf 1876133)) (lf 3277139))) (node (node (node (lf 7379382255801213173892) (lf 774698303698001936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702695) (lf 8043708244528061857822) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 9224317869750525509644) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 137452242026566) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 97316510998665) (lf 954855485616971816) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 88520215658510) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 9002956941965119864846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104999932092)) (node (node (lf 10404369013426366930954) (lf 6420151563962208682000) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516145) (lf 16778535034) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 8560027923010472411158) (lf 14832804045) (lf 14832804045)) (lf 3227941)) (node (node (lf 1026915284316102788) (lf 7895918118056491204636) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 50033081294923) (lf 7453376393276635529224) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551554600) (lf 9002920919765170602010) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3473761))) (node (node (node (lf 42334217707533) (lf 1134986279256612880) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288702993) (lf 9297978767246163886132) (lf 3288702993) (lf 3288702993)) (node (lf 133605361377491) (lf 1125977980355641358) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 16375513196) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243039678521868309) (lf 810743594935025710) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9150418326558640242840) (lf 88521021014036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 84669643309076) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 33537051025429) (lf 7896026197850478526480) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 134151224066156) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 134150485868566) (lf 1827035) (lf 1827035)) (lf 3424565)) (node (node (lf 1035927981531652230) (lf 6863008536317934354460) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14631403723) (lf 6124958620587021942796) (lf 14631403723) (lf 14631403723)) (node (lf 1630370142566047818) (lf 9224119724561060380708) (lf 1630370142566047818) (lf 1630370142566047818)) (lf 3178861)))) (node (node (node (node (lf 1155205) (lf 3342711) (lf 1155205) (lf 1155205)) (node (lf 128105521160357) (lf 6862945487022662680606) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448523) (lf 90169349013516) (lf 14027448523) (lf 14027448523)) (node (lf 131956832059566) (lf 108862791794726) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 43433863553039) (lf 774704902311346204) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 9298276019115222040654) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 7305658328797149446158) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521802424) (lf 8560235117180634153034) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7896026205551422750854) (lf 981884780365242422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 945844442769276954) (lf 8389107741) (lf 8389107741)) (node (lf 121510733373595) (lf 945864778902454292) (lf 121510733373595) (lf 121510733373595)) (lf 3244303)) (node (node (lf 105014031999119) (lf 8043492068447412797464) (lf 105014031999119) (lf 105014031999119)) (node (lf 113812943986823) (lf 891787497707831304) (lf 113812943986823) (lf 113812943986823)) (node (lf 876611) (lf 1098960780235997206) (lf 876611) (lf 876611)) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532865974057410572) (lf 9150404802561591132190) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1712209) (lf 135249326424076) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1044926380263669798) (lf 2007157) (lf 2007157))) (node (node (lf 927837190414786694) (lf 927828389891956766) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135802102669479) (lf 909801900177178632) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631447) (lf 8560181040999756775438) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732084829) (lf 9224471030620763357266) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269787) (lf 981897974504865827) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 13288874054) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 135247849947156) (lf 1810525) (lf 1810525)) (lf 3473689)) (node (node (lf 319523) (lf 7896134288639582126104) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 7748380183268449107976) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 111061009776666) (lf 15638257831) (lf 15638257831)) (lf 3424597))) (node (node (node (lf 7379454317793767399556) (lf 810727102260609040) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819226791) (lf 9150566932148176764958) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 1125976880844734476) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 134153975529546) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252850316) (lf 1116985074618228776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 747686058359308302) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 1125977980356362254) (lf 5973385289) (lf 5973385289)) (lf 2056383)) (node (node (lf 120409073885339) (lf 5829873768000938803216) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 1107994370789785670) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 9224110709665224228886) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 10846928735012546469922) (lf 9297870667660967264284) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 58829979639883) (lf 8560199052099731406856) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803241) (lf 9076743924857162055706) (lf 136905372803241) (lf 136905372803241)) (lf 3162467))) (node (node (node (lf 9887797121270329483274) (lf 711652308504789016) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703057) (lf 9298086853637220974644) (lf 7583703057) (lf 7583703057)) (node (lf 1089988771796639890) (lf 7748308128972945932302) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577781975) (lf 137455329034356) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650343447) (lf 963865983540641827) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414197357364871227) (lf 108862456250388) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1794139) (lf 1044925280483049492) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 9298122862643030704144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369674953) (lf 76974940848136) (lf 15369674953) (lf 15369674953)) (node (lf 14967038111) (lf 7748524306153106620438) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 22542605918217) (lf 7600896313666168111132) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625469003) (lf 7748272099076415275020) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792478765) (lf 127554355527716) (lf 68726792478765) (lf 68726792478765)) (lf 3285391)))) (node (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 8043555122140730982430) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448463) (lf 7453232280287582666764) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161131920359472) (lf 11140956198) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 43433863667727) (lf 837755297094647836) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 725156514947497992) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 9076545759876487626766) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732002907) (lf 9224317903835385970762) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 84628054252200188107210772) (lf 1116994970222878778) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 747687708901818404) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 945866977925742612) (lf 138003676356811) (lf 138003676356811)) (lf 3490065)) (node (node (lf 8191210140627843104910) (lf 6641602569237720039448) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035945575865450695) (lf 7748308125674411048968) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1990885) (lf 90170288537626) (lf 1990885) (lf 1990885)) (lf 3293515))) (node (node (node (lf 1188989886728962057) (lf 684626310546522128) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11611185293) (lf 7822257243650597011486) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 8560181039900245147660) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1125991174495895590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 981871586225709086) (lf 9346855575561) (lf 9346855575561)) (node (lf 855785096552431766) (lf 725162012774154252) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804653068487) (lf 7748542316153569624078) (lf 135804653068487) (lf 135804653068487)) (lf 68727329366077)) (node (node (lf 32437539397643) (lf 1117009263874179139) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564859) (lf 13557047370) (lf 1564859) (lf 1564859)) (node (lf 8389369941) (lf 693636813235109910) (lf 8389369941) (lf 8389369941)) (lf 3277083)) (node (node (lf 1315075283132653602) (lf 6346391615862070296604) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 128106595147913) (lf 108860778528776) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 134150754304026) (lf 16577781959) (lf 16577781959)) (lf 3539287))) (node (node (node (lf 1812062219) (lf 963849490866135056) (lf 1812062219) (lf 1812062219)) (node (lf 1564847) (lf 7896026211044618059816) (lf 1564847) (lf 1564847)) (node (lf 1522263958689046594) (lf 747675606019375118) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9298262528114529304756) (lf 14093746258) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161207443) (lf 837764093187670060) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 909815644944941070) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 909809593067159572) (lf 5973286937) (lf 5973286937)) (lf 1056881)) (node (node (lf 120409073868947) (lf 6715326490739862650896) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548465) (lf 945866981079924810) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 747680008763654166) (lf 6376087639) (lf 6376087639)) (lf 3309863)) (node (node (lf 100617059377319) (lf 8043537106642709839900) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385855918146) (lf 9224281838754483224584) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9150666052579048063144) (lf 91270471270436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309923))) (node (node (node (lf 112710479126669) (lf 783709902542848024) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 8043744286519220420662) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158293) (lf 84671925010446) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 909835983628353606) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1252030385236410391) (lf 819754092724666420) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16845889723) (lf 747686058896179222) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978075) (lf 945847186716147732) (lf 67626206978075) (lf 67626206978075)) (lf 3211529)) (node (node (lf 990895282853224602) (lf 6715317487938654404632) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 125358554317000) (lf 6124958618387998687240) (lf 125358554317000) (lf 125358554317000)) (node (lf 106390194915959185433296928) (lf 909809595349286934) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506497)) (node (node (lf 89464347826477860678565896) (lf 8855274910680699322396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912724082829) (lf 747674506507747340) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 137449960325156) (lf 68726792233005) (lf 68726792233005)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p32105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352069c1b301a503660d980d881af06cc06b417d835e05f20d0c1ad034106760d6819c826b06c409a412f836204ba098c1b10261066e0d6819a833f06b40cf47d183663f3a3b1c81f0ec51e061a9857f0fa21e023bbc77706a51e0e1a987830f013ff62dd8431004e0e9a7fdc0c901193bae0db8eea9dff0dac24e8efe9df7018477d476186d61d823b5c83d0ed53fe620182429fef3b043a64761836e1d827fac24304553fce178823104593fc612c802501753bfe2818efe9e5f0fc40ae80ba8f3f3cbc3cf4fef84b200940f74ec5860208ba33ac10d0cea043a1c6cec507193fb62d385a28e331dd438c474b836a1d2a7f5c4a5072128ce519809512dd015e02f80569fd3007c7824fe78cfe199a7f2c52507e13f8e06f81169fc30dac1c886670f16204e3fb8812838706d40e1482f8fee20ba3c3c82b0f0e3da61b5838c80f701ec121474b8386166c7b4874a9fbf03842954fdd8032073a7edc0630dd53f660b680729fab008c7ea4fd78d4e3c942314fd581ba064c08b4fd381ba064c0b44ec786d63b1a3acc75903b53c76011819301751f863f0859a9dab006c78249698b3a005c1c147db8fb63b523cac5e90e2f06dc78e46e7814e259404f8968814f025404b8a2480af061405380050dce1c5a02ac057000e015239dc1a701ce0b54091465382460ebc3ca873a8c93192432985a29fa30c9c0c041338506035a021c04302653f3e22c828b01b13f3619586ce9347111c4d14fcb889e15242ca461f8dbe187a7e4c45701ad06060d781809f8f0c5c3624fa58c5e3e92390c0130b4e1c827e2c5810b0a102a7e1c4e50ae611242ca4fc1804602ca7c0c57f1f0206422a1c1ab00da150c0bc4fbf834e0c4c03581789f7b0a546824f15800a3c540a5471d85b213842bf871d023d3eee27481309f73008c7b847618ec2076a7dbc40b07013ed612c822e9f130edc7c44fb385ae07fa7d8c40301151e563c187948e3f1f4c38f4faf84ee11140614fad88d200327d5c00f00193ea6118808e9f4f18a42d28fa58b66168a7d1c4bb021d3e863148f969f3f004c1dc83828e8b1f4c3a24f9d8772014a7cdc6290b453e6631585bb1f2f16ac2d14f9588460fb27c9c0df0c5a3aea7c8c3b900a13e3e21583ec9f1b16bc1c247658ffa1d9239ac81f0e691dee3bd83529f17057c1f84f898b4e17727c3c1a90246031c7c2c735103e1c6a3b8c83d0ee11ce63e987389f070c5c0bc4f818e8e1f2238ec735103e1f3237bc6f70e391d1e41e8746901b20ac40647fb8b5a0742390c3c907051bee37d87208faf1f5c2cd45e78dee1fea2f2c5e70b3a17927bfc8210f271ff43c94f7d802a00327bdc0111d913de60dc82a69eef169c0098219039d3dd606e8f189ee708fc0464f7181ba00327b7c62d0b4520d612d81ee906720d44194f6d8df61cea7b5c74310353da641487d68f5f0db403083e28dd700143d787f70dd53d9e2dd83a69e23064c0b146fd90521bf23b0c7611e220e3a7b2c4bb074d3d8e01583a69ec303840064f5f852a070a7aec5790b293d6e14081c5043505fe0d7817e9eb306bc2a68f529eaf3d342964989812e02544c44f558c56168a7a9c56d0b293d3e224856d1e9e20742ca83e91ea313ac1c3445588aa189a7a7c5470a920e1a4d1c3e9086926464c8809313451de63bc8352903b112440e85949e9b11d423b86330a613d2e1f4840a9e930714112481d876a10d23e8c6fb0fa91bd637a881c8f6b20d43da46f98df21f442bf47698ed21ff441b4f4787d214b2395c82b0e55384e70985051c211cf6408873c9e8b169c1c24f4388b6038a7a0c5db0d353cfe2ed86588edf207c3b74f3d8c5e168a79dc1c506420a7a79cc5b70b4504b60d8812c9e6f06b40d889869e6b16f42d14f33836204ca798c79b0f593cbe3e388309e5b16ec2d14f2b8b72168a3adc75b1e53204438b4773907a1dca3a1c8350e853c9e36f861f06a61fec3fe877c9e4b1eb4416c81110593c8e1db839e9e4308fc0444f1f8b5a168a3ddc83d0f751e9641e87a48fdf20a43f74f1d8eb207623ecc7d90b353c6e3ae872d8fee1cb278cc01d1e091e363e3878c9e2f3b8c3ab4f158dce1cf2789c18302a11bce37987609e231bcc3c746e58dca0dac3c383909e1f0dbc77f471590561c52786c4bb0056045a77dc36b081e3bea785c36b1e1306dc7624f078dd60012782c01300193c061b78f009e07037c0064f01893a3bfe1c884631dfb1e1c41587aa9df717ac75f479b90221e6a370c6e100091d5637987549df3005c201838688c30dbc2304ef780b63b2a767c0051d9e070a391c8290e453bd602d816d029d3bce00e800c8f631f1c3d84ef186de18fc3eec59b08c21f74777c7f70f5d3bb61db85dc8eb3166c3ac882b0fb13bae0fc81da9dd3005c0064ee782da03ca772c7dd0b353b8e414874a8e0f20a43834ee186da17ac37446e790221b9a76fc0c9003602da75fcebf07cd3b763e3879e9db7009c00646e987ca1e6c3748ed98dce001275fcebf0f353b5e76087989dab0db42cd4ec39d861d62377c59b0fbe1bb637786ed00093b4e011800c9da30014767c74b10521b82766c063046a0fe4765c16d00f13b2600d800c9d8f0e44762c7871d871b94371c6e300093b0641587869d7f1ba475ec7db0b353aee25d847a9d7320ac3ac41dd836e077222ec36f08b9) (ReplayFast.packedGroup 6 0x281e5038a4d02762a1250ec0e10a4e058a4dfc9bf143e050c50e51358192013a899c3010459409e3e7880d0ba2409c3334759836e1d62898c1fb03b143ee1f3840d21f60e9a897c00f1ec144b650a8a5f01f2266a895c3a91ed144a626182c0a24f2a4409d8a12a24b1c540524ffb801e3fea891cee30381448603183e6a23f1bd43bf511d8faa180a86cc02d03d9235646a90d8a237172c0df5119848a08aa88bc183048a02ea88ac02903d5444e1b586eea223006c7b0510f9dc6070a886c01f0019442e29283ee9463290451880fb131d442620183eca20f17ac3ed46bf8d7e1e023c3c40f0f0e1eba882c02d0749440e11f8015039d440600f8011040a014a87bc01121ed43fe31985a2a1fb005c20550fb892a0e42836d06d0c0d1f4e01087d2a1f307e40ec50f7840a073a87ac29503813c5e0fc81bf1e2e0762879c36d0dd143c60108faaa1df0fcc1bf50eda0420692817d02f07e1199633f8664a1d71e347b450e9905e1a9a873c05f0dd9439601083a4a1c7041c7dd50e18042003286fc503072143761f4852aa01f01648074fc780b23f1a86dc74d1d72076a86cc7d921af1f3c2e84ec39d86076a3c3c7870f311c16382878ea1ab0f2c1c150d3840a434600f81eaa19f151c29850cd80320e0a865c02d03dd43261a3819ea18f012c1748134a18b18cc29380e108f1430e13e80daa18312740d250bf8232014a388c7110f4142f62748134a177128422f50b98562076a85bc49508fa11da85ac5b10b4542ce29380e120c142c61af8363054142be0ce80baa15b0c8413c83688eeb1dd41a950ab8b760e8a564cac906d142a633f8642a14f114431350a589de04c2851c8130eb942762db909ca0a3128482850a1893a0e3a84fc44b0745427610381eaa1370b8c1115099a0061ff284bc0190b5e11541448285039d425614580b6a127085c3fdc2990ff542462298132a11f12541d2508d892a19a2845c59d074542261ac8224a08b0f24822508589763d941d284492109421e16e86d7058542161d29061077a41ba841c41b20993b4676881bea103003c029500b85c21a5a1ddc41b07760e8a415c40f10550b2623c84730012125480542c585920d5c162482b90563da283fc6630ba141f612281dca0f707ec0ed50798b4e0edc1c150778b5612341c3507589ee125483047c985d61a5a3c9c3b10f261f22839d06308f141c627284cca0df144428d8594a0db1fbc3eb506b8b560e0a834cee32091419e246906588ee418e0048386a0c318cc23d47db87c61e6c3ed505f8f1a0e3a82ec163035e05ec2ca505b88fe117a82cc62b20af16942d14f319e620f9a82ac38708fa1182829c02d207141461588104a09f004c1dc8384a09b0ecc1d1504b8b6a0edc1d1504983ee06fa823c47d1dde117a822c0131e89410e2238382a07316d481c5041802e0e1a81fc2b103b91d263a48352a07b10340c180baa0770ea423e8f449daf3b5c1f35039876e0e9281bc3f308fa0e1a81ac5a7002e3d14819c38309c6153c2ca503189ce1a5a817c4f7072140b61d4847d070940ae0fb8716a0530eb41c75027855207c40f650258cfe19124c4c9890b35408e20783e31dae0692810cefd08bd407e08d901d82061cb4783501b83263f0280cc29904061fea80bc5af1079405622980d8a027156419581809037206c41986c284ab16f412a820103d540462048386a01f02fc03b500d881e3b1a805c38507520e3a804c28d0cb9401e6f887f1191940160fe81bea007125420683a6a0031ec43a94fff84ce07aa7ebc3290da13f4612286190c2d3f3e23e83809f8f02fc76c870b00ed3e763158f969f2320343334f838b76207a78fc5af00320e1a4c8c36f000926263d8845e907b00640e9482b87c60ea41f9838290531b8c760838e903f18ac78f481187720084027480587f20f8a401c6190c091ff628283908fef00ac7b847f1881e0692329c4df0ca51fb61b78fd68e3b06a438e47e59312264239dc4db0e75010e17480428fc7004c7ce47d380263e423e3c6db1f8d1e9e0d38f828d171b7434546898dba1a220bbc1a702ed05e60d381788d0f1b7434346c18db61b020dfc1b5037d0e2e1b5838a871f0dac1c741c1836a07020dec1b50379031e0d580c6818706ac06141238352048a08fc1a9023d04860d481208d871b6c36146c58db61b121f1c36d07c50f961b683e487c30db41f043df86da0f7a1f3c36d07cd187636f861c8eeb1f4c3d347498fa61d22002c77500091cc63ba87308e531dd439447118eea1c42382c7750e091cbe3e3872e8e4f1f1c393470f8f8e1c3a381c7c70e0517be3fe85ee8f7b207c3de47b7903e1eda3c8c81f0f211f0641e87c08fbf1fdc402473f8fee1cfa392c7f70e491f5640887f08e17204438547cf90561f9237fc82b0dfd1f3641488028f9720a43f145ef8fda17ba2cdc7df0b3515fe3ea857e8f931f3c2bf477f8f9a15fa3bec7cb0afd1bc63e4857e86a71dfc1a944638efa0d4a002c6f10009117e1b7845e87230dbc23140c5835603120edc1b703b5075e0db81d683b306dc0ec41a586d60e420c8c1a50321020e0418fd0934715b44d14133836604ca7e4c1b31f913ec600b8fb09f7706c47dd4f8d80323e327d7c1ab1f5d3d7e0da8f5e9ecb00ac7b24f5b85c63d6a790c0151e413cee1718f3a81b706cc06d40d58366)) (q (ReplayFast.packedGroup 6 0x462e0da81b71bbe462c10450d1836a20fc0db8ddf041209648c490d0a18f13cc863518f8bb60892868c83f036a06dc6ef820904b2009486882bb0b820adc8d050d1836a37c441f81b71bbe08248b98259004a45d46fe90d103ca07ac8c1918b86723ed20f2c1e50456217c587828306d143468b981b5036e377c1048259004a02ec20682a905ba0b6c15a82e103d6351c2ce85a10b6e12946fb8fe10cfe37ec246865ca00f096401285bd231e3ed2104c1b5036e377c41f82091a8e00a415c82b504b6468a799c5b720b122ee291906090bf08bc18d822a841346940da918b1be232348b981b71bbe20fc10488bb094a37f415d85c1056e217c1b4824f0456460c141823b21a2211c60b80bf175923de127887d850a08aa42fd173036a37c445d849f1bea06dc6ef885f1b3e21f418d889384b608aa43ed173036a08b41208327182e224c0b68cf290bf45cc070885385f21e7642f8160841303d48d281b5231637c46469173000216640c28d9f041e08241aa835d05f20b0c3ce8df310a60f9c27b816510bf0c9c1164853836a37c464681851b3e083c3ce8df305f245cc3cc87971d821c8c803849f01f237d4070863108ee058423e816b01de33ca3cec1b505f245cc116832702ca13dc29291771be9083e0da8c8d036e377c206840f012a027c6f9825b0b7a185c1f6885308a2083a104c1b5191a06146cf80f5234a462c6f882a9036e377c41f80010b32217c47b849f094a37d46fe80e10c6211dc15d85c1056e11ec1b484f70a4a149c6f98dff07ce1e7441791a7049e21f42778f33041243428d3c599048a459e11782f10d4d23de0d291670205217e0da8c8d234a462c6f882a9036e377c41f80f9034a1e2c40988f7048a024c42f8669068a37f415b8369050608aa107c7d10516189c2de820e91ef06d48d281b71bbe096c47b51a5836a462c6f88495234a06943c58813234d46a608d8cf2841f083c86851a7892a0aa40da86790cd237f28d2c1b5231637c464681b71bbe10342078df304b60fc411786af2295468e2de91a1a30607aa8cfc4e51f95467612d81eaa337096c76248bd830a22f28ccc02d0b86465e21683a6a32b0bec116484b909617244345193863a055c0bf519188020ed42ca51898b8600b48c4518f83d64636115833905ba46028c5c1b5036e377c01685c3107e096c8c4c1eb05ba08bc19c9183a30608ba8c3c577034145ce0da883f036e377c8b9918584b616f42be916d067a0684115802903de07ac15a9180a2ff09041165173836a20fc0db8ddf22e645fa8c1c22b23030a0418d8368a2ff06d40db8ddf04b200948bcc5bd03d545ce12c85bd1f6a08ac7f7831b067a0a0416e8368961f079c579c339045d21c611c822a907f06dc0d781ad03662cac8b98f2110ea2b14557883f017e2b6c421c02522e920fe42181b7165645cc43a8aaf15ea06cc0d8883f02362c0401480dd00320032421c1b7165645cc43a8aaf035e06cc7908ac515ea2c44438816d22fa210c05f8ada95df0e4c21a4875836606c400f887495db2c3c0b68af290eb00448bf4871836606bc0128029003e21c45688aed15f62afc552816d017e210a438c1b3036221c45778aa715a62b0408d80bf107d21c60d781b110ea2aec5508acf02da046c4384875835a06bc0c2889310ea2a7c0b68aa290eb06b40d8818510ea45e408d8abca2ff0814026517d836606b48ba5179836606b40c280bf108d45d612c80b293b316fc4ec5069836606bc8348adb00c2016459e8fb1158941a60d981ad035e41a405980b91f8245d40058027081a2c047908b37158a016c02e8b11167a058c27b852522ee2d0a834c1b3035a06bc1139179016a002c0b0906916223c848bdc05b158945e611381b3035a06bc20690691e422b1402d805d16222cf40b081650a4a109406e84f716862cdc5809177893e3c3a8bac231036606b405c840d22e941a61188b21036606b48bb840d1fe202e405a8b2b048a006c557875783ee07648348756a2ef08c459081b3036245d41228259165645dc3a68ec11d72076487c81f103ee2d1c557805507520efc7b48b36a2ef08c459581b3036206fc0f881f903ee2d1c55783c900a945d65908365036606b41b380b31f82009c00d802516022cdc557821b165607dc8ba874d209145d60d681b11d823ae40d281db01f603f44c35173836a2c824dbc1b3035a06c44db8953012a26528b8c78d0fd145be2e183a2a2db096c117516b8aee066a8b4c105034a459e398878ea2cb138c8b1c5730b291c2603b803d0dfe1c228b0c33d0ae205740ce515f8bda14241f3407b850601ea75fc36d1d7d457675c8ec1071e198c0ed4ffb8192003c7fd915b81164566193817ea2af036c8aac27d0455454e2738698a2a3138c23284c8a29f16c482c514d81be12f431884769e830bac7a042d385a618ec343514b8aea0d1433c86d8a29308bc115831b0506090a27ac3290d9d0bb627a82ed0269451e14580da8ba7189c36785d3228b416436849d98056130c1d349999332296c07389d88c97192c2d14115878a178a088c111001604528a1c52307dd45063178f2aa27f15242a78478854b023c045828301b10a8e152835d054544f6178822ea27704f4501513980b21bb289bc64708c21ec44034a85a0021182526c72d01fd260e4e780f71305287e4e280f912fd) (ReplayFast.packedGroup 6 0x46b60498337032146ae16e827b03be088a8d4c57d0341469e283846092d3100c4b451a589d6138c1d251a38a9a14ba8d0c42507d9427e22a909f0c4d467e2e08f3ca203139c34a4ff18dfa00f215cc029057207ba7e4c49f08bd3e6e22b80d883cb07b41a082db21590006000825b03c9079e00f80111f360b9416f81e703a13e6e0268fc9220107960f2822e9653152c36741e58002096c7cd8ff1000e00040f2820316520794000820305b645d62d781d09fe307940008f9b040645e27cdc22b107e079411e8239067e0da2596c6cf0cbd2ca62de81e8926f08e449b4af3845a08bc11e823904ae0da249bc23d0b6e081c2d48227213a07a4003833903a20b6c1b443ab847e0eaa498c5a91f4924b62d68f9a87570eac11548658aaa2192495c27d0156035a488c6291e55243e2b786af0db121a61a4833f045d00060f2883f0b3208e42d78019047a21a445a800091e713c42768f8c916b0d04579486983ca20fc1b4886903a20b6c000486985ba00022ccc0190b5e1662432c4f5115a1b3a1a2c3450db1213e19f86d89007200c1f6484b84fe189a423c56b0b2a13942718f8c907b3f0c2b98f8d09c61652401c0190b5e200a413cd5901ba36aa3fac3ed07e20e8c1d387978ad6467a1d5c25f045a005411f910305960eac0e9470d8a06118230dc0070b3308b411581cf03a6065418c859887570c641d545df8b76185a2ccc33b075709ec1b443338aae06020e4c553030106560e982e3039d00060db81e5032a094c41f884704be0da41658c1b04c2325400086150c26183419983ab046207242518bb301a602fc432859903e20bac10b870910d2171c70e459983ca00640e844a3802208540e841c9836e079470f82cb18360ccc64a883f0b3207140e482e705ca0a642ef8e211c3a128c30d80bd009a015401083a91c2e1e1c70c83ed07e2113c2a4856f078e165230dc231036e306c000859900ee1c3c3fa86070d6a38943698e230cfe24c48488868894706dc60d8c951766034c05f884b10c90eae0db81e50596306c64a822d1c3e0eac1718299039e00442d18bb301a61ab405f86cd109d0eae41e81e4866706dc1f983ed1c320fe470f42cb847e005488182e303a5065642381e5107e06dc115822f046208e411f8c1b1c3e065419f83690596209c48888f306660eac1f983f907da38621d5c1b71c3e306c5948b2d00021664495870d07e224dc70c8fc507c622d43cc87970b463b0438387ef0b6216ec2dc807700f218143038e1d1c2e388c13b853d0c360c5c7b481a509460d4c1d586f8904f06dc70f8c1b104e15e430885a3116b0cfc17881b70b321ab471286d90c52388435a86070d461fce41787f290db037c70d482783ca20fc0db83f307f2386400c8803a19a10ac7a783ee832b06dc1158e1f046208bc20681951c320fb41f883f30e1b13dc17881b70b320cfc2b786af1c4a1b6435385b9104e185c3f78802832b10340db81e50456387c11f8c1b047208c41178847079a0fe419f886d0c2e16ec2dc8e17081e325438683030db23c740ca85751f8a3564496890f01fa22d2386c599000206dc0f2822b1c3e08fc60d83f9046208bc19f85b922ea02f403b87070f2e0f9427b870d0e7e16ec2d082f11d8a1b546d585051c36462c05d81831fe2052a8c5c00b0046418423c84e3099945d605c80b70afa008c36c8ec5033921b60db8e1f07f20bc400085990c3218143fa87f31dba20bc1f2886d0b461ab471285030d46386c35a862d1c4121b60f285b108aa189c22890cc909f213c43685fb10c945be016916ea2e700441028fe2a1a300942de826703dd3fc60b68cfa9fc7073c19081d0917b00b41d348ad863e08b2423c1e5047a16bc00c87898416074a107c25b10bd082e18c822c83cf16740f641e5836a06dc6ef81e503ce170441a8789036a06dc6ef81e503ce1704423802d1be2083c10581a50f0a1bf40f481f1003e2eb401491751a8d1e260da81b71bbe07940f385c11fde32342cc8847005a37c400087891be6408c1f9801f175a001c1d483ad0706169c6fb4789836a06dc6ef820f03ca079c2e081e90456217c140878909ee3fe41f7478983ca06d40db8ddf03ce1704107822f05e200b46f8820b108e06943c4882d0052351c7f78c8d22e616647878df50d4e37fc7628523117a367a423c20f03ca06d40db8ddf03ce17040f4802d1be200a46a3883f092a127c6fa86310cf60bac117833f2305083e0da81b704b6377a0f3c1b5036e377c12d81b5036e377c0f2883f03ce16f48b6822b03d20cfc8c0420b836a06dc6ef81e5041e007c2de81ee83cf06d46fe81b71bbe07948658df1108e079c107820a908f07948b981b5036e377c24a84a5093a351c6fa80291fc5083e0da81b71bbe07948658df122e610347f88c8d041e22b404b85bd0c2e1f44423420b836a06dc6ef81e5219637c40d285bd21a1079e00f820b03cd43463c286fd036a06dc6ef81e5219637c40f781e90052007c0f8820d1a8e43445d65175a35200fa865c5c3219543466fb8cf3075a0b8608d803e841319fc8b885d083cb45cc0da81b71bbe20fc1548209004a096405d9175081a43446fa918b0b3a16842db85c30b8207946fb8df11bfa0b6c170849d034a3f843c5867f1dde37ec22f847d0cb9462e8c581b5041206dc6ef802504b220fc0f582dd2305))) (q (q (ReplayFast.packedGroup 6 0x3c9c41d86b3018213fc360867f16e218bc35844ff835e0d9c2c98627141e171c502883b0366257422284e105b21b6c45181ad13a2030441f81a30bf217c450384ff0d8615fc31c863b031a06243f08faf023e1ca477344ff835e14fc1b88a0a85e7161c1ad86d90db606bc0d9895d0346198417985c50d1220943c184a784d609dc4f5860d141d0bce33080c116e61b6c0d781b312ba068c2c983670c4e2db450782770b9217ec3c189df13ca209434382d30c6e3cec4f642b38d6616442c3836506b60acc36c86970c561ac2159c6b3035a06bc4e8921d018206c4335866f0cda27cc08880f70d622c2a060c587035a06bc1ad81b10d3a1b64159866f0cda044406082f3243a129c09d8a0d13e603f458044a7835a06c40888a3514a603ec58042f3835a06c4088858d06c21a7436781b3034606bc2c98367148625cc54889fd13662a2c53d86db0a8a0c5c07e84d50ace0b3c19a8b050d6a2c1c3468627151a09dc222878081831a742c3835b0db219842c683610d9e06b40d181b109fe141c28082f3069a1dc436d80c1027a179c5188a4109aa1dfc3de84a681831b6c0d681b1022206cc0d181af138e256c4f789fb01ee0b3c19a84d5094e2c143df87bb0d7a3db43bb86f101820482179c1ad035e1ae2159c58d06c21a7436781ad035e0acc17986b9828e050c35089d685e71a742c3835b0db219840d981af10020bcc35c85e7027a256c222843d13fe182c4fb46b9869a138416c858d06c21a7436787710db6140427f81b3034606bc2c98367223e1be42e288230c4e1a1c35c87810d7604f44ad827713fd1aee0d981ad12c209dc52242f38b1a0d8434e86cf0ee20d342c3835b0db2198435d82f2900306b40d78a47027a28023b8c1ad035e44ea35dc1b3035e179c09e833712b627a4222860d13fd179e0d981ad12c20d46222843d148a182c51e434d835a06bc0d88981027a263a179c34f069a0d4428084ff035a068c0d7859306ce138488f86f90b8a208c3ff86270d0e1ad430e8a45027a27fa159c69d0b0e0d6c36c86610b1a0d8436781b3035a068c2c9836703620acc31386bb05e6290c4b98a9113662a3c54686db062e0b642708277088a179c37d8f6d0f06062c0c386b79f5e05b408f42f3836606b40d182f305ea487409d8a5714b2259435b8a548d7706cc0d181af036227f45098a1112ba261450782f305ea1ade36d82d909c209dc22287830bcf209440086870d6a1872159c69d0b0e0d6c36c86610b1a0d8436781ad035e171490d82f305ea1adc1598a110276295a159d21d0cc206cc0d181af0dba0b6427086891032208441287710bce1e0c35d911f244204ec2b48567031225745048a0d056609ac30a867913cd48860d981ad12ca3e141358b6f94aa183451246bb836606b435d813b12ca3e1421e8a550c16293a35dc1b3035e25747c2843d141e182c50446b78b1a0d8434e86cf035a06bc90f8a130d6e1aec7d38b6ea43f04ec2a28a58a43b06b40d781b1132e04ec4c2511f8dba0b64270911f0d11486e0d981ad034606bc0d88a4312e62a444fe89b3151e1b6c2a282d909c21a2441088230bce3e14546860b150e15a421e86f88baf164c1b385d70c4d1d2606286f78dee118a0c8c0f7059e1d240c8513ba276292290cc1b3035e0d841b38243002e022a8d0c403002e44241f791a11e9e0e0a90bc49d20b5485613c8242a2b315348ac46eb8dd61182909c73d029948462778134a41f453c36c45658aee0672269c4d30aca15fa840c0d721020362906c0870665194617386510d35482e14180daa413017c0024491891e12442ca52079ece1e5c8555205836e0012901c3a508920e9a900c1b51ebe0a542cd85f70c8d47fe190829ca3fb0fbc22383f0a3f7004c1c051f98a92102a8fbc7cf0e9943961dc90e4a3eb1e841f34f1180123c4212ec57d0db1094612e825106d1404600b9010a3e7100c1f551f1876a0e128b2c4470c6644fc319906122ca11e28f7c4871e8947b63928750a3d7003c7644f258bda140c2308f250d4947a62d98fec8fbb0dbc3ee51e7804e02d28f2c2611d89478e2da83b70b4e17828e3c009011545ee8e3858d0b0e45ec22d852d0a5641a489951e1a2560e0a372c6e50f55477e11a81be9dfb069477e845ca3bb06cc0d68842a3b7108c59b512986ca06b41ad81b100560434894810ea3b3476402c805f1581476655d805b15a544f6122913ca3af16f412d8616a3ab16ec1cf51d386ca0d6c16051d18b623fb2791c5b51e452c2624e849f1611471e0d981af1f62471a8e7c6b5226d47260d681b10052037415e810ca38f473c8e2cac52387016456d517ba38e470c8bd91c500b2473c8e4517ba38e45ea8e7c1b3035a098421580b8a39b06cc0d691cb804e109405a51c995c2149456951c7a38606cc0d78fb0a38b0d941b0836706b62b242928ac0a387470459e806115b547061309069045546fe13080b29f4706b40d880df1f4546f6130822ea37716e431885a2a3731ad483651b78e6a1dea82bc3170d8529762db9056935707b42c885870b82170c266496d836606c452e89ab006625b2495c44d125546d617182db03d91e262ce821506d208f43c451b3877e00841d151b1809a014c22b813292a7258c07b89529f0b09dc222861e899f0b6427081211f0a0312265c4cf0b06132a8d7c4e50989) (ReplayFast.packedGroup 6 0x16442c38365035a0d6c0d880c502e620040bc824b13de044407b8b0b0da604fa0b9c1b3035e04f44ad89e90126111413b86df113e05142b1834d107e068c27081730df21bc43b687ff0e8e093430f91ad0b9203dc7614173835e06cc0d683610b1a14ec29c84fb140627e436881710c2202e42468ae0818b047c05381b3035e04f44ad84450dbe158c1a681a30c2618544fb809502e203144008179049627bc4fd80f709aa3e02062c4e1018905c60d783610b1a14ec29c8a0313f204ee32486d0818b06cc0d7895b088a09dc36f85910346164c37c86f10afe1ffc3d286fb0c3e104c06285c50b8e0e2401883cb13e9047e0d981af014e04f44ad889f028a0d34060883f069e062c0c38337066a27a44f7860d02f227fc4008445099e00cc37689db0ebe077c0eb8b330da6474a053c1ad014e290c08f8a8d02760cdc3068a68827706bc05389fd035a290c2c98367023e2a3431384ff224e0c5c2a281b1136604ec54784e105b206440d98973035a290c0d1860d0c1629a4543826b0ad210f43c0416f90361a2a08fc1b1014e26cc09d8a8f09c20b640c881af13fa06cc4b981ad14860d940d183610b1a0d9c13b8445031e449c36786d10c5605c408f8311062605bc0b98a7114ce3e1c32a8031006629840e28f5b1e7208920b8c1b1136606cc4b981ad1486062c0c38337066a133c5348a7b05e600c401991ab14c1047e0c4844504ee1e041a9817102ea1c7c39c8faf030a047a0c4c2770311063e13b84e105b20c5c14b8189831e06340c483530e3e1ce435b4297862e1514222827709c20b643c0857f0316061c37d8faf02da1c7209dc191014e06c44d9813b059e14020c8c0a7035a290c06081af06c2164c2c683670dbe1b6c54e8a8d224e189c30491448277029c2b38297027606c44d981af13fa06cc4b981ad148603042c8836503460d842c6836706a61de43bd871f0e720acc419876315060cb453080330e762a240c886d10d36449c2e285d50a8a1f1c0ff8a8d037211142fd80c714ce0194121432d814e159c14b813b036625cc06085d7065a11145464567835a290c19a850182f229ea14bc1af014e27f40d68a4306c21634188831714e20a5c893432d836226cc0d789fd036625cc0d68a430b22068c1a987790e7220cc1598a831e820644544854109b6039c3c08189023d0ace39c871f09be14fa0c8c6370c9a449c2a286c2827706cc4b9827304ee29842eb8a8c814f06b490e81910276029c26a84e114a6295c125c5910b0e0d941ad866d027f1a649078696814f06b40c8813b03662594185921d06ca068c1b0813f143600cc13982d5014e295436f844504960cb451a817914ae17241598f87018e039438d8a2d0dea1d8c3458fb30c6e3de2159c2d504e600cc0d681af06c20d9c032806b02da26fc09182430e6e06e43b28fb284970b54139803306a6092c38f82b2814f06cc0d689650346182c3068a4f0172289421e80a7065e2a643a4413f835a064409d921d027e0b3c16c8a3502f2295a14bc64f0da105e62c8858706ca0d6c3378699241e402a09fc191027606b409f80c102f20cbc1968a25146a077c3068a55052e296430a91d3107e1b4c5b985f10bf20fc48798b66852f0d842c686cf0da20bcc2804179832204ec0d981ad12ca05e4135827716dd05e60c8813b052e06cc0d6896506164874060859103461e0c3bd835310761cd438f853f149605e4516856714ae3d0431b864f243e1b0c52c4567832204ec0d68179145a48740d9896503460a5c185877b0e6a0d4c38f853f1496150c52a87830f7220ec1b0858d0ace1b4431b865714a2150424241798346064409d829706161dec39a921d01ca05e4091448581ce12122b3c191061604ec06081ad035e487c52c87c70d8618ec2fd8637145a3cec4df45438b260d9c2ec86268a7f00d4221833182460ace0b680c6852f06b436f86dd14aa175c52b4179835a064409d81b312ca48741b085930b1a0d9c01a8a4b02f21b7c36d8a550ba629620bcc191035a04ec45f883f243a06cc4b2813f000a1ecc01a8a4b01ca0c2c0d181af0f061dec1a987b90e6a1d1408f8543140e05e41b88a5082f3150c41f81b3035a164c2c685411f7e05e40328fc708162b3c8e5848315ee127c1c84191a43a0d940d981ad034606bc1b0858d06ce27444ae83310566284c36886370322193c32689ed14160c1c16880e909b62a6c12589df0bae283c13b877b0e6a1dbc0918297006200d40dc918f1409092e0198273236e048a0c8c58d06c206bc1598a130d9e1b4431581ad13a20cc490e859306ce284427f8627141e0644184830713ca27b432a85a30496277c2e48b4684970d941b381c5043a078c1174191835e06cc4ae844504ee138416c86dd0c6e06b44e881a30f061ddc1a988250ed61c7c34585c70b9228144ef853f0322024c04a89eb0c2a28220c8c1ad035e27440d18191049627cc28089ea8a7f06bc0d9895d035a27442c885930ad2159c0c68a09141a03141c98031079514061b283670c26077c40f821c89ff16341b084a78da20bce2c3835b1f4e483a159c1ad035e274419881b312ba487418682b314220bcc2e284a709c20b6436d81af06ca068c1b08783104a1a2c31b863b054227b2179c2d909c20bcc36d81af036625740d1859306ce189c5078277088a1e0c1a9871f0e72)) (q (ReplayFast.packedGroup 6 0x23522bfc061105515a600887888acf0dbc4c4454580c240322a1c027231506ae2da9084835306a4329418f8356063a269c43b09a5079e10281e68a7f0ecc8c84535836a1bb2299c0612045140636e871c852f111c14b426b8c5a09aa27fc36b2409095e12b8b0e89f7482c8ab44f5a312432a08ac5a70229093e127887089c3003c89a44d58b56419a267c36b1fd5030e2d980c2844300947ff421f84420d8c10f44a7878a47ba242c0df1d75111680390d0888715ac8a8443d835a4612209c06322bd0eee2dd83ba808706c402143b180421f8a1c5c5450f8d075e01481d686a70c9c906435189da19421a7c02b1f450d362e188bc866b16d48d9425d86960972198c34b23510cb62e19104862311648a3430d867e243a184c55509e90c1e2d790cc8107154c04142f38ab23f3216cd15d0ba10b56850849d20410b4e27b849508f50b46174813085670ca42a886ce852f162c2c7844907060e042d5849284ef100c139cfb102aa0fba135c48d08ee00241c2424d8a6a1604299424b88fe1f720ffc4a5071d075e2e082bd03dd071626e85c70d11068e2ce83fd0706064622483ec831f0c2413787828313098405c418792221b620bccee70e461b820b9c7cd0c8d05c60d681b1000e0024087416f8cfe409a0a4c5c10b45051e2068ebe827f06cc0d68a4f12ea024c535413b8c6212e423d411f88560fc2063c7c10e81031629d86a10a19030e2d2868d0bb903062f491b8814f029c0d681af02ca2c42053c0c7035e029c0618147036606b40a18957018a274c22286df0292068c1b0858d023e04fc0608f850ffe04ec37c40c1814e030c0a38143023e031c0d781b3035a255c06289d3088a1b7c0a480c10b220d940d183610b1a17140b786610da61b3c5b989d70a760c342fd877d0efe26fc41986f50d8618dc34d89d50b920b4c4de8f3b138505be09f811f0b0e0d6c0b786d8827714ec29c89d7027627320b7c1af036606b44ab84450dbe225441f81a306c216343768f9d0da2275c29d830d0b361df42f888330d8904fe0d781b3035a255c44a883f0b220d942d885bb0b7a16e430986110d32270405c89cb13aa025c5748add15c62b5c2e385c922ba1b8a08fc1af035a06c44bc84d509c2273c12589d4818f06bc05380c30286051c0d6856113960d842c68611018e0c3418389d713861b4432a864a818f030c0538147028606b40d78561139618544e0832f0c2206c44bc855f139e092c4ea82d90366255c06289d3088a09dc44a8149018216440d185931e4e17142e385c9139226f41c983cb02de01148a58b5903de0e2c7848b32818b029c0618143028e06b40d780c70ac20312063c0a70186051c0a1811f018e06b40d7859306ce189c27f89d7061a14ec36d85c50366255c0d889790182068c37c877f10721d9c3c886c3027e272401a83b0827f18dc0d681af0b260d9c31384ff13ae17140d98957036225e41b28361027e150c4ea89bd0c7600cc1398fb31ef2270a08fc1ad036206bc4bc84df09c2272409f89d4818f030c0d680a7028e050c0d781b312ae10f4062c60b1395030e0d981ad018a25841a88189014e0d3408f880109c206b40d780c5138e14f40d181710afe3db437d86f910460b640d989610b260d9c0c38a3d018e189c30685c509fe2884345877104d6025c31c853f018628fc0b98a38818f06b40628187147a0624053834d023e200427081af138e14f40d181710afe3db437d86f10f4a1be43ff82d9028206cc4b088b3107e16442c98a450d76031c30e853f02f228e401883cb071210440c5c5eb0ddd061e0c480a7069a047c40084e1035a06bc06289c70a7a068c0b8857f1eda1bec37c87ff05b205040d98961116620fc2c885930c16291435d80c70c3a14fc51c817900620f2c37684230b3617ac59e41799eda1bec1984171814e06b40628561147a1854117416f8da616442c383610b1a1314266863301be1ac409d8478818f171406286bb035a2914053834d023e200427082d9035e271c29e81b312c203042d884ff1f0a1dc43ff87f9062e1c7c419816f0f8e18dc31c863b0bf217ec51f8a291476031c4df411f831206b406280a702e2061c08f855f02f106260d680c506c2164c2c683670dbe1b6c5228a49094e189a0c3c1ad018a029c1a684d502f3092c5204173835a06cc4b081af138e01b41b88a3a827f164c1b3813e82e306b40d989610b260d9c2228443148a28e409fc5d50c4d047e05381ad035e03144e3853d036625841a681a30b260d9c37c877d0afe20e43b387430f6a1bec7b6811f148a189c2eb85d5142e28e413982d50a7d047e05381ad035e03144e3853d036625841a680c10b220d941b0858d0c3209dc08f86370da21a6c34b87710b8a16cc3e385f90bf628ec4df813f147e031c51482d10a7e0dc451c40c7835a06cc4b0836506c205c403280c700660a9c0e28a1682e30d841b382430b5207141b885e0827f06b40d98961035e271c1b0836701ce18fc3d38a2900ca090c0dc81c5142e00cc16a81fe823f06b40d789c706c2163482b8a490da219342428a3e818b047c0d981af014e04f44ad8563018216441b281ad0346164c1b380c513fe189c30686090c1613fc4f489f7017205c43b8826b012610f45728aeb0db61b4c8a78ae90d2e2b9c40086810d061afa062c11f035e029c09e834d0182) (q (ReplayFast.packedGroup 6 0x7dc41dd0db03811e26767868300ad1c6602f86ee8d7f14a44d483f08d1727ec4fa41bd8b5e1afc1c49109080610341f7815b037a13dc05e883b0d161c646fc84f71e1e1274000878901ba17a44e1805f014a0914117885f067e0c344ffc6d306051a2e3c787b31ed211841d4868a938736a43698da69077100c88483ef09ee10342d589c3107639bc00087890bd23c3c24e85ab1cea1b4c73b49fd8016263a4fdc36b21cd279e21591bd0d5e0fc20a0c0f302821bb24e7c6ed13e9270e6869109080610341f784f71e1e1274000878913861b4c68849c38bd2344a35fc9e70b5e16ac20186bf1386354441d8d969387279c2d785ab0b4e100c35f89fb07de13dc884840d0712056c787849d08b626241b5840513fa11fc41d846113863bbc0db8ee5139e038a4fec4f70b5616bc1b58d611aa606dc3c489f50dda17a402f8d9b0a5235024fdcd4f1076364a4fcc5e913ef00042cd49f583f21d4c3af89f3837e1a0c87c49ef93a226ca4f6c2451d8927ae23f920093d30c4c0bb49e78d7e33723c4c36b00121f643ee8ec108fa1e224f2c869060510162ce800b080a096c4efc1ef05ba07aa4edc49f0f1a1ec435c883e92eb002c215897507e1275e396872b0f161eac35d49d58b4e364a4e8c36b2411273e06e85291aa217a46ab49cd81ba36fa4e5c5070bd21f724e1cd4515fa270c6aa49c799ba037467449c38b3a002c202825b13830adc0f742cf81ea3d0a091c101020a0b3c09149bf800a26ce3c787b30d75262e4c58d9e9353185476249a7823203c24c7d17d0b3a09647f78221231a3ed24c5c0dd1a8d25d68de826112af458405d48b383d607bc16e8224903737dc0fd8dde8f2307e487a415b9f1e056a3c4d12b07011a2e0048fce8c0b1e44302415b8b56056a30ec1fd075a1e220adc15b080601fe00483ef07da06f422680d9054a0d7c0aa807e84e745dc63941bd801209cc098c08d01160c9c098415b916606f4064827302b6047a13bc29508fe255a0adc00b07d2056c05a41bd9166038406e868b0d2e206c0058009221209dc20182970366033c1f784f70ada14a40aa85170b2a023c1e38231070211f4277908103e206f43a987b108c218743a548b3916625d46478cbb15ba318c201871d107632d24bac97508062624653871da212100c1f7856d00121c724c4c00924321ee238ec50f08da1c742ca8985878e47ea4bac36b0012116c4598c8d0d2e25d48848403081a0a5c63483ef09ee15b44c283810de214bc3698f0118d926162b68403159e00241e385951eb21454047897318dd260623087dd226e1ea42fb910e92eb22cc6468403107632b24b9c23112cb17a43a548b38806032400483ef11663fea4b0c1fd0df314d437c495da00243d24adc11b052a11fc0fe895781e247b487a490f8eaa43d236fc49f06d61b7a415c4e9025d0b4641585810b063fec1b980c90016002416846eb8a0a018c23f86ea85a313841688050825b04b402647b58f6a43d246ac261017522f60fc81fd176d22ce2a6808a9057002c41548a3a2361812438c3ad03fa0b8241fc49f034920ee23f83ef09ee11843d487231dc6175e00482950bad20e67af82311067098411546e5893e1b947e4482b81923b7c412c825016920a627b811e904b0d1c0ce48238856442235fc49f2212100c20686bf07dd208628286db0f66117240fc49f071d206e1b5836f19691a2e6498c91191e31746388403093e11fc345413182fe021c098407f82fe01fc098c54d07dd04b6096813109e6014240cc089011a155c0bf48018ae60fc23ffc56d219d1fe625d83a48fc707e40fb8b868f8f0ffc2ca841507d91f0635a8f248f7f0a14145808c8f7b10841ff47bb8112405404747b9835e06cc04447b58e061d4a3d3c20d03d1082e190820a8d4b1ad435247a58386181c3c8c7d50e9d1e260e087819fee3da23bfceb920fa08aa3bec78f071d1ca62f58728880b002c2ce820f04b608ec0f7822f06720da21ffc3ff08091c761ff83ed089a1c723bcc59f0b3a12a48d284768eef09ec112477187e247f48b1476f94da289c07c89a68edb15c40cd476b803e44ba3b3c767145603dc4d4476781fa03ec4c5476581160c9c0464763868e06823a4c27d01b11a5e34b8cac8e8f07c415481e88e8b152c36547438fbe19123a0c25b09e91cee7af87398462224a39bc42307e2481c1f641d784b6075a39ac2eb0d351ca603186ee8e3f06d43f0875503ee412434187168e3b456c046471b8a2a0fba37dc02b077a12c41d246f98ea60702378c5470a9e0fba374c1f90d891b7e36d87b30ff91b6e03180048d8b0ac40ed90a31fcd1b0e2b785948d83105c1ff83ec8d7f13dc78746bd8f1a1ec435dc1a50d73103481746b7845609140ec46a1801e3bca34bc29518c11a2e1f783ed09ee103477e468783ee41240ec868384624462340c523228645941f8466f8a8e1652335c021077e0e9232bc50500c61ba232ac7a107c9130e261865380560e92328c0631051193e0318c7e8c9b13fc3f043d587a60f54375464b8c9617b42f48cc28c9733242f58cd68c93140c2f687dc8c3f32f42f48cb88c3b334c2f48ccc8c1b32c42f48caa8c1709048ca4405880a1652304c52f014d17c6274839e8bcf1ecc8d345e189ee0fcc1f745d781e63d7c0b58fa8847708ec129822a8bab152c7eb45d391ae) (ReplayFast.packedGroup 6 0xdac0a08e56905316ac0ad807f0b4e187439481b50242341a394c1b500fe0dac4e689c7052a11fc34585eb1dca1f843a587df0eaa191c32290f50bfe07e42e6878713a91a2e6b380dd1b6d18760da8e53147a39a42f585050496342a0adc8291476056a168c1b50c3a285a0adc5ab0b4e20a4394807f1ca6341c4ed807f1052262472885ab0b4e1ca459e8e53036a17a472d815b05a238643458ca485a301fc68380f5036a27f470c81f90c3a27d487a805b0e061d3461688711d722f0487c8245045e0bfc16849db836a01fc1b5859b0fae27ec7718ca521ea07e45124729836a01fc1b587291cad262616788298b4e16ac03f89db0bd628c45218a45145a06d41b587d70dde3b8c03090f503f226240708828948b36ec0708e5c948736fc0708e60946301fc2d58a3113b70dac72b8a2113b6341a520c1f91da125ce4b980e101be34ea51fcd0901be337251ecd6b01ba36ea51dc1b5024128e62078ed70fe128c62f581b507b3127c1ec4a2d9a1228ae0708ce893b706f43d889da94530a546834a2194423942512c9fd1c3128860708db685a3038400582d10192289c0594a1b85fe08ba1ecc36b0b361e343d8883f07220f643774a1184c2002c11780bb05e23c4a503c49f0ff90b3e09b82ce880b0dac207805682b710140ad49d78b56169c75149cf9d2e03846e6461d86d6273a090c0630241062e387875282430dac0c5407f80fe187409080e113ae259402d85af1b3d275e2d781210c3a0dac679807f12ca03846cf816d01be351c00089d7191a37e437785e913ce37fa502c2f1237904862d78120904b209405b49d7830a3c1c78a873f05e2053411784f7140d048630e81211be9272e0c28a048f13399c2d28e6e8c3b1e244e580df0c3a038469d805b19ba06d41b586ed0ea6275c29e8d6c93af272c06f861d0b5635ba4e5c789024218744b9805b036a0dac4e586ed13ad25ce6b480dd1b7120a670d89fd194d1e2630e812100fe1a7e61780df1811187634f81b506d601fc09080f5105225cc070861d1422016c3708ee30dda27d450d8d0d1c3e0a544fe87891955286e0dc853d143528460da81b9001633a46de8295046a14f4767874d00b23ae44c48a2918fd18764b980e106d6048434f882900fe16ac30e8dbe92e706d41b5869f00fe048441489cb12e636e402d86ed13ea28440da805b0dc23b8c14a853d0f1238d44fe8ccc94230dac03f81210d3e20a44e58973036a36e402d86ed13ea06e40ad8cfe92e706d40dc89731cbe0fbc508823507e6030473249cb824216ac7304829836a16ac2d389cb01c236ec6858e691052399a4e5c5a71cb920a614a8a208d3f03d40da81b9024201fc1b5800b1302272c512882918020a543c48bf10d3e07e487a874d1d7228a687c82450456217c8a48243016602dc1ac8a278af60672512c5a71861288602d82351d9d285e4fe8e1a93af1d4c684853d1cbd272e608898181c230ba090c1210002275c2d785ab19e6262c6fd8df908fe272c6ff807f12ca275c2d7898b00b616ac6fd8cf300020dac00287b3242e284a4b2c5af182d04862d38120905316ac61a412193ae01fc50b8a2100fe275c2d58a17144a0dac23f817906d601fc4eb8a170b56289414a896508fe000409080591b7a31fc414898092cb06e406e8d6d142208d44b28d72824301fc4eb85ab142e289414a800106d61b8437680050dde1c8c3e689db0f6604846de4a25939a39a430ec05b037200041b586ed13ea1872510c1b900020dac66e8d0b01ba33a402d86ed13ea286e0ad8cfa942f16ac000836b181230cc61a80dd180230440a0c29513b611fc4c087270281275e2d389d693df16bc6fc49eb88fe05e24edc8070ea627aa4ebc9ef0b5e0dac00089db0b36127c03f8df90bd237fc0ad89e70d7e377c6468d9f030a275c8288a138da637f24f7c36b0002276c2cd8a170b56127c4f78001142606e44ed807f143627d45104a1b86d600044ed859b0ea601fc50d8d0d1cde11fc7af86e5046210347c5822c943706e411a85e9037e070c50d81f9052a1872509c49f06d6284a510c15b1b55286e35f8d1293df000473385e91cda279c35f8ca913de36ea50bc0010b56127c03f836b186230d42d78c171866276c2cd85e91872056c60d81f90d8a1b4c61b48a3846a228a509c05b137d28462cf913306023b14294921506521ac2507c2951cdd05e602d81b5052a05e2505cdbd01ba35b24e6c9cd1add275638e80dd131336ac4fe8c7e8e3b35644fe8c728d3f306c4fe8bf08c3b056c710453d846a3d7a0adc59d0016056a286d1bd04c210ac797449b850a189a0dec47f1f9104861e680dd037a1c7423f846108be03c407986470c8a13dc24b849b0a7a1a7c34283f10a1a10343e2861d1eda048238ec5ab1b2e17a435f8d9a837b169c2d580dd1b22275435f847f0c8e1ad46ca415b84b6083c11581eb0502090a03fc5af080626240ad8091037a038438e807e837b06f42d78df50b5e100c4c485a702b610140de8a0b1cba06d43458e1a941706f420183ef0b5616bc1b58e611b7225ce294815f1a1237d472f8e65045a0a544b9415b8712100c0ad4a098a460fc2503c3f1048a103402b47898f12017c0c2840d1db23b3c1f8873d046213dc11682f102a12816252810494071d7c0ee4a018e2a02824e1c52907e11e2602f87889353))))) (q (q (q (ReplayFast.packedGroup 6 0x43ec40578002015a763c0011d8d3bee0008efa9dc300047704ef180023bc27a1c00115ae3f1c56147bd80021ef256ac69715a92c7e0fe81fb163d3d060008fc68ddb00043764f3b89ee0bc40534f398f623b7400590fa84c716a41314f2f8502088a78ac2e91f753c4e277812e9e1f153c2494f098b4e178a77ec8f30d313bce1d685d122e20e3a76bc72301e11f9e3ef87e686870a1c06d41138686044c0cd4ed1a0d6124a0aac1550019384e316865e8f3b16bc0e747698ab21b42245c17d03020c743ce43158646060215cc48b1a9d09b61b786ec846f11fc87a8f5f1dce03cc323826d062a08dc3b4838a84cb099415c476f821200323b3c7670edd1b0e2a386c29667097c5994da19c2636a46d185031b41384e70985090a0e381a766c02902193b0e00c917499231bc46484ebb8a920fa42984da78b72185a6cac00f2219364e2d886269b2316242664a278166289c05b4d618aa605fa6abc35f02fd354e316800b08ee001c2d58c069a9f18b423c4d4189e21a5266bc62b0cbe196427882e70d31334e045844d01520a92664c62d091a11da649c5a107de11e423d854f1923138c3b8438d875a0e32647c54709c615ac2ca4c07980e0e12638d1fd1eba0fc2637c79708023f0c1f84c07870e1e5c23c4bb7a0660e125b7c403070524b62df892c880b115c9054085810a0cca0dac1b5080915a6108856884af007c12b4a3980c228e24c8c36b0dd91b6e1b686da8a8718cc2a141ab805606aa103c01f040d1a4e2da869283cf0d8c0f341b7836e2642548c5a5152120d62de883484d716ac13544e180361382408c0131021135631684d48df716d437d466b8b6a19aa261c5bf098511168ee844496db201c90045f189e617c21dec3bd1f952d9e12d917884b31b4c12c4b59884e0fc2599c25306d12706144909e84b3096c41a908703d5088611f8892804b1704012825922fa270411044258b761092587c4231ecd13d600a84f4931f00944c741e58b5207920b5c02d02d5083601285b70419098e10c801103a10886110825904c6460a212c02708492c2e18880b6960f10348764b058d560fc2106d17d04b23ed4110822b05fe08348c04aff846201e212bd17310ea081487b823904ad159e000856687b300041ec4afd8f6227da4dfc001137d2bae33e85e295cf36d406e8d6484c70aec13181ee953b17a4724425784ae0da2002c7310de6001254dc3a9103d2a6624e845e83cb16dc0f24a918c521a3432c46a58bd21a920a4c62902912a3e4ed8e6a951b3ae477189da951712843624145828a1bb2544c06100b230b2543c2f904592a0e282912081df04e40774a7b850e0362397c5050f661e8484c9120828b128439787b10289166e08d8102828f166c3d887fd0a0a018c0a34a7180c6017c65f4147892a051c1d3460986b616341b083030c1129ae2df8f3c8c0b18140df4a698de61d544ed4a67852a473a0a2c14520a1298602f818514a23c1a349c3bd0d2617723dec05f030a1ef47834a579b8203746b84005a0a240fc04c800494ab19f48044a518e5a04121d5caff0756301a527c05d181d081e43a8206949735cc06e8dc29493016c5f84a478c5e396a32dc23f03a50ace32e82b30cb5081e8b990d3040a43dc0f681d104f20d048da836883cb427410381d103ca073a521d1b521591ee63198f2c89eb0eac11f87b884cf10c413385de82d745f412c84f4821304240b54a3b8cbe1964518c2e722a51c660db87188faf00043eb4109801610c41308ffd021202ea516c00b144b2c8439b8df286330c64150471d856234422b2cca701c231fa1d7cf7f075d0f3e3698575099105ae38e8564829b0fcc02f8009011a023c05e816b01460f3c0a640f1823603c2217c42322f60fc2050c24501411076217841d0b29285e2bb80b4940f01fc6f849fd800200124f9c52907dd276e0fc89f293ab016c5fa49c784621fd61228f168f8f002456290690f711bae375851f0a2a1f1a3dec73f02a11c7600591bd04c210c40ac80ba8dd70fc43de83ee884b10948e687f4828b05141c84565801610c48de8ffd04c202ec19e85648dcb12bc1d24405846a3f1a03fc5af00fd0b460009112824337d406f8d4680ff01fc0908df880ff0484168807f07c735b406f8e5e80ff0b4409081b51a1a1c7403f836b1caa35b406e86eb1b790b4609082d10dca1c7468681b506d616740058e5f07c603846de80630dc23b8c87a81f103f2387c0f58245080a27f465546e585a206d409089c70e3a0dac23f81bd07b21b943d983db0009271e0908d0c8e3b16ac73745d79fb6281a1f1c5a71ccd0b4603f81211ca9050623f84608243050403f80011be617ac090898b1a8e33cc06f8df50a0a092c0adc5ab1bf504860a0800100fe37cc0ad8df501c204846cf415b80fe05046f985eb0002127c67985670b5611fc6fd414182b605044b985a70b5601fc51f872900c626244e383e30bae037c1688ca68baf25cc03f872900c617ac0da836b0fc213fc38e43e3852a25cc03185eb036a0dac004840f13f627443708ecf0ea61e3c3d08723046a3da41f1869f07520fcc7e785d6938f35bc06f8e60931335ac06f8e5c8e53359c06f8e508c3b0fe4766871107c905060ad85a70b5606d403f861d0e5204840a0482980c6103c4e891f4828316ac0ad807f0b4e18743948829036a) (ReplayFast.packedGroup 6 0xd941ad804d058e0d3c0d981b112de26b401a838e869f1e340d981ad10860d941ad804d058e0dac2c381af0c122874280834f1ed2103405a90570a8518260268b091ff22c0a280c04d15f6129458e434f86d606b40d781b1069e25fc4c681390dd90d3e1b581b3035a06bc01a86ed12b204e44af414586de051215ec1b3035a46fa0e3c49f136505d677190f482e3016c376413f8dfa1b82039c1b3035e2af47908af0809b16441b281b3035e164c1b3813f009a2abc0398b3706d62bd40b880dd01be01fc588860916863ec4562805b02da1b8c760817521422d348178fa516562d1c1e5822303f627720bac17101be03743048073166e01fc004804d155e16442c683a9075a0e145a38493201a3e9480a417180e62cdc0268aaf0b2216340e383a9075a0d3c5a3817102ea3e9c8f48f450c62124a0e3c04d155e01cc59b836b038e1b8c75c81ad0362140424a811102ea0aa415e8b2b20f62d1c33991e88a0301cc59b836b0efa071e09f81af03663ec4562917b038d0d3e2c880730b0e0d3c2628b37009a2abc0d6858d03620ea41d68b471f4e169c8f484930cea0fd60038384869f12540398b37027e12f41a78ec7081a41a41f8434f827e06bc0d98fb122f641b48e283ef06f63b4a0e3d08500b62c420bac365035a0d6c0d8900a80e70d3c5a181b1035a00ac039810f092a04fc0068175081a013455791cd15b60dbc0d981af1f62006456291c5017e1b8c4f1871509ee02941f782451f0e08aa039c175081a0134557813f239a2b6c1a78b4306de06cc0d780dd15ea2c4402f86e30dc23ec438a8707158a02fc0b680a50d0601ca0bac04d155e04fc8e68adb069e2d0c1b781b3035e0fc41f6917b07e63ec456280bf02ea037457a86e116221c1c0b6807482eb04fc1f6802b001a44a41ba916e809b04fc0ba822b048a00742c88587036606b40d781b11f6220440098ac5166e003402680dd01be07c4588860900b60634595902303be27820c6c36b21ce07620bac01d036606c40ba8b21002221d4006804d01ba037c0e386091022450480a4175827e0d841b381b91f0e090c0d981af001e022a09fc1b3035e2cf41b6813f158a441456d806102ea2cdc207818d01160fcc5a485eb1f8e1eba0c6c017158905d659e910515b601840d681b1069e00ac5a18175021e3ecc24a90f3162105d61a78b43027e2b1459e836d01ba1b9c58883f30cae2d2209fcb3d06da161c2c6805d027e037406f8af516222d0c2968505014e0bc484c413f827e441456d413f827e13dc59e805d0b0e06cc0d681af0b2606c40488175162205847d98301069e2d3c59b84350bda103c84e83e70222043c3cc82a9005200747608eb916562abc0ed80bf219a3da20bac13f167a161c2c681370a5a14c427b8365035a0d6c0d88175213a044408780290da60b020bac5eb169104fe59e805d01ea06cc0d681b1014e42141788b1121f62cac0148ecd057a210c08782a9169a2b6c24a8ffb069e2d0c28287fd0f561eb4406873d0f363bd40a7815102ea063412d813f081a0f841fa806d0cce14044aa4ffb836206b487d8b2b0052043c24a81b310862b6c59e805d1ff62cda87dd0fb167944160d981ad04c23f0287dc1d522522cdc8428b1106b60d84053830305e201741b68365035a06c457a84ff21321e3c2828b4320c212f424a82c10fe204340118adaa1e714144f150ed96262bde57b816d158d2cc68768b1f166143b60fb81fb1645439e376875ea1b709b43af50d395c2278e1b789e2a19b00e44a84a038dda280a856cec10fb1427624a834f14722cda4f1d00707212786262811092fb27844be80e913c5426677a873d1db1421e24a83a921013f3e7e78b2ea10b06b40d78162a1030dac3be500ba0160442836c1ad035e0d841ad917b014e058c23c8633060541ae24a8544a0d3161c1ad85230db1419e1bd8478a0af45ec37645b78b6e3fb2819c1b3035e164c2c683071e42102a3adc0a50eb60762817d1c920461822813c1f70df1408e0d681b1057a3b3403f919ea0434504304501f8b56244280ecaa1075a2b8a80ac5910b0e0d940d6835b036213141608110a01b16dc7aa500b858200a40875009876e3d12803c9fd0f6518262c386088efb27f43be465593fa19527ffc3f91dc13fee2078ec69ff3127c2528b689fdf3f1c1f34feb894a3b1a7edc2b116993f5e2078ae89f9f103c56b4fcd9ed227f43c74fc78f363b627dfc1b3035a10c48f346e7836606bc8e3413f836606b4373813e9f77103c7b44fb5852a07f44cc4fb38b0e06b40d7858d02c60584180852a9f530dbc1b68b5c9f470dac1b68b509f171bb43a94f8786c20d9c7fc46578bd6195a000c001227109b6000826c871b00041c645d78002175a002c0010009051600081448c9b000432641478002051a324c0010c9129860008a60905300044144a41800229027c2c00124113b3e0008ece93f700044fd49d1800227424c8c0011321195e00086569043000441046db80021b6a36fc0010dbd194600086508497000412540c1800203021eac00107a93e06000906c8ddf00043774545800215123eec0010fb93afe0008ebe9eff00048834f79800243ca3edc0010fb53db6000901c9eb7000480f46e380021b8a370c0010dc13b660008ed89e0f000478347e180021f82772c0011dc93af60008ebc8fb3)) (q (ReplayFast.packedGroup 6 0x3e8c1538017137a0fcc019853312a62b7c57280630bd61bba4a9c533053e3e8c33d8f850f42254c5b28b5716e2103c2f587ae92a70a7c7d1853300be1b8c3958f850f1e161c2c984350cf6164402684cd166e18240d981ad0362272c25281ff099e0ac44a98545136e0ea47e78035156a007c0274533853e19ec3048b1d16262c5458c8ad3094a17ac29942a7853e19ec3048aa1054e2c745898b15094a3b1c2078aa2854f2a8414f8fa30cf6182454586e31d8200cc15385d7959a2ba457c816d02950a9e0ff83a920662a2c30484a500662a8414f8fa3009a28cc3718ec10bae123433d85910b0e13341b281ad06c20d6c0d882a705861d9c59e87f115a92a2e550829f1f4600cc55c4a339542175c23e829f1f4619ec3048a3316ae2d4c5898b5109422082519c67b0c123fe414f8fa30dc63c1c7608eef1466117c3f8803315c128ce22f8b5c8baf2aec05386ad0c1219ec2c8804d0b0e0a7c2668abb157a3e8c55f8a33163a2d942eb8b68946719ec2c8804d0b0e0a7c2668abb157a18245198abf1ff216342c9840b0b4e16ac7d18ac116c22d8c5508a8b102a1992560c67b0c123fe45608b17163217ac1ec4ac1836606b455086511d8e0ea4206840f070247ec00380b520392afe14f8b5316262d445638b55154214147ff4a338c1219ec2c8804d0b0e0a7c2668abb157a3e8c1b281b3035a0d6c01985a30586476455f8ff91d8e1b8c56d8a331d821fc47ed85bd165d2afe8ec8ab8957b18cc2394abb853e3e8c33d8591009a161c26686090b2616348bd8f5700123edc1d4803315721b8c76081ff1ed23f5c5b24ab9853e2c4c876814b15b914b6117921504590a7e1b0835b053e029c181852d076e01ca296c36106b60a7c05383030a5a16bc2dd86ad0b4514b62dd81b1036620441b28367044a0d841ad80a7060600cc026867b05863e7486c825984b22b6a14fc35b009a19ec1b282c3036206cc40885870b1a0d9c55c85310a5a18cc55285bb1f3a168c2d7822521b22aa45538443053d2a9e5538aba95732ae42c3804d0b2219ec29184c90b76108c1cf83ed06e62c142d14ab986b619ec2c386d8955740242358aa4954f2a9c3044aa996622ae455481f915552aee30481ad036244b2553caa701fa03ec79b4aa78c1206b40d8899d01ee2862552c5b51fd92a8e0198ad2954300cc8ec483fa15a20fa54fc365036606bc1b0836706b62d747d88ac895171bb4136836b16a527fe28183e48cf719ec1b0835b13fe029a33dca8b0b5e0d842c3858d06b61b4c18185310cf608b214fc36506ce08941b0829f035e06c45578b21168e2d2c7da8af4951746ec8104a818012419a51bc4b906992786004846d070d27762d78f2a93a711f47e449c993c62d0a0a5c6091e0e1cfc0a549bd836606bc04549b1893e3b1a4d6c7bd227a015a4c6c1ad035e28747d9414b830a052c79d897a831310340c446558a0619524bfc4a113c525ee0c292131db125be76c879b12db2d3c2f683e5035a06bc27b850302c603845a149678b0e06b40d7858d014e3f7c0b0495f881a3fba4acc49f13c520163aa87e08efb038429290848d37039c44042598da6182412c85bb0d3616bc3be469b96563f6c026836506b60afc2c8869b035a06c45a38b4b169a19fc51b89b101f22a0212ccb2b009a2c041b28367043a01341ad82bf04b22014369895e900b01342c88587035a06bc50e86d3099109661b28367043a01341ad82bf0b221a6c2dd82591fb6256412281dd0ebe257c18090b3100a029c7d4905692bf3f6c2c883650d3606b44b3896d168e257c588496d835a2c9c5868b230cfe061451b4967835a2dac5928b1b12bf07e40c28a1492b308ac2dd807312b2168c1b9921892b316441b2869b009a0d6c15f8259036606c43198811168e2d2c5578b4d16862c7c545467b836606bc1b083671f62090a12cc62f0cf501ce03985b504b20e9400390590b2216342d3900921fe124a12cc0730b6a169c3be407380e6170c016804d04b11df602685910b0e3cf43be4073836606c44ac8055155e01cc3048959166201341b2835b057e257c59586d31fb5257e0d981b112da259c01a899a80e706cc0d78f210362256402a8033009a06b42c9858d06ce00642d78307039e0fcc1188627081620144af8073154a2a8455c8a9f15462a9c0c2816d13a626f42e589c880e706cc0d78f21009a06c40398ad115c62aec5678ad303f6046c0b6897a80e706cc0d78f21037201344b78abf159601cc56081fb0236061479b496f836606c47a080bf10b2213401c884092bf06cc0d78aab15862b5c57680bf108a3d0a4acc36503660d9c0d88223043a0084008804e900b0c0429480a6806706cc0d68033003646fa019cfbf00651e662da804d0b22161c2d390391f4a1df687f84c88dcf1bb44fa467580ba17ac40240338da600ca32bc62f23d104e60d981ad108601341b2835b057d00ce5578b37036606b4421804d0b22161c26681390ebe18240198fdb16550d3e2068ec6806718240d981ad10860d941ad804d058e2d340d981b1094a25bc4d68b2b0066076a09cc1b3035a210c557878d069e195c0d2838f081a02d4005860906d60d940d981ad035e0d9c0d88953130600d401b8995133a086c3768f2122f6019c09c90851581195e30484a5169918260268b00869f1e340d981ad1086) (ReplayFast.packedGroup 6 0x3be4884847d160d20f65e4829517290f0622383c1070520762b98383088e1d023ffc4770ffe11ea401c62d091a00ca3e3c5a70706101c1b3479989c613123cbc5031d7d00ce01984768efb002c05b40338066301a3b9c03314851dc60198b328e8300cc5db473780663242399c03318e11bae01987708d8700cc6a946818066324a33dc033191d19be0198c6e877b00cc1de41e58066079230dc0330e811076019841c8c1300cc37545d780661a021ffc03307fd16660198736892300cc2484595806646822b4c0330ad1164e0198af284a300cc128459180661e5a2c6c033126d161e01991828a7f00cc8c045338066211a280c0330c35137e019883c898f00cc2cc442f806614fa1b4c033100506ae01981aa86cf00cc81a4365806641ba1b0c0331f950d6e0198fc2869f00cc7a7430b80663d7217bc03310390af60198594855f00cc1b4425980661b0a0e7c0330b3a0e9c2b6920308ee1de433741b3806606bc1f683f106e2323c1cf41ad806606bc0d68f22835f0ff41f641ad991e0fc20c5d051222e40fa099c0812415035e06b813322a9048e2828f78814f043c039c2df0269013601980df00260ee425d83a1074a16742d08139070a121489f8447090e3d4a019c04d024606cc0d7801701160fcc7d881ad014e287403985930b0e1644070905d09ee00cc1b589fd0f420962053c123035e06cc0268fb1002e022c1f980731f5227f43d0825916920c0405384f7167a17ac1f241898316403a026c04d0b26163420581230efa2d0c0c481ce853f0dac4df41cf806601340e78073024606b40d784f702c603847d489fd0f4205941f9830104b3048c039896d1679073e01984f723b60fc20d8c40f0f5d06261b7860900e6127c4df404d958a073c14f81cf0312013427b81b0809b048c0269084839f2b6c0918189035a06bc0e78259006613dc0b28301055e140c5a742af83122d0a12cc12300e60db44fe878f079a3ecc004807f081e47820e7c1cf006613dc1f78b3c829316ac0a441cf824601cc30481ad035e0dac4fe87b3036213dc0b183ef001201fc5ae89d3070d06c603986091686127c4e44189824601cc0d681af0efa038450e908509ee00cc1b589fd03121e8456d803300e62cf45a7840f0bda0f9a0c4c1230efa2cf4039812301c2421427b803306d63b643cd81ad035e28744b783f903120f9c2f68b72831306b40d9818880e7470409181ad035e45ec0b191c30f8d013600582bc806701cc59b84950c1200cc07c80fb039e0abc2dd81b103662044091804d0b0e0d940d681af06c216341ad82bf138a28d417b800b01c240e429582591f3a0a8217bc1230c120d940d6836103623ecc6648af5054203943b341cf892a073a157d0530b8600b40d881b3102201341b2836706b6096c15790ca827316741ca8382806700cc24a8139039f2c3c09181af036606c44088495009a0d940d6859306ce0d6c003800b005a058c0b082bf0616088c5538aa90b5e073c31382270b7601341b2835b005a0afc00381b1036620441b3830b04462a9c55485af05ee0e5c2ef430b8b4e16d41db82f7873e0fa41c14139824606c40d98811092a01341b281ad035e0d841ad8139000e002c0168fb302c60afc66482a1155609661b2836704462a9c7618aa88273048c24a9039027216ec7628f9d04b6096209cc4952072048c0d881b3102201341b2836706b6259c09c85c304b620d4157c8b3058619cc4ee413982461254304804d06ca06b41b3835b03620afc1118aa715520064006815f132e03f44d74033836206cc408849502460d940d68367239a009c05990390066210c09c89670446089c5538aa9053b16bc7ee4073824601cc3be8b37085e2722039c123035a0a740d78a1d0602029c8bd8af51f522634005860906ca06cc1b081b10dc62cdc37f88110f3216ec0398aaf1f3a0ea47ad82a105c20aa40f88ec321b22cc214ec29f166e0a741b68b3c853b0a7457a8b3d02460384842917b1db21e6c5a781b1036620448bd85ed07ce0f9420683f3155e45ec304811b1eb60aa41578adb165626dc25c8fda855f06c40d98811009a0d941b38a37005a0d344d5904b08863c7c11242a786da257a14fcfbf166d0a7602685910b0e0a742638fbf053e161c2c6852b024606b40d782a715be434c02e87c702c50a9e0d981b112aa06b44cb8095012626e430a89a4853f06c40d9804d0b0e164414e84c71022182457a811b155d0a762c3858d0a5618240268365035a06bc1b0835b036226ec5298a0d01ee29fc15f8af50236039453c8aaf10ea0a720a5c98313e1048e2c3835b0cf61b6433d829f036606bc1538fb11542048c589850102960d3c504414b854e19ec091829f162614041b581af03663ec455089bf162d048e01981af03660a9c7d88aa10cf616440268587053e133430481ad0a6606142eb812302962bdc44a414b8cf616440268587053e133415381af03663ec455085330bae2ae4091c609030a0f3434e81ad03620dac4e884a502961b8c3d98ec7210229844ca872b081a0abc50483f109ee1ef4091816d01ce117c54f4123861606b40d989630362265401a84df0c12048c399877305ed175e0d781b3054e3ec4550867b053e2d5c1b585d68a6718240d781b3054e3ec4550867b053e2b74574836b094a27f4763840d141226cc57042a7853e))) (q (q (ReplayFast.packedGroup 6 0x37c25a1ce4d093e398a50fc1b70f410a9e15383a6931b0d948304979883e0af20aec571067a05740cf4951803602ea4a7c51f07e125361408f4890fb21f45a1898c8fcb15242b582bc82971f944a8894d013e253a07ec14b143e03f407d897896bb15242b68f4696af15b428a841505792d562df84b9073d2d4e82f8b2296a32c84299c51d05790aee1b483fd080214cc26f83f0856f0aec15b82ae969f148c1f54b4d8016002457183a4969718c423d4a858af602c44f84785950a3d7a3b0c05505ca4292091c063024508461b28472839708440e546f7875a43ac59146c784c208ac09980b68d27009c855468f805a170c0f545dd8b6a0edc2d385dd0d261a3c2768a0e861f1b1c205426f83f60eb424f881f0ec21e1415682ab0dfa3b8c3e5803d200a07042e7826f1f5e0c3c37b438d86d60e32588c3b71621200e2d58802815b020c1808ec5001a05a40568346969308d41fc900e868f0d1c8c34b479a1a1ad46894b4383ee07f46804b3d8b06162486e4b29865a194c162497b852a35ba0ffc1ff0f1a2c8a43ecb9b12f62e4213fc27f10f9073685881cc86471aa459440858646021222cc4590516364a548c4e5089e12d454885550579079600c81e4966f01747bc4809852a40940fc890f10112cce02e89628f8f005c3e34b3187fa0af2597cd410d2a121c1c24adba2122dbc77c844915b52cae0fc883a964f0dbc3eb483f86de20fa592c48d1a9d2c8e1b589f6835f10540d741cf8b3e073a484c2a312112c8623d8479163f12cc58ec4890579299e23f8a669627018c2848b1307cd2c6e045915901192c662d6862d091a3c7c7c6865909e20d8258bc01920112c562ce85a10cb9030e1c280c308a21242589c6db0f412c462d383a507460f04587c5a715c52a062d5848d0c5a0dfc5408384961b26747e9831d03012c2603f800c960f008c7744967885a259a582c54f05792c0e2f6840f0f2d02ae22680aa8f3f1b8c39581008e6306147f381050e62205a352c79f0d492c062e08203056e07a257dc63321690b0e1618355054122ce02c88b295f301844c84af78ae2432257ac05b06d64262579c009000e16fc25c847b15e311dc1d392030ada151c8d282bc95db15b422382bc95d308e443482ae95cb09ec1b183590b0d2b8e2b9874095c3169c009866b208a3e7c19a84e30a9e15cc1e082bc926f0edc2da85a7097218c41d2839f000e002c804893708f52b7e803845e95bb1414230806306de401a56dc49106e2147c1f74ad786da401a56ac47f08c21ea43d88ee316d92b4e2f48ee5105e1a92568c63108f211dc28784ab05792b3e292840307fa100424382bd0e9215ec7f2474982d2058c18e8332815702ac3a44acd8cfe435c3ec4acb8bda14247bc4ac980a642947c640d3850e034a3f3c67f21521f9c2e84ac7832a1dc41154781875a1e0480249c7a266271c7624ac5817e00ea382c705007d26de7e089b701752b0e11a87a49583058c4f88166957f0d2430b4abba3ee1742085c10b02d1020e862852722660c0404181669573098478e4ab580560e8a39bc59f0a4a1cdc23d4a9f89762a7a557c40f1efd2aae32287cd0fad073e0e7847a95532a9c6c184bb1d052a9e25c84bd1ae92a8e8a588348e6f167c292873708f12a8614180d2953f167c23d802b039d2a2e1d39203061529fe29184789347100c1f744358ada002c00389a307020e1c224859f086a11dc287835a94f30db41fc80c0949b42341d3427d84fa3e6a1a5ca4d1e0d06761a5819c94c706840cf8a5f803a3dc2166c5cb059a3c9a4e4c4e507262722529c0211f3e0ee4845433b86060cec1154a43915a1b3251bc5ab0c5a41ca1a4c3490db128ce2448a1d142a162c2c08393146640441c39073000e004c319863107de10d4130858b072616042c484cd086a28dc06d83590db128de4d580b29467122450a8a1d07263c7c2c585890b02167c2d385ab08f2037c03f80e107de133421a8a331b6a385c51acdf11c86392c7238fbd06da018c0fc86f8946719e48684a1d87020dfc0048a198b3e11e250ac47308ea167c8314a0f8b4e402477691e3000e0bac81890388a7f0ce429f4a0d85fe0aba1d7c3c51e8907162e383af038922b619488ac934315c40cf499f9342267c0738a62934303ac07289a093e30cf40d0419d8afa06724cecf111f71266e2a78987889e0af2099c453026503de4c380f7133a03f44cd40f781ee03e452f49879432261c07d8a1493bb16ac1bf479d888e3d2a3b9c631096a11ea1a0c019005a170c0f590d91d861e741a0877293a7121c15e49cb849e0abc17e85928cf73be433d91f2939311241e549c5800e26fe1f689bd869e0fba4ddc40306d126e61b590ad2141040e15884a502051b0e24686c2936f11341a149ab832e064c058822f10be0c0a4d2d0e91dc9265e2dd8f64932b112415e481b903607dc0fe8e1c931b33c40fd8cf6930707e45d6497b83f22e4a4b7c1f9178925b61b687d91d8219341e88f6892cf106c15e496386da1bba089c113033d257e68582951cd125565078d0c8f471edc3d149538b860d34901856d057924de2b68547090e107415e834f208522ce0b6897a80e7043c08b84ef00e521d60118193021d1fe601587f88df701fc2d141ab8b6a00ac7b28485097606ac37d856d0ffe480c28982bc908f077478d81049087) (ReplayFast.packedGroup 6 0x169c0a9814d1cba257c7368e691cce140c23f91ce82a716ac70d8e251c3e38842818a66829b002c2cc80a10456091479d80090ede053467b8ca6829b07e404780090ede053465880611b2505362f6871681ef3cec2d58d0f1a1234346898d070a062b4a050c0090ede03dc117815303d6002c5b98599011e3cec2ce85a709360bf430b85790db21b940af85ab14860af42ad83a5092a08c4050814d02aa1024152816519ee394468383b11cad059609b80090ede16ac2b28c61076232b20a6ce1b1c323894281814c814339747298e6d0a0602820aaca690dce27d43d98155000201746524155930230e486f8c2c81ef002c2d382310b5e16ac15180dd011e00243b781eb0b3a091412f8253044e03dc1d390ab068e15d41dc83b50db219e4336821f025e0bbc157832702ca13dc0508f17029b386c67d87851c4103de113825f01ba002c2cc8b7300121dbc2d7859d085a068407b816506a60c9c90a817b05ee0af48d2838081ef00243b780dd04be10b40d08245046216bc2d5808f001616645b981eb0b4e13dc0aa852b167a151c2c4838107720e4c10f812f054a48541ae82bf01423c5c07b8d588143397468587851cd1023e005808f01ba03847628615079d023e005859900121dbc2d585a7011e116c0a689891952394c6dd895f1cce01841b6818518de1b8c6188ecf0e2a182c118822b014220620a6c00b0b3207ac0a68cfb19d23d1c683414d80161674004876f011e037c77685ab0b5e0a8c22d8599020e05346b38a21194a395c0c2805f052a22c4373414d83f2037c22d800b0b56169c2ce836d029a0e9c85586d3092a0ea41dc8f7113ea1b9c381806305c225ca0a6c00b16e6167c0a683b506ee0e4c108414d885a0db40fc85ab0b5e0a8c0058b7300121dbc2cf859d074a11c423484a9143a0af42ab855508121ac417d86150456090c1b18ae521c6266467b8696820f002c2cc80090ede07ac2d5859d192a38646d58f5d1c3e38846ac836d0bd6061414a8f8512c231bc76786e31db21e845d98c1b04621c5439e83b9029a0e8c20687ae811f002c2cc80090ede07ac2ce81071efe023c20683a721561b4c24a83a908be386c70c8dab1eba43ca22fcf3b0b5607e422f8e611cbe394473185eb1599117e7a78dbf195a395c02f90f2820f002c2cc85a71cba394c6dd8c6b1ccd023e2d785ab01c60a8c005859916e600243b781eb0b3a3dfc52d81f9143e0ee487284c3092a13042588107057a013c06b8409070211f42a9808f046206fc3a68753101a1ec422f8e610cca398a52dc5ab1c3638646d58f5d1c3e388428285eb1925287e00585991e7600243b781f9143e329c7688db8943f169c2d781eb043e002c2cc80090ede16ac52d8e6f1b7e32b472b8a8300be287a52dc59d00160a5423f8f4f1e96296a7bfcf3b1a1233a46868c6d1a0d03de07b81fd03f22eca7b8cbc517962f243748b9c879f16741d390ab076a0f3a7aecf5700c238627abcc7d00c632627a9c5ed0ddd051e1b7859d028d0ec623f829520b63d3c3d481f10e46269c1d84f4fa1ea400482d4f4b86ee423a7a4c0610ddd156e1b983770ab51b961da86e49e8f018c1b686e69e870a54517c1850d6a28ba79dc36f06da394279bcf311cca14247284f318a0a141c72d4f27a27a1c5a790c409070131be02d8c6e8deb1bd43444769a1ca0ed4097432b86561da2788c44b07d93bb68b5919703353b4602f86e69d9b0dbc3774a838bd62a0a75dc0591e0d32462f58c9098d717ac6354d93a1b643e24aec95d0281354e2f583f90245353e06f897499ef01843734c939e620502648c36d14d21f820f7c06312c503fe2f580fe8203002c2cc40ff86da1c62050c0bd0141015e0c2800b020203fc24a82a91ece07bc2068056991f14140a041478bda051a635c36f18d531c61b685eb0fc131be11a8ece98db17ac0a3472f8db61cba635c59d0016051a633c0610dd9015e122805692f3140c4bc4c5d86c60d74121833b0459316e28782bc85b30eb40fd87cf05b12bbe275825895c7111c571857315dd301e2328ed0976f15348c94b5d8ada266c5ae854907d23d320efc27b03be086a4a9c547234a254a5cdc4a915da2c925c8c1fd03812b260098ac8936f008c4db4b0f86d63f32056c52701592b561b78ad495d3018c5654aaf80c22aba161c2db0585267e11e8ae892fb267c4be4a0f8b6a283a0e2c44103891dbe013876e87830f04587478588fe1e12567c0e1159d06ae06f81aa92a700b44a9494d85c6253259ecb3d15d9020e0048082946f123451b4a7f8c6629fa43ac0dd10e91e762a4879c8783169c1e0404d804201325b9c5bb21052dbe00b8b6e8d2715b475d42078022081a29fc2dd0a7d0c8e2188692863f0c7c1914af38c622bca576c54915d91cde0708736953f037c54f499b89d6266a132c5bd04c910f6222843c87ab0db41ea4b6d8ea62db2326c36b0c9919461b6865096e3115c0248a7a8e0b0eb40fd870520512b7e1b78ade96d7002c0048b118b6a2c4246ac00b11a9277e27382bc83d716f4005883504b6224c0f589df0a7e08ba5b4c235209119561b785e907f2017432a4225844a087c16e90ca96c716ec3294afd85462d8a4bccafd072113766338c6d18be31ac62d86e918b9071626e81c4816b02d4219897896cb12bc15e4b63843e0bba5b0ce4b1f7a)) (q (ReplayFast.packedGroup 6 0x47c42d78c0d1b2e27ac6a844dd8b76108c1f8851f07da137424a89b289bb108c2cc83ed07e2145428f802b0202175c45882bd0da613742dd85f109ee270c212876d0366008401688a712b603bc63c88471a8503be1b789c301de2ea45c488b308062de2077c11b136a327c6438a0301de264a501c47f1f3a3362077c36f08ba1ea43d9872301de48124dac11b06de05346d98a0308ba264c4da87b3013606da501c47f1f3a37724adcbe31bae33445018d8c914f256c26e84230b320fc428a851f005604042eb83ed11620af41f981b30042270c1fa85bb084a281c69e8c77173e06b47ce910923e20dcc2d78d871b1605f4605839f1a9a19fc0da816d09ce229a503c95b09ba108c2cc83f10a2a147c01581010bae0fb445882bd09ee06cc1fa85bb07221ea47718f9d221247c42d78d471ade14f4604495b8b763e744ad4a03830a280c0a6495b835a256a501c11b10ed256e26e84230b320fc427b8021005a16ec35585a30b5e280c1c887ab101a19a41588ddf1c3a38844ad8bb294071664016842307e204042eb8661061a08bc1228e1b13030ac44c0903e89bb108c1f8851f07da16ec26e89b3885e0e7a26ec4230b320fc428a851f005604042eb83ed11620af40d98021005a16ec2128495073612bc0d689c309ee3e7426e4999856242e44c0d0a30cd1254e0fd86c489bb3e3443e84dd2212254c4c089e319c126064f18d2b19fe34bc3628d3092a7016402f8bfc916316ec2c7844f0da613241cf484780be278a2e7c1fb0b9d06ce2dd842303650fd60038598835b108c1db85a7035a0fd482548218b7209720d6c423035908061008203055d207e40f8a7314ea18e453b481f9042207c54948218c7a18fc54b481f8c762a523f8c0bf0e111ebe1c28f0f07051e7e79b8a4b1b72140c3454795903e40b47e447859f1e047c21585491e3a099c0cc852e8e632a7c2d146f1893a1fc2245c057091513ae37884eb0579011e02384fa8e2b017c5f746e780c601845f646e58b3a185c2bc86d881970abc12880ca8397004411c81ca8197006c0658a268cf300b44a9466d8bda1f822cacb910afb3fdc814455b83fa3bca260c36d18cd12c6030840f161d11c602b8011221911b602b90e086a7015c1a9445f83f20ac441d4405804e3d821e7c49d08fe2b7a1d8c40f1dfd0d8e24e89b2820b061424f810486a712e40e742dd8ea61d7c34342bf9f164122153c017080e0e0213fc4e90fc9099e01180ba80930124202425f81024242129c2e5026908466d3830c83bf0b740ef40d588a603520bdd109083204fa0b2c11f1f1e10ac8de826122c208ac09980b882bf23dc313409986d60264423810522d21cb404e8f0681330dac04c878f034a027c04d8a0281331bcc27f809903b9055602b8594827f015c77c8b6f2212048637884eb01ef10a415e408f80ae3be4201846d07dd01fe31e866680af023c2d7807f1be2002c2cc805701ee023c2d7898b024231ac6f940578b5e023c09f805719e504fe07b85eb027e023c2d78a2c80af04fc04785af0016289404785af027e002402b80610ede323202bc08f0b5e015c6cf80e11d9a37d202bc13f01ea023c2d7859d001604dc071815300ae2eb41dc90e5074615cc2388469081a28741f98447057a10046f980630fb5015e09f85a70b3a002c02b827f213d015e08d85a70b5e023c6fb813f01ee002c2cc8df306da018c37186ed1d72015c6ef907b056227e46fe86d31bfd015e2d7808f027e002c2cc8df306da018c371872b0b3a099c02b8c8c82a70ed425483a4829b061402f811b0f3d051e1b78820827f023c2d78a06820f128439840f793de023e047807f01ee341207dc427057903de047807f01f6041c09f81471c92359406f8e4501ee11fc4048ad51c9a141c3698e4e827f04fc0a3c07f0b56023c725413f81ea041c07d8137011e16ac2d385af00fe0a540f582a31c2e28d44ba8ca300be061437388b10afa066a083c07f011e169c72340fb811e169c03f8e4700fe023c57385ab027e03847258e451f7a03ec03f808f020d04fe03f808f1b69041e0fc80f681f73d3c13b80fb165603de0f58e16807f04fc01f40a18b1213a42708fb6811f16ac2d7859d001600243b78599011e290c050845b01c2037c1518eed01ee341c6b38a211caa329472b8f431cb503de004876f011e0284070836d01ee36f463f8dc30bd23d2207bc36d00121dbc04785ab1486028422d80e10b5e0a8c005859d01be3bb407b81eb00c6041c3738c94820f018c1b680090ede023c2d58a430142116c07085af0546002c2ce80df1dda03dc0f58147020e1b9c71241478b561b9c71041078a1217b4031836d00121dbc04785ab1486028422d80e10b5e0a8c005859d01be3bb407b81eb028e06140a68b470dce041a0a6c0090ede023c2d58a4301420384005859d01be3bb452c8471054d051e38c8d5881ef16ac2d38989195236ec7368e691cce257c51740a18b4e16ac0f580090ede002c2cc808f014203dc79d8147194e36e472f8e6500be14d44fc41478b3a002c0a38dc318da39ca0a3c59d0016140c2f6814713ee31fc0308f3881ef3cec7288e531c3236dc72a8e571cb607e479885e91e4e2b4a050c00b0b323cec04781eb0b4e0284115824501ee394c70c8e551cb607e43ca40f783d6002c2cc808f014208b417880f70b56) (q (ReplayFast.packedGroup 6 0x1db2068c4a9097612cc1dc8919057a034478a88108da33cec1b6836b179e12a4259890d12321b4415e8407060d1b4625986d1043e00b448c89168dbb3cec01886dd119212a4259891312320af42038307043e00b448b4919802e12247904917802e12a425982bd1f5a0a9a489cf3b0dba2324486c39b096612a400b83b3057a0c143b648c980623cec0d3836d06d63a1473f8e831cfa005c40584e50796162c203907722023a0436588c890170dac1b68e7d1e76202c06f88030aa30dac1b68e7d1d0639fc0d38e8522023a0435a867f12961d1436585510aaa2872464c6b5113b19fc4a5480b86da0dac6ba8e831a2a3c5408d8575099a163c2738741111e16ac33f8e808dbb1b7433947c78d963a0468a86b50eeb046c448476d8912404236ecf3b09661b461db87c68a23186c10f44c58c52155432c867d0ba21fa438182e11a3d01b678a806c886f00b42e1919c8823189c42582890d1d09a62c5858f04d10c1602b800c834f069c1b7836d10163942134c49311fd069e24a876d098a202c25d84b9095212cc28882bd04d2069c20d86330b76168c1b683b3122a2a945b985af2202001c10f838108a2177c122832f060a35f2197c32f128e249c2e588d6865f0cbc46485c711a50cbe2e685c912490c161b68ea5130238ba0d3c4c5095212cc28882bd097212ec0d382690589069e31984c50eda12e40d38aa52201069e1978465098a12a42598511057a12e4319880b0eda125418286b10656069a182c633098a16ec2d1876d0a221b5c25484b3057a106c25d82fb060a0ecc55285af06f2294c415916f15f90c1615787710c4a185a0d3c6b1034e0c14368432f88fa131425484b30a220af420d86330b76168c1d98aa50b5e45bc4a941a786da396420d8437034e0db470c8269805a2dca0d3c36d06d60ac44c08999122e243448c8913113a0cbc13485610dba0b5c20881a70ee9254e26284bb10161db41b6836b155236046be8cdf1a9620246ad45118c6613142dd85a300ae12a42c58511164124e6435863910dd22de46086391185052e1b6814b115e33146638c991982254c5c148af830a22dc4248097115d052e6768c8302962e9a47fc3b3070a0dfc00388fe922b0ecc010904f23f6167447fc4472099228e48d89150c7e23fa407c23512f9202e07784c48f3312fc5b2470f870e16441c2452987860af2262c76d06da0dbc1b58597092a15d436989391cf63a243cc8e8b1d1a13148d784cb1f1a16242738e030a52169c743867f0cca249c407880b0faa3b8c387838107e6100c4518c3c8e1f0dac1b78017187a14f468b452986d60dbc7c68e0306da39ec0018ef9070a0dfc61e801307e608d468b8bd10a7a1d4c3878ecb201e371c65a85291619256e0048057070924e636985751272002402b80df08d2133427283849273175c339489582da225248fc4db09122d3c4ca838292130dbc1b58e44915b22b436848b3923a248431c891e8edb1db47cc867291130edc54048818c220fc2296c31f0a591db63b685230f4728dc3378a808edb18ac1b7836b104a03bc4008c3d1f3a1db42dc87a3098920961b6836f06d63e6473d48018b56005c56d47a38ad620023b6c36b06de16ac744859709ca139c271837f0cb22c547c683f30d660a345618e0281b7209406d90c306b242ba0a5c11b029514de2cb823503f2181226dc4011661120e0c288ae88730fb45ab83ee87f714dc415837f06da0dbc6a085991a4a349c690867f127224cc49f888f0872136c1fd87a3090516661bf8d4110560e1c00b83a91e3e0db43b687b511120db40fe8ea31afa0a5408d859911011ed61b68baf17ba2f6c5eb82950cfe24223b6c36d0f6a2ebc5ee8bdb0eda2f5a3dac36d0f6a22267068e091a96383c439c67f0236223a3dac36d0f6a21cc6c08d7d0edb1db487a487386da046c170888910f21bfc1a1874d108206fc87a806f18911ed61b6836b15523aac3da82e08bb321cc2ec88889163301460c8c47183e312c4048c4880db046c420406b916201ac03688e2916322840378896914f0db41b78c4517aa02fc65f484794660af20c8c19106fd1db633f8aba8ce70db42f8c36b1c85176603688408b333c7c15145158ace40b44dc44dd890a12ec2d08f62895f17ac4b1442f979a17a45e343458ce60d12212c5d91381108e2d484f4877b44c47e885ce86970c3411741ad8a32316a080c7e507e103be0d6842307da03bc08084230b760d2c1cf844f07e214641de899b15a20fd21a5c0ef084616ec25c84b309520fc43f28451157d06b621183f11f2a03bc21185bb0a920d2c29081af035a10bc15e839f095e0fd61a486d90c2e0d64853434b9f2a152407781b38ade14ba077c101084616ec21289c30b3200b401580210bae0fc41f6876d0a3e145445882bd0be213740778d891ba633346968be1030a046c43b86d31ba633347598d2d1c6a017c0c282b102360d2a077c4230b320fb41f885150a3e00ac08085d711620af436988a7108e13742dd85f109ee270c212876d0366008401683f5221247c41b98c33073e1254077897f00b2016c64248a789ba1094634842313861374677884709ba108c1f884f700be25fc3698d36908f166401584dd19c6108c4e185990056137469f8423020216642eb802b06de13741f885150a3e0fb445882bd03660fd42dd8f9d2212) (ReplayFast.packedGroup 6 0x34948ef816f0e9905ae03680d3009e169c2d7816b043d034e79d80cd0912162c2c080a1009e012c0f881a706da0dac7428e7f179e35d426689190c620d0c61d80d31c02477c3a686ff038a015c2d585a708f23a0449283cb0e8a1ad444a41c58c6212241b6836b1a2a0b841d4895b227e0dfa069c36d06d639fc0d38e85003216bc7c68f1f12c60f2c35a8a911d01033679d806d009e03340698672821b0db41b58e7f0f8e3a12069c4b3004e107415e904b209a0ecc2e18f8d043d0336050804f00da3cec0d3848d019a2c7c0138b7281a3215c6c040cd86da0dac48b8d74814301b479d81a706da0dac25d80df00463a1473f80a1091a11942448e810d96345435a8ee918762c346e2817d12a5028603680231e76037c050858b1dd20db41b58f3b097639fc0d38e850096033474086cb0d6a22444a08d1501ce03a445483151215033603680231e7612f406f84b70976013c02581a705da2c9400c8531032604340ef89b681430dac027836d1e7612ec5e781a71d0a03d455484bd01be12dc0368919057a021400c8d1501423a042d5862d0a222c9489f854b1e7e0dfa050c36d06d639fc0f88c3b1c02477c3a887df0e9e1f543a686ff046a165c35a82950c0e42a41f98e7d0b4e0dfc1d4803d01420a04121832906410286035855911d902160118f02809f012c036804f010a004c27284e301410216036804b009e3cec0428b1f0ce502160428f3b05c619ca027c01300360f0c066804e810b01b400d804b1e76138448680d10192139404284cd0ae6285a025cf3b09d20ba40258135121a034478a8085896e037c36e88c880970ba427481351e763c5425e836d06d6021461d8013038a012c17690450aa1021625d8f1480db3cec04284a909760e6c58f8f1500da2044229844d14a501b60428f3b09520e6c58f83b309763c540d3848d09121b2c233806d0da20db406984b5068e2104446889510ae046c55291010c7a223c33f8ead0d6a3aa244ac891006a24a2446caa5110f0db40d38bdf17b21ad45ee9101113a2f5a420c36d10de210442b811b17be1ad45ec48579afe1ad46c244b586da215a1cdcf3b010a12cc25d84a900da1b441b682e301a612d41db83b3057a14446a0839b0aaa3c54443885797b631243f388571081221e212836d17820db4616885786da02fc6524425927221721a3c36d1a4634a46028b9918ca1ad41a3439b810a12d41db8f3b07320e6c21286d105c6272478f91d7043d14462d5862d147615542a58a36896b1b4479d808505c6034c0368f8d12b612d4003885706fe14445cd904b22de087a288c06d010a3cec36882e301a612d442b837f000e256c7c684b3097612a40d385110b6a412c50788ff15da188c15e85571582186c62e821a8a23021479d86d105c63e3428848579e7612ec78a800712b63e340d3859d0b3e16ac2d3837d074611e4880821f0e8a1acc22584108d670db42ed863d0d66223c44385c711191ace1b687e70d66249c4358933128e00d42fc8bd88d6718e435947e79b022f6c08d8d248d6724f42e389228c7b3a9c75086b51d45176e1b68891129621bc4948949006a171c5eb44b592b63e341718f45070a0e0410f859f227e45bc2238fb685c7004c1dc8915209e256c1c08fb70b3e44fa042c06d0da23cec0f8836d06d63a0c25a80850026411473e82e305da3a042a891010cfe0ea4025893f111e1f9c0748d1485db16ac316907700660e147e280df20e10b8e1b6836b1cfe069c74286b30d6a3a042d5862d1475021625a836d06d61b4461d8cb31cfe069c742806d1e762f3c06980bf10ba0b8c43786b51d0216ac316865f0cb2345451882ed0bb621041c2837f01ce021442242e390ba069c1b6836b05e6211468a80eb01ce215c42082e3217912d61b6836b0da230ec6598e7f034e3a140368f3b091a122474086cb0d6a07145e780d3068f02fc43741c586da0dac73f81a71d0a3cec2468e810d6a122436583470aa2169c0e2434786da0dac7408e830792350448941c580260db41b58e7f034e3a1479d848d1d021ad468a85970aa20e0c10c83f31c0208d408ec2950f4901b63688f3b034e0db41b58661097212d425e84ab154e3a1473f8cb3187601b42468489122e3a0415e86cb1a2a3c5401880130d6a0f0c4488929023a07141c18ae308a624ec4378095012e0d1c46141c583e20db41b585970b4e16bc39a8e01129608d48ef81c5223a1d3a036c36d06d61b4479d84b9187639fc0d38e85095618c40368013208a225474087350d6a258c02b85af08f238043a2823512962504476863d0502090c190c3211215258e1b6836b187618c41c3838500663454227840b01c215542ab8dc512a705b4454489586da0dac25c8c3b19662a9c25e86310b5641dc1c28033089e102c68a80e10aae37148b58185112901b61b6836b0da23cec25c8c3b19662a9c25e8bcf01a602fc0368d14924b0db41b58e7f1d0a3a0435a886f0e8a1b2c2aa847900ae41ca368c90d0da1246615e876d1232169c1e54347868e23f248bc36b06da2f3c73f8e851d021ad42448f130d961dd468a490d9e7612e433946dd802e16ac24690770eda261c1c246d19e761b7436880d10ce523261b5836d1d0639fc0d38e851d021ad448682bd0912246446490451a82152c489c89d1cf9243620383c30e421542464c4891432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec4848fe514120c5c0be83f110ca14640d6848700920bc411783490c2618c40bb8ad08093121c5048fe506d60124473889711be23b419d820b11ba07142d58e128093121c1f8851914123f9418a82e1044e0c6c181835706b20cf419c82a104863e344798ec3078e13cc024811101720252170c2e1113d0c562d58b190c5a197c62e91fe85c32474490836b038a240410582a3054223cc17288b3110a039c68d41c581d618fc68d416b864a1b3a04ac2e102d60c5421281c5012a207a18bc23108060dac2638c2b06d639241b582351be10c561b58cbd19722fcc6408cbb02da1ad445442ed891a18b4239404f884e013a03bc00306de0dac05f80a30e261c1c03b8231046a131c70142e982da345a171c36f06d607e40fe8e291fd22f42027c0ef04f60fa426d8909090e2af42398631009d0b861b58c031a362e5c63180bf08490b5e43388590b8e21aa15cc00720710a9e05f81f70eb509fe0108f04832b405c0ca8318830f0e94329800b1582066a0bbc0570b45050e0c288c2818f21a40c340c5862e14ec0a180c5018e05da13dc3fd080200e41ad859107e1086e20180e10e91036e01c859101b610041ad83f082d70dac6bc8dcb115e32ea06dc67300720dc41b9837509ca03340d3836d209e036c0b584b3097212ec15e85550a222cbc41581a903be2f5c31e8d7d0eea34820efc82b019a069c1b681df110e07f40fd81e3068238620efc36d17b607f40fd81e3068238ca0d4c36d119e236446b88790c721f9a06dc03907260dc41b9904f09ca0ea406681a706da0dbc06d89d9097e1e6426d855517aa3a5c74f8e991af6047446c84c50d6a3a6a08ec1fd03f6381c1a08e2c81b700e41c9859107e2036c01c83930732069c7e283f481b700e4272840901b5040600e8052807300e42a784e301b715d415e403987e6069c1b6836f06d63e344ad811d0072036c7a28007002e43f482591f9187634542ab85551cf638047428e7f046a077c15c86b51d01036e01c811d12b63e341f980db22de04048fc8fc5035211e42d0859f0746001c3a041a986da0dbc7038e991d2e38b46228537046a186478b82450bbd040608e80db22de00e44ad8f8d034e0db41b78495002e10241c287990b3a167c2d583a3156a008408084791c0e3a5c7168e9d1d3635ec45e86c4820315ac29584a90fc9036e01c895b06da0dbc1b58e7b01b6005c1c2859f0b5611e42a884ab0fc9036e1b6836b06de39ec20591f9227e0ae43188550807304747c683f3019a069c2018401020205ac10d83f10a4a06b413f84e703520e140be85ab01b600e20d4c101023a0fc40d684e712b615ac568827f08de14942018401043605ac7c683f3019a069c1be817d00720c2451d80da80730dac01c822b10960cbc7028c3f046a3a4201cc36b11ca231447388e111d621ec44b843b05ae173401c80e70351086e15381ad0dd5040608e836f06d604047a2800720963912080c403023a3e341f98101019a0dbc1b584e701de3a241708e02823b3e341b7836b023a086c13d80ef1c0509ee2b984db09ce09ec20183f3019a0a9c07782e186de0dac2cb8c3d1d0e08d419786190936181447085cd11d50a9e27380cd0b62045213dc36f06d603bc744421b823a3cea0efc5971152250407587a4823b15cc4ad8f8d034e0db41b5811d080215242ab8555227e0ae42cf874100260a8c72184bb1056077c0f1c36d1c22352c5d78e0d19ea046c44886b51c15077e1b68e5706da341c14a889b0d36241208ec573057a12a4255811d21fa0f041c285ab0aa104762b982bd095212b427484e712b63e341f980cd034e100c1f487a30d02045415180db07d20dac116822b150a212c3a4832f02fa3a4461f8d19101e381206dc36b0b2e08c424d832f1d2a3a4468c8e931c0a1ad408e40cd834e012c06d81df0ae6078c10e80cd080610041f484db06b6137c256895b08f2167c3a0801304f60a04121835d043509ee1f4822d04562a1413d874918ba0cec10dc20f0435033606d81df0ae6078c10e804b019a13941ad81ad146508762718b1c819b0c1c1c0837f23f6001c2d380cd043d078e0ef804b01b6069c2248447060e078c50e837f054e47ec29285a718ba1ddc17041e383be111c02580db08ca0fba0efc1a70096036c0ef84e509c60fc40f191090b4e14944ad8f8d07da0df40068c5d05c209ec0f0821c85c3161c115885f06b2090a0f1c0db0096077c2c784e509c60fc423785251f1a069c387867b0026168c170821f03c63174844858685c3077c271804b01b6163c27283f10e1e11bc292867b00263e340d385b718ba086c1ac827b0b0d077e02581df07fa04020efc3ed009505be2fc88e882d712a425984db021a12cc25484db082a0e4c58f81ad143904360d781ad07d5036e02580ef1211034e0aa8017001a0e7488440cd834e2a8a050c029003a087a036c5571581013e43486d88097012c79d81a706da0dac027806d0b12163c27284e3095a12a45e78d75014243f44ee810c81430dac027836d1e7601b42548bcf0956138c27283af101501b603680d30646013c066858b1e7605ac3b6806d01a6009c2c080a1072605bc1ba840501b5071645b88b882df3cec066848901a612e41db851107260e641d4816b0eda01b4013858b0142013c0f8836d092a3c7c2cc83fb043e348467a8d27180a) (ReplayFast.packedGroup 6 0x1b62021c0210fa200b4361802b0016001c2dd803706da115431383810b1616142c7844b066204bc1cf8b55092a069c22186cb0db20cfc0b481df0296034446c4039848a00f401b836d06de03bc74b8043197e00e40158021005a1f445ea8e2d03f608ac1178285093611542c2844b060e27c410f8097119900e65b9836d06de091402185bb1d2e126c84f841105120a2c14e87d31c0e22f411d8038808716ec0138431209a4254313403d806e169c39083b70b6a0dfc1c18307000e005c8259039234a03348f1868f0622112c58f80ef06da0dbc5ea8e071c5a10c40fb8039914e213201bc36d06de0dac2cb83f3009200dc73d803901b600f41db90391e4616d400390090a9e010c122822b085a08c415e84ed0bba3c2430c81f11d32102c30284231c0d010e024836d06de0dac01b8e7b007a00e481c80072012153c2da83b70ca635ec3358bd51e46036c21682bd09de177468f860f023621fa01ec03906da01241b7803706d639ec1cb803700920db41b78e97007a10240518043010e087c08ec5af09e9024e1658222810f00e41b6804906de0c5401b836b010e39ea021c03700920db41b7840900720dac73d8315008638b4043c32d069a10b417b404380920db41b7836b006e39ec5ea811d11a616ec20480db00720c5465f823b01b2010c0528e07027a231478b8087048a024c30b822f115610b40ae82f7030d04f611d803700920db41b78e99002e0c5411885fb0f762364195882505e502962d79102814700f406d823b0c4d00f61b6804906de00dc5ea8e97062a03544538043007a0a24853404380920db41b7836b006e010c73d403d862a035401c80370092229c430814306e22174268837506e60ea4433836d06de31145ea8e97197e2d7c5ad836b1cf60fcc00181f1007a1c24380870304e21c2c79487e900ea17442a08313038a0d34206834f014602944318563066e04f428587c50f861e0c3db8685090107160f8803700920db41b783a917aa0c54453803d0e061d7c00183f3188a1c2411886b71c59050e18a80d5006e0124453886706da0dbc74b803906d639ec196885905ae172c426821f05d616bc00c8f8d04460d4414081d281b700e4024836d06de0dac01b8e7b088e0e6a01cc04906da0dbc1b580371cf60c540668039080e114422991e30fa63a5c5ea88a700870474426403782860c6401b844f076e036c1b04037806e0c6418a804906da07140d380cd097212a401c840708a2114c8f187d3067a3314624910100850cf62c585ab091a0c8447f41c5806e050c070804919920eba021cea317b602fc16b40378c6e0c640a180e100920db401b804b21660c5c1b0833d090e0dec223845108a63c8c1d081c50d961cd401580430bb60e5672d86b51ca90dee024814306320cf42438361065a038418b836d1c32341c1be8b510a3a1dcc2d08e5921ca194c5948bc11e26359c08d82b111050d860708317089e0dc41da853308e900de1b680491caa18dc18c804906da00dc1bd81a7097200e4227845123c644041b0437b828601241b690b31cb50d861978ea6806f18dc18c814301c2012434e86b5006e0c5c365833d06f60de41b88361088e11442298f2307422d540e28b2f0bb600ac7894361863201240a1833d06e20cb4243837b01c20c5c1b6837d16a214743b985a11c321fdc72c8b291ace0ac448d433d81c20c5c23a84770a3a16842cf88ff057a43f48f840378c6e0c6402484b9067a00e42c5844f08a2114c48a86cb1252478c4378037110d00e606d83b700710cf618c84bb095212e4024854f06e22c7c365845108a6478c3e991011e26176a0a1c36d00920dac721833d0286113c1db80da82870c54024839d067a45ac25c84b3019a069c1b680390b16114429891e315024404365832f198237346be863d02850cf618a804907820cf41b085490ada0bdc20243618c6216fc223813b08e6015c1b88b4c867b01241e0833d076e101219ec04907820e7419e85bb0ed2101219ec04907820c541ce836d072a31d419e85bb080a43941da836105da1a541f4433d86da012418a8cc71982160c2bd856d05da1a54662867f06790e561ca83978b7643921cac3c100920c541ce836d082a0dcc1b88375072a0e5c1a784751dda0bb46a084650fce359c19cc36d08ce0ce433f83fa86730ce44a2446797ae046c690446586da0dbc4478877084a06146e889cf0cfe373a212cd831afa19fc6c0441587820124202c4470b7610b41d2837d00160c5c7a643c1878247521fdcbdd0236349a1f4c31500920db46328b831982331c63a887319890f061b883c100163d9a1e0c049062e11d42b78f4c875f0db472b439d8976037c015839d1eca0e842d0837108ed0e7606f84bb16c60dc45ae84748737113c8ea431580920db41b583151c850e6606f802300e50c561cc8315088e009c1db803920710e6618a844701b601241b6836b1ffa390a1bec54f13a50cf64a2888f067303e4460431580920db41b583151c850c961b28abc862b0c547fe43218b4205ac34c835d05ce2cb20b5c5a1162a05ac32c431986da01242f843178a92153c23a431580920db41b58e43004e412c5b980da85c3046c43c4037806e236213dc0132221025e04f80971091082e8b083f0838b00841d0404981de012204ac4870359013e35a8cce809310041fe8403009e)) (q (ReplayFast.packedGroup 6 0x25a049c135025e0b7c086403d806e3c7c0018077005a01440518039007a231c47a889910fa03ac07388ef04a621fa025c049006e01dc2448f1f000600b402880a30072265c097804b007a231c43f88f510fa039c074889911de153451b82a2809701dc244858b0b0200dc051804b064a0d22025c581034e0d22024c437005b00dc03b8003019a029c02380930096087c016834d039e3ff421682f7091201241c340878912021a049c077006e028c066804709aa1cd41838f1f07661224043816f015e029c00c85af01260af40a190c7000616ec3b7813f21fe12d428086cb129a0344162825d06721d9c447863b1121021e577808682df00dc03b80a3019a0c1c1d98f1f0912466415e40d180060db421280d11295058601b85d8827f10b47b340f9917e250c07c888a815f00dc06680a7008e006478f807701460c1c2d783b309123dcc049c0cd050e2dc41a1841d069a024a03bc0031e75012630d81de808f0ae483c4045804e04243b7843104c20c8c5b98ee9008e02da001c13f0092011411380ef05120dac1b78e8902de09e461e803707da0fbc1b4840d0ada183c4958e0304860d54193819b1b8e145c0018009002605845e88183016232d405f807710de17e44334003851200dc14b82bd0006015c7a8822280071034024828901de0dac1b78045187a00e4001800d02c202bc3b18a63196a00a45e882a71c51066e0b780ef05120dac1b78e89009200dc1f6860f027e09e4022836904860c9c0cd82e91879066e01b88a1114a17e4454416f809204fc13c8045006e0ca41b48242827f0a24077836b06de011461e813f00d6404c14480ef06d60dbc02480371d1205bc30783ec80d700dc035413f8092011401b892b07d90126115803700921c8401c8045027e215401b828906d60dbc0778045009230f43908bd1017e3e3c65a413f8516482a024c28901de0dac1b78e89051203bc1b5836f008a30f401c8037009223e40508e03046a236c788849a8143425c1834049806e00e447885f9027e23f2022c6c1008a0124290803713e6145c15e819b01421854884419b8b56123c77c40a181de0a241b5836f1d123a3c01c8e8b0d961ad447e4045806e0fbc144836b06de03bc00b80371f1e26ec8848e031d1215b40e2834f00ae16ac2d3800d1d0e0b8c050860f008a232c46985f90bfa23642ea88c4808b01140f0821e81430a241b7836b01de32d46e38039118e02846bb819b09050716144836b06de03bc884856d1376380c01b8f8f002e00e411183830702169c2a38e870a5e0b8417181c5015629ec463428981de0a22179c63115a2146423c42e1802e2c6a16bc3eb01f7105c07d4289851200dc1f683ef0a1e16ac24684d506b60dfa144c03707de0fb4144844b035a183c115849b0b4e0f1404a837e82df00dc0b782d70bf617fc49742d7806e24d42fe8948851300dc1b583691c9200dc1f7850f06d60a8c5b08288851711341f64289806e240c48385f9115a242a07bc41901ed05be01b88ed02de238a09fc3ef063e08ba09cc13f1dd1036e1b68e2f1a4238245eb8d7d03ee0b82028c0a300263e7c52983b90042014409c859f00ae113406d8380844b0e1c2cf847680d701ac42d884500e221420efc007003240e410f419981be12dc011819900e5073e02b81ce821b037c7864039807204341128245121200dc0ef8f8f07da0fbc21a8289060a0e1a144c85f045608bc8858f1f002e090c142c359060509c62c085830925089601b8909090e052a111c00900ae0e0a0efc037228507161b5836f002600dc1c185ab1d16015c1838e030e423a1c68b800d0da60a5400e801f1d1a35dc22f8e28835326fc1c1415d82ba052a0c3c50f14660faa0aec4871309052e1f683ef082e06b2086c673007300e40778f3a814f3e7c2ce90e4809300dc1f740398072091405380490b3a167c02b837708ee0e4c30b4049814e0ecc01b80a300720914024814b1e3d021e2df8b4b00162a2a024c037048a00f405383a907660ee408680a30092089410f8359069a021c519830a810f170c016834d006e028c1b286790ada021c36c4049806e091401e80a707520ecc1dc810d02ba1354051804900720db4347813d1c5e3a8c7048bd703ee16ec46b88d10c2e43fc2d1842d0c620c2c1a28ea505461224519854b0cc6228a0aec4d50766028c6a085bf15e60e1c2448a8b04b2057209ec03707520ecc1dc80a3029604f20aec00b1695052e24482bd085a177a0a1c0df005601cc2bd857109b904f63478037007a043426a80a300920c9450a838720ca27840038af30b420e9c2b682bd0a96045c12e8096822f04bc0f181a910fa07f43da410d806e028c024836d0b2e033425984b90976087434782bd1e3e14442cc91011a42349c692887d0cfe174a053c0370146029c1bf8383000e16ec5b98b1f0749012e025832d043d029e01b80a3009200e4122859d0b3e015c05380070702036c20d861681b7122458f898d16a21ffc1cf40a7953e16ac02b859f0b3a00dc0518049007a0db41d28353034e033425991010d1e0cbc6be8e2f1d4a18f45b982b116420af48a5854b1235028e24383b512b60dfc1c080070ef101260d7810d035a108442340398072091401e8048812f029c08b408795e60d4c1c34049848a16ec115822f050a126c22a858508960e7c5aa833f034e) (ReplayFast.packedGroup 6 0x1b4c01a40e7846a0afa021c0e7006a36dc1d18fa708b6370c02185ed1b7e092c67440e7806a039c6dc41278792049a1d1c5a71e790e860308b02873b3bbc18c439b83c61d7a1cbc23506850dee1138a8d0511000e001866c857f000c15f403f800600fa0a6c00302990dd60018eba86e7000c37c436f800640aa1b6c00318dd0dae001896086cb000c569435d800626921adc00313590d6600189f882e3000c0b84001800600021a9c0030f790016001800486a3000c530434d80061c620dac00303690d260018a40868f000c7c2434380063b3a0bcc00302f1030600180c0867b000c5b6433980063e0219bc0031ed90cc60018534865f000c902432d80063d6a194c0030dc50c9e00186e0863f000c76c431980063c1a18ac0030fc10a2e0018ee48513000c3eb425980063af2126c00313ed089e00187d8844b000c4fe40d580063d02068c0030e9500d66d58dc104b236dc6cf80d1006a081c1888db71b860c6414440358006116c1268db70b5600d406a82251b8617b47728eef044e004c14542259b6e370c2f68dbb031636d206ac5ab053a2e8c0018db703ee370c2f68dbb164e3b940d387cb1dde077c015822521be0ea483f4035806a03546e14253800617b44bc40d58006140c2f68db5093a035400b8ee51dde0c5206ac50301a900d65708dc31746140c01a801704a6402201ac035000e40e424a80d593c601746084035876e2b848048b11027a41e4789802703be0b1406a8971135e00d453e4227844e2e9218cc25320890c5624e8b5320761172153c3f30e4103466cf825901a20a9c6db8313840e0c4600187e10eaa36ec6df879119d10a9e1538db881a303446db831107920a22188c0031b8617b477287df0cda1d542d38289208a11f46df8ce9052a43d4322830b83e22baa068c0d11b710a266e18ba3000607dc6df82890cd90c1e1db85a70d861234444904b0d260dfa182c1fb01f90ba62f6824b19cd0b8e8f18f890bba1f22163c49d13c50a9e2d58f6e853b004c01090e5077220741d14259800609646cf8db71f3a36fc6dd81f91b7a17ac3f08289921e33a212cc2591b8109e6001902684b3169c6cf8db704b20a2413c80131b7a17ac145c16f1b6909e682c82788513169c5708f5504f109f6001871e84f336fc5d181f7025e33a212cc2591b71031606280cc84b3169c87f425388fa192210fc0030bda087a113c49d21bd08961d2849521bd087e24e8978841301744c842078bda370a0f1c0030dd9078606f82c483bf0ac469d40af897602ba0e2c1f901f9069e0fb80fc833716f47ce418b875a26e20c1ced70f5105f6009816f893a1452093c0130202049c3d740e9893e03a20b4c3b7098505860e0874d101a19920a1c49d075a0824814413d80562c42097c47f052a43d47a7883b0ea2198c3a1411789420ac42cd8f1b2171044e001880516d1043624e855a80ff128415890b910761d7c3ae87b1102601fc85d40fd80061d6207cc62d14b903ae2ad8a550b2903a608d870481cf18c48f440db80062aaa068c5a51edd033636182ed09aa054c57683a6818b12e425984a90b56123428888ff057902be31680df00562bc47c940ab8b5a13d2052c0031ea5028e20683bc81430f1c294408ba006278a043c40b090e1cca03bc447160901be2b589de80d70ac404c405180061c5a025c71d19b9012622484ea8087140c2848db8807b044c08740398942002c760872b1d720694206818a806f000c377402d88e2081a001c02d000619ca016c077005a00dc1d9841b16a900de03b802d0c6212e401b80a30072015c09d825908ed00e603b802d15e612e401b80a3070e021c1c1402d806e01dc051803d12ce265c01b8077014600f44b38043069a3d9c016800700160892016c043006e01dc05185bb073e0ecc7b3800b131a011c26a8695007a00b4001803906da1b2c02480a10096231c47e88fb11f2172431e404b80863d9c003802d0b760e7c1bb80491fc63b0c14e803700ee028c1d9800b131a00f426a86cb057a157402386951ffa000c028812f014a09f4068800306da072425a82270ee20b6c577825d01f20ce407e889102c203144424049806e010c023807709aa028c34a85bb073e0ecc7b3800b131a00f436580d106ee001c23e8ffd000600b4028812f01b6078c024813d04fa012c1aa835d0eca0b1c25a8347052a097415187668097010c7fe85bb073e00dc0018077005a0144051804709aa1a5409780db06ee11f47b380070766012409e82a3058a0bbc3b84049800600e401b836d0fa21154425849b0f7e23c442a88db00de22c2021c03700ee028c001802d00a204bc01e81a709660af41d9841b16e6088c183832322de001c36190790702301c1c186950d96036c19880d1065e1f44312804308fa00dc024804b09163584046822702d1012e001803706da022c90a806b116101260d386cb000600dc1b688530eca05f425a88b1110e0d1c08d8160807b00dc0018077005a0144051858109123c7c024803d004e3ff421883232096069c25d85111a8204bc06d81170d9a0d5436c403d809200dc03b84891e3e162c001802d00a2028c0258a3306ca144c2a58f59007a02ac3078af723c6024c04b80db015e135434a8116815f00b48f1803700ee28cc2a5858b01460d94244800300a20e4c28886950d65025e25d80df0056))) (q (q (ReplayFast.packedGroup 6 0x7e48ef875321563b74206867481cf039c5fb409f80e201040bf809f01fe397c0a784af1889053e25783491d2d03fe5708e5f185e08d407f83f901522f0a07fc2bf17a9027e0208e89095e39ea038c04100e2027c07f817f029e2fd42578bf8829f09b43a9814f1aa632aa0a7ccc30936330207fc04102fe0c6477780ff048e2fd207fc3191dde09b43a982b8813f32cc5f98d53197101c6020817f05260b240388c2d01fe30ca038c2250f420c6439f826d0ebe1d4c0d785051aa6399c0fc90f9037e0914118822905e2053c0a88071013e0f820d7c5bb1f3a06bc8ef81f91ca506be34e81ae85930c64777826d0ea60ae41238c2c85732b841238bc116d23952149c0411c860a4407f8c408523354c724424995ae091e56e87fd08fa125415c9008835f00043af8225167e2cec72b8e5303f243e418a83730492091c2f782910526118a0cfce4b191e34120bfc06300be2752020c0410a46268c020817f031318cc291845282ff175c02041558b4e0f145b740a780360592043c0bf075a07ec7f883268083029c02086bf05c2368a020c6bf010e0104069c5230c66175c8a183f123fa10a41be8450808301040538db8810f021c06984032285034e05380410d7e36e2043c6bf010d02a611a818916d1021e02080a7182236e404380a900b215942eb40a9814e0b246dc40878082029c6dc85230bae0fbc6da800900ae021c8f8819e814f1afc0aa8d9f035e116c0548155035e029c069910908060fbc27b840d1e0205fa1a7c017069e2dba0bfc40307de13dc884840d0da645dc6a140d3835e100c1f7851f0e36034c00b86c1054a182c0bf40a788b602a420183ef002e04847ce84f708ca029c6e48dcb03f22574675442181de36d20d7c6bf02aa367c21084391daa05960b28023035d108635f815518221afc210815518fe016411284371b76169c7d283631b81108635f80ef02aa36d21afc3ad0b9d06be21586c71f1d055622d82e081a7100c23086a0814f100c00b80d3035e0554053835f01b21d920aac60902aa09fc236419f8842067a170c9e705c110e6215826122921df21c0cb2305df1ec43c6849d0d750b860208df500823234170805f008213fc1b18a1285c30104108c0ef1be1067e26d84388083279c0204179a2823352020c179033e023c02082111cba111c653421188ca05e20cfc1790082175c653844708ca3972067c357033d01064f381790c16116c10881d5026e005c201910902420a5c1f7871b1f3a147c17082a3057a131406783c716de0e041118b0909da13bc36986a100820b1417781398dae0aba054c0170806442414b83ef015204e2262c2a51aae03620bcc9e702f1130e25b8c308593175c02b8f0b059112de61b8fa7186905e610884b702f230c42238bf0896f016c0bc843709fe1e3c25b8e5d0bae015c16444b782f2016c27f8363086e39ac80f8e6712be0db20bcc17917e205e425b85a7185e0b241a3878e896f05e42d38fa5096d12fe3c687b1092512de61b84b593a20d8a0bcc05b0b4e13fc3c784b50592016c0f18d09229e39840bc82dd08fa41145e142c98a4618cc8a18087059112d602d84ff06c6169c7d28d11229e39d423f817889574504735449b83f2477a249ca99205a4282245c6970685021e1fe854f0a46021a244c7530ebe2a3a241c4a506a1120602b8afa88df40fc731421181de0842236c58f0b12005c201817f0549117621b826d05ba2e1a108c9e704221172233c017080626fc5b740a981520b82108c21113ce119600b840322120fbc2d3834f0705084610890591c9230ac5b0836c842308442d884650b7246f4186811e869308d41a4446588ca10dc72344618142088a1cec39d08c1119602d805f17e5117e2508980824304842ce8969002e100c4de9108824316744b48ef92212068c09042118b62117c360823b0856047c8de82610c4e084222fc5b108bb391c2238ca28197032c1288a1a884310844a744558f460bb2229d14323fa1004043845192b619bc239444b8736076a224c05b086d0d461588350888f017c21b42d786f2122416b444380ba3afa211c5b9084510de0f189f4884b00942dd8db4884716f46d9441d804a105c2de8daa882f010c6db8d9f192236f216cc5bd1b5d010e0218dba82c30a540fc8809216e0582086c2d90651010e2d880258086009430d8db7021a370c63f85ed00c2105a174c1e306b104362228042804b010c086919f1b6e0ba4012862f23d2015c6da8c7f1b7636f42f58aaf07f2089c6088ec1002e3eec88683ad174504361748d9f008604346db441b8f1a3b742bf410d9f3a106c6da8dc11b7e36e424e841d1b7619fc0868ba3003e111441a8c7f0552103c7f0441d893a08342a28c7e883743fc6de8057131e17ac63f8db500c2103c1f443eb80c20faa20cc49d0a89105e1688db487f70fec1c84415894a0cb20fec67f03fa1742208c57d200910263198730880b01842078ebe87f73bbc14543eb866209321f4cec720ea3afa1e0c5eb076b018401b43af8f1a133a1d1cf91044d0c4e57c8b2285d3186c0214207852a0d0a021cdab006b0e8c01a80431b6e0c4c6db8207006a0e8c22d8da51b52368417440359f4200d2188c01308d9081e6dc8043075e0e8c6db82070622367a1d7c0350c623e5a1d3cec1044d0e9625c8631027611dc2b790ce8747) (ReplayFast.packedGroup 6 0x1ea43d887231dc61f3419e823680e701cc8f28004825f07dc09743db960e0dbe4ce8553161901ce22880051daa01cc020841d06de39421d3c05b18590dbe5e1832b80c60a460f182dc8493009c81c422989f602da0d5c0171621051661691eb178101ce0398041083a05140318505033e0b1c2d38fa50dbe35c20cfc50500c6169c7d281ab1aca25fc726414580e6010420e80051ace169c7d28e59028a1d7c85c81f71daa2f0203fc26d05b901ce002802300821074039807f00c614140d5819f09fe0b1c3d98141035e3ba425b41af8a0a281457a41ab80c609220cfc0231dd20a44615417983ee257203fc041000a10740118ee91e3230b45e0805b03ee078c3a991df1ca901ce683806300e312bc6864005808201c420e800500fe00140208071083a01cc0708ca700e600140208071083a037402b800b001231cc5888ec519463e94122849f130232ba002c04100e210740398005035601840d74005808201c420e8073000a038402b8a2112e613043af8ec51f4a09142374005808201c420e807300ae002c004819f00c21a2c5888fa502f2001472c419f96d6067a0d7c1e30ebe037402b84371d8a35ac122903f095506ae4e38e52833f078c3af82250f1e037407080571d8a3e941228179033e1bc42a28b4314ad067e6b2903f1c9905e604f8e4282a3127c2a2414f87ba0f6c78040ad848a1d5a039c04100e21074039807f008201c420e89c700e6010472983c11ccd01fe4e38ca880e70104038841d00e616c47629133048a08c40a7807f015a32ac2f583150eaa070c7ce8696815b08c4030840f0da602b472f8757178617ac15387da815b0f0420c8e7080ff01fc6518cab0bd60c543aa86f30d0e2b845c0407f829e3b14122807f015a17ac1b784391785053e18086330a4e453c358832b02cd02b672f8e490c6642cc0d580ac80ff0f047628e49229e1b4c73785b11ce20edc57082e3178e183c0fb8ab500fe35b2085c23101cf3d7c6304099874e1bc2039c04100e2107403980838a4e42cc0418301015a042c006407380823294039804100e210747629133048a08c43ab8bc10da6394472c8f191ace0ac424f809880e7010465285a7008239440208e430b6a45048a78e591cae01cc6b380050562128403f88170cce07c40fb867d17820efc7844073a29e395c8a08e591a0e04bc0fb8f19178101c6020807100e605e422d815101ce018c0a7844700ae262424184aa82a301c40bc80730082054402b84470f72391a0bcc07300e20104073819f00c606bc114806300ae1414163843702f106be0d784b10752103c03184ff0f4214141f083f30445117602b8a6a833f0104038807301ce018c0cf822900c6015c21b8cb700c62b7423e904f08b9114e2dd829c833f01cc0d7807100e601040cf80e6878b015c255419f80c608943d984471a16323c02b8e471cd216ec7aa40e781ce3292039c071090201c40208073078a067c65380630a0a0b1c229446d88fa256a229c0571f4a32ba1e2c19f19490afe02b91411a21067e0cf83c509620ea4207805f044a1e8428282bf01fd067e728805f044a015c7d2809f8f661e3c02b800909263962039c071008201cc5b58063044a1ecc722914f033d01ce00580091622390a038c04100e2027c039846d08a632940318484891319fc2ad4485890a1a5c13c44858c6616ac664848d092a03ac654446d813e12140208453194a018c369846c890b027c78c8b8082c317ac5914073813e01c40208489194600c409b816100e632940318c6103c61d4c0fb90f5195a11b425c8cc880e718cc01584850976146c23b803d00e648441ab89a082c305846514489813e2e0404f801321c2328a236ccaf195231cc0fc839b873642e2231c96716a911866b590b91cd5027e02f846108a6027c038846d081e0fa42f58463071a399a236c05f08a601c423681f7088e078c3a98d0b1c8e43d42dd80c51cd111b6229809f08c7111c5e244618082114c07342c987d209fe2f58bc682c318cc552409f80e2010404f827f0592103c02f86330652078c1f485451d721d4c2f584950da633245478d0d1cce058473742c980be103c31984ff0a8a1e8424a847b09ee0a9c1f0427f80be078c22882c8813f09fc04f845380e211462d38afa88732b84722441b977e1c8472483f31dc10f561f990548527106c126407180e20a4c0208e51078b29c427f83b998e2397a170c5eb1cbd0a4e03880410526329436982e08693018c32642e180c614141638cae852701c44fd89d10f1e0a4c17086f10da61222170c04113f60b264fa8e5285270104038805f13a21e84149840f0962141407f83a9057f0f841f983d508fa0ae62d3837e8527453c32b805f1cb2395c123c3cf1a0d03fe282882880e303fc0388ca6845310dc6654071808203fc0388e511c8a43c426082dd178506be2238e5c81ff01c402080ff035e329411490f100c61172114c063086e32da0d7c0ff008232940318249194505466528063029f10dc65440ff80e2010402f826d01fe111c72981511ccd03fe02f83191dde010407f8247029d05462f5824c829f017c136804115c20b745e040ff80be09b43af8753002e169c7218add08fa41141c383f3024617ac3438bd281cf111c729409f888e391a038c04102fe01c404f8cb5197e33345fb80e7170a00841dc8ae11996)) (q (ReplayFast.packedGroup 6 0x1d7c733907b178d020e1588e70808718b42dd8043018900d601a83a7000a32341d38035000a01842dd8409010612bc6a840838da60f340028039082e020c2dd90ff00ae18cc830847709ee0d6c2068377073d020e24a83511bf900fe08d803e808716d4021404d8bd617b470a4035806a01342df84b9019901361968caf196217b41d38c8d006a116c2dd80af000631cc37986db056215940d38eeb17020b3c6544043860e1b0c0a98096806b16ec01a83cd008600f46394043806a0f34021803d897600ac09f8f650ff200ac06f84bb009a054c041803d0126033c09a4043876a17ac2f68d98806b00d431883cd1e5618c425c8057027611dc1d28513090e0ddc2314035874e00d41588caf078239c201ac043006a0cb46574035874e00840ea83cd065a192c18a82270de61b6c406903f006a09140ed822f085a0bf436c42cf80423eac3358495066a0efc1e6832d0c960e8c07e867d03e2179431182ce865b01841b742e38bd617b4739404380860e9c17182b11bfa39ac6488e7085c70e9c02183cd05c6018432580fd0fc63232171c1d507ba17b407e881b13062f12167c60f10be3fd20a2c2e32012011c31082ce8087010c24a804785c6188402340438b8a0e9c0a282b11cf2010c1714145878a32bc73c8a4301ea0e9c0ea82c500c20f84151832d028a29bc14a8d1087c339c435a8e74878b0f141ee806119610f762578e72878b17b41ddc227101a19a2196cd39065a2faa04bcb73012d0d861e6836086df0894257836e874f186c1b3436f800639ca1b3cc9500c208946388e1e86c301847ab432b8e0e0c9a0cac5af032909d6243891e831b09d40c6408780b2021a16bc48705ad05ae2ce816a85ef123428842e38b6a0b8a0c8c3fd03210b3e2438b1e8437149410d42cd800e334a12bc47104ad048600b8120830f10040c3426f80ba1b9a002c1b9000908a672b86291cb1076e2dd8a4c831b110416640c38b4e030a04bc0e1012d051e5b589370b6a177417186c3060e18b41dd8096808717b42da83b70ff2169c5b583cd0c42011c25484b3043a0d9c15e8741057247e42ab80071582412c021840d1625011e81c8f23008e001c216837d201105166aa8bb1065a33e204bcb510a262c82041c02b097601340a98361012e15ec041406d8a2603840368a3281970af4070851308ea154c560408385ee144c519407f800a37d2032c47d134d00e60708082800b051403f8039008200147298a450db631c47334005828a019400280410452038420e80cb031a341a065c43700c60e9c4fa870301c2002c00480f501962f04438876f1c85032e30580c9019620641ab82310fea289a01dc11b007505160ed80650082051c0a2818d13ea1c0c4388d06828b051c1378005008206340a2414784de051c01c8005008206bc729808306561072137c14706de076c03280f5007200140208e5300ba3b545e281f713221d7c369846083b7076c0028041059e09bc0c68c2d002e3b6a137c26f03b60dbe020808308921072167c1db00820634721426f83b608a603f8041031a39420edc0391c8e01940028027007201fc72e80411ca6020c006841d15e6018c73581e305621d7c0ed81f71daa2f12032c07f00720104032898912e63d1c3944065807201946b58041031a359a032c147045201940028041031a2c1c6164065800a01040328449083a149c1b790c48453051c01c80050082020c20e8229160e30c2114ced5178a07dc0b8875323be399a0a3c07f0082394401c818d1cb9042661591eb177d027e5f391eb18a501fe002804107ba0424114809f028e01fa114c09f031a042403f803900820b3c20e8ec51c8e091422e845f1cd5042604f807f007200140c68a3d00c608a40848e46845328f428282c7078906de282819f8fba40dc7bc409f833e01fc02b8041036e29a48a0809e836f01fc00280410212390a0cfc0390082394a0c6c041045101fe0028ed500fe00e4020819f031a06dc114c437138e018c20e41b78082001401c807f031a06bc16e833100c60f720c6c09116762cfc0c68e52833f00e4032819f00ba078c21b8753178a2da473341af986247ac5e2418d985a051400b826f1db6390a091c123206e2b7203fc0051daa063411481af00fe2e720d7c229031a001476a81b700822c1c4e3807f083a2ddc0d78b948453001476a80411ace2c1c0cf418d800a3b540db80390082394c6b58bc5160e07dc6188d0b00ba06341228ec5035e10720dbc0051daa06dc0138ee9004e09842188b730451067e01c80411ca630b40cf8bc0836f00e40208e471c862efc03fc041138e1074031807e833f01044e3841d00b601fa039c1b7062900e6002804107ba01cc02b8afb0072018c0cf81e1844a0ee20cfc039000a01040f0819f0dbe0f720cfc1e10072001402083dd01ea067a0f0d14f00e600e4002804103c20f768f2841c83c30f7402b8fa50a0a018c0f082c709fe1ecc6478e7483c307842f58d0c87bb0f745b58ae687bb14140318b6b1c96341414a82790835078602b800902de0afa0a3c49f0ca2051c1d4846c807301cc02b8fa5008239640398041000a453c01c87291a0e395c14a80571f4a07545b58e43056212944d48e51054607845e08a6d08d2411201cc0571f4a396434e8b6b1c86127472b8d0720b60f743d580390d150f7614a847f20b6) (q (ReplayFast.packedGroup 6 0x3442123c6f1048d08de4e887a11cae103c5418e6e80eb08dc03a40f98b7a03e41f0423780da0e240cd8095020b096c449820f050901d6082806d06860e24047809500be27ec18c83270ea61cfc38382371a1a39bc61980751ebd08de4fd87530712023c04a8409046e1cec60042378ea614f41e28d12820b01b402f81051cbe09b43a9880713a20c643d987251cde34344aa81410a0e08da082c06d0686017c0828d091cc20a541b5836d1cba1194617410580be09b43a983190e5a102420b85bd059a096c4498029046233740df87470209105e02f826d08fe0cf2204c05f064e1c1c6878409186a4424232840d071a39a2204c05f017e08d47ec43c58bd22c8a1a1c05f0e7220f41a141198b7a18cc37d8118840f17844ac410f881e104a07cc6330df6175a036c61b1be2186c651806d1c8601841e2810f1a0a0f84204876b177e224c118813b040e391c07c8e4a88133414721806118560b344498007003e08c45df80d5040e0fcc83b8e4a87c3096c10789e5045d0f7601482cc878b186c0878e451946393c0368e430a0617b4260883104b6459a036c61b021e328c7278a9d00da025461543c3803e0b321dfc6750e222d221dec5ab091a3be2166c25b112620d45b3853f045d055e201910a812b005c201910907823ba40ab83ef221610d404a844d1635055e201910907823fa477483bd07de0b340ab916c877b100c88483c11fd23ba41f782cd0ada468a198d10b087a086a16bc059046a04ea08cc34f0a460b5c53f410f83d6186c0878e45077e392c6f88119177e36546158e49046a175c72185eb1be23ef406841198c6616dc72383bf1c96328c1de805f1be23ef41b5410f8c360cc47f48bbf021e466c6da410f9946390c03085050652278c37f84950b7a10f412d86d31c9a25fc6b28029021e4454774811903e22b1461543318c3637c465186bf1fd236d45df805f06621d4c193831f0e0e1cf41e188011e6630ac7238d05200a01d67f980748787186c65186bf1b6a017c6f883270e460cc440387530d3a392c1e180291aca0f143698e4c878b08943d984a120b634121e1ce4b1be23ba46158b611a0a0db411b43c180ae119a1dfc803002e18cc2db85ab164a3324246814914761b2429643bd8072175c20e43b380ba0b42111c057001200d41c38223090e115c1e542f785ee168a1a7c5bd21fd0c8641786a285ef1674316848d05ee11dc239906501c21524298858306410bde246859d05ee0d3c19043af9cba2f0c3c08e44874f127c12685670f1a11f454d895a804b16f401243a58a0a0e8e03182c6873f3cc41638e5881fb12947f5903d01f90e4e1d68b52868f0d1c2f34377891a256c1e183c70cee0c92174c0df05d102c6058874886df004c401407580be05b405f8ef50bc201d216fc05901aa1a0c16f435b80ba0a72047c5d7011e06221a8c44d09f50b4e030854505a63afa1a7c4e702d506de0318057001206da19bc22506c50cd64c88358865b4854142c243050a08ba188c3651fe60302185cc8b00b23052183c3ed07e2148426d4305875e2c8a174c4bd16950b7e05f9125065103de07b894e8197032c6f9414383f6050a065cddf01960104167cdff0bd237e2160c7b309250af602d8318819737c40658df282b705c46db40cb819637dc6ef815b19e5028e1d680a282b701046ff815b00ae0b0415c891113160af46fd415b862a1bcc59387cb02b632341c0842b1daa37f45d685b9075a0ef20adc24d0122000460b9109134613dc1a7824b02b50b0612682ef1bf90af6283824a857309343d8849f0d7220fa065cddf1bea093418a80cb191a047c4118525182e05c46cf40cb8196038415c40cb8f1a032c15ccd9f00be0cba065c5251fca442c2068acf01960692051c0a31ed10a761d690808087128402141db80ba159c3ed847d07e60ae20cfc5050e5e16740cf408b81163afa0e9c06304d9073e02c843682ef000c73240af80c202ba0a9c31108a5051e2f58df8828b21d47ea82df116a0b0209dc1e30ea6401209ac3a9008503f65288318806b011401a40c580ba12ba049cf7d00ae13d2023c1fb00a1010e18a86f3056242e418583a2800729a4001403d802a196a01ac0ef006a00f46b38035018a024c72c80c50126011c00c8043028a16bc2dd829d006a186c72d8e531782386472a81fb056217a407e40cf80b20ba2062c0c5008d01b602c8036808f03bc01a8df301de04ec00280350126396409d80050126075409a803d028e010c0a280470c42001c25484b3057a412c03680ce826b04ec01a803d1ace001402185bb0562054c87281351cad054e0028043092a394c3748e56827703bc09d413f831222ea09dc0350c36386209acbc1145226a2067c0ef006a359c6f98e19000a329420e80cf1cb218c479680ef00ae0e92067c05f03c61d7c1a882b12172125477581f71ca619ac5e040cb892a11d2049c6310b7e024c0bb83a4812716fc25c86310e62038409d84770a26147424380cb0766118a01ec5bb007900d601a8093018b16ec2d790fe8127024c01a85af018903361588304818b13d41b780af80ba2fc2049c32d0da6024a04bc1d11e5e074a049c035065a0e9c1da85eb1ce217ac2dd84091ada17ac2dd90ff00c20ac4260875f102a024c85c8021002207c40e781db092a0e4c85f833681270ac42dd90ff0b52) (ReplayFast.packedGroup 6 0xf34026807283030f5c1e982de82d737cc10881051bea007c0c0816b03a6066c2078f9d203e37b40d68f00833705ac0e98181003e378c80f8801033637b20e9c181003e37bc0e98def0a063bec6f441d3803e06040b5901f1bda378c00f83810bd237a20cdc30b066d06060c0819b028e02646fe41ad879a141420e86131d8906060c081ad1be637f41678380835b05ac1c4801f1f4e032a0d0c2f922fd06060208df282d706040b58105003e01fc6f2416b803e06846f58181035a007c6f1806102d506b66f586bf1b3a017c0b5c6d302d637b20d0c181008237cc0cd8dfd093a1bc43c58eef1bf6416c679419b8da606020c8c583084e0c1a0c0c389003e06041e680cb08ca37fc6fc8c1700b20cd20c0c04d062637ca0b5c3cf19e1058631a91d0820b041409a41518c6216e42d1815105e6163c1fe814a82a3121c1bc814a80df18b42d5848d08aa168c0c88187035a05ac278806f04d5043e25383fd09b606b45ac4105820a0f3401a801f0196169c2328afb182e37fc0678df8820b37cc0a3810f00c2103c0828df8826b00d46f84119828e37ca04ac4a5026a07fa036c3d9029e25fc1eb89b0804b0fc41f6856f07e9007e0128c8d003e01b404a8df2820b1f6c14983f9002e305a04ac061098202546ff83591bf102561a784af13dd01b6036801f02320e24082401f80da00946fa82cd0052351c24f8c8d003e15146f9401f80da009416680291a8e127c4498231003e2eb4646838902a2025460b805901aa17844f141518d7e1b4c6cf84b51bf9041604a81048293189c8eb404d809a38442f48e0a827f03842928fe52216109c10d8401158206841aa8180820b0cc4082413b8526043e2cf8057013903fe2f5809a81f304fc2ba827481cf017c07f40bf844a08da04dc1d3049900961e1809b1956026c01280bf059a224c3618231195a31c43aa80e6804b026c65380bf004a466c65885ed00da0f641ee8c72817f026c0128ca50662026c6538ca5004a466c036860d07ba0ae463940a5893e0a7a04dc06d013602fc01280a501c233242468b25092a431427b82e314710296036809b017e16ac488819b05c6103c2d580a501f2397c1df8151185d03e6207806103ae0b8c04c40a597862f341d88bca813702fc08780bf0b56244404d806d017e03e42d5863702920b340148007112608c4123813b00b207f40528e5882770e24112813b046e39647388d711cd602540b084b6848f2f041c08bca813703e403680bf0b7a16ac1c48893059a10f412d80070052132c0a48231040e01b424e82370eaa08940df809b03e21e2c0f48813055219a211bc78f0581081e73c85e91ce107f61c48095185e0e0461b40f9833602fe07c80bf00da0b8c1894151802e0a4a05fc0f9017e0094036906b216503e601280bf007203e4012806d0662395c72d8e55072a17a444982cd04b608c4014822f1ace0bc40a8840d23ae186435187f30c0505463c08e530b4e46ec1828e5881f300941988bc0817f01b405f80f902a239942f6831282a303e40368151017d075e17187971cf10546171840f00c20b3412d8029045e0bc40a88d731ada35bc28186a507cd06d62f58098817f01b407c80bf1cbe2f1c72a838911260b3404a8231005230cc6b6805912b2178406a40bf81f202fc0a4ce510b7a01b41c4889304b6083c04a8231048623dc140861703d215e4206834523a20eba05fc14901f202fc012416180b2081c0da40bf8b7a01b444982cd04b6083c5218231005208bc17e81611cae0e546b3849f0822394c8e88635017e08ec15b87a7055d02fe6168243017e0a0c338897682c308c412d85bd00da0e2404a9149048623dc140861703d215e4206834522961e048e88e691cda35ac61886b5093e02fc4bb414981f22f245e08bcd0d6a17a45e6806d0712096c04a822f16ee0bc402c83210631027620782d281371274860809d0136288a07cd19b004902964dc816f075a275a03ac059072d00960368075004a029407c8db8814b029403a806d004a31fc2d581491b8212741b18843044a03fe02c8c10814b01d40368025014a36e46df806d004a2e8c63f8389011e370c04a8a43054633a46de8c11052a1ad405f823512d62a8453240a59b7e31fc05280591822442420183c11dd210341f7802909ee45dc69d40a5864e3b8c44982311ebe33a203ac06d00ea029407f8ca502c2043c65340ff814a01b407c8ca70b560524657849d06c6210c5248224814b01b45c080ff194a05846538063195a0ca43e781d7014a32c20ebc63323a232a436981fd195d058603185050dbe0b1c63981d7195d03fe036838901fe329c04780950d2e32ac1b68bf081ff01b407f805b17e2442420183c11dd20fbc206802909ee09ca07fc8930462122a03ac06d00ea058407f810f8d860b3207fc9d10f4208dc087819b1cca0b8c07f423780be39440cd901f073d058603a823700be01b44e889fb0fd6091c1368285081e0e340b0863305c62c8a0b0c5b702c2399a142c2851caa1b4c1ac8e5a850b39640fe8e530b4e0d3c72d83591ca907f61d681fc84db27443d0805f1cae103c087838d1cee1144734424793a21e8402f8bc1081e043c5e681eb059108de03689d1046e0ee4728423780da27443d0805f046e091c0eb86d31e6225646b3810f1ae5091e02f89d10f1e1ecc1238e59191e))))) (q (q (q (ReplayFast.packedGroup 6 0x136c06b818102560854050805481ef30d4008847f022a00e200ec4c7047208f409c8369080200642d7801d024a08548d8810106e203da08ac1b9186230cc615896506d2131c1f98231047a08e40608c39228204e461b82ef028619fc4038b770c8a0a34251404f8d7e0452008c01102c23134758803906d2131c1f982310206375435f8eb70bd2093419c80a70002013a0b0c039186a0aec1b484c707e6039411881031b7d02c6292910b01623f92053c0a70a19043e000861e8023004408781bc822b05842d984c7047a0da41698191042e1a4408a84da821f00e400c810f06d100460088e5d0072072c17b80f883970aec1b484c707e6039411881cb020637640608dda839731440608c54802300440dec039098e0da411883f3037903de07b8164837b30bc72f80c11cca1afc086cdb90207016c1958ef6802300e4081801108fa00e40b685af00320cc4086416d8a322d62008c0390022040e00c8369098e03e41f982311c9e030472440e581c21494567847480f30da426383f30462065403c8bc701822f3203cc1fb075a1fc2008c039021a05b401c8011010a16bc1b484c701f246ec1f98231047a065402c800106ea193419388070e5a081c38390251dee01e414680e50946040c1348d3b12e63c620caccb1018232aa042c08504d904360b681650b5e00641b484c701f246ec1f98231030203047388cab178e01640864181979a021c658416d986600641b484c701f20fcc11880c11871011e61b8931186100e608e80471cae05b401c80470b5e390c72882c1037a11fc72981fb0302011414041819caa00dc194826f1d7245040ec89ed032905b601c8047003216bc6168e5102da0a0402d8db71f72359c13591e504dd05b672a83cf0c9a39642f48a471e55011e0238c3500ba12bc737404782da011c01c805d006e0c642f58eef1c92397c022814102a632ac0c08bc6808f05b400c85af007230ac6178c3302a606f423f85eb16ee30c43248123008e30e44f68c1082db00e40b680190b5e072c02e83cf05c206720e5cc2f053e30ca0b6c03902da068661b805d095e39c20b6c5af228205b20cec03700c601740578c11185e3ee41ec8c0882db0b8c12680370f6201746178307187104ee2d7803d05960684150413380c2193a01cc11d0266395c61a8e6f07f2017400c85af237604ec01c80331b7e11f40b682bd064e0a343838aff202d04ee73783f900ba39dc5658dbf0b5e46ec73a8e6f0bd6017401a8e4b0032067409d8cac833b00d472591111f722f241798d6e826700d40998e431856031472441338b5e00648dd81ff006611f457d8039033a04ca019c633006a0e141c380331f8a113c8fc80df0816364455e419d8b5e065472a8c331ce236f4733805d057a04341468bc70396405c251823d027106562f58c2d1cb236dc729815b00b605b433f8807063e190438585f50bee01e2099c5af15f600e487f8019044e0934760827502b60c5c8de826105fe065417d823902720acc00580df144e04cc2b484a305ca014c1d48f69081a067446a41338266088a159c0390b5e0c5c00c8f7b0c6600cc2438afb007246ec01a834305660c5e0bf84ae856746f4006830d0a85056e0ad8c2c83ff00d413781ff1c862ccc61541ff856603840ff4275986605c46de41ff84de0c54126832f04ea05fc8de82f103fe39541048c32856709bc2d7824d0f1a0064159847d070a0e1c1d4844f071e102c24a8316856709bc00c82b31ef60ccc1908e55027632aa190c26f049a05cc14683208667396c09d8cb0864316bc80b84a3047a0b4c0bf81e2856709bc2d791bb049a00641598e55186639c45e3813b00ba05c41798cab1b7a3ee46b642b384de0a243e68227049a16bc8dd8019001a1404118827502e61ad4060828d0c820fcc761838303e20ea48ae896d1cb109d672d8209187107fe12c882d0d6a1a8a07cc5af01f1049e09381fe812f16b400c90171d86025c17582b283ff09d419041bd8b6a16bc0ff8019162e41e42a7840a830711fc0c181bc839307241998386868716147e290d485e70ac420a41738d6a17a40b98288857b0bcc15e43359f7235a4158903f048a03f207bc0f706630e1c1c283c709b50c8610c8f7704c60f24390904504be1d82185cb8d171e3ee45be40f9831203e453f43078a060502182c62b091a200c83b838501be06247e2844f23f2102c18782ed0b121964266868d07950bf62c184e50a620bb217cc01910050bde00485d685e71c9477342df806a46ec72642d38ee2091a167c23d150d09be1718e550bd2396a0bfc17f04de36da164c26706a23f02123c247045506be0d78ca8858f45046e042c182a62f0215bd1e51b6d03de2c180f6853f17ac0b742139ca202fc72c41cd8472084c0e6428580b61932140ca891949013e0278ccc84eb08641e4801b159109ae113826b0515028e2dc80a2824f16bc10c812684e70fe4574426d82ca25d4764426b9dde3b043ca42698ee22b1c123c22f04720bf4157421b80ba3ffa09fc157027d084606e83da83ff00d41344195803206520fec0351be9079e411846483af05ec1e041d383ce007a0cdcde502d7111400f41058ebe41f2045c62d0b56474480f82f6809b32340828df5003e01346ef40738a06089404587b30f42001c1ea83e4809b01340208df3028e0ed2026c16b00c2) (ReplayFast.packedGroup 6 0x325c2f583ea80db16f42dd8e1701fa16f403f85b900da38f407f8115018a309a08ac4230bd616e42de859d002e3ee41358d6281ff03fc71e40eb80c617ac30e406d8b7a03e403f849d0b7a16c412687b10ffa01b471b8db103162ee47ba8ed5074e357a036c07f093a16f42d8824d0f621ff43c680eb05b20694036840d15723572075c07f01ee16740c5817d0b6216f42d0859d02de005c5ba80eb07f206b459b410d81ee16f42d8807f0b7616e42ce8de11bce37b46f4849d021a378c2f5824d0f1a40a40be8baa821b03dc06b4107835a278a082c5b90b7a388a075c49d020e03ac6f18bab06b63052075c49d01d604141298bbc820b12740824107893a38bc71d8c230a0601744f141058316053c14e410183162dfa07ec5bd1c3103ae24e8bb5091240a4719878b208e03aa07bc5b901ee2204309834a81ef16f407b8e1881f718444e140f78b7616f470b85bd01ee03e62f58e1e81ef167403f801902de16f42dc80f70766309a07bc59d09e90336263836904620fcc081407f8b7a386c066801101ae01fa066c07f024230bc066807f13ea006c0008ca680ff16c40088e5d1ca237d403f817681d317a474440d78036013206ac42b12a1006e13091bd13ce0594215811f0f0a006c4ab40cd8b623972063c22f0c2a0fc2061c26d0026059205ac5bf1f4102be7ce837706dd028e0518c7d00b2303a051c05b0e29025e0f7841c8107100c0ae40778562264408280fc80ab0f3400881d523a2032a027c29502e500968dd805702a100768a684bd05d206641cc8193219d005606f86a08023013c00a801103aa007431584c7047a08e41b4840107fa00642d6813905321fec175865d091e124407d894e803b131c00c801d2126267a00ec5ad003a16840128427018d0076263801d012e0a644cf404f802216b4488403d84a202ea00ec4c70032013c4cf4015802a007468340398bda27fa00ec0550072005600e801100ee006401e801d006a020c0a980110b5a07540519103002a07c43fb82c11ca2045c6b340a380320074041803d006a00441608e511ca607ec08b8d6701463e0c13740a3849a00dc0ad8fb9050101de2d684f500ed00f6041803d1cb1021e72c82291e55020e00885ad09ea0074041801100ef00d400c8b17076e04f483c848f1f8a030c26480771e4500f605a801c802b00542d6823f007a440c14d909b050e2062041c0550106021c031805d015e304400c8fb8810f007401a81e1003a004425785ad1f0616ec17180a2810700740a98035002202d406b80d51f060b8c04381fb0106017460480cd186d020e257844b010635b206ace5d03f6035206bcb77018a2f1a06acc2f1ad2398c02e839a816b24b400840a380e639ca043cc311cce19547364071864a15dc05a401d803a01560558010803b015400e8e5480ab00747248055003a006400885ad1866017405f89111ce1015600e8011003216b472f8911091a00cc045404f842a1fea00ec01d18560314721401d8032004402a9093003a013c0388e51003216b44888e59017e0a0402d883304c236dc11e824680e3006400885ad0bd60fe402e80711aa6195405f84ff0f1e1e842bf808680e3017400c8011212616b48a78e65159636e4167826880ab00740278019002216b402a80711ca2244472c816f017e09bc140805b056d01c600c80110b5a17ac1fc805d09fe1e840d880711aa6195405f8087922239e465791e51b8101c600c80110b5a2444731805d09fe078c3d0875f0362329c00d8833066a08c40864055803a013c00c80110b5a03147288e53178203a40438d67194a3b4c7dc868b02b6016c197875f0fd2084c3c780a2803b013c61685eb00320072027c019002216b44019077091a037c7e28385089e47e420582ed0b122444266401d985606746164011802203bc08e804e802304742d780111a0a013c0088d0f002234340388369098e08c41f980c101aa116c02a80111a26342c00886bf19d2006400e914104da33740258d11020e318206ac36907e6131c11880c100e200640088c01172a344c35f8ce900b6029405f80d519ba0afc7698c6080ab086413183c9024e0b9c17285e50bc6116402a407987fa0df41984071802234341b484c704620fcc00880c10032342407c8d12809f004468380110073300402e80708023047401c80ef0022392c01c84c706d208c41f98011009e035c724404f802230aa023c0590c19004601c801100f20da426383f30462011c61a810308b6013c6df404780f20044023803906d20fcc26382310206116c07b804f1b7903de01c836907e6131c11881030b52030407b8dc31f4a37041e7805913ce31fa023c47f008e00e207bc03908b6013a023c4c7047a08c41b483f3003216a40e685c508b630cc0608c39008e0b541d483850f5e16c409c84ed042e3c2203cc07901ee39bc01c8369098e0fcc11881031b7e1afc73b85e9014e09340008cac80f303dc01c80791c920da426383f30462035e0608e4f0d7e040c2104079802203dc01c8369098e0fcc118810300f2399c6dd80c10d7e39b203cc4c704620da41f981030b5e01e435f82c705de050c24e867f102a2e8c333801d03bd01e6263823106d20fcc08180190b5e035c0608dbd014e065402c837500f213fc7778f750f1e1e546b640d7898e08f41b483fd0802370c0c880a705a6)) (q (ReplayFast.packedGroup 6 0x1040188dbd02ca27ec30640e9814a03b407c82dd015a011c3c680d99fca442c20681a5092a0392056c047006a39242f48047006a004407680411c9d011e00880ed0082011c07780ad01d23a3a056c0a501f20b740f180ad0bd203b407780471c9102b602380ed01de004402080a50062059430f805901f207dc6218403002e34741f781a909ee16ac4ae8e4a811b0594360823b0806005c06c8130808f03b4052803102ca03e402386c10476100c00b82a501b20fbc0468bb7046202b4117404781da0294018816501f20b740f180fb008e17a400880411871011e07680110082011a07dc0f901da0294018816505ba078c07d801101da01040238c3281f703b4052803102ca03e416e87b10d8208ec20180172212119406c83ef011a06a420684f704621e047578d3502821e2207cc01101da02940188165009903b6137810701f603b4137810701f206e42de825b045e1ab42d185eb13dd03b60768e18820f05ac0768e1902d603e607c80ed84de004407640c58406406458081e905860742052c0c5014a09ba082c22102d502f60c28329017a280207ec0591929029606280a501fa03fe71285e91c3d03f606280f182d60356127889304b603541178585084e16340a440d582d6224c12d8869133e2c0436c40a581fe035407780f10bd203f4062860d03ce4114619847d020a35b4052816d0201041607a8f1907c60d1c50540ff820a03f407885e901fe397c0418c32820b03c42f480fd01fe004406a80ef009a399c6198e4914d2075c35081c71ad903fe00880d501e217a402680c51cce073c30640fd818a10ba078c0c5179a03c400880d5009a031407e84371cd903f607880ff0022035402680ef018a393c6588e6d00be004c5348dc3038e297c6b940f181aa03140788cb103ce016461c40f181fa03fc00880d5009a0f3418c81e30e4a1f7c078847f052a0cf432380f30bde20dc1c540f181fe004407780c501e204147d38e4f066e081a082c1e718b103fe0628e6501fe004406a804d01de03140b68e4f196227ec4fa8e6d0203004c25384db0e4103fe0628dc3018a01fc732406b894a01aa07ec0c51a2503c60628d1301aa03bc062804d01e201640008375065210dc3a98eef1d8239b4739842f0b4e14f40098e771c9e124c4888e7881e30354062860c814b397c7248cab00b2029206ac0d5018a09ba06ac0c502ca029c8de82610856217c06a8303032e082a062c0f1018a05aa07dc0cf040616f412d81e905b63b0a067c24f019d03c607880c5818a023c00180c78b5e168c35686ab018d03c6062808f018a032c00d80031f3a386c06280cb0d7e36ac0268c9519f6387c20b8e208197004402040c581960312067c0fb0b25032e06580cf01e209fc5e040fb85f62832078c47104ae13d40e940cf888a031606580110189032e06780f1000a0134022816b028e032a078c16b0189033e06780ed800a0462067c0c5041a007a062c0f91c31025e7c7811f080206ca03fc01314be09ec09f406784be04b202ac005002201341e682611d8a025a021c0c505c6019c1db807f008607dc06280551a2616d401a8eb5022e36640158653156a06ac24a840d03b6315a033c043076e01fc02a8113034e0ac461c80671ae5010e062805515c20edc5b585a70b6a00d45f28be90bd609340218edd09822e845c58ab5160e103433a8b7a818b03bc72d405580aa3e9c73c4067802e04f202acd1300aa2b845e64055818a05a473b83b700fe07dc0338ae11e9e09dc24a811b049201540778d8480cf00d457083b700fe34cc75b8be51b1e0a540fb811b04f243d43a687530dfe1c9c01d80f101da11f40339009002e313a062c3b700fe2b8401a80ef018a3a7c6998eb51d6e2f9463881f7121d03161db8ae100fe39e473b8d13025e2f3202acce518f6366c02a8ba080ff0044191804c80db0114026405583ee0a540308372800716f42d8806d002216ec06280cb0b420154026800300fe16e48de8dfd043e37fc18081ad07461072062c0cf018a01b4002807f000616e42d88e531cda087c73540cf818a01b403f80030b721674002837b019e39642f68e78819f10dc24e814f14d21e3c11b902900262f02062c0c5024201fc03680030b72006c4fa82ef186e000465740c58b62048461885b10b7239ac03f8003066e01642d8801b1951000e036800300da004406b806d0b76004409080410b62031474a8c3f003632dc0678e90818b16ec036812100360312001c0fb0b6216ec7238e43000a000c72740fb8b7601b407bc0111be1031653489f5062a30ac0088041021d01b62dd85bd1c2e01b400d85b90b7a03dc68180f7018a01b403f81210b7a03ec19b80a3070217a407e40fb8b7a317a07bc0c500da048408685bd0b6201fc2dc80f701f60cdc05183810bd203f435f8ca081fb016435f8c2881f738e464f8c2705ae2eea07bc10d00fe03140368105002604842de859d066e05bc05185e903460bbc0c8833108fa124419e80fb1c81031603681210b7a01fc2dc8e3d184a0cdc04cc05900363272036c10d01ee16f403f85bb0b7201b406280991c6238f464e849d074201840838e3e813316f42d885b90b7601fc086806d018a026471c8e2f036a326a04cc5bd1c3216f42dc85bb00fe043403680c50b3a17ac04c8313193d02662f5809902fa0402062ce2b1c4e) (q (ReplayFast.packedGroup 6 0x22a048c01100e237cc07d82c080db00440d9806c8117002c004819c810f03bc038c1eb012e01c404b808101be015c0048011010e013400d81231be5021e04b80910142021c68381d701f23002043c005010e13dc2838f3107de100c07c8c38810f015c0a7808b01f2042c0a48ec108fa256c1d48f69081a02bc8848086815f06cc26140a1834e025e05780810122028406580dd01be075c08a80e7012e31fa050c011014102be0f588268143037420e4091810203746da81eb012202840088cfd098e08fc0668c1c814307ac70b808101be024406b80af0122032c02b80091a0a328c7278e4902f6141c615817d046a052438390371ded02460d38e428103002c04082cd1ab1020600880a101021074092810f01e102060708d6901e2002c16680d301c204dc02b800b0012050c0488833237a09848f282310636056446a80b3052e10cc1418243010203241c3847d0922262c0b4897b03861d4c3d8870d1ae505a600582cd026e002466d80fb0615050e0928057001203aa09cc01107550496092801103d63562092c12500da3522092cd6503d6054c6ac80fb173903c60508d6681d706a463940d380223562050c0ef1aca05a40eb8c0901de35940508d7100ae002425f817112e5030e263823d139502860508057228203c46ac40a982d63512050c0110142030c02640a18196015c48891bb01c604dc6b48cdd139a35cc0278d6c812735a401a8d648117002402b816e80e301c409280af192901c604d8e1880df127c283819480cf00d470d403382463862016c1ab1929007e00f869d00de022a00fc03300ce00cc00f862d091a1b0c01a800912b641dc038816b089e16ac0f29019079600b487b85c106123bf432c4071891a256c0708071003e162417e4071803e01ba033c2f902d500ce0388e25003f01c42d586c30142024c009836f20ee037c019801f0152386200fc01f21ee081480c8066815301c40498033015200d470b848d0b56024c0098385075241dc1f981428127034c049810d0151034e04980a9014212348628db7015f017c01b40a1891a29fc1de818881271b0c0508093091a16ac0508017070a41dc1f980d3218a10741d4862d006a05ac70c80630db61e3c3d0813909ee11cc24a838f18e238aa050c0d3091a431431685ab006a0c140048019164a11dc20e84f7014205ac70c81b5210e38ac60e8cfd01d63782050c5ab006a0c14004848d06fe2c943ce86c30d8d01c631685ab091a071c06580a50da62bec03880af00122c9423b80a1147501c603885ab006a2bec05286d3091a005c83b8385089e335c1e584e5157a028635491bc80e30294019c5ab091a1b0c009803320ee0e143b680c9080e0f1c03880a0838f047c0e3862d23a1071e3aa86f3002239b44ed8dfe80671b4c1b780130b5612340c48032838b00c470c411d823a046461041bd9042185a0dbcee917fd06d60318a4e806300c45994055806201520d9c03106f506c60188404835b00c41c94073806201ca0d5c031062502560188094813700c404d41a980620a4a04ec0310139069e01881b6834700c41dd419f80620e9a0cec031033d066601881c4824700c4091419580620fea0c6c0310885062e01883e881b700c406d41858062069a089c031022505be018816e830300c40d8417d80622c9a0bbc0310ded05a60188b2282c300c41ae415d80620d320adc0311051054601883d8829f00c4125414980621f720a3c0311d7d050e0188786828300c4145413f8062096209ec0310fd904e601883e4826300c41ef412f80621a9a096c0311de104ae11f8832824f00c415c412588b6006a042c031070101e60b68013010a01e40d44121806209aa08fc0310629046602d8036815f00d42468305015e00ca08ac0310c9901460188050821f00c41a4410d80620ed2085c031044d013e23f804e8147028c01b41079dc603fe018828881fb00c412640fb806209f200ac137015200541f08c94802b03ec65280a900de00c407d8ca50022013414482271dc63ae43438b81002a0fcc0ae40158062004402680fb194a02a41448ee3044e3ae43438b810fde32c465683590f1a1ad456c80c1062218041188233046a13dc1158bf107e2091400a840d03ba01446398f69055a063207dc031015232c428480fb009a03f4656836505120bc4771810b045903f605483cd011503ee0548cb100223254110827317e103e6018828481a300c406840ed83ea0aac41d40e980620b42067c057237502b601881ee815302a400f85af069d02a664a80a5802200140264037806200da020c0fd183500066518001185500a6014825504ca0abc15a85bd04ca08040f6403180620f74018816b0b5e00c40b580a9019e0104003825b0b7a0312020c2cd00630294076803102ca010407680ad01de385a056c0ad008202a4076808f1c360cdc072c6d31c4502b6054804101da325402f86bf1b5502a602080ed01e203fa023c13f01ca12b426d404181da02940188011008203e416e80ad01d217a4023813702ca02340b889fb17f5011e076804701d217a407c801100820294018816501f639b40f385e9002201040528dc3196230e488583f3015103ee07485e9015a011c05280ed01f20b743c6801100820eb45348f690fd610341af91091fca17cc60980a9191103a607480a501da03e416e80ad0022) (ReplayFast.packedGroup 6 0x2600d8009000638640338065036a04ac1b040678006386404d8d9c80cb006c02580031c3216bc00c8065024636c405f865500ce36ca032c5af09ea000c70c809b181d006e00d80648063000c70c85af00320e7427b85031c4a44cc180823d006101960328c1a80cf450471240659c42019423f80090006386409d804d1bd246f48f282f10f823892032c00917fe04ec67840098372000c70c800901361072004c00900ca479464a40658012012c0018e1908320392004ce210372012c0018e191c4a140c032814f0362026c64a841d00ce063466d80230011019e2068ab919b501960018e1902a2012e0338e1680630724025402d815e000c70c802d006218cc02b806900ca01b420f8433043901b613088330da646f418d86d50a86003405b801900f5015e35791bc8063007c7108e25023e1d5407e813f0f36000c70c8031005a20cc8de82f100ae474403681ad092a019427b816080db08c40018e191a023d7c6f3823f184629e471b40579c4a20cc8de831b04c2167c318806d081a0cfc186825d060602ec02b80b9000e01f40e4406d8b3e1e340018e1908263da40d283a900da13dc23590ef026101b624a86310b3e20cc118801f1c42000c70c806d041201dc05184a51c45028e09c8cdb1ebe02a203bc08b0422303a018c0031c3200b40018e191066028c11f807700622dd2051c0871726021c00f8e211756023e419823100f3041c7af401b838a000e047801b000601e439b80870106028a03cc00300f2023a057c0351c2d023e047800302ae0232047c01b016636ac00d80030166023c71280c31c4203f4063910b07e60304118822b015e011a063c78d006a38ac06c8db08187007c00140b381fa006c0b88c1a816305b41ff814a801300240db40af801202c2050c009035d0276004809c813f002477440998012027a04bc009021102560048f18812300240c5408b80122c1a043c0091da90206004885280ef00247bd4075801247aa036c00908e901a6004847880cb002423d400d8012003202bc00902c5012e0048166808320b409740038006006c70d40038006006e0b5801b0d7e035200dc16b0b5e096c11783e10d5a3cd2001c00300ae116c70f80651c4233ec14a80ef0036385c64a80750082306c77c910916de09c4024404188b6000c02b801b00960102032c5ab01de244470b80851c45000e22d800301de006470b85af02de244471140039c42131c118836907e616bc27a8003018e389406080370132309202bc45b01ad012e00481b902d644242d3840d1c3a05dc0938bb30d423562023c191008d00a6014816a807b0024350403382d60512012c30109ea18ac18786b0802b3ae4085400b80d227a2004c065002a00cc005802500122c440f5803d00da385c6f88bbf03ee341408b811b1c9a09dc7d38e4a807b002c0128009162201b40f58015208a11f401e80651c2e37c472180050c92393a01ec0150066067c0eb801508b600940058009162203f400d8000804b009401e806502a6391a01ec025002a00cc02b8009007a009400a81eb1c3a342c0368df7009600cc5e2811b04ee39a408b80b51cd501b6019801503d6004400580251c3a00245888e1700ae048201ec1211c8d009600582cd004a00f400a8033033e385a012c03d004a019e077804506ce3862020c041006d009600a845b00490196019819f002900f60198015033e004403681b31be1005602b803d23760052025c1f712dd0056032803d006a012c01980f512ea00545158d051a22120c630401580ca0044025803301ea25d400a804c80970194008803d01c200d4019805700161074025804d1be237cc03191bb00ee37f2025c06700ca00cc07a805701020054688804b0332342c2d88094810300f401a80151a09019e067803c80cb07ac01e80fd006a385c0708dab03c627ec0318c951a9e386201ec0651bea00f4684406583d6004470d402582d600cc07a80e30682080c0614015807a00540dc816b1c3e00940708dbd006e03e40318c3303ae3952012c0351c91005600f8035037200545b080351c9606e4151803301ea015c0f58e17000a393c16f86b50cc20ac452182c514dd005600f81b902d6009400a8e21052a0db460d81d7015a386200ac1b902d6009400f8065006e03fc0ae80631dc6005441c8e5680cb353c0ae8014804b06e400f82a301c200cc07a841d1b5636fc0658187004a0a546e186cb058a370435a82b114dd01560ba80fe80a7448c07f403d837205ac70d803d0366397201ecb6b1c8a06e40b58e1b0066015c00191d1007a0a547308629012a398a01ec1b902d6386c07e80ff01f61c9c7718bc3038207c40058009079241140328052806707ac04080df0066386c01e81d70022020406f803312e628fc6fa83e30d3e016c0b88235086e0b740818e5d054e2f0a01ec067010e020406e8011083a037c0198e0700c601340058055237a20cc6d0831b06060d5c0cb803d081a051a043c067006607ac04080dd01be36b408e819a80cf019c01981eb10da0202033c0330102037406f81b9083a019c0028e450e521e7c031831f028e056c39e840d1422329a038c4131cc9019e03380ef002200cc04080dd01be10740568e5080cf00cc0f58066806707ac04080dd00ae00240388dab010e00ca038c07101de0044038838901020374048842500c6)))) (q (q (ReplayFast.packedGroup 6 0x7c00d8045001a006405a8153021a000c3f1869700a5007e00d8045000600342df8019000a169c0218fa70a06000c0a9807300c2318465681791701006e0778023003300340018011009a005c0228000802f003c0018011009a021c369801b203e37d400180110032005c6ff40198006004402680391be5005e0018011009a46f4178850319e62eb46a38dfb08fe060c0968f24801b003400c801f0072396401080010ede005c0d04021800600e472c80111bfa001473c8e710caa054461b808b1ae1007e007800d000600446fe8005003232bc0868e5901de00040d98e6b0b4e42d42328635186e00a4738401b810e022c00d4019801e398c006c00f000600646dc801f194e00940098f75001a35a4010806b000100960078003002200746fa401f801e000c0088df5010e00760048bc28033006407780850001006600e801902a6011400f802380120b0200fc00301f603f42608b808033000c008841d003a000400c801f093a000c002854504a632c200fc003194a01ac6b38f75006500660018019003b000c008804d1b3e00e46f991e5008a46f46ff800105e2140c24e813c803303ec00c400b822a047c3aa80fd0f621c9c14a807921ea053c23f921720b607d427c80db01e6125c3448f6b0015005601183a117010006016901f0006007400f800101f60052000c02d0b56328c07e84c100020094721402d8006007c002801d1a0a393c725804f1c91007e07b8002803b003c7224019801e00540438bc2802b00e400c801d0022021c5e78ab715662ebc07e81b30029007600c801d003e021c011c011175a00145e6401f893a140c1c891bd0f5a0bc4020401d810e2efa00cc0871795005624e878d0f6242840d28a990722135c21d85610a721e4a007c019001e005400f8cac801f0434007401b84c2006c0114019802a00bc00c801f1add00660018011001e0f3400e801908390076056800e802b00f4318802d002a00bc0018005001e0f3407f8009013a3b8c01a8095003a2e0201ec02d00060054017800f01fe3b8c01a809500122e54047800501fe3b8c07e8edd02163b045ca8aad179a2ac45e58b8121ea06c42a28fbb030207e42af84fd093210fc3c9403599ba43d40fc81f71ad62e742d38013010e03aa00ac0150b3e18b4016803500060014727800f079a0044724804708fa00f420e827315d230ac1f99040807b00b401a802f1aca00247ba8bbe802b007c01a8e49005a00d4001802f1aca003c023847d00d213dc10d8c2b007a0052023ce4b000a393c0088b6102e500be0248003002203fc7718047005e00b401a804b037e07e47238fa716c1012e0018049005a08c40dd911900a1012600180ff1dc605043ef8047005e19840168005006a03b40e081c303f207cc02482ad1c9e2ce459a8e471f4e392472582330d6a05cc3bd864309b21bd2024c0ff1dc600b40e1823100061dfc0854047808e003c0178631013a03f4016800923a2082405040478006047c534802c805f00b4007803700c20174025862d008e0124001802f1a21012e0238003001e00dc02e8061005a06cc024800923a2026466a4049894a000c15881a2808f003c01b805d00c200b400180351c9a328c1588185012d00be73a8c37195e015403a81f7179500b60018011009a00b4007801f010e37ec5d6802f1bfe042c07e8ec11dba011c7b483ad1bee47443188df91bfa19d42678c170116351a023c003002201344198231006e0f440608df8805f000c008804d005a003c1e691e5083a015c031806d081a0242016c003002204d2011c26104ce008c58581bc801f000c008802f001e00e4026400f805e003c22d816d003e011c0168101023e00243aa8bc717922e5429e8b76805b000c08f8a691a1639a40168c30808f055c041808c805f00bc08f8003008e29a47294047805e395400180051cb6007c6838e57052a01540b981f708fa41145e0403380122f02017c003002237ca007c00f006a390a00ac009177d003e01c800f008e442a007c015005e08b400180cb06760c741158245002200e402680350066108402f8049007a003c6b280bd01110126001803505222efa017c039005d005601c8015005f00d400080fc802b05b401c8049045e43241228003016209043b8802f095a04a400a8110805f020c01c80350006075401740498006032c18d89e4805f00bc04f40398006032c0088833237a0984053842b02ca0c6c76f832c806700d46514015855200540ee40319b720574653402d800603ec07f80f91dc614f472f8dbd00fe2f1a014c003036600440898085024e045407e80f900b21af424a80291f4e37046b88033195d00a66548087178900965b7840322123be404f89c50852012200dc9ab0591002607d8003800600da003c1331b6e017c65240038012000c2de82cd020a1114107889302d6096c014800702fe0b4c762822f018a0d5c580858d0dca213c2c2815e8013000c70c8367005a006c02580031c3200248f291bd1c4a0bc42818d59093e04f2004c009005a0066011819304c220cc040901b00f60032004c0090156000c70c802500ba309400d8009009600642d680031c32407c14f8c26804b006c004802d0b5a000c70c822500621e8423e8f1f1f1a0fcc227803923f20094712402d8012000c70c803700c606d4055841c8013002400dc02d1c35) (ReplayFast.packedGroup 3 0x7dc82482790076053401f83f705ea0a3c0c784d28017003c0018009026e0454018806300723942004c00f0036000408f80190006002c006800914d22f0c72e8013010e169c7d383c9006e329c0d587af00b239440aa8c2e8017006c000800300320014006801519d2370c0d9800b1b763e9c6df401580320054043800d1066407c11880d1001220f200ac01d0006006c0008019000a003480f8009002a004c00f8cdd1ae635bc0d9800a803f049c09085a7000606cc0a88e52802b000c00a8b9d024e2f0200ec0030036000400c8005001a3dd480f811f001229a45ca8bcd00162f2200dc00f0032006c0a9801c8037)) (q (ReplayFast.packedGroup 2 0x3600680e9000100360778022800b00dc0018039000a002c004806300b6396c616809f0116009c6b3806f0001002e007800b185e0464004400b801e0024001809f0022002c00080ef02a6009c53883270dfa078c3a982250f4202940fe802b012634245a28b411cbe394479b8bc3194e3994574807106a6) (q (ReplayFast.packedGroup 1 0xc0088005009a00e46f9804500020e9400b8dfc800b0024056800d000e0014001800900be06cc6544007800a002409b800d00be016c003846517e1) (ReplayFast.packedGroup 0 0xb0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32105 : (runProg 6 (evenMask 217) (s32105,get4 s32105 0) p32105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 44] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h57 h69 h74 h85 h89 h98 h117 h118 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32105 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1016,Z5145,Z1016,Z1016⟩,⟨(R u98 Z1955 98),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2755 u50 50),Z7531,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z289,Z4071,Z289,Z289⟩,⟨(R u96 Z1238 96),Z5695,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2157 u34 34),Z7073,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3055,Z7773,Z3055,Z3055⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4427,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1512 85),(R (R Z6250 u25 25) u89 89),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2311,(R Z7221 u74 74),Z2311,Z2311⟩,Z3353⟩,⟨⟨(R Z723 u74 74),Z4910,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z6737 u25 25) u89 89),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u112 Z2472 112),Z7374,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,Z5224,Z1039,Z1039⟩,⟨Z2014,Z6964,Z2014,Z2014⟩,⟨(R u119 Z2872 119),(R (R Z7585 u25 25) u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z321 u3 3),Z4155,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5958,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2205,Z7106,Z2205,Z2205⟩,⟨Z3115,(R Z7803 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z590,Z4547,Z590,Z590⟩,⟨(R u96 Z1556 96),(R (R Z6358 u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,(R Z7266 u74 74),Z2336,Z2336⟩,Z3399⟩,⟨⟨Z775,Z4959,Z775,Z775⟩,⟨(R Z1813 u97 97),Z6778,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2512 113),Z7403,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3670⟩⟩,⟨⟨⟨Z173,Z3975,Z173,Z173⟩,⟨(R u85 Z1129 85),Z5262,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2047 48),(R Z7004 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7631,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z372,Z4243,Z372,Z372⟩,⟨(R Z1408 u89 89),Z6042,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2233,Z7146,Z2233,Z2233⟩,Z3180⟩,⟨⟨Z627,Z4667,Z627,Z627⟩,⟨(R u96 Z1603 96),(R (R Z6505 u25 25) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z7304,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3451⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5059,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u98 Z1856 98),(R (R Z6831 u25 25) u89 89),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2616 113),(R (R Z7442 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5368,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z7042 u25 25) u74 74) u89 89),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2999,(R (R Z7715 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z450 65),Z4331,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1446 96),Z6142,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z7181 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3317⟩,⟨⟨(R Z665 u69 69),Z4773,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1650 96),Z6606,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z7329,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3506⟩,⟨⟨Z968,Z5089,Z968,Z968⟩,⟨Z1893,(R Z6864 u118 118),Z1893,Z1893⟩,⟨Z2677,Z7492,Z2677,Z2677⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,Z5167,Z1021,Z1021⟩,⟨(R u98 Z1968 98),(R (R Z6921 u25 25) u89 89),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u127 (R u119 Z2818 119) 127),Z7540,(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨(R Z294 u69 69),Z4087,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1245 96),Z5733,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2167 98),Z7081,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3077,(R Z7777 u118 118),Z3077,Z3077⟩⟩,⟨⟨Z551,Z4459,Z551,Z551⟩,⟨(R u32 Z1521 32),Z6286,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,(R (R (R Z7241 u25 25) u74 74) u89 89),Z2315,Z2315⟩,Z3373⟩,⟨⟨Z737,Z4923,Z737,Z737⟩,⟨Z1765,Z6746,Z1765,Z1765⟩,⟨(R u112 Z2477 112),(R Z7378 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5236,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2018,Z6970,Z2018,Z2018⟩,⟨(R u113 Z2921 113),Z7598,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z333,Z4183,Z333,Z333⟩,⟨Z1360,Z5974,Z1360,Z1360⟩,⟨Z2217,(R (R Z7122 u25 25) u89 89),Z2217,Z2217⟩,⟨Z3141,(R Z7810 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z601,Z4583,Z601,Z601⟩,⟨(R u96 Z1560 96),(R (R Z6405 u25 25) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,(R Z7271 u74 74),Z2341,Z2341⟩,Z3420⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4985,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z6791,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z7410,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3697⟩⟩,⟨⟨⟨Z186,Z3983,Z186,Z186⟩,⟨Z1165,Z5266,Z1165,Z1165⟩,⟨(R u112 Z2061 112),Z7013,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,(R (R (R Z7700 u25 25) u89 89) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z380,Z4275,Z380,Z380⟩,⟨(R Z1412 u89 89),Z6074,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2238,Z7151,Z2238,Z2238⟩,Z3191⟩,⟨⟨Z638,Z4715,Z638,Z638⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R (R Z6514 u25 25) u89 89) u118 118),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2376 112),Z7311,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3465⟩,⟨⟨Z926,Z5063,Z926,Z926⟩,⟨(R u98 Z1860 98),(R (R Z6836 u25 25) u89 89),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2646,Z7455,Z2646,Z2646⟩,Z3758⟩⟩,⟨⟨⟨Z255,Z4037,Z255,Z255⟩,⟨(R u32 Z1206 32),Z5537,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2113,(R (R Z7048 u74 74) u118 118),Z2113,Z2113⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R Z7720 u25 25) u89 89),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z475,Z4355,Z475,Z475⟩,⟨(R u96 Z1456 96),Z6162,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7191 u25 25) u74 74) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3322⟩,⟨⟨(R Z670 u69 69),Z4821,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6646,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2410 48),(R (R Z7346 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3531⟩,⟨⟨(R Z984 u81 81),Z5104,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1899,(R Z6877 u118 118),Z1899,Z1899⟩,⟨(R u49 Z2686 49),(R Z7496 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z5184,Z1027,Z1027⟩,⟨(R Z1998 u55 55),(R (R Z6935 u25 25) u89 89),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u127 (R u119 Z2830 119) 127),Z7545,(R u127 (R u119 Z2830 119) 127),(R u127 (R u119 Z2830 119) 127)⟩⟩,⟨⟨Z300,Z4115,Z300,Z300⟩,⟨Z1322,Z5745,Z1322,Z1322⟩,⟨(R u98 Z2179 98),Z7088,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3087,(R Z7782 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z561,Z4481,Z561,Z561⟩,⟨(R u32 Z1531 32),(R (R Z6306 u25 25) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,(R (R (R Z7246 u25 25) u74 74) u89 89),Z2327,Z2327⟩,Z3380⟩,⟨⟨Z749,Z4929,Z749,Z749⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6750 u74 74),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7383 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3654⟩⟩,⟨⟨⟨Z141,Z3871,Z141,Z141⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨(R u119 Z2022 119),(R (R Z6986 u25 25) u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2933 113),(R Z7607 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z346,Z4203,Z346,Z346⟩,⟨Z1380,(R (R Z5987 u25 25) u89 89),Z1380,Z1380⟩,⟨Z2224,(R (R Z7127 u25 25) u89 89),Z2224,Z2224⟩,⟨(R Z3156 u117 117),(R Z7824 u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z614 u74 74),Z4609,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1575 32),Z6426,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,(R Z7276 u74 74),Z2345,Z2345⟩,Z3430⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4999,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1844 u34 34),Z6804,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7418 u118 118),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3704⟩⟩,⟨⟨⟨Z190,Z3991,Z190,Z190⟩,⟨(R u85 Z1177 85),Z5293,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2070 112),(R Z7022 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,(R (R Z7705 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z392,Z4291,Z392,Z392⟩,⟨(R u32 Z1425 32),Z6106,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z7156,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R Z644 u9 9),Z4743,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1631 32),Z6570,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2386 112),(R Z7315 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3493⟩,⟨⟨(R Z933 u81 81),Z5068,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1875,Z6849,Z1875,Z1875⟩,⟨(R (R Z2652 u50 50) u51 51),Z7466,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3762⟩⟩,⟨⟨⟨Z267,Z4049,Z267,Z267⟩,⟨(R u32 Z1216 32),Z5603,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2122,Z7054,Z2122,Z2122⟩,⟨(R u127 Z3037 127),(R (R (R Z7725 u25 25) u89 89) u118 118),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4387,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1466,(R Z6178 u74 74),Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R Z7202 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3327⟩,⟨⟨Z678,Z4844,Z678,Z678⟩,⟨(R u98 Z1749 98),(R Z6682 u118 118),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2431 112),(R (R Z7351 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3572⟩,⟨⟨Z989,Z5132,Z989,Z989⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6890 u25 25) u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2736,(R (R Z7513 u25 25) u89 89),Z2736,Z2736⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3858,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1031,Z5202,Z1031,Z1031⟩,⟨Z2007,Z6951,Z2007,Z2007⟩,⟨Z2840,(R (R Z7580 u25 25) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z314,Z4135,Z314,Z314⟩,⟨Z1348,Z5883,Z1348,Z1348⟩,⟨Z2197,Z7099,Z2197,Z2197⟩,⟨(R Z3103 u128 128),(R Z7798 u118 118),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z565,Z4503,Z565,Z565⟩,⟨(R u96 Z1546 96),(R Z6330 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,(R Z7259 u74 74),Z2332,Z2332⟩,Z3390⟩,⟨⟨Z768,Z4939,Z768,Z768⟩,⟨Z1799,(R Z6756 u74 74),Z1799,Z1799⟩,⟨(R u49 Z2501 49),(R Z7391 u118 118),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3663⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨(R u85 Z1122 85),Z5258,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2032 48),(R (R Z6991 u25 25) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,Z7621,Z2958,Z2958⟩⟩,⟨⟨(R Z350 u69 69),Z4227,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1403,Z6006,Z1403,Z1403⟩,⟨Z2229,(R Z7140 u118 118),Z2229,Z2229⟩,Z3165⟩,⟨⟨Z620,Z4639,Z620,Z620⟩,⟨(R u96 Z1599 96),(R (R Z6499 u25 25) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),(R Z7290 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3437⟩,⟨⟨Z883,Z5031,Z883,Z883⟩,⟨(R u98 Z1848 98),(R Z6813 u118 118),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7437 u25 25) u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4011,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1186 85),Z5305,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2076 112),Z7035,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2993,(R (R Z7710 u25 25) u89 89),Z2993,Z2993⟩⟩,⟨⟨Z404,Z4307,Z404,Z404⟩,⟨(R u32 Z1432 32),(R (R Z6125 u25 25) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),Z7170,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z656,Z4756,Z656,Z656⟩,⟨(R u96 Z1645 96),Z6598,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),(R (R Z7321 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3500⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5075,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1886,(R Z6858 u118 118),Z1886,Z1886⟩,⟨Z2673,(R Z7474 u118 118),Z2673,Z2673⟩,Z3767⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4059,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1229 96),Z5638,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2134 u97 97),Z7066,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3044 127),(R (R Z7732 u25 25) u89 89),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z519,Z4407,Z519,Z519⟩,⟨(R u85 Z1500 85),(R Z6226 u74 74),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2301,(R Z7213 u74 74),Z2301,Z2301⟩,Z3337⟩,⟨⟨Z697,Z4904,Z697,Z697⟩,⟨(R u98 Z1755 98),Z6729,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7367,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3615⟩,⟨⟨Z993,Z5141,Z993,Z993⟩,⟨Z1934,(R Z6896 u118 118),Z1934,Z1934⟩,⟨Z2748,(R (R (R Z7517 u25 25) u89 89) u118 118),Z2748,Z2748⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3842,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1017,Z5146,Z1017,Z1017⟩,⟨(R u98 Z1957 98),(R Z6908 u74 74),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2756 u50 50),Z7532,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z290,Z4075,Z290,Z290⟩,⟨(R u96 Z1241 96),Z5712,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2158 u34 34),Z7074,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3056,Z7774,Z3056,Z3056⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4435,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z6266,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2312,(R Z7225 u74 74),Z2312,Z2312⟩,Z3357⟩,⟨⟨Z724,Z4915,Z724,Z724⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6740,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u112 Z2473 112),Z7375,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1040,Z5229,Z1040,Z1040⟩,⟨(R u119 Z2015 119),Z6965,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2873 119),(R (R Z7586 u25 25) u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z322 u3 3),Z4171,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z5962 u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2206,(R (R Z7119 u25 25) u89 89),Z2206,Z2206⟩,⟨(R (R Z3127 u57 57) u63 63),Z7805,(R (R Z3127 u57 57) u63 63),(R (R Z3127 u57 57) u63 63)⟩⟩,⟨⟨Z591,Z4563,Z591,Z591⟩,⟨(R u96 Z1557 96),Z6378,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,(R (R Z7267 u74 74) u118 118),Z2338,Z2338⟩,Z3412⟩,⟨⟨Z777,Z4971,Z777,Z777⟩,⟨(R Z1814 u97 97),(R (R Z6782 u25 25) u89 89),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z7404,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3674⟩⟩,⟨⟨⟨Z175,Z3977,Z175,Z175⟩,⟨(R Z1147 u118 118),Z5263,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2048 48),Z7008,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7697 u25 25) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z4247,Z377,Z377⟩,⟨(R Z1409 u89 89),Z6050,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2235,(R Z7147 u118 118),Z2235,Z2235⟩,Z3181⟩,⟨⟨Z628,Z4675,Z628,Z628⟩,⟨(R u96 Z1604 96),(R (R Z6506 u25 25) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z7305,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5060,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u98 Z1857 98),(R (R Z6832 u25 25) u89 89),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2617 113),(R (R Z7443 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4031,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1191,Z5436,Z1191,Z1191⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7044 u74 74),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3009,(R (R Z7716 u25 25) u89 89),Z3009,Z3009⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4335,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1450 96),Z6146,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R (R Z7183 u74 74) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3319⟩,⟨⟨(R Z666 u69 69),Z4778,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1652 96),Z6618,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z7330,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3510⟩,⟨⟨Z969,Z5095,Z969,Z969⟩,⟨Z1894,Z6867,Z1894,Z1894⟩,⟨Z2678,Z7493,Z2678,Z2678⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5173,Z1023,Z1023⟩,⟨(R Z1974 u118 118),Z6925,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u127 (R u119 Z2821 119) 127),(R Z7541 u118 118),(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨(R Z295 u69 69),Z4103,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1247 96),Z5738,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2168,Z7082,Z2168,Z2168⟩,⟨Z3078,Z7779,Z3078,Z3078⟩⟩,⟨⟨Z556,Z4463,Z556,Z556⟩,⟨(R u32 Z1522 32),Z6290,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2317,(R (R (R Z7242 u25 25) u74 74) u89 89),Z2317,Z2317⟩,Z3375⟩,⟨⟨Z738,Z4924,Z738,Z738⟩,⟨(R Z1787 u3 3),Z6747,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2478 112),Z7380,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5241,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u119 Z2019 119),(R (R Z6983 u25 25) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2924 113),(R Z7600 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z336,Z4191,Z336,Z336⟩,⟨Z1368,Z5978,Z1368,Z1368⟩,⟨Z2218,(R (R (R Z7123 u25 25) u89 89) u118 118),Z2218,Z2218⟩,⟨(R u127 Z3143 127),Z7815,(R u127 Z3143 127),(R u127 Z3143 127)⟩⟩,⟨⟨Z611,Z4589,Z611,Z611⟩,⟨(R u96 Z1561 96),(R (R Z6406 u25 25) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,(R Z7272 u74 74),Z2342,Z2342⟩,Z3424⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4992,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1826,Z6793,Z1826,Z1826⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7412 u25 25) u89 89),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3699⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,⟨(R (R Z1172 u21 21) u55 55),Z5272,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2064 112),Z7014,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,(R (R Z7702 u25 25) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z385,Z4279,Z385,Z385⟩,⟨Z1413,Z6078,Z1413,Z1413⟩,⟨Z2239,Z7152,Z2239,Z2239⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R Z639 u9 9),Z4723,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z6522 u25 25) u89 89),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2377 112),Z7312,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3488⟩,⟨⟨(R Z930 u81 81),Z5065,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1869,(R (R Z6837 u25 25) u89 89),Z1869,Z1869⟩,⟨Z2647,Z7458,Z2647,Z2647⟩,Z3759⟩⟩,⟨⟨⟨Z261,Z4039,Z261,Z261⟩,⟨(R u32 Z1209 32),Z5561,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2115,(R Z7050 u74 74),Z2115,Z2115⟩,⟨(R u127 Z3026 127),(R (R Z7721 u25 25) u89 89),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z478,Z4359,Z478,Z478⟩,⟨(R u96 Z1457 96),Z6166,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R Z7193 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3323⟩,⟨⟨Z671,Z4836,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6662,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2428 112),(R (R Z7347 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3536⟩,⟨⟨(R Z985 u81 81),Z5110,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6881,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u49 Z2687 49),Z7498,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3855,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1028,Z5185,Z1028,Z1028⟩,⟨(R Z2002 u55 55),Z6945,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u127 (R u119 Z2831 119) 127),Z7551,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨Z308,Z4121,Z308,Z308⟩,⟨Z1325,Z5820,Z1325,Z1325⟩,⟨(R Z2185 u74 74),Z7092,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3092,Z7784,Z3092,Z3092⟩⟩,⟨⟨Z562,Z4483,Z562,Z562⟩,⟨(R u32 Z1533 32),Z6314,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2328,(R (R (R Z7247 u25 25) u74 74) u89 89),Z2328,Z2328⟩,Z3382⟩,⟨⟨Z761,Z4930,Z761,Z761⟩,⟨Z1796,(R Z6751 u74 74),Z1796,Z1796⟩,⟨(R u112 Z2485 112),Z7385,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3656⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,⟨Z1113,Z5252,Z1113,Z1113⟩,⟨(R u119 Z2023 119),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2936 113),Z7609,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z347 u69 69),Z4211,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1383 u25 25),Z5997,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2226,Z7137,Z2226,Z2226⟩,⟨Z3158,(R Z7825 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z616,Z4611,Z616,Z616⟩,⟨(R u32 Z1577 32),Z6446,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2346,(R Z7277 u74 74),Z2346,Z2346⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5007,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1845 98),(R (R Z6807 u25 25) u89 89),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2603 113),Z7421,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3706⟩⟩,⟨⟨⟨Z191,Z3993,Z191,Z191⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5298,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2071 112),Z7025,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2989,(R (R Z7706 u25 25) u89 89),Z2989,Z2989⟩⟩,⟨⟨Z400,Z4299,Z400,Z400⟩,⟨(R u32 Z1426 32),Z6110,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z7157,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u127 (R u119 Z3248 119) 127)⟩,⟨⟨Z650,Z4745,Z650,Z650⟩,⟨(R u32 Z1642 32),Z6574,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z7317,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3495⟩,⟨⟨(R Z934 u81 81),Z5069,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1879,(R Z6851 u118 118),Z1879,Z1879⟩,⟨Z2660,(R Z7469 u118 118),Z2660,Z2660⟩,Z3763⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4051,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1218 32),Z5625,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2130 u97 97),(R (R Z7057 u25 25) u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z3038 127),(R (R (R Z7726 u25 25) u89 89) u118 118),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4389,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1476,(R Z6182 u74 74),Z1476,Z1476⟩,⟨(R u112 Z2286 112),(R (R (R Z7204 u25 25) u74 74) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3328⟩,⟨⟨Z679,Z4854,Z679,Z679⟩,⟨(R u98 Z1750 98),(R Z6686 u118 118),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u112 Z2432 112),(R (R Z7352 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3589⟩,⟨⟨Z990,Z5133,Z990,Z990⟩,⟨Z1924,Z6892,Z1924,Z1924⟩,⟨Z2737,(R (R Z7514 u25 25) u89 89),Z2737,Z2737⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,Z5203,Z1036,Z1036⟩,⟨(R u119 Z2009 119),(R (R Z6960 u25 25) u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2852,(R (R Z7581 u25 25) u89 89),Z2852,Z2852⟩⟩,⟨⟨Z315,Z4139,Z315,Z315⟩,⟨Z1351,(R Z5887 u74 74),Z1351,Z1351⟩,⟨Z2200,Z7101,Z2200,Z2200⟩,⟨(R Z3104 u128 128),Z7800,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z567,Z4507,Z567,Z567⟩,⟨(R u96 Z1547 96),Z6338,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,(R Z7262 u74 74),Z2333,Z2333⟩,Z3394⟩,⟨⟨Z772,Z4940,Z772,Z772⟩,⟨Z1800,(R Z6758 u74 74),Z1800,Z1800⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7396,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3879,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z5259,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2035 48),Z7001,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,Z7622,Z2959,Z2959⟩⟩,⟨⟨(R Z352 u69 69),Z4229,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1404,Z6030,Z1404,Z1404⟩,⟨Z2230,Z7142,Z2230,Z2230⟩,Z3166⟩,⟨⟨Z621,Z4643,Z621,Z621⟩,⟨(R u96 Z1600 96),(R (R Z6501 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R (R Z7296 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3439⟩,⟨⟨Z894,Z5042,Z894,Z894⟩,⟨Z1850,Z6816,Z1850,Z1850⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z7438 u25 25) u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4015,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5345,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2083,(R Z7037 u74 74),Z2083,Z2083⟩,⟨Z2994,(R (R Z7711 u25 25) u89 89),Z2994,Z2994⟩⟩,⟨⟨Z405,Z4315,Z405,Z405⟩,⟨(R u96 Z1440 96),(R (R Z6126 u25 25) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),(R Z7175 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z657,Z4757,Z657,Z657⟩,⟨(R u96 Z1646 96),Z6601,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2399,Z7324,Z2399,Z2399⟩,Z3501⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5077,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1887,Z6860,Z1887,Z1887⟩,⟨Z2674,Z7478,Z2674,Z2674⟩,Z3769⟩⟩,⟨⟨⟨Z285,Z4063,Z285,Z285⟩,⟨(R u96 Z1232 96),Z5658,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2135 u97 97),Z7067,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3049,Z7769,Z3049,Z3049⟩⟩,⟨⟨Z522,Z4411,Z522,Z522⟩,⟨(R u85 Z1501 85),Z6234,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2302,(R (R (R Z7216 u25 25) u74 74) u89 89),Z2302,Z2302⟩,Z3339⟩,⟨⟨Z706,Z4905,Z706,Z706⟩,⟨(R u98 Z1756 98),Z6730,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2436 112),Z7370,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3616⟩,⟨⟨Z999,Z5142,Z999,Z999⟩,⟨(R Z1945 u34 34),Z6900,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2749,(R (R Z7519 u25 25) u89 89),Z2749,Z2749⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3847,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1018,Z5152,Z1018,Z1018⟩,⟨Z1959,(R Z6909 u74 74),Z1959,Z1959⟩,⟨(R Z2757 u50 50),Z7533,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z291,Z4079,Z291,Z291⟩,⟨(R u96 Z1242 96),Z5720,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2162 u34 34),(R Z7077 u118 118),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3067,Z7775,Z3067,Z3067⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4443,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1519,(R Z6274 u118 118),Z1519,Z1519⟩,⟨Z2313,(R (R (R Z7239 u25 25) u74 74) u89 89),Z2313,Z2313⟩,Z3359⟩,⟨⟨Z735,Z4916,Z735,Z735⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6741,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u112 Z2474 112),Z7376,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1041,Z5230,Z1041,Z1041⟩,⟨Z2016,(R Z6966 u118 118),Z2016,Z2016⟩,⟨(R u119 Z2876 119),(R (R Z7587 u25 25) u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z323 u3 3),Z4175,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5966,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2209,(R (R Z7120 u25 25) u89 89),Z2209,Z2209⟩,⟨(R Z3130 u57 57),Z7806,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z599,Z4575,Z599,Z599⟩,⟨(R u96 Z1558 96),Z6390,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,(R Z7269 u74 74),Z2339,Z2339⟩,Z3417⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4974,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1815 u97 97),Z6784,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2550 113),Z7408,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩⟩,⟨⟨⟨Z177,Z3979,Z177,Z177⟩,⟨Z1148,Z5264,Z1148,Z1148⟩,⟨(R u48 Z2050 48),Z7009,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7698 u25 25) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z4255,Z378,Z378⟩,⟨(R Z1410 u89 89),(R (R Z6058 u25 25) u89 89),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2236,Z7149,Z2236,Z2236⟩,Z3182⟩,⟨⟨Z633,Z4683,Z633,Z633⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z6507 u25 25) u89 89),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2364 48),Z7307,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3456⟩,⟨⟨Z920,Z5061,Z920,Z920⟩,⟨(R u98 Z1858 98),(R (R Z6833 u25 25) u89 89),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2628,Z7453,Z2628,Z2628⟩,Z3741⟩⟩,⟨⟨⟨Z247,Z4033,Z247,Z247⟩,⟨(R u119 Z1192 119),Z5441,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2110,(R Z7045 u74 74),Z2110,Z2110⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R Z7717 u25 25) u89 89),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z471,Z4339,Z471,Z471⟩,⟨(R u96 Z1451 96),(R Z6150 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R Z7187 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3320⟩,⟨⟨(R Z668 u69 69),Z4779,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1653 96),Z6622,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),(R (R Z7344 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3512⟩,⟨⟨Z971,Z5097,Z971,Z971⟩,⟨Z1896,Z6868,Z1896,Z1896⟩,⟨Z2679,Z7494,Z2679,Z2679⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3852,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1024,Z5178,Z1024,Z1024⟩,⟨Z1977,(R Z6927 u118 118),Z1977,Z1977⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7543,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨(R Z296 u69 69),Z4107,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1307,Z5743,Z1307,Z1307⟩,⟨(R u98 Z2170 98),(R (R Z7084 u25 25) u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3080,Z7780,Z3080,Z3080⟩⟩,⟨⟨Z559,Z4471,Z559,Z559⟩,⟨(R u32 Z1523 32),Z6294,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,(R (R (R (R Z7243 u25 25) u74 74) u89 89) u118 118),Z2319,Z2319⟩,Z3376⟩,⟨⟨Z739,Z4925,Z739,Z739⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6748 u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),Z7381,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3869,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5242,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u119 Z2020 119),(R (R Z6984 u25 25) u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2927 113),Z7605,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z343,Z4197,Z343,Z343⟩,⟨Z1377,(R (R Z5985 u25 25) u89 89),Z1377,Z1377⟩,⟨Z2219,(R (R Z7125 u25 25) u89 89),Z2219,Z2219⟩,⟨(R u127 Z3144 127),Z7817,(R u127 Z3144 127),(R u127 Z3144 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4597,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1573 32),(R (R Z6407 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,(R (R Z7273 u74 74) u118 118),Z2343,Z2343⟩,Z3427⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4996,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,(R (R Z6795 u25 25) u89 89),Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z7416,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3701⟩⟩,⟨⟨⟨Z188,Z3987,Z188,Z188⟩,⟨(R Z1173 u55 55),Z5280,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2065 112),Z7019,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,(R (R Z7703 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z386,Z4283,Z386,Z386⟩,⟨(R u32 Z1418 32),Z6094,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2240,(R Z7153 u118 118),Z2240,Z2240⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R Z640 u9 9),Z4734,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1628 32),(R (R Z6526 u25 25) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),Z7313,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3489⟩,⟨⟨(R Z931 u81 81),Z5066,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1871,(R (R Z6838 u25 25) u89 89),Z1871,Z1871⟩,⟨Z2648,Z7462,Z2648,Z2648⟩,Z3760⟩⟩,⟨⟨⟨Z262,Z4041,Z262,Z262⟩,⟨(R u32 Z1212 32),Z5592,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2116,(R Z7051 u74 74),Z2116,Z2116⟩,⟨(R u127 Z3031 127),(R (R Z7722 u25 25) u89 89),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4363,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),(R Z6170 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),(R Z7194 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3325⟩,⟨⟨Z676,Z4839,Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6670,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2429 112),(R (R (R Z7348 u25 25) u89 89) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3542⟩,⟨⟨(R Z986 u81 81),Z5122,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6886,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2698 49),Z7499,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3856,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,Z5196,Z1029,Z1029⟩,⟨Z2004,Z6946,Z2004,Z2004⟩,⟨(R u127 (R u119 Z2833 119) 127),(R Z7560 u118 118),(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨Z309,Z4123,Z309,Z309⟩,⟨Z1327,Z5821,Z1327,Z1327⟩,⟨Z2189,(R (R Z7096 u25 25) u89 89),Z2189,Z2189⟩,⟨(R Z3099 u128 128),Z7786,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z563,Z4487,Z563,Z563⟩,⟨(R u32 Z1534 32),Z6318,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,(R Z7257 u74 74),Z2329,Z2329⟩,Z3384⟩,⟨⟨Z765,Z4931,Z765,Z765⟩,⟨Z1797,(R (R (R Z6753 u25 25) u74 74) u89 89),Z1797,Z1797⟩,⟨(R (R u112 Z2487 112) u128 128),Z7387,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3660⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨Z2025,(R (R Z6989 u25 25) u89 89),Z2025,Z2025⟩,⟨(R Z2942 u89 89),(R Z7613 u118 118),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z348 u69 69),Z4217,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1394,Z5998,Z1394,Z1394⟩,⟨Z2227,Z7138,Z2227,Z2227⟩,⟨Z3163,(R Z7826 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R Z617 u74 74),Z4615,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),(R (R Z6497 u25 25) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,(R (R Z7278 u74 74) u118 118),Z2347,Z2347⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5029,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1846 98),Z6810,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2604 113),(R (R Z7435 u25 25) u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩⟩,⟨⟨⟨Z192,Z3995,Z192,Z192⟩,⟨(R u119 Z1181 119),Z5303,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2073 112),Z7026,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2990,(R (R (R Z7707 u25 25) u89 89) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z401,Z4301,Z401,Z401⟩,⟨(R u32 Z1430 32),Z6114,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z7161,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u127 (R u119 Z3251 119) 127)⟩,⟨⟨Z651,Z4746,Z651,Z651⟩,⟨(R u96 Z1643 96),(R Z6582 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z7318,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3496⟩,⟨⟨Z936,Z5070,Z936,Z936⟩,⟨Z1881,Z6856,Z1881,Z1881⟩,⟨Z2671,Z7471,Z2671,Z2671⟩,Z3764⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4053,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1219 32),Z5629,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2131 u97 97),Z7060,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3041,(R (R Z7730 u25 25) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z512,Z4395,Z512,Z512⟩,⟨Z1482,(R (R (R Z6190 u25 25) u74 74) u89 89),Z1482,Z1482⟩,⟨(R u112 Z2287 112),(R Z7207 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3333⟩,⟨⟨Z680,Z4878,Z680,Z680⟩,⟨(R u98 Z1751 98),Z6718,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7362,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3613⟩,⟨⟨Z991,Z5138,Z991,Z991⟩,⟨Z1928,Z6893,Z1928,Z1928⟩,⟨Z2742,(R (R Z7515 u25 25) u89 89),Z2742,Z2742⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,Z5211,Z1037,Z1037⟩,⟨Z2010,Z6962,Z2010,Z2010⟩,⟨(R Z2864 u55 55),(R (R Z7582 u25 25) u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z316,Z4143,Z316,Z316⟩,⟨(R (R Z1354 u74 74) u89 89),Z5951,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2203,(R Z7102 u118 118),Z2203,Z2203⟩,⟨Z3105,Z7801,Z3105,Z3105⟩⟩,⟨⟨Z568,Z4527,Z568,Z568⟩,⟨(R u96 Z1548 96),Z6342,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,(R Z7264 u74 74),Z2334,Z2334⟩,Z3395⟩,⟨⟨Z773,Z4946,Z773,Z773⟩,⟨Z1809,(R (R Z6768 u25 25) u89 89),Z1809,Z1809⟩,⟨(R u113 Z2506 113),Z7398,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3881,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z5260,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2039 48),Z7002,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R Z7625 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z353,Z4233,Z353,Z353⟩,⟨Z1406,(R Z6034 u74 74),Z1406,Z1406⟩,⟨Z2231,Z7144,Z2231,Z2231⟩,Z3167⟩,⟨⟨Z622,Z4659,Z622,Z622⟩,⟨(R u96 Z1601 96),(R (R Z6502 u25 25) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),Z7300,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3445⟩,⟨⟨(R Z905 u50 50),Z5057,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1852,Z6817,Z1852,Z1852⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R (R Z7439 u25 25) u89 89) u118 118),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4023,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1188 85),Z5353,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2105 u9 9),(R Z7039 u74 74),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2996,(R (R Z7712 u25 25) u89 89),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z443 65),Z4319,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1444 96),Z6134,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z7177 u25 25) u74 74) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z660,Z4763,Z660,Z660⟩,⟨(R u96 Z1648 96),Z6602,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,Z7326,Z2401,Z2401⟩,Z3503⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5078,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1891,Z6861,Z1891,Z1891⟩,⟨Z2675,Z7486,Z2675,Z2675⟩,Z3771⟩⟩,⟨⟨⟨Z287,Z4065,Z287,Z287⟩,⟨(R u96 Z1235 96),Z5667,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z7069,Z2136,Z2136⟩,⟨Z3052,Z7770,Z3052,Z3052⟩⟩,⟨⟨Z531,Z4415,Z531,Z531⟩,⟨(R u85 Z1506 85),Z6238,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2303,(R Z7218 u74 74),Z2303,Z2303⟩,Z3351⟩,⟨⟨(R Z719 u74 74),Z4906,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u98 Z1757 98),(R Z6731 u74 74),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7371,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3617⟩,⟨⟨Z1005,Z5143,Z1005,Z1005⟩,⟨(R u98 Z1951 98),(R Z6902 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2750,(R (R Z7520 u25 25) u89 89),Z2750,Z2750⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z5160,Z1019,Z1019⟩,⟨(R u98 Z1963 98),Z6919,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2759 u50 50),Z7539,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,⟨(R u96 Z1244 96),Z5727,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2164 98),Z7080,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3075,Z7776,Z3075,Z3075⟩⟩,⟨⟨Z542,Z4455,Z542,Z542⟩,⟨(R u32 Z1520 32),Z6282,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,(R (R (R Z7240 u25 25) u74 74) u89 89),Z2314,Z2314⟩,Z3372⟩,⟨⟨Z736,Z4921,Z736,Z736⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6742,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u112 Z2476 112),Z7377,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3865,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1070 85),Z5235,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u119 Z2017 119),Z6969,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2892 u118 118) u128 128),Z7597,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R Z326 u3 3),Z4179,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1359 u74 74),Z5970,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2212,(R (R Z7121 u25 25) u89 89),Z2212,Z2212⟩,⟨(R (R Z3131 u57 57) u63 63),Z7807,(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩⟩,⟨⟨Z600,Z4579,Z600,Z600⟩,⟨(R u96 Z1559 96),Z6394,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,(R Z7270 u74 74),Z2340,Z2340⟩,Z3418⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4979,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1817 u97 97),Z6785,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7409,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3686⟩⟩,⟨⟨⟨Z180,Z3981,Z180,Z180⟩,⟨Z1154,Z5265,Z1154,Z1154⟩,⟨(R u112 Z2058 112),Z7010,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7699 u25 25) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z4259,Z379,Z379⟩,⟨Z1411,Z6066,Z1411,Z1411⟩,⟨Z2237,Z7150,Z2237,Z2237⟩,Z3190⟩,⟨⟨Z634,Z4711,Z634,Z634⟩,⟨(R u96 Z1606 96),(R (R Z6510 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R (R Z7309 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3460⟩,⟨⟨Z922,Z5062,Z922,Z922⟩,⟨(R u98 Z1859 98),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2645,Z7454,Z2645,Z2645⟩,Z3756⟩⟩,⟨⟨⟨Z249,Z4035,Z249,Z249⟩,⟨(R u119 Z1193 119),Z5459,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2112,(R Z7047 u74 74),Z2112,Z2112⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7718 u25 25) u89 89) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4343,Z472,Z472⟩,⟨(R u96 Z1452 96),Z6158,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z7188 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3321⟩,⟨⟨(R Z669 u69 69),Z4787,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1655 96),Z6626,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),(R (R Z7345 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3514⟩,⟨⟨(R Z983 u81 81),Z5103,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1897,Z6872,Z1897,Z1897⟩,⟨Z2680,Z7495,Z2680,Z2680⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3853,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5183,Z1025,Z1025⟩,⟨Z1990,Z6933,Z1990,Z1990⟩,⟨(R u119 Z2823 119),Z7544,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z298 u69 69),Z4111,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1321,Z5744,Z1321,Z1321⟩,⟨(R u98 Z2176 98),Z7086,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3086,Z7781,Z3086,Z3086⟩⟩,⟨⟨Z560,Z4477,Z560,Z560⟩,⟨(R u32 Z1530 32),Z6298,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2326,(R (R (R Z7245 u25 25) u74 74) u89 89),Z2326,Z2326⟩,Z3378⟩,⟨⟨Z740,Z4926,Z740,Z740⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6749 u74 74),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),Z7382,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3651⟩⟩,⟨⟨⟨Z139,Z3870,Z139,Z139⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5245,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2021,(R (R Z6985 u25 25) u89 89),Z2021,Z2021⟩,⟨(R u113 Z2930 113),Z7606,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z345,Z4199,Z345,Z345⟩,⟨Z1379,(R (R Z5986 u25 25) u89 89),Z1379,Z1379⟩,⟨Z2223,(R (R Z7126 u25 25) u89 89),Z2223,Z2223⟩,⟨(R u127 Z3147 127),(R Z7818 u118 118),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R Z613 u74 74),Z4607,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1574 32),Z6418,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,(R Z7275 u74 74),Z2344,Z2344⟩,Z3428⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4997,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1843,Z6798,Z1843,Z1843⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7417,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3703⟩⟩,⟨⟨⟨Z189,Z3989,Z189,Z189⟩,⟨(R u85 Z1175 85),Z5287,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2067 112),Z7021,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R (R Z7704 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z391,Z4287,Z391,Z391⟩,⟨(R u32 Z1419 32),(R Z6102 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2241,Z7155,Z2241,Z2241⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R Z643 u9 9),Z4737,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1629 32),(R (R Z6530 u25 25) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),Z7314,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3491⟩,⟨⟨(R Z932 u81 81),Z5067,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1873,Z6848,Z1873,Z1873⟩,⟨(R (R Z2651 u50 50) u51 51),Z7465,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3761⟩⟩,⟨⟨⟨Z263,Z4043,Z263,Z263⟩,⟨(R u32 Z1215 32),Z5596,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2121,(R Z7052 u74 74),Z2121,Z2121⟩,⟨(R u127 Z3032 127),(R (R (R Z7724 u25 25) u89 89) u118 118),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4371,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1463,(R Z6174 u74 74),Z1463,Z1463⟩,⟨(R u112 Z2281 112),(R (R Z7197 u74 74) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3326⟩,⟨⟨Z677,Z4843,Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6678 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7350 u25 25) u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3566⟩,⟨⟨(R Z988 u81 81),Z5127,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6888,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2705 u21 21) u55 55),Z7500,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3857,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1030,Z5197,Z1030,Z1030⟩,⟨(R u119 Z2006 119),(R (R Z6948 u25 25) u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R (R Z7579 u25 25) u89 89),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z310,Z4131,Z310,Z310⟩,⟨Z1333,Z5835,Z1333,Z1333⟩,⟨Z2191,Z7098,Z2191,Z2191⟩,⟨(R Z3101 u128 128),Z7797,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z564,Z4495,Z564,Z564⟩,⟨(R u32 Z1535 32),Z6322,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2330,(R Z7258 u74 74),Z2330,Z2330⟩,Z3385⟩,⟨⟨Z767,Z4932,Z767,Z767⟩,⟨Z1798,(R Z6755 u74 74),Z1798,Z1798⟩,⟨(R u49 Z2500 49),(R Z7389 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3661⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨(R Z1119 u21 21),Z5255,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2030,(R (R Z6990 u25 25) u89 89),Z2030,Z2030⟩,⟨Z2946,(R Z7618 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R Z349 u69 69),Z4223,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1395,Z5999,Z1395,Z1395⟩,⟨Z2228,Z7139,Z2228,Z2228⟩,⟨Z3164,Z7831,Z3164,Z3164⟩⟩,⟨⟨Z618,Z4629,Z618,Z618⟩,⟨(R u32 Z1580 32),(R (R Z6498 u25 25) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,(R (R Z7285 u74 74) u118 118),Z2348,Z2348⟩,Z3436⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5030,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1847 98),Z6811,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2605 113),(R (R Z7436 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3710⟩⟩,⟨⟨⟨Z193,Z3999,Z193,Z193⟩,⟨(R u85 Z1185 85),Z5304,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2074 112),(R Z7030 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,(R (R Z7709 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z403,Z4303,Z403,Z403⟩,⟨(R u32 Z1431 32),Z6118,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R Z7166 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u127 (R u119 Z3252 119) 127)⟩,⟨⟨Z654,Z4751,Z654,Z654⟩,⟨(R u96 Z1644 96),Z6594,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z7319,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3498⟩,⟨⟨(R Z958 u51 51),Z5071,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1885,Z6857,Z1885,Z1885⟩,⟨Z2672,Z7472,Z2672,Z2672⟩,Z3765⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4055,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1221 32),Z5630,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2133 u97 97),Z7061,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3042 127),(R (R Z7731 u25 25) u89 89),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z518,Z4397,Z518,Z518⟩,⟨(R (R Z1488 u21 21) u25 25),(R Z6198 u74 74),(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2295,(R Z7209 u74 74),Z2295,Z2295⟩,Z3335⟩,⟨⟨Z695,Z4892,Z695,Z695⟩,⟨(R u98 Z1752 98),(R (R Z6720 u25 25) u89 89),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2434 112),Z7363,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3614⟩,⟨⟨Z992,Z5140,Z992,Z992⟩,⟨Z1932,Z6894,Z1932,Z1932⟩,⟨Z2743,(R (R Z7516 u25 25) u89 89),Z2743,Z2743⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z5217,Z1038,Z1038⟩,⟨(R u119 Z2013 119),Z6963,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2865 u55 55),(R (R (R Z7583 u25 25) u89 89) u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z320,Z4147,Z320,Z320⟩,⟨(R Z1355 u89 89),Z5954,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2204,Z7105,Z2204,Z2204⟩,⟨Z3113,Z7802,Z3113,Z3113⟩⟩,⟨⟨Z588,Z4543,Z588,Z588⟩,⟨(R u96 Z1549 96),Z6350,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R Z7265 u74 74),Z2335,Z2335⟩,Z3397⟩,⟨⟨Z774,Z4953,Z774,Z774⟩,⟨(R Z1812 u97 97),Z6772,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2508 113),(R (R Z7400 u25 25) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3973,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z5261,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2041 48),Z7003,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R Z7626 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z354,Z4235,Z354,Z354⟩,⟨(R Z1407 u89 89),Z6038,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2232,Z7145,Z2232,Z2232⟩,Z3176⟩,⟨⟨Z626,Z4663,Z626,Z626⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R Z6503 u25 25) u89 89),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2360 48),(R Z7302 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3446⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5058,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1854,(R (R Z6830 u25 25) u89 89),Z1854,Z1854⟩,⟨(R u113 Z2615 113),(R (R Z7441 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4025,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5357,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7040 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2997,(R (R (R Z7713 u25 25) u89 89) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),Z4327,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1445 96),Z6138,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z7180 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z663,Z4772,Z663,Z663⟩,⟨(R u96 Z1649 96),Z6603,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),(R Z7327 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3505⟩,⟨⟨Z967,Z5083,Z967,Z967⟩,⟨Z1892,Z6862,Z1892,Z1892⟩,⟨Z2676,(R (R Z7490 u25 25) u89 89),Z2676,Z2676⟩,Z3773⟩⟩,⟨⟨⟨Z288,Z4067,Z288,Z288⟩,⟨(R u96 Z1236 96),Z5693,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2146,(R (R Z7071 u25 25) u89 89),Z2146,Z2146⟩,⟨Z3054,(R Z7771 u118 118),Z3054,Z3054⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4423,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z6242,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2305,(R Z7220 u74 74),Z2305,Z2305⟩,Z3352⟩,⟨⟨(R Z720 u74 74),Z4909,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6735,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u48 Z2471 48),(R Z7372 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3618⟩,⟨⟨Z1015,Z5144,Z1015,Z1015⟩,⟨Z1954,(R Z6904 u74 74),Z1954,Z1954⟩,⟨Z2754,(R (R Z7521 u25 25) u89 89),Z2754,Z2754⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32105 ok32105)
