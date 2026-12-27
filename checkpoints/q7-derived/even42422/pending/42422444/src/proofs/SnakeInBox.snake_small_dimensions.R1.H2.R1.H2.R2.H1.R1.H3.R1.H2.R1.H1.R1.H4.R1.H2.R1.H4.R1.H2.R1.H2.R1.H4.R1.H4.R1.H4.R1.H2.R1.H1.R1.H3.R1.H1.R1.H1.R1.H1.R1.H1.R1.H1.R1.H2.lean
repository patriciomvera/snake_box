import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s11516 : Store4 := (node (node (node (node (node (lf 90119) (lf 46734814781461) (lf 1062931982679687190) (lf 90119)) (node (lf 10182981059645284720644) (lf 1007733) (lf 111058459705418) (lf 10182981059645284720644)) (node (lf 1433647) (lf 3309861) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 7600833264370896437278) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 2617368583) (lf 135804116066455) (lf 5503336484) (lf 2617368583)) (node (lf 119307280490633) (lf 139654822838458) (lf 119307280490633) (lf 119307280490633)) (node (lf 29140480991253) (lf 3473729) (lf 29140480991253) (lf 29140480991253)) (node (lf 1486230763086635018) (lf 17247928402) (lf 1486230763086635018) (lf 1486230763086635018))) (node (node (lf 2885804043) (lf 6376054863) (lf 7785037866) (lf 2885804043)) (node (lf 855771900802187414) (lf 3318163) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 67623924949019) (lf 3342667) (lf 67623924949019) (lf 67623924949019)) (node (lf 114912724082829) (lf 78068681359374) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 43433863536647) (lf 62129722466349) (lf 130849266352178) (lf 43433863536647)) (node (lf 57727112241189) (lf 3277077) (lf 57727112241189) (lf 57727112241189)) (node (lf 1459212463857270853) (lf 3178861) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 113813078204559) (lf 81369363791892) (lf 113813078204559) (lf 113813078204559)))) (node (node (node (lf 4630585349) (lf 102762974726248130400632852) (lf 84665751126042) (lf 4630585349)) (node (lf 14295474325) (lf 974899) (lf 1108015258624950354) (lf 14295474325)) (node (lf 61026049777679) (lf 3309863) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 10805198898) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 4765048839) (lf 8120901657) (lf 108859436351524) (lf 4765048839)) (node (lf 10404224882845128286218) (lf 140204578889967) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 64324987297813) (lf 3260741) (lf 64324987297813) (lf 64324987297813)) (node (lf 13826097355) (lf 74774575726600) (lf 13826097355) (lf 13826097355))) (node (node (lf 5033517067) (lf 140751985574048) (lf 7785300010) (lf 5033517067)) (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 3342675) (lf 4228341815) (lf 4228341815)) (node (lf 1062963875027648652) (lf 1044913185855520782) (lf 1062963875027648652) (lf 1062963875027648652))) (node (node (lf 113260302041231) (lf 1639378441399271468) (lf 127551134302258) (lf 113260302041231)) (node (lf 1342104577746755594) (lf 3277079) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 13758963909) (lf 3285391) (lf 13758963909) (lf 13758963909)) (node (lf 14027448525) (lf 891794095583313940) (lf 14027448525) (lf 14027448525)))) (node (node (node (lf 2483200005) (lf 1761367) (lf 1044919782925025306) (lf 2483200005)) (node (lf 10256777044238889312262) (lf 8389566549) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7583703081) (lf 3244331) (lf 7583703081) (lf 7583703081)) (node (lf 110514274869385) (lf 10805477426) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 92369178460297) (lf 14564368585) (lf 130849266090022) (lf 92369178460297)) (node (lf 14698127515) (lf 2105597) (lf 14698127515) (lf 14698127515)) (node (lf 3825655833) (lf 3211591) (lf 3825655833) (lf 3825655833)) (node (lf 44535388921925) (lf 76973598867468) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 80999653353768227677749252) (lf 15839592644) (lf 108857154650162) (lf 80999653353768227677749252)) (node (lf 1319057) (lf 3326217) (lf 1319057) (lf 1319057)) (node (lf 12819292319) (lf 3408225) (lf 12819292319) (lf 12819292319)) (node (lf 61028197556239) (lf 693635709831168020) (lf 61028197556239) (lf 61028197556239))) (node (node (lf 7674638256168252850312) (lf 139654084813006) (lf 135247850012722) (lf 7674638256168252850312)) (node (lf 33538124898341) (lf 3522841) (lf 33538124898341) (lf 33538124898341)) (node (lf 47834057990151) (lf 3449251) (lf 47834057990151) (lf 47834057990151)) (node (lf 16174948497) (lf 81371645755412) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 1543577607) (lf 52232641372183) (lf 84670180638746) (lf 1543577607)) (node (lf 13745439023113) (lf 139654554370230) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686381) (lf 3391797) (lf 16174686381) (lf 16174686381)) (node (lf 119310502109321) (lf 129753177489490) (lf 119310502109321) (lf 119310502109321))) (node (node (lf 1812045835) (lf 1794139) (lf 111055640870954) (lf 1812045835)) (node (lf 720662262378037388) (lf 3195139) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711622839) (lf 3195211) (lf 16711622839) (lf 16711622839)) (node (lf 59928551710733) (lf 1062926485121810444) (lf 59928551710733) (lf 59928551710733))) (node (node (lf 112160656195725) (lf 1621357445551554600) (lf 111058459639858) (lf 112160656195725)) (node (lf 1324083581899038726) (lf 3244303) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1548449) (lf 3539297) (lf 1548449) (lf 1548449)) (node (lf 114912858300559) (lf 81367216242708) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 10335994004) (lf 111225898279995991998988336) (lf 1044942872669470788) (lf 10335994004)) (node (lf 129754989985965) (lf 3178789) (lf 129754989985965) (lf 129754989985965)) (node (lf 13826064583) (lf 3416479) (lf 13826064583) (lf 13826064583)) (node (lf 1744981) (lf 82466727870486) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 141837671120900) (lf 64327135158293) (lf 82471157121046) (lf 141837671120900)) (node (lf 10182981059645553156100) (lf 958547) (lf 1062977062656868434) (lf 10182981059645553156100)) (node (lf 25841409253391) (lf 3326245) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 8855364983772758523934) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 4764852231) (lf 118761685827734) (lf 130849266090020) (lf 4764852231)) (node (lf 7969822190145161576596) (lf 114852675792889672658288700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 64324987412517) (lf 3178821) (lf 64324987412517) (lf 64324987412517)) (node (lf 1486237360156401674) (lf 74770146426888) (lf 1486237360156401674) (lf 1486237360156401674))) (node (node (lf 5033287691) (lf 106390194915959185433296928) (lf 135247849472042) (lf 5033287691)) (node (lf 270367) (lf 3326211) (lf 270367) (lf 270367)) (node (lf 8389107771) (lf 3162451) (lf 8389107771) (lf 8389107771)) (node (lf 112713566560397) (lf 78070828908558) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 81605370651179753903570950) (lf 1639378441600868428) (lf 7785300018) (lf 81605370651179753903570950)) (node (lf 57727112224777) (lf 3293461) (lf 57727112224777) (lf 57727112224777)) (node (lf 1459208065542299652) (lf 3244397) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 131405532717199) (lf 1044916484390141972) (lf 131405532717199) (lf 131405532717199)))) (node (node (node (lf 1409392645) (lf 119311307415701) (lf 84667898609690) (lf 1409392645)) (node (lf 954862087519273109) (lf 1007699) (lf 130849669234770) (lf 954862087519273109)) (node (lf 131404458745999) (lf 3408169) (lf 131404458745999) (lf 131404458745999)) (node (lf 57729259970569) (lf 8657715250) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 1122313) (lf 14564384981) (lf 111056177938468) (lf 1122313)) (node (lf 10404368998033204142090) (lf 1056895) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 93091568025198314593337364) (lf 3293509) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14631403723) (lf 1062924286098554888) (lf 14631403723) (lf 14631403723))) (node (node (lf 24740957888523) (lf 1941737) (lf 891820483057057842) (lf 24740957888523)) (node (lf 1319071) (lf 3547567) (lf 1319071) (lf 1319071)) (node (lf 4228341807) (lf 3391829) (lf 4228341807) (lf 4228341807)) (node (lf 1695823) (lf 78073110872078) (lf 1695823) (lf 1695823))) (node (node (lf 1187857) (lf 16980484269) (lf 129750157590578) (lf 1187857)) (node (lf 1342104577880973322) (lf 3293463) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 116561924391109) (lf 3342703) (lf 116561924391109) (lf 116561924391109)) (node (lf 14027448521) (lf 891794097865015316) (lf 14027448521) (lf 14027448521)))) (node (node (node (lf 4630683653) (lf 48934106488855) (lf 1062934181702942746) (lf 4630683653)) (node (lf 10256777044239291965446) (lf 8389566517) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11879702701) (lf 3309867) (lf 11879702701) (lf 11879702701)) (node (lf 128107668906183) (lf 8657993778) (lf 128107668906183) (lf 128107668906183))) (node (node (lf 109961364504713) (lf 16711885013) (lf 7785037862) (lf 109961364504713)) (node (lf 14698143899) (lf 2105593) (lf 14698143899) (lf 14698143899)) (node (lf 3825639465) (lf 3293511) (lf 3825639465) (lf 3825639465)) (node (lf 51132458688581) (lf 76969169731596) (lf 51132458688581) (lf 51132458688581))) (node (node (lf 81000834017446539126980612) (lf 1908841) (lf 108859436351538) (lf 81000834017446539126980612)) (node (lf 1315075283132653572) (lf 3244301) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 17114325151) (lf 3440993) (lf 17114325151) (lf 17114325151)) (node (lf 52232104501263) (lf 81369363677204) (lf 52232104501263) (lf 52232104501263))) (node (node (lf 1237141) (lf 139654017433774) (lf 137447141703730) (lf 1237141)) (node (lf 24741897609229) (lf 3244315) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468216364308684806) (lf 3187075) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 5839167571) (lf 1044916485195890708) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 2617319431) (lf 103367511432038939215151126) (lf 3355787300) (lf 2617319431)) (node (lf 84628054252200188107210760) (lf 136905775456473) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3959857203) (lf 3359031) (lf 3959857203) (lf 3959857203)) (node (lf 128107668906121) (lf 7785300001) (lf 128107668906121) (lf 128107668906121))) (node (node (lf 2885787659) (lf 51133398212635) (lf 5503336490) (lf 2885787659)) (node (lf 846764701413228692) (lf 3227907) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12416524441) (lf 3244363) (lf 12416524441) (lf 12416524441)) (node (lf 59928820162573) (lf 76973599244300) (lf 59928820162573) (lf 59928820162573))) (node (node (lf 112161729937549) (lf 1621361843598065704) (lf 1107996566926999602) (lf 112161729937549)) (node (lf 1324087979945549830) (lf 3293455) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1450145) (lf 3211625) (lf 1450145) (lf 1450145)) (node (lf 131405666967751) (lf 81369363726356) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 1220629) (lf 9445818464107210014896) (lf 107759924822084) (lf 1220629)) (node (lf 129754184654988) (lf 3195173) (lf 129754184654988) (lf 129754184654988)) (node (lf 14362935495) (lf 3383707) (lf 14362935495) (lf 14362935495)) (node (lf 48933972369477) (lf 909809593067388950) (lf 48933972369477) (lf 48933972369477))))) (node (node (node (node (lf 1409359877) (lf 48933972254741) (lf 909809593604456470) (lf 1409359877)) (node (lf 10537345173) (lf 958515) (lf 127551134302290) (lf 10537345173)) (node (lf 61026049810471) (lf 3162407) (lf 61026049810471) (lf 61026049810471)) (node (lf 40136939708425) (lf 9298276004821570879540) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 2617434119) (lf 135254427492502) (lf 7785037860) (lf 2617434119)) (node (lf 1269787) (lf 140754468831420) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 3195205) (lf 31339638464533) (lf 31339638464533)) (node (lf 1486237360290619402) (lf 74770146476040) (lf 1486237360290619402) (lf 1486237360290619402))) (node (node (lf 2885902347) (lf 1777873) (lf 137447141163050) (lf 2885902347)) (node (lf 270365) (lf 3350935) (lf 270365) (lf 270365)) (node (lf 16980091067) (lf 3195219) (lf 16980091067) (lf 16980091067)) (node (lf 130305886871693) (lf 78073110609934) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 81605370723245044522893318) (lf 1639378441600868396) (lf 135247849734194) (lf 81605370723245044522893318)) (node (lf 89464347826477860678582280) (lf 3326229) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1459212463588810756) (lf 3309933) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1071971074416623758) (lf 81371645493268) (lf 1071971074416623758) (lf 1071971074416623758)))) (node (node (node (lf 2483134469) (lf 14497259668) (lf 909811792090644506) (lf 2483134469)) (node (lf 1237015) (lf 679987) (lf 135247850012754) (lf 1237015)) (node (lf 3288719401) (lf 3162411) (lf 3288719401) (lf 3288719401)) (node (lf 114912455614661) (lf 17247649842) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 79791760605864921497911300) (lf 14564384969) (lf 7785300004) (lf 79791760605864921497911300)) (node (lf 10404369013426366930954) (lf 1056893) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 30239992635415) (lf 3342661) (lf 30239992635415) (lf 30239992635415)) (node (lf 14631420107) (lf 74774575988744) (lf 14631420107) (lf 14631420107))) (node (node (lf 42333143932939) (lf 1908933) (lf 107757643006002) (lf 42333143932939)) (node (lf 1319069) (lf 3178761) (lf 1319069) (lf 1319069)) (node (lf 4228309023) (lf 3424599) (lf 4228309023) (lf 4228309023)) (node (lf 61028197556295) (lf 675621311321653268) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 82209907429036952849072136) (lf 1648386740367253582) (lf 1108015258624950322) (lf 82209907429036952849072136)) (node (lf 1417261) (lf 3375385) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 3457393) (lf 1630279) (lf 1630279)) (node (lf 14027448465) (lf 909808494092828692) (lf 14027448465) (lf 14027448465)))) (node (node (node (lf 4630814725) (lf 65426781003847) (lf 84670180376602) (lf 4630814725)) (node (lf 14429659287) (lf 7852433461) (lf 14429659287) (lf 14429659287)) (node (lf 16174686383) (lf 3326251) (lf 16174686383) (lf 16174686383)) (node (lf 119310502125705) (lf 17247928370) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 109962438246537) (lf 16711885001) (lf 7785300006) (lf 109962438246537)) (node (lf 1286173) (lf 2105585) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 3342663) (lf 3825541145) (lf 3825541145)) (node (lf 59928551710789) (lf 76971317280780) (lf 59928551710789) (lf 59928551710789))) (node (node (lf 81000834017453136196747268) (lf 62129453998121) (lf 111056177938482) (lf 81000834017453136196747268)) (node (lf 1315079681179164676) (lf 3293453) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 96718788214909369626001440) (lf 3473761) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 114912858300615) (lf 81371645378580) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 1269909) (lf 1974385) (lf 891820483862380612) (lf 1269909)) (node (lf 59926403964965) (lf 3277083) (lf 59926403964965) (lf 59926403964965)) (node (lf 1468220762355195910) (lf 3219847) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 6107603027) (lf 693636809342795798) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 4764803079) (lf 135804250415303) (lf 5503270948) (lf 4764803079)) (node (lf 84628054252200188107194376) (lf 1153058409375531192) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1378133375436881971) (lf 3350935) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 50033081294923) (lf 10805477458) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 5033271307) (lf 50033349713947) (lf 127550328553514) (lf 5033271307)) (node (lf 17044242358287) (lf 3260675) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622809) (lf 3260747) (lf 16711622809) (lf 16711622809)) (node (lf 59928551661581) (lf 666610815679496206) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 112161730035853) (lf 15638012073) (lf 127550328815666) (lf 112161730035853)) (node (lf 1384489) (lf 3457297) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 3309929) (lf 1613893) (lf 1613893)) (node (lf 114912858267791) (lf 891794094777843732) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 46731190542357) (lf 9445818463007429755056) (lf 108859436449862) (lf 46731190542357)) (node (lf 129754989961356) (lf 3227941) (lf 129754989961356) (lf 129754989961356)) (node (lf 14362984647) (lf 3506559) (lf 14362984647) (lf 14362984647)) (node (lf 51132995625029) (lf 82468875419670) (lf 51132995625029) (lf 51132995625029))))) (node (node (node (node (lf 2483101701) (lf 64327135043605) (lf 82471157383190) (lf 2483101701)) (node (lf 12147990677) (lf 974931) (lf 129750157590610) (lf 12147990677)) (node (lf 61026049810447) (lf 3211559) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874311) (lf 5503336481) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 4764917767) (lf 5973385241) (lf 108857154650148) (lf 4764917767)) (node (lf 50031738724379) (lf 115457138711704186634616894) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661720085) (lf 3227973) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410416455883) (lf 74772294025224) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 5033385995) (lf 1712289) (lf 127550328815658) (lf 5033385995)) (node (lf 270361) (lf 3482023) (lf 270361) (lf 270361)) (node (lf 12684992669) (lf 3277139) (lf 12684992669) (lf 12684992669)) (node (lf 1062963875027697804) (lf 1107963581577969678) (lf 1062963875027697804) (lf 1062963875027697804))) (node (node (lf 95668115996815) (lf 1639371844329504812) (lf 137447141425202) (lf 95668115996815)) (node (lf 1342097980676988938) (lf 3211543) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1459212463857246212) (lf 3342701) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1071970524325265550) (lf 7305793440084505690132) (lf 1071970524325265550) (lf 1071970524325265550)))) (node (node (node (lf 4630618117) (lf 14295793812) (lf 84667898675226) (lf 4630618117)) (node (lf 10256777031044749778950) (lf 8121131093) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3288670225) (lf 3195179) (lf 3288670225) (lf 3288670225)) (node (lf 119310502125765) (lf 7785037857) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 79791760605869319544422404) (lf 14564384921) (lf 5503336486) (lf 79791760605869319544422404)) (node (lf 10404369013426501148682) (lf 1056881) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 93696104730989123407855654) (lf 3162439) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1679437) (lf 666609718449569804) (lf 1679437) (lf 1679437))) (node (node (lf 42334217805837) (lf 1941701) (lf 107759924707378) (lf 42334217805837)) (node (lf 1319065) (lf 3211529) (lf 1319065) (lf 1319065)) (node (lf 8523341871) (lf 3318163) (lf 8523341871) (lf 8523341871)) (node (lf 43435743043599) (lf 675621315750838292) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 79724190736521) (lf 1648379043718479918) (lf 130849669234738) (lf 79724190736521)) (node (lf 26941055131685) (lf 3424537) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435608825863) (lf 3252619) (lf 43435608825863) (lf 43435608825863)) (node (lf 14027432137) (lf 1044916484390404116) (lf 14027432137) (lf 14027432137)))) (node (node (node (lf 1006706695) (lf 47834326425623) (lf 909811792627712026) (lf 1006706695)) (node (lf 1253401) (lf 139654621749462) (lf 1253401) (lf 1253401)) (node (lf 11879686289) (lf 3277107) (lf 11879686289) (lf 11879686289)) (node (lf 128106595147913) (lf 137449758998578) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 109962438312073) (lf 16711884953) (lf 108856349179946) (lf 109962438312073)) (node (lf 15944730714125) (lf 3162371) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 3162443) (lf 8120639513) (lf 8120639513)) (node (lf 42336231399437) (lf 76973598982156) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 94568470151309) (lf 1621361844068098120) (lf 1062960569982206002) (lf 94568470151309)) (node (lf 1315079681447600132) (lf 3211535) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1548465) (lf 3490145) (lf 1548465) (lf 1548465)) (node (lf 131405666967755) (lf 81367216209940) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 1269911) (lf 62129856946281) (lf 891820486144081988) (lf 1269911)) (node (lf 59926403915789) (lf 3293467) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468220762757849094) (lf 3391869) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1522266157846528083) (lf 82466727837718) (lf 1522266157846528083) (lf 1522266157846528083)))) (node (node (node (lf 1543626759) (lf 135804250415255) (lf 108856349179940) (lf 1543626759)) (node (lf 119307280507017) (lf 139654890217690) (lf 119307280507017) (lf 119307280507017)) (node (lf 1482805) (lf 3440961) (lf 1482805) (lf 1482805)) (node (lf 50033081278475) (lf 8657993810) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 1812062219) (lf 138003407790235) (lf 130849266090026) (lf 1812062219)) (node (lf 720663361889681550) (lf 3293443) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 32439015923739) (lf 3293515) (lf 32439015923739) (lf 32439015923739)) (node (lf 114912724082885) (lf 78070828793870) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 1171471) (lf 1941613) (lf 129749620506674) (lf 1171471)) (node (lf 22542605918217) (lf 3178773) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 3342697) (lf 46734412161093) (lf 46734412161093)) (node (lf 131405532717255) (lf 909808493555761172) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 10182836931263069331460) (lf 974965) (lf 1062960569982271562) (lf 10182836931263069331460)) (node (lf 1062952877965025420) (lf 3260709) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1646665) (lf 7822194192156302082076) (lf 1646665) (lf 1646665)) (node (lf 64327135158341) (lf 1044917583901769750) (lf 64327135158341) (lf 64327135158341))))))
set_option maxRecDepth 524288 in
private def p11516 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5dc000832f04720c8c16344cb82ba004c10382510306132c0e584b289eb08f40fb8321069113ae1008183002605941bcc37906b3085c1ac44d9808a0f720eac1c1049207540d44197836a0a8201bc197006d12f607a8045092512c601382c08957035425e8172844f009c11341c1838209221c6c0f50961068e11e81a286d3077c27281a88643011c15941d783ae07040d442f5832e05ea176c23d008e12aa113c047044d0b76070818306550b1e0d581af09690a8e0e5810104e5050e0d781aa8257020c1d080b501da0172063c1430255026e063809a8017002c2754245804a0a8a0c6c18d071907a60f48244846f003417a413d827a08da09dc00903160592051c13b01450ad60c1837c848b09140f584d88453070c17780b10355086e16e82ec826f08840bd409b845204dc04d415b838a06aa066c0d1019a015a0acc2b50642086a0aac2c702a903fe06880cd02b2056c02c80fe81f3056c0ac80cd01a203e217ac0f301a5031602083688187031406182f484df041c13744f3807e0aca278c04505650c3618680e8898b012426244ef832205ea14ec009053913b610084b289d703cc25680d7068b0b8417f400180020d12274c0f709450d160bb834503ed09c6154827087230a0c1c840cb81a2032c0f08068896f037c25b423181a2032c0668059034e01a207ec19702f103ee07d815701f908ae118822b02f5139e0f081a884fb0b94196411584e6045413e44e582f207bc0be44e384ee099a168c2d106590a760c28162845b026401741ef845a07ba09cc13905390e360c7824886ef081c0b2435d80820aca199c33306b90c6e154829685e706d426742bf802a0c6a151c12d057d051e03784bf028301640a380ba82570bcc1bb812b02820a8a11bc23705390d3605081990065045e02e8059022e01c2032c01f05ae0b9c032834d012507be1c681ee86af0e341ab4249871a0922270c239039606b226fc1af09bb072c0d4432b802a0cac0b244db80de00ca26cc20d02d5135e00884d686fb00540b142d984a60942164c04905b10a9e0e181a884bb00c412e803281f303e402b414f8592053c1be82a681b3038406c42ab835e0aaa26bc12901a912de00a84b68557012415581a089ab02f403244d381c2125a268c03f0581133e02481a0857f0afc06d44cd86020a5406b44cb838a06a2264c1cd03410bd615e82f50155131e25780e6898b000c1918490892f009406d436380360d8a1b7c01306de0d521bac17f042205ea155c49706810a96162836a85430aec260833b0555076e0ed8374853f1254069414585420a7c0a282a482270164089814701f1130e1b78166855705fc15544c186de058a12cc27704b10b6e16d8312893305f40bd81cb02fe12640d04497858a039a1bac18d02f10d3e06f834e86e3041c07342af800e0aba1b7c32300050db607a80d686d3040c0734363800a0aca1adc0f506a50d66013817485570aac0bc4355836a080424b435381c60d3e00380d2869b084418ec1cb02f90abe00c82c0855b07e40b5427986da09e2155c1cb0341089e064839502e906e60dc81a080fb089c03e42a785560a9a04ec0c701390a8e15682a284f30abc13c42b3863a0aca172c31d05c90b4618e82d085ef0d3c17b42eb869e0baa171c34f05c50b561a782d486430dc41a642f586d20bd2170c36905c10b4e1b78362859f0dbc16942c386ea0d6a15cc375059d090e1ac8242856f0d5412142b586a6090a0aac32102a9000e15b800285670b0c00140c98572000a036c0c900d901c606880708177033405d40b9819a02e2060c0cb018109ee15a827a8147033c051429d85660a7205fc0cb017d12fe037805a826b00fc09a44bd872a0bea24fc023093d127624e81a4857b0af400144b3896605ca16dc34f05b512ee011803f07b912d600a8166895303d407442bf80060afc18444a3801a034a1eec1770663000c198837505710dee0c1816285b3128c0744135817a007c032800309520b6203ec0c500fa04d404e41ef83de092218fc12302520f720e3c16b049e071a18dc4b502c90bbe0e180588137055404d831f06e20bba16ec37b06350b1e16382dc8973059c195c32b01a912de0b184b58656034a1b6c2c706d912ce0b2837986460cba1bbc37906ed12c60b08015065a0c0c06b432b86020bc61a7832a85970b2c1784373805a0c14166c37305990e8609483a086330c641214357819a092213ec2b504f90d4613b826e86970a341e8431986a20de41a542c985920d5c12142e786ea0b9a179c37906310ac61b782f2854b0ac4152436186e60d82251c4a3094d0ba61b482e886670d3c19942bb8576000a075c041020603aa18ac2f906090b161628314895f0c4c160c003057f0b0415f42d786ea0b5a1a2c33106ea0d1219dc36f06750c0e1628302861b035c17c830c86870c8c1a144938006124c06b42df86e60b7a1a3c369068d12b605b800b01050be61b982f8862f0da418b44ab8346000c19d84a986de0aea253c0490345129600a80d2893312640b144a386260cfe1a7833e8943011c0d2449f834a05dc24ec3950671126e0d1816709330cdc191c3730645125e0098166892b000c249c2f906e60ada248c1b502cd0e8600880d6872b0dd4198431186de0c42183c375060d0e361c6828d05060e521c6c3a1050a0e32247c21103ed) (ReplayFast.packedGroup 6 0x56c000816d00d201c421d846308420f841d381af038a04a41038185071a117a0c0c15b00020604129c015084106060ad800104a601d40f6843b081e1084189818108ba092c22f80f5018a10ba129c00102b6118c011843b06ba0b4412984cb00120f4a168c04105820c0422e842107c2092c1d080f508bd045e02284f1022d0b2e11f81aa82b705b40ad8071038a06bc0188001050a10b422483ad090e005400e8185053a1304196804506060b1e20c81e904d701d41f8415b800209ac03a8073050a056a0f6c02303da0b04020840a82b7008c21684490832101c00a8041027e07b405e82bb06260ac4057823902b612a4243426b80020a14011842d08920fc4135812100820d7424980f5090e092c14dc009090909ae00a801307a90966142847a8487130c15e8301035e0b840954235850a0fc2119c011024203520fdc0f5008a04fc18641e5800e0b420ebc1af0981066622383ef08ba0664241403581ba01ac01a41998022048402080f5092506060c18023007e07ec08bc4c1066a06bc26e81728013060c19a832d02e6137c15a400182da000415381c30012017c044811703c902260e18088822f0004141828d038606ac1458473047e10541438471016605b4004805f054e072c12780cd03ae09240c0807b00b601e40cc8117046605aa0c0c08507ca060404f8007075108c618980c480030a0c1468001089d07b601184d083d703d41d041e9802204841b6408983d607b40f4816b01120bba114c09f0491085609684d283f7008c27941898986137c1ee40d18506021204ec28d010f0a0c2344001800202ca02cc39502ed00060b6808700be02740d4818900f601640f681e501a2072c011801509da060c100800104220854146828b050611c4234847306360a6c124418983f6087c0398188843f0a3414183e483f7085c00a809d0352072c0b68087004613ec1ee81ff051a00fc0f1c3e500ea10520e9c3cd00ee0f420e0c13f01d1060610b84ba82af085c0ab409d82da021c05981af0046005404e8181040212d419682b3007e062403b8283051a10520c4c283051a100a0c0c09d002a06bc0118181007e0acc19684b503fe0a340424181830201cc03b834a83030f3c03a828d07e9027600a81af0046085c0ab820103fe07ec0fe818900ea066c0c28181051a0e3c1c9809d0829066e1bc837c83130a341f2409d807e02f41ee82bd03a60ba4121808f01260b2c04e4157800213841a1414180d600ca04ec1310139045e10f831a819f0fdc03983d6810f02cc03881c5035e00c4141808701420a340674087830a021a067c43308d612dc07a844081430a0c043c28d075101c600485010352078c0e58031022e033c285814100e20074242847b0916038c0c4824f02e6021c24340718352078c0e580a1049e11e4038844c81430a1400e846108be028422e4141849a11ec12682c6822f06a40e5850b002a033c00e818502e60cbc19a82cd05f200b408b807502820a1420c84f10891050620784f10875045e00e81a9039606140b9832f0646045c1428434822f0f5c1bb8432819f0e9c05dc285075902c61428420801314040d481e3039600c400480b3051a0a0c23783a9089e0074126824f08d211ac050c18901c605cc043c33304b100260d481cb0356002400a828d05160a0c23983a9047e00740c2841502e60cd42788440805b037c1a784f9005902161f280730805002614683a3084a00740c2800903fe12ca038c12301c6062400e80070955016e0d581a900b207b4038811702ae02c405d40598a0e050402d403180d2140403780a1035606a425f8059010e08c40ec80ed010a092426d8031069a05fc06e80cf08fa0a1422840cf8852033c1468452819f066c142844a814301bc27b825d019e02840e0408780de01cc03a81a9097e01640e581d901da021c042835709b60974018834d02fe08d412880dd04d608a42858315080e106423d8449002a12940228494862b0b1c15f828f05220a541c242c7850a1132114c0b305060a3422784150806110400a84d8833707fc15f409f8416140a034c09f00ee140403782290a0e06bc27b825d012e033c03481ad039607040cd803501ba0c54163842707d211f427e8474858f10a4163847707d6114c00a8201024212e2163c31f034e0f9c00a82c709710c561a2850b0a1a0fc42038463086a0044090812d01aa0c5424b450d850a0f8427e844c8a171084284c28508590d160598283051a113c1f28403040213ea0d3c0110252080c1a240b385060a342124069834e02cc0344507835602c402c4501828e141204fc501013e01e207fc1990491033607f80cc8a031404282c3c3050a0f2a281c19902d5140603c809f028f0a0c14683c4813f01bc0a384f704ba033c04f81c0868b02041a284d688530a0c2144377800a06141bb40a380de028a1e7c283079d028e26d80a3006913fe10b8226822701bc08984be89fb00440948207010209f425a4495804e1252168c019092a0d6a017c01501c6006404c818b02760b440174105804a0412133c26704aa034a08ac2a9022a09c21a1c4b5068607da116c02700220624071822c89b3085c01384d882ef085c0138176820b041426344fb842e009c000410b80d2042c06044f981da01ac02d44f783860714128412b825204aa163c1ff04020faa000c01507ba)) (q (ReplayFast.packedGroup 6 0x58e141844c82ab0554005844e82b712740bb4159839e127a0aac14100b301640a7c00b08c501660da8015004e002c10b82ed082a01d41f2820106aa0dbc1a18325033e01620a5c40d00ea0f7a0a2c00b000211520a0c00b00021154093c28301130004005845880d70a34284401d839a009c19083dd0682086410981a50476007201dc2a90289002e142828d001610b200ec277066a0dac0b9835104da061c0a7400b8076002c146801c80170a14005806b024200441468089083204960fd844880d7008c005c28d001600ec00ec2850175002e142802700d60484008801d001602de07a8049092501ae00580b701ea0a341f88075083201ac1878307042a10d208dc27504e103fe0bf8140816f00ec026c28d0099008e1468022811301dc203404b80f603fa01dc28d0a12014400a804b00020a3401d80b701120494142803903060e6c1cf811b005210d208dc049000613c42608323066a0a240d981b102ca081408d4125851a00ec07b40b7802a03d40f4830105fa0be4178833f062201ac0928049036a0bcc05b8002824b105c03b8404823705cc0ba824102b101ae02281c08077012c00a805100760124013812109260acc19a800306460b3407d828d00d6060c116837b02e606bc14281cf01da0eec1d684bf079503fe052807880970a3402580b9846a01cc1428406816f05bc0b1404b851a0054028802700d6060c05b804900060acc260828506460cd40d981b102ca05d410c8213009501ae146806b004e005402880f50076012405c40f7850a01c2062c419080e011c190822709820cb410c8213036606c40258164816f0004044c285090101ae142803880ab009c198835880a30a340ad404b84120e7c1cd831880770a1400e4033837a12b413e8166803b00041468480801f0a34216400b851a1122000c00b0002003c210400b850a003c000842c801309ac20c400180960004007800901ee0ed4079803b001a022404f80a5022e031409480b7060203ec00582d505c607b400e820700aa014403f81af00d6025c0d4838907860e9c22681d901fe00ca08bc3fd00e60f8207bc2850113003c23180090096003c0008407077601cc03b800d007603cc1f88121061a04fc20c40718112101a011c40700e60fc2004c04b001e000401380f700120ed4006803b00e20b04180823701c210ba004c02301ee009c00780010011008e07b80270096003c0008023076e003401d807105820c0411b810f81c210ca01ac46b049611a2011c01501ee009c025800f004600ec159829b002a0b04180824b006903ee006803b01e6124a07bc285004e012c00780010776003401d80f3017312c405c84928177121c127847a81730c4c08d80e8815b093c22f409f87fa01dc207408980ee1062025c00f009610ea038c44d049a1172036c21501c20c1417c8232809b11ec1268484801300241da404b850a003c2244039890a092c2434023801e00041dd4009802a003c0118301009a002417282b30072014c103804a8047005417182f1058200e4011805380e20f82011c0150252008a026c04d00a601a6125845c80a7103c01c8035802a000c19182bb059e117c0de80f709820a7402984a302fe00d41d3404d80ea0f8422e80890496117a011c207010601340b3400f8166070c011800f051a000414183b7089e09341278031010a11a405b818507260e3c23580f30076003415d800309260b3c18882f9024e049402a805101ce03a411b835b00d206ec087806d02960552011c023049a003c1468283089d008e007828d0506008c127844e804702cc14181c3004e085c146800108d602741db800d00760b0415983dd06020d9419a81cb06b206a40d780f704cd003e146800f004601ec0684023801e01d414680ac801f0a3400081c3004602ec007824b0506021404f815d041e03ec0598403006203cc03b80b701720dfa007c28d004602ec00781c3050602740188183022e06160148432818b03cc1d0409f840207fc042402383860a3410b8027004600ec00780c5013e0622062c027042e004c1008188815b009c056800f0452092c141846b084a10540de80f70072066c15d82c102fe06141678301018a0ea2114c00f004e02740c18359066a0a0c15980390829070e14682830881055e14180318062100a04fc1ff07c9008e0008023004e0a0c04f83b0819b0fe403b8408818b014c01a80d281770a34056c00105060eda04fc4fb09be055a025c1290742012c041408981ee0e82018c0770829008e10081ff075d0006000809f084200040188023013e0a9c04481c3049e033400380ad04520e9a056c023002200041f0809f800214240008031049e008c1538089038603340088007046a092404f80ba80e301d42074023806209340388023054e072c1278001015a0314020835d066a0d9c231818185820c04210845f08ba03d406b80d302e60a4c12a8264818b02b4000843a815b00c40e181ab047209340388023049e0004062804105820aec18982b1030204fc05680b500ba03b4074418185820c04142842d058e121a0adc285089103161428001089100c6062803100021132038c16d09ee01c2062c03100020962034c46b084a03d406284328063056c00082530302056c000806900ea01cc21d840f07fa009c278832d000205b40388031035e0a741d340698302) (ReplayFast.packedGroup 6 0x94240800900ce04841ce848d00ae07541dd80fb0891027600c8434811f006420c408b88fe0e6424483b9016e0eaa033c0750032120401c807704be0f2400f81988087000423e4037890200d603b83ca804f0e2422a8027078500be03a83ed00ee0ef200cc0b305060062016c40900ea0f6200cc015006a000414684530866009400c8415008e019c17682c10192010c0d781b702be0c0415c83a9005a0eda00cc28d0032092c04e8035006e080401783a900860124220404380320a3421980250002114c125809d0086051c00a803501120a8407681af036e12fc1db404381660a0c00f80350086005416083090032092c146809d08660364081844080cf08f415984f50682019a03ec10301b1019e108831d094100de03a83e480330064146800c806b032c0628035006e018e03b8146806b00dc059801f018a00d4033828305160a3400f8441082a11cc020823f0286130a01ac20103fe07e400f8019051a0a1c0f981f5006a0f9403a8415017a00fc15d82c101920ac418082e7015e02ac049808f016a052404b81310116047c06a80e101c601f410d812e806f0a3405f401980c606d40618355064e0cec19683030402004c146825f02ba000412880cf006e1314179801903960a0c07e83a8806f106c22084d709fa037404b8099006e0e92067c43708a607ac20f4063851a018c05f406780ce00fc063c349065a130c0b281af02fe06ac0bd8239091d018e141828d019e01dc1e2815d04be033c031808d018601ec03c820100260a3414580e5018e072c0d681a902fa05e411f839703dd031e00f844106ba01041b584c3018e098413740e5803e108c21f843101ea010406b40cf851a033a06bc2c10461033e0008452801706d411e800b066e0cf4191834702c20dd40fb40c384be057416c80c2816f02dc0ea4089804a0222063c01f020e131a061c28d018606d410f8075016600540678047047a0a0c00582ed08820cdc1a08025003203d417c832306c20b1416480d301ae12d413480e7021a04cc0fe80c706160392067c2830829030e14680c3043e01d4065828d017e0a34141841502ba097c0318425088211bc07a8045020a10ca065c0150165031614680c3800203061418452816f08740ca817a80ef032c0134067803e13ca031c1df06d206a412380f90391015e0c98055843a05ea013c4e703c21392006c28308d5002e02381a280030034000800b084100360598001801a009c000800b08be092c231845d00ae045c094820705ba10ba000c027001a019c0058001002a018c10080bf00ee060c0b28327065a0ca419d834702ae0804023823d00aa0aca03bc0770496027203bc0630402002c0008457080201dc2098047047a0a0c01a818302ca0c9c196832906760acc1a3805583ee05c40d2401d803a074a013c00d00aa009c005845f00af093c2264027802a01540a08027001a002c05b80c10306053c1038129005e0594259832d039e0b9418182b301060e84024803d016a03b41d980570a0a01bc1d340c1801601a6034845e816f0054013808d0016014c1c5804706420cd4196835f016e117c125845d03060ad4113817302ca06cc0d88219042607340ce828f0186095c12d82b7022209e205bc00b00a6029401a81830189015602a800d00cf002c141844f049e11aa02ac067028200540c184eb09fe0154141804900160f9403a840880cf0034005805f850600d2018c02908410036006800b08420034059402985061092006c00d0062002c0008117002211542318129001610ec05b8029085d00c60068031049a002c04e805f00ce004409380470506110407a80cf086502fe141845880cf0034031c00b01a1017e005815680770fec03b840c803b01d403983f4801b00ec005803102160074003800d028a05540a780a5011a097c0b6807907860ed41d3806f069a10ec07a828104fe119c232806308c2073405f80670182088c02f40bf82020aac0894063849a0aa4111829902720a5a02fc15102a60a6201dc155017a05140e7805f001600c4126810b003a11740038047029e0294013808d04be00040b683a7050209fc2338465017e10ec07a803b08c2079c13b83830702046413d403b839e093401d8239034a056419c8211072a0b5c18d817300c604f407f401d8216002c1c58155028a00c4126810b029e056c013804704fe0a04160831306420d9c19a825f00160e1c2338465003a1184154843b01ea060415180e682b7002c22e4145828a042e0aa8031049a0a0c052808d042e097c005800108b2011c11e815902b60a1c14583c503960734238847308de0aa408a827104e607c40854155804e002c000805902aa014c008816f08c505561418001001600c41268059004e11a420a807507ca00440aa80f500920b04180810f01a501660b384588063002c02c803102c6002c02c8031089d033e014808981c20a7a018c03101120a0c00a800b022e081c248832d06060e8407a843a81130004018800b02cd00c6044800b0062055423181b5002a002c11e82ed094e00a419b832306aa033a0aac00b088100c6005803082370ffc03b841080b3002c02c816302a90166005814100b200540da8283004e05bc02383210582130c1a08367050209fc26682910342132407a8263039610fc222811b088505be0298129016e10ea0b3c28308a9))) (q (q (ReplayFast.packedGroup 6 0x2140f283a880170034001803300ba0644005817909de01dc0ee8027009e08bc26d81c68017017427780a50006093c005801308d609fc2364013814a0174277800b001a000c009809d0789004e052805d09de002c00180770026017405284ef0016000c010805508e1008602e819102f2072c028800300ae03d4022801102520e8418082fd05c60cfc18881a5034203a405381af055a020a006c003008e000c02e824f001a117c006803d00ba0134008803f000603d40108129074212f418082fd002e0b8c19f8311005e03a403081a5099e029c0d7808303f205ac0c883a6804300ac006c04d0022000c00680f505060084219400d80060174127800c809b000c0218051007e000c02e824d009a045c22e81e5074e06440bc81cb00d2040c217404d8006014c02880f5007a0a2c001805d049a01cc1418469010a11cc02f846f009a072c219810300d10146001804780a2110201ec003007a0144001803d00ce0174126806d08aa117402580470396018c230406d850600f2034c02f05b600fc00f84d480cf0a0c056805c807b000c02e824d049e11a423584590882012c02380f508de072c01e4065810e1172029c05707c901360ed824d049e05f40bc818f011d005602e8191002a13ba021c05d049e00d6006845e8067051c1e1402b8006118a012c1e30506014a004c099034d000e1428003009a0254012828d00e201b4004402580ce0a34012840700860174015819100e60eb41f88007015500ae0158137080d00961468067042a04b4184830505f2010c07084e9004a017401a817f02d206441dd83ad006613e41a9403585d605ec1088093012202f404b83bb079600d426d848100ca0eb201cc0390595019e1428066806b000401a847c80cf000c14680ba80bb019c02e800308f50176142805c80cf0a3402e406381ea00f202fc1d100790176001844f0506000c226404782f205f402381a88067006c019403d808200f202ac28708c500be020802e807b041c1b882a506a100e60df803d00aa00e2019c0070065016e05083a680af0a0c1f04051850610ea014c029024204a4234402987e6048c1f140278052009a027c02900cd012e0148368808f00a40f7403d8052063201cc029049100de01e81b88067037c1b980da805300a41c8838880530a14146839c804f082c124400581320014040402387c601d42084021808200da00ac05709b5004e22d827f08b1002e1108078800700040058003001f0304228400b8002000c14680888007003c0018023001e000c00c800f001600fc013400b8016004c014800f00bd002e0148201001e002c00a807700720a0c1e280210865005600780be802700a40078047006600a40098015001e008414182c108820c2403e40338052003c0318033008f0a0c2194033805208040258013002a003c070804705060f1422c823d09360a1c0d781b7075211c41db813702fe12fc07682be8053012c0098015001e013c231806908ba081c0948033076a00a421780210036141403783a6809f012c0078463085e004c0948207001e0384195827f02fe04dc2324047840204ec1b1832c8073004c00a82b3018d00de01080d68053081c00a804e8047034408b401982ae027a009c00f00521084007c28d001e000c07b400f850a008c1428003051a004c028800f024207ec01c8019027e011c144830d01da03c407980ef00960e7c1dd848d044204dc24c817f035e017405a84350242038411982fb06020bfc16182e305ee0b0418b825b00fe02a400d811d029a026a015c2890919002e100800a80330a340518285051a014409f8045002601ec0018481085a048400c807705120c3420380f307760e7424681c503aa04dc0ca805a80330064216812100a204fc022801300f6120403b8037085a00e4144830d01e60eec045802b002e062c0eb805a80330a34051828d00320a1404a401980260a1400c80ab8242049200cc41d0032011409f8021095e03aa051c0030171008e0018022812b0a3421a406f80de0bd404a825c813b09fc1e3408f822a089200cc42b00ee0efa001c08f00060064058408f8032000c2164089850a11f2027c2c1048500be07a80e6804f011404780770781000e001809d00320004228802f007e011c013402f809e009400c8001013a1144017801505820acc180832d01460f0c03b8455054206bc0da81b708be0ed4125845d01c2022406a80ed052a12fc09d83a681470c24180804f004a0064000809d08a2000c00a843b020604d406c81cb08ba03f412583a708be03d41a74003813a00bc00c804f004a014c001800108a210ec0208049004d013e00c809d085d000e1038129002a0b04001849309860c0416f81af010604ac02783b4813b0a14017408f808e011421c4065808e0aba017c01908c600bc00a8019013a04b403280e1048a01142244065804a005400c8001007211f40328481008e065a032c001003211f4012801500ee0f2c01f80bd057a032403282e90212024c108817d03be122a033c1dd049100be017808e80af08bc051402f8032027402b802f004a06d400a800108fa0a84024844880af01d401c83f100da118a017c0190002019c017802708a100be033809d0032000423e802f00da015a033c01908c601d404e80150032015c070806d048a01041ed40578002006404e847d0512) (ReplayFast.packedGroup 3 0x38c04c81a708750016003800b000601741268005003a008c1ad8301001a052c02481e4800b03d4005800300ba093403d800908d2046c22e80290742080c18082e300090026003800b0006038c1ad8301001a004c02484550076002422c40138016000c1578018801b01dc019801700820b02005c00b0006016c010800d00a2000c02e824d00360f8c00983e48037009c003805100420114001805d049a0a0c234835b06020b0400d8432804f001c02880210006118c09484bd003610ba010c00300850036001805d049e00d4001805d049a01940018051008a002c03d800d00260a0c1d34013808a07941418116801b)) (q (ReplayFast.packedGroup 2 0xe9c207819102f2072c13f828108ca119c01c8059009200dc16083b5003e00541e14007802201ec002805101ea000c02e82830752064400480d30602001c17e40098006043a003c33f02f2072c02e82d3000e06bc0b5822b0419001e26784e308b2012c23740058016000c02e824d000a110421e802d019a) (q (ReplayFast.packedGroup 1 0xe03580018002000c007800300ba093c01a800300ba0934032800b00060094002805101ea002c001805d00f60044003809f011a118c1d08301067e) (ReplayFast.packedGroup 0 0x180010061)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11516 : (runProg 5 (evenMask 217) (s11516,get4 s11516 0) p11516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h82 h83 h85 h89 h105 h110 h111 h114 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have good : Claims4 f s11516 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z2145,(R Z7348 u89 89),(R u1 Z8 1)⟩,⟨(R Z483 u9 9),(R u57 (R u49 Z2898 49) 57),(R (R Z7800 u105 105) u122 122),(R Z483 u9 9)⟩,⟨Z1148,Z3495,Z1148,Z1148⟩,⟨Z1819,Z5214,Z1819,Z1819⟩⟩,⟨⟨(R u1 Z100 1),Z2235,(R (R (R Z7515 u82 82) u89 89) u105 105),(R u1 Z100 1)⟩,⟨Z606,(R (R Z3157 u117 117) u121 121),Z606,Z606⟩,⟨Z1315,Z3617,Z1315,Z1315⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6644 u105 105) u122 122),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩⟩,⟨⟨(R u1 Z206 1),(R u48 Z2406 48),(R (R (R Z7640 u85 85) u89 89) u122 122),(R u1 Z206 1)⟩,⟨(R Z773 u111 111),Z3326,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1485,Z3670,Z1485,Z1485⟩,⟨Z1954,(R (R Z7107 u85 85) u89 89),Z1954,Z1954⟩⟩,⟨⟨Z319,Z2750,(R (R Z7714 u89 89) u105 105),Z319⟩,⟨Z993,Z3417,Z993,Z993⟩,⟨(R (R Z1733 u33 33) u50 50),Z3810,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2016,(R (R Z7241 u89 89) u105 105),Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2159,(R (R Z7423 u85 85) u89 89),(R u1 Z39 1)⟩,⟨(R u73 Z492 73),(R u57 (R u49 Z2908 49) 57),(R Z7825 u105 105),(R u73 Z492 73)⟩,⟨Z1167,Z3505,Z1167,Z1167⟩,⟨Z1828,(R (R Z6506 u89 89) u105 105),Z1828,Z1828⟩⟩,⟨⟨(R u1 Z104 1),(R u48 Z2261 48),(R (R Z7536 u82 82) u122 122),(R u1 Z104 1)⟩,⟨(R Z639 u9 9),Z3248,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1327,Z3637,Z1327,Z1327⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6836 u89 89) u122 122),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R u1 Z213 1),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R (R Z7670 u85 85) u105 105) u122 122),(R u1 Z213 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z3337,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z3706,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z1976 u110 110),(R Z7152 u105 105),(R Z1976 u110 110),(R Z1976 u110 110)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z2759 u50 50) u53 53),(R (R Z7720 u89 89) u122 122),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1067 u17 17) u53 53),Z3427,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u114 Z1750 114),Z3823,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u112 Z2058 112),(R Z7258 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2189,(R Z7438 u89 89),(R u1 Z43 1)⟩,⟨(R Z536 u9 9),(R u57 Z2952 57),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1219 32),Z3521,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1848,(R (R Z6522 u89 89) u122 122),Z1848,Z1848⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u112 Z2279 112),(R (R Z7584 u83 83) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R u73 Z651 73),(R u112 (R u96 Z3306 96) 112),(R u73 Z651 73),(R u73 Z651 73)⟩,⟨(R u32 Z1419 32),Z3644,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z1925,(R (R Z6956 u82 82) u122 122),Z1925,Z1925⟩⟩,⟨⟨Z268,(R (R u114 (R Z2574 u82 82) 114) u122 122),(R (R Z7698 u89 89) u105 105),Z268⟩,⟨(R u112 (R u96 Z823 96) 112),Z3359,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z3759,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z1993,(R Z7191 u89 89),Z1993,Z1993⟩⟩,⟨⟨Z404,(R (R Z2834 u115 115) u117 117),(R (R Z7730 u89 89) u122 122),Z404⟩,⟨Z1100,Z3439,Z1100,Z1100⟩,⟨Z1783,Z3861,Z1783,Z1783⟩,⟨(R u112 Z2076 112),(R (R Z7275 u105 105) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2207,(R (R Z7471 u105 105) u122 122),(R u1 Z90 1)⟩,⟨Z567,(R (R Z3051 u115 115) u121 121),Z567,Z567⟩,⟨(R u96 Z1242 96),Z3564,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1859,(R Z6634 u105 105),Z1859,Z1859⟩⟩,⟨⟨(R u1 Z199 1),Z2295,(R (R Z7635 u85 85) u89 89),(R u1 Z199 1)⟩,⟨(R Z719 u110 110),Z3319,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1446 96),Z3663,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z1934,(R Z7017 u105 105),Z1934,Z1934⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z2651 u50 50) u51 51),(R (R Z7709 u89 89) u122 122),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z959 u17 17) u51 51),Z3385,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z3764,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2007,(R (R Z7227 u85 85) u89 89),Z2007,Z2007⟩⟩,⟨⟨(R (R (R u73 Z455 73) u89 89) u105 105),Z2864,(R Z7748 u105 105),(R (R (R u73 Z455 73) u89 89) u105 105)⟩,⟨(R (R Z1143 u82 82) u85 85),Z3488,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3875,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2136,(R (R Z7332 u85 85) u89 89),Z2136,Z2136⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2146,(R (R Z7350 u89 89) u122 122),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z484 u9 9),(R u57 (R u49 Z2901 49) 57),(R Z7818 u105 105),(R Z484 u9 9)⟩,⟨Z1160,Z3496,Z1160,Z1160⟩,⟨Z1821,Z5288,Z1821,Z1821⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z2237 u105 105) u111 111),(R (R Z7518 u82 82) u89 89),(R u1 Z101 1)⟩,⟨Z614,Z3181,Z614,Z614⟩,⟨Z1316,Z3632,Z1316,Z1316⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6795 u82 82) u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩⟩,⟨⟨(R u1 Z207 1),(R u48 Z2471 48),(R (R Z7641 u85 85) u89 89),(R u1 Z207 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z3327,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1523 32),Z3697,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z1957,(R (R Z7121 u89 89) u105 105),Z1957,Z1957⟩⟩,⟨⟨Z322,(R (R Z2755 u50 50) u53 53),(R (R (R Z7715 u89 89) u105 105) u122 122),Z322⟩,⟨Z1005,Z3418,Z1005,Z1005⟩,⟨(R (R Z1735 u33 33) u50 50),Z3813,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2019,(R Z7242 u89 89),Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2177,(R (R Z7427 u85 85) u105 105),(R u1 Z40 1)⟩,⟨(R Z511 u66 66),(R u57 (R u49 Z2910 49) 57),(R (R Z7827 u105 105) u122 122),(R Z511 u66 66)⟩,⟨Z1194,Z3509,Z1194,Z1194⟩,⟨Z1834,(R (R Z6507 u89 89) u105 105),Z1834,Z1834⟩⟩,⟨⟨Z141,(R u112 Z2269 112),(R (R Z7539 u82 82) u105 105),Z141⟩,⟨(R Z640 u9 9),(R u48 (R u32 Z3274 32) 48),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1330,Z3639,Z1330,Z1330⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6864 u105 105),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩⟩,⟨⟨Z255,(R u114 (R u113 Z2549 113) 114),(R Z7688 u89 89),Z255⟩,⟨(R u112 (R u96 Z813 96) 112),Z3339,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1574 32),Z3708,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z1977,(R (R Z7155 u105 105) u122 122),Z1977,Z1977⟩⟩,⟨⟨Z353,(R u114 Z2778 114),(R (R Z7724 u89 89) u122 122),Z353⟩,⟨(R (R Z1068 u17 17) u53 53),Z3428,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3825,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2061 112),(R Z7262 u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2198,(R Z7439 u89 89),(R u1 Z44 1)⟩,⟨(R Z538 u9 9),(R u57 Z2953 57),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1229 96),Z3524,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1852,(R (R Z6523 u89 89) u122 122),Z1852,Z1852⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u112 Z2280 112),(R (R (R Z7585 u83 83) u89 89) u122 122),(R (R Z189 u66 66) u67 67)⟩,⟨(R u73 Z657 73),(R u112 (R u96 Z3309 96) 112),(R u73 Z657 73),(R u73 Z657 73)⟩,⟨(R u32 Z1424 32),Z3649,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z1929,(R (R Z6971 u85 85) u89 89),Z1929,Z1929⟩⟩,⟨⟨Z270,Z2628,(R (R Z7702 u89 89) u122 122),Z270⟩,⟨(R (R Z906 u17 17) u50 50),Z3375,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1608 96),Z3760,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z1995,(R (R Z7208 u82 82) u105 105),Z1995,Z1995⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z2839 u115 115) u117 117),(R (R Z7731 u89 89) u122 122),(R u73 (R u65 Z434 65) 73)⟩,⟨Z1101,Z3445,Z1101,Z1101⟩,⟨(R (R Z1788 u33 33) u51 51),Z3866,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u57 Z2086 57),(R Z7280 u122 122),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2212,(R (R (R Z7501 u82 82) u85 85) u89 89),(R u1 Z91 1)⟩,⟨Z590,Z3086,Z590,Z590⟩,⟨(R u57 Z1261 57),Z3572,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z1864,(R (R Z6641 u105 105) u122 122),Z1864,Z1864⟩⟩,⟨⟨(R u1 Z200 1),Z2304,(R (R (R Z7636 u85 85) u89 89) u105 105),(R u1 Z200 1)⟩,⟨(R Z720 u110 110),Z3321,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1456 96),Z3665,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z1940,(R (R Z7019 u105 105) u122 122),Z1940,Z1940⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z2652 u50 50) u51 51),(R Z7710 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z960 u17 17) u51 51),Z3388,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z3794,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2009,(R (R Z7231 u85 85) u105 105),Z2009,Z2009⟩⟩,⟨⟨Z459,Z2888,(R (R Z7751 u105 105) u122 122),Z459⟩,⟨(R (R Z1144 u82 82) u85 85),Z3489,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3881,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2138,(R Z7345 u89 89),Z2138,Z2138⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2151,(R Z7370 u105 105),(R u1 Z37 1)⟩,⟨(R u73 Z486 73),(R u57 (R u49 Z2902 49) 57),(R (R Z7820 u105 105) u122 122),(R u73 Z486 73)⟩,⟨Z1161,Z3498,Z1161,Z1161⟩,⟨Z1822,Z5650,Z1822,Z1822⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z2238 u105 105) u111 111),(R (R (R Z7519 u82 82) u89 89) u122 122),(R u1 Z102 1)⟩,⟨Z618,(R (R Z3210 u110 110) u122 122),Z618,Z618⟩,⟨Z1321,Z3633,Z1321,Z1321⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6818 u85 85) u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩⟩,⟨⟨(R u1 Z211 1),(R u112 Z2481 112),(R (R Z7642 u85 85) u89 89),(R u1 Z211 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z3328,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1549 96),Z3699,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z1960,(R (R Z7125 u89 89) u122 122),Z1960,Z1960⟩⟩,⟨⟨Z326,(R (R Z2756 u50 50) u53 53),(R (R Z7716 u89 89) u105 105),Z326⟩,⟨Z1014,Z3420,Z1014,Z1014⟩,⟨(R (R Z1736 u33 33) u50 50),Z3816,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R Z2028 u111 111),(R (R Z7245 u89 89) u122 122),(R Z2028 u111 111),(R Z2028 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z2185 u105 105) u110 110) u122 122),(R Z7436 u89 89),(R u1 Z41 1)⟩,⟨Z512,(R u57 (R u49 Z2913 49) 57),(R (R Z7830 u105 105) u122 122),Z512⟩,⟨(R u32 Z1206 32),Z3517,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1845,(R (R Z6508 u89 89) u105 105),Z1845,Z1845⟩⟩,⟨⟨Z164,(R u112 Z2273 112),(R (R (R Z7549 u82 82) u105 105) u122 122),Z164⟩,⟨(R Z643 u9 9),(R u48 (R u32 Z3280 32) 48),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1374,Z3641,Z1374,Z1374⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6866 u105 105) u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩⟩,⟨⟨Z256,(R u114 (R u113 Z2551 113) 114),(R (R Z7690 u89 89) u105 105),Z256⟩,⟨(R u112 (R u96 Z819 96) 112),Z3351,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1578 32),Z3719,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z1989,(R Z7177 u89 89),Z1989,Z1989⟩⟩,⟨⟨Z378,(R (R Z2808 u51 51) u53 53),(R Z7725 u89 89),Z378⟩,⟨Z1095,Z3432,Z1095,Z1095⟩,⟨Z1765,Z3829,Z1765,Z1765⟩,⟨(R u112 Z2065 112),(R Z7265 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2203,(R (R Z7441 u89 89) u122 122),(R u1 Z45 1)⟩,⟨(R u73 Z542 73),(R u57 Z2956 57),(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R u96 Z1236 96),Z3525,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1853,(R (R Z6524 u89 89) u122 122),Z1853,Z1853⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u112 Z2285 112),(R (R (R Z7615 u83 83) u105 105) u122 122),(R (R Z190 u66 66) u67 67)⟩,⟨Z671,(R u112 (R u96 Z3310 96) 112),Z671,Z671⟩,⟨(R u32 Z1430 32),Z3651,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z1930,(R (R Z6985 u89 89) u105 105),Z1930,Z1930⟩⟩,⟨⟨Z272,Z2647,(R (R Z7705 u89 89) u105 105),Z272⟩,⟨(R (R Z907 u17 17) u50 50),Z3378,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z3761,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2004,(R (R Z7212 u82 82) u122 122),Z2004,Z2004⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z2840,(R Z7734 u105 105),(R u73 (R u65 Z437 65) 73)⟩,⟨Z1102,Z3446,Z1102,Z1102⟩,⟨(R (R Z1789 u33 33) u51 51),Z3868,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u57 Z2089 57),(R Z7296 u89 89),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2223,(R (R (R Z7505 u82 82) u85 85) u105 105),(R u1 Z92 1)⟩,⟨Z591,(R Z3104 u122 122),Z591,Z591⟩,⟨(R (R Z1275 u9 9) u17 17),Z3613,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1873,(R (R Z6642 u105 105) u122 122),Z1873,Z1873⟩⟩,⟨⟨(R u1 Z201 1),Z2313,(R (R Z7637 u85 85) u89 89),(R u1 Z201 1)⟩,⟨Z735,Z3323,Z735,Z735⟩,⟨(R u96 Z1458 96),Z3666,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z1943,(R Z7046 u105 105),Z1943,Z1943⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u114 Z2670 114),(R (R Z7712 u89 89) u105 105),(R (R Z298 u66 66) u69 69)⟩,⟨Z989,Z3395,Z989,Z989⟩,⟨Z1712,Z3799,Z1712,Z1712⟩,⟨Z2010,(R Z7239 u89 89),Z2010,Z2010⟩⟩,⟨⟨Z472,Z2892,(R (R Z7779 u105 105) u122 122),Z472⟩,⟨(R (R Z1146 u82 82) u85 85),Z3491,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3885,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2141,(R (R Z7346 u89 89) u105 105),Z2141,Z2141⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2156,(R (R Z7380 u105 105) u122 122),(R u1 Z38 1)⟩,⟨(R u73 Z491 73),(R u57 (R u49 Z2907 49) 57),(R (R Z7824 u105 105) u122 122),(R u73 Z491 73)⟩,⟨Z1164,Z3500,Z1164,Z1164⟩,⟨Z1824,(R (R Z6505 u89 89) u105 105),Z1824,Z1824⟩⟩,⟨⟨(R u1 Z103 1),(R u48 Z2255 48),(R (R Z7532 u82 82) u105 105),(R u1 Z103 1)⟩,⟨Z628,Z3234,Z628,Z628⟩,⟨Z1324,Z3635,Z1324,Z1324⟩,⟨Z1899,(R (R Z6832 u89 89) u105 105),Z1899,Z1899⟩⟩,⟨⟨(R u1 Z212 1),(R u112 Z2485 112),(R (R Z7667 u85 85) u105 105),(R u1 Z212 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z3335,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1559 96),Z3703,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z1974 u110 110),(R Z7126 u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z2757 u50 50) u53 53),(R (R Z7717 u89 89) u105 105),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1065 u17 17) u53 53),Z3424,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3817,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2029 u111 111),Z7248,(R Z2029 u111 111),(R Z2029 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R Z7437 u89 89) u105 105),(R u1 Z42 1)⟩,⟨(R Z534 u9 9),(R u57 Z2949 57),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1218 32),Z3519,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1846,(R (R Z6521 u89 89) u122 122),Z1846,Z1846⟩⟩,⟨⟨Z165,(R u112 Z2275 112),(R (R (R Z7581 u83 83) u89 89) u105 105),Z165⟩,⟨(R Z644 u9 9),(R u48 (R u32 Z3284 32) 48),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1382,Z3642,Z1382,Z1382⟩,⟨Z1924,(R Z6914 u122 122),Z1924,Z1924⟩⟩,⟨⟨Z267,(R u114 (R u113 Z2554 113) 114),(R (R Z7694 u89 89) u122 122),Z267⟩,⟨(R u112 (R u96 Z822 96) 112),Z3352,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1581 32),Z3756,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z1990,(R Z7185 u122 122),Z1990,Z1990⟩⟩,⟨⟨Z380,(R (R Z2810 u51 51) u53 53),(R (R Z7727 u89 89) u122 122),Z380⟩,⟨Z1096,Z3434,Z1096,Z1096⟩,⟨Z1772,Z3854,Z1772,Z1772⟩,⟨(R u112 Z2067 112),(R Z7272 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2204,(R Z7461 u105 105),(R u1 Z89 1)⟩,⟨Z565,(R (R Z3046 u115 115) u121 121),Z565,Z565⟩,⟨(R u96 Z1241 96),Z3559,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1854,(R Z6530 u89 89),Z1854,Z1854⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u112 Z2287 112),(R (R Z7634 u85 85) u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨Z676,Z3317,Z676,Z676⟩,⟨(R u32 Z1432 32),Z3661,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z1931,(R (R Z6989 u89 89) u122 122),Z1931,Z1931⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z2649 u50 50) u51 51),(R Z7707 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z908 u17 17) u50 50),Z3384,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z3762,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2006,(R (R Z7216 u83 83) u89 89),Z2006,Z2006⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z2841,(R Z7738 u122 122),(R u73 (R u65 Z443 65) 73)⟩,⟨Z1114,Z3447,Z1114,Z1114⟩,⟨(R (R Z1791 u33 33) u51 51),Z3874,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7321 u83 83) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2225,(R (R Z7513 u82 82) u89 89),(R u1 Z99 1)⟩,⟨Z600,(R (R Z3152 u117 117) u121 121),Z600,Z600⟩,⟨Z1307,Z3616,Z1307,Z1307⟩,⟨Z1886,(R (R Z6643 u105 105) u122 122),Z1886,Z1886⟩⟩,⟨⟨(R u1 Z205 1),Z2341,(R (R Z7639 u85 85) u89 89),(R u1 Z205 1)⟩,⟨(R Z772 u111 111),Z3325,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1483,Z3668,Z1483,Z1483⟩,⟨Z1951,(R (R Z7088 u82 82) u105 105),Z1951,Z1951⟩⟩,⟨⟨Z300,Z2734,(R (R Z7713 u89 89) u105 105),Z300⟩,⟨Z992,Z3412,Z992,Z992⟩,⟨Z1723,Z3800,Z1723,Z1723⟩,⟨Z2015,(R Z7240 u89 89),Z2015,Z2015⟩⟩,⟨⟨(R Z480 u9 9),(R u57 (R u49 Z2895 49) 57),(R Z7798 u105 105),(R Z480 u9 9)⟩,⟨(R Z1147 u82 82),Z3493,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1818,Z5095,Z1818,Z1818⟩,⟨Z2144,(R Z7347 u89 89),Z2144,Z2144⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11516 ok11516)
