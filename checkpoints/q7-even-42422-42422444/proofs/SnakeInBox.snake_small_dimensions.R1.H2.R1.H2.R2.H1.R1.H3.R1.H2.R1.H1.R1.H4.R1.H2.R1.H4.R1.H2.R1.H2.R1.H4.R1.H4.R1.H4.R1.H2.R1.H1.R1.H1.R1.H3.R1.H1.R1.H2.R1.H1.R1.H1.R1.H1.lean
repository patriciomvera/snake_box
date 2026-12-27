import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s43374 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3539325) (lf 9224281871739832057924) (lf 1335443)) (node (lf 33538661834773) (lf 5756068777307456864272) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436416017) (lf 693632410759413774) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 1126035154961088534) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161240211) (lf 878297595318222876) (lf 14161240211) (lf 14161240211)) (node (lf 67623924883483) (lf 6641602572536254922782) (lf 67623924883483) (lf 67623924883483)) (node (lf 103366625961301253300994070) (lf 127552879132686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672658288700) (lf 909817289648717860) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 900814494413422636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 107756703195158) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 945837291111596052) (lf 8389369947) (lf 8389369947)) (node (lf 3326235) (lf 135247849472038) (lf 3326235) (lf 3326235))) (node (node (lf 32438747504683) (lf 1080966176089964602) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982156300482) (lf 9395421196) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66527500509225) (lf 134148203528214) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 1126008766681628714) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13423149208) (lf 878297594512916496) (lf 8560235114981610897478) (lf 13423149208)) (node (lf 846777897163456660) (lf 8043492064049366286352) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 185823237144659) (lf 9002749776382260445198) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672183) (lf 84665751126042) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117110136348821) (lf 1144003926019784732) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 7896017198347805163550) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 882786895388655636) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889967) (lf 7748515306650433257508) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 105014032031887) (lf 927837191689322542) (lf 105014032031887) (lf 105014032031887)) (node (lf 178126521434181) (lf 3355754529) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604047) (lf 9076689878363098628116) (lf 8523604047) (lf 8523604047)) (node (lf 3309861) (lf 945866977925742630) (lf 3309861) (lf 3309861))) (node (node (lf 103365905588364) (lf 1135017068199903304) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724033677) (lf 891789696731332620) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 111055640870934) (lf 16846282987) (lf 16846282987)) (node (lf 3490139) (lf 1108019656671526954) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1171471) (lf 1135014318145765392) (lf 115462277578826) (lf 1171471)) (node (lf 135252682408119) (lf 6862900447727854010392) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327672045589) (lf 891790796242894862) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 1107970178647736346) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107210772) (lf 954852741804097566) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341815) (lf 9298276000423524368428) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 738671705568083988) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 9076743930354720194596) (lf 1056889) (lf 1056889))) (node (node (lf 1319065) (lf 900818892459933748) (lf 1319065) (lf 1319065)) (node (lf 117661570228418) (lf 1044943972181000225) (lf 117661570228418) (lf 117661570228418)) (node (lf 761889) (lf 84664945688598) (lf 761889) (lf 761889)) (node (lf 3277107) (lf 16509747238) (lf 3277107) (lf 3277107))) (node (node (lf 130853696299150) (lf 963883583041880142) (lf 130853696299150) (lf 130853696299150)) (node (lf 100949364644900102929432590) (lf 134149814779916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788145326) (lf 945864778902454294) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3375473) (lf 1098987168514752562) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10035244966473436872716) (lf 918823944382414872) (lf 137453047332946) (lf 10035244966473436872716)) (node (lf 12416639157) (lf 9371657643955939688476) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109332) (lf 107761669537806) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727731871803) (lf 137449289236506) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407194837147) (lf 900812295390167080) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325175) (lf 78073983025166) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 9932423188) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375377) (lf 108856349114406) (lf 3375377) (lf 3375377))) (node (node (lf 3691372583) (lf 954863187500105782) (lf 3691372583) (lf 3691372583)) (node (lf 128107132035269) (lf 9002650696090946486284) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 909817289648668694) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 135247849472042) (lf 3522881) (lf 3522881))) (node (node (lf 11879702673) (lf 981902379597906006) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491791) (lf 738668406630432782) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846332147) (lf 1071972167417741334) (lf 16846332147) (lf 16846332147)) (node (lf 3408249) (lf 1108013059601662002) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 319503) (lf 3441023) (lf 9076743947946906239044) (lf 319503)) (node (lf 64324987412501) (lf 6862873421732043227152) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948559) (lf 84671925010446) (lf 16174948559) (lf 16174948559)) (node (lf 9150688575524852891828) (lf 90170288537626) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46731190542357) (lf 900809546141335580) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610971) (lf 7822194193255813709854) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804250415315) (lf 130851414065166) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754468946164) (lf 1098968476816850980) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 103914386137229) (lf 954870334929666092) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548465) (lf 127550328414230) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 1098959680723894292) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 945863679390810150) (lf 3473693) (lf 3473693))) (node (node (lf 1342130966965354539) (lf 1144016570873266234) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1679437) (lf 90169349013516) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 107756703268886) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162451) (lf 1126010965704917034) (lf 3162451) (lf 3162451)))) (node (node (node (lf 42334217707533) (lf 878304191582781456) (lf 9076743949046417866822) (lf 42334217707533)) (node (lf 1499191) (lf 6420169582758764707864) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 882783596853903374) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1144050661371822294) (lf 945840589646413850) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 954862087519248530) (lf 878296495940796446) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685107381) (lf 7527109338470707314718) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 1044916484389912596) (lf 5973385289) (lf 5973385289)) (node (lf 140204578824383) (lf 108862657576996) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 855771900802187406) (lf 963865988708352046) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 954875284611965122) (lf 135247849373729) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070927) (lf 8781695095570539806740) (lf 14967070927) (lf 14967070927)) (node (lf 3506473) (lf 1126010965704917030) (lf 3506473) (lf 3506473))) (node (node (lf 26941189349391) (lf 954875282128011340) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713499443340) (lf 1107962482066341900) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574799) (lf 130849266090006) (lf 69826572574799) (lf 69826572574799)) (node (lf 3440993) (lf 909834881834975282) (lf 3440993) (lf 3440993)))) (node (node (node (lf 43433863553039) (lf 734173610880778264) (lf 127556905664586) (lf 43433863553039)) (node (lf 16510337207) (lf 9372062965723380514840) (lf 16510337207) (lf 16510337207)) (node (lf 119311307530437) (lf 9529802766) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641238745) (lf 107762474844186) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563877013) (lf 981874339568369694) (lf 14563877013) (lf 14563877013)) (node (lf 4228309039) (lf 9150548930943806783542) (lf 4228309039) (lf 4228309039)) (node (lf 9150562459341049888920) (lf 7453223277486374420500) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105593) (lf 9076843009546522525732) (lf 2105593) (lf 2105593))) (node (node (lf 29140078370853) (lf 954862087988478004) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460473106039095364) (lf 1098993765584617505) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1827033) (lf 891797393312530454) (lf 1827033) (lf 1827033)) (node (lf 3391797) (lf 1126030756914511910) (lf 3391797) (lf 3391797))) (node (node (lf 3288719405) (lf 1135020366734786638) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 9076897039547911536652) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 1098987168514752534) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3482023) (lf 13556596786) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9731956877) (lf 954870333587488792) (lf 9224480037820018114642) (lf 9731956877)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587207) (lf 108861181181966) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204713140459) (lf 90162772361252) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 102815008776339) (lf 954855490918711336) (lf 102815008776339) (lf 102815008776339)) (node (lf 9371806279240076607646) (lf 1071934785297694734) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003676356763) (lf 1125981278890672148) (lf 138003676356763) (lf 138003676356763)) (node (lf 3490065) (lf 344102) (lf 3490065) (lf 3490065))) (node (node (lf 31338833174565) (lf 1080963977066709046) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012101) (lf 666609713215078412) (lf 15638012101) (lf 15638012101)) (node (lf 1597603) (lf 1071946878649925654) (lf 1597603) (lf 1597603)) (node (lf 3342661) (lf 945863679390810154) (lf 3342661) (lf 3342661))) (node (node (lf 16174686381) (lf 1135024764781297750) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297806) (lf 882783596853772302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315731) (lf 15570108438) (lf 16846315731) (lf 16846315731)) (node (lf 3506553) (lf 1099009158747635762) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 581671) (lf 734170311808974864) (lf 9224444001326417690692) (lf 581671)) (node (lf 93091568025198314593222676) (lf 6346391609265000529936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432081) (lf 738668407033200654) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 84665751093274) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1243039680132513813) (lf 927848736091652124) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 137451705688218) (lf 6641611579735509680158) (lf 137451705688218) (lf 137451705688218)) (node (lf 135804116164807) (lf 9003083042754686468110) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468896956) (lf 909817289648783396) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 846764701413179532) (lf 1116987276527599660) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1614019) (lf 135247849332758) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 8781532965983954173972) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 1107993268392067110) (lf 3408159) (lf 3408159))) (node (node (lf 26941055131661) (lf 927851487487967304) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458688525) (lf 891789696731234316) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117020815994978472) (lf 127550328487958) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342675) (lf 1126015363751493674) (lf 3342675) (lf 3342675)))) (node (node (node (lf 95118293082253) (lf 927848735286345744) (lf 9076843028238220197958) (lf 95118293082253)) (node (lf 65425170161715) (lf 7895909108658213191704) (lf 65425170161715) (lf 65425170161715)) (node (lf 8929206034056095482002) (lf 1044913185855160334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1125984577425588250) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 819744752982736926) (lf 3691192343) (lf 3691192343)) (node (lf 12685058221) (lf 9150395803058917769260) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 1107966880112623636) (lf 5973286937) (lf 5973286937)) (node (lf 140204310257855) (lf 9224263839749136498724) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 999903581619609742) (lf 1080959579020197934) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 108860308766770) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 134150351650836) (lf 17114587351) (lf 17114587351)) (node (lf 3309867) (lf 1098993765584617510) (lf 3309867) (lf 3309867))) (node (node (lf 61026049810447) (lf 981896882039767116) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 108861046964236) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 891820483057057814) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539297) (lf 1098986069003108402) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113810124972175) (lf 878296495538143256) (lf 135253487173706) (lf 113810124972175)) (node (lf 3825655833) (lf 6641539521041959993372) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 891790796242960398) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302812360920) (lf 108861986488346) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 32437673631771) (lf 1134996726899245086) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 76974471397388) (lf 8523341871) (lf 8523341871)) (node (lf 51133398212635) (lf 9002749779680795328532) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 9003083054849314373668) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 1116991674574110772) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 5682236762817187397644) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 1071941381091704854) (lf 1777873) (lf 1777873)) (node (lf 3391803) (lf 107756703334442) (lf 3391803) (lf 3391803))) (node (node (lf 3288703017) (lf 981901277938794580) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717255) (lf 6051198666989325418510) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191877809) (lf 1044946171204288534) (lf 132507191877809) (lf 132507191877809)) (node (lf 3277173) (lf 1126010965704917042) (lf 3277173) (lf 3277173)))) (node (node (node (lf 14026940559) (lf 1116982327987077144) (lf 9076870068527682142312) (lf 14026940559)) (node (lf 16711622825) (lf 9298077833243826683932) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 8560199055398266290190) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578660539) (lf 945846087204519972) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 981886983818403986) (lf 1080956280485314600) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1056831) (lf 945837291111456788) (lf 1056831) (lf 1056831)) (node (lf 138003407790235) (lf 945837291111530516) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375385) (lf 137447141097510) (lf 3375385) (lf 3375385))) (node (node (lf 10920940896786848227364) (lf 900822190994817082) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1663051) (lf 81373255860236) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 3355754518) (lf 15638241445) (lf 15638241445)) (node (lf 3539273) (lf 1126007667169984554) (lf 3539273) (lf 3539273))) (node (node (lf 32439284441139) (lf 1135026963804553306) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 1044913185855029262) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 16375513110) (lf 66528305913909) (lf 66528305913909)) (node (lf 3244411) (lf 1126035154961088562) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 13490266265) (lf 878288798419763216) (lf 8781560015069509140550) (lf 13490266265)) (node (lf 103915996881045) (lf 7379409277394614468624) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855378520966094717072) (lf 7748371179367729233934) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1684415537923153974) (lf 10335076378) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 117108525670547) (lf 981874339434151964) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 6715425577628246376478) (lf 4094124061) (lf 4094124061)) (node (lf 1108004270019068102) (lf 738671705165316116) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 115457138711704186634747966) (lf 1071946878650040356) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664234464075638292494) (lf 819750800632234030) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1613893) (lf 882795691481792545) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 7453376399873705295892) (lf 6376087583) (lf 6376087583)) (node (lf 3522847) (lf 13288128550) (lf 3522847) (lf 3522847))) (node (node (lf 103915460010125) (lf 981894680869027912) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052440094493409292) (lf 945832893065019404) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7449960491) (lf 135247849406486) (lf 7449960491) (lf 7449960491)) (node (lf 3359063) (lf 16778215466) (lf 3359063) (lf 3359063)))) (node (node (node (lf 94568470151309) (lf 981874338628845584) (lf 9003083073541012045894) (lf 94568470151309)) (node (lf 65425170161703) (lf 6198817661073102192664) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135158341) (lf 1107963581577871374) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 945840589646479386) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447049751) (lf 900827138461597726) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 9371765739143089799212) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 84672327663636) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099197104318) (lf 9224281854147646013476) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270361) (lf 1135014320159031342) (lf 270361) (lf 270361)) (node (lf 5839118407) (lf 891820483057057825) (lf 5839118407) (lf 5839118407)) (node (lf 17114587295) (lf 9076870022348193775636) (lf 17114587295) (lf 17114587295)) (node (lf 3522863) (lf 1071984262045827110) (lf 3522863) (lf 3522863))) (node (node (lf 131403519221903) (lf 1144026466477916236) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104534031) (lf 115458116829196) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773255855) (lf 1098986069003108374) (lf 140203773255855) (lf 140203773255855)) (node (lf 3260771) (lf 945864778902454322) (lf 3260771) (lf 3260771)))) (node (node (node (lf 113260302041231) (lf 819744752580083736) (lf 127557442535506) (lf 113260302041231)) (node (lf 8120639541) (lf 7822131141761518780444) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771093) (lf 9529868302) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445854496202495295672) (lf 9224317877447106904090) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1270064576834273307) (lf 878297596123529256) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325087) (lf 738668406630522894) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 81367216209940) (lf 67626072629275) (lf 67626072629275)) (node (lf 3514795) (lf 9224471005331995918372) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682631049378) (lf 900819991971561526) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14027399367) (lf 639588116256112652) (lf 14027399367) (lf 14027399367)) (node (lf 1925349) (lf 90162772344854) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 127550328553514) (lf 3408193) (lf 3408193))) (node (node (lf 7583703081) (lf 1117009268907638868) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 81373390077966) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731607728) (lf 1107996566926999574) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3252619) (lf 1108000964973576242) (lf 3252619) (lf 3252619)))) (node (node (node (lf 14027202705) (lf 878288799225069596) (lf 9224480053213180903534) (lf 14027202705)) (node (lf 34638576115755) (lf 6862945487022662680606) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232641372183) (lf 9224281842053018107918) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372076526007534436538) (lf 1098968476816818212) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 85835946946058649289785356) (lf 783720904101576748) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 466977) (lf 90162369667094) (lf 466977) (lf 466977)) (node (lf 1126021967331803290) (lf 1125981278890704916) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522841) (lf 115454224252966) (lf 3522841) (lf 3522841))) (node (node (lf 15637749925) (lf 954870335869190202) (lf 15637749925) (lf 15637749925)) (node (lf 1486246157188956235) (lf 76968632696844) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1908841) (lf 115454224154646) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 13288128554) (lf 3293515) (lf 3293515))) (node (node (lf 168229171806259) (lf 1135039060579942512) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448841) (lf 1107963581577740302) (lf 5436448841) (lf 5436448841)) (node (lf 1675407238955171892) (lf 1108016358136594454) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3416479) (lf 9002902928456405270596) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1597587) (lf 3359103) (lf 115461874925636) (lf 1597587)) (node (lf 64325524299827) (lf 5829855753602429288464) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965201) (lf 7305604285601620901902) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618513108) (lf 738675004639838234) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 115459056894099) (lf 810737553593761820) (lf 115459056894099) (lf 115459056894099)) (node (lf 94905178124558541550665754) (lf 6862963501421172195358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 8781695092272004923406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227422780) (lf 1044925280483098660) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86322065875085) (lf 918828892922937388) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564849) (lf 108856349040662) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 1044916484390141972) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 137447141163046) (lf 3375389) (lf 3375389))) (node (node (lf 58827026571307) (lf 1080971125435793466) (lf 58827026571307) (lf 58827026571307)) (node (lf 1053955576194228418) (lf 1107962482066112524) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136905372803273) (lf 135247849373718) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408207) (lf 945866977925742634) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1155085) (lf 810737552788455440) (lf 115462009143366) (lf 1155085)) (node (lf 1098981675520925860) (lf 9297870661063897497616) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505580115) (lf 9076536752677232869390) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775308983) (lf 882790193923702810) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 810733705035423890) (lf 756694358199435294) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094009373) (lf 8043591150937750011934) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 891794094777614356) (lf 5973401673) (lf 5973401673)) (node (lf 140204578889951) (lf 107763145932836) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 122606218076303) (lf 927848737299611694) (lf 122606218076303) (lf 122606218076303)) (node (lf 178126521466949) (lf 1318950) (lf 178126521466949) (lf 178126521466949)) (node (lf 6375989279) (lf 115458653700116) (lf 6375989279) (lf 6375989279)) (node (lf 3326245) (lf 13556596774) (lf 3326245) (lf 3326245))) (node (node (lf 103365704188044) (lf 1144024267454660680) (lf 103365704188044) (lf 103365704188044)) (node (lf 114362968260804) (lf 945832893065084940) (lf 114362968260804) (lf 114362968260804)) (node (lf 16040943819) (lf 115454224252950) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 1126034055449444394) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2080514063) (lf 1144003925214478352) (lf 8781596046065551425610) (lf 2080514063)) (node (lf 135252682408119) (lf 6715425574329711493144) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327135043605) (lf 909805195020812302) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456473) (lf 1125984577425653786) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10330573028833030774806) (lf 954870333990141982) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228341807) (lf 7896026217641687826484) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 738671706104954900) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 9224317882944665042980) (lf 1056881) (lf 1056881))) (node (node (lf 1319057) (lf 918833290969448500) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 1071965570347876385) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 84665214124054) (lf 729121) (lf 729121)) (node (lf 3309875) (lf 16778215462) (lf 3309875) (lf 3309875))) (node (node (lf 1071961176731410574) (lf 981897979403911246) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300615) (lf 135249326424076) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144045712696787118) (lf 1044943972181000214) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3408241) (lf 1107994367903711282) (lf 3408241) (lf 3408241)))) (node (node (node (lf 82209907429036952849072140) (lf 927831143637172248) (lf 9076870056433054236754) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 6862963500321660567580) (lf 12416639145) (lf 12416639145)) (node (lf 1098995421161226388) (lf 8781532962685419290638) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827243499579) (lf 9076870025646728658970) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102814874558611) (lf 918826693899681832) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819226783) (lf 882783596853862414) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 1071938082556919828) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408145) (lf 111055640805414) (lf 3408145) (lf 3408145))) (node (node (lf 1324087980348211239) (lf 963870386754863158) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399365) (lf 9076437672385918910476) (lf 14027399365) (lf 14027399365)) (node (lf 1925283) (lf 945846087204503574) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 137447141163050) (lf 3547567) (lf 3547567))) (node (node (lf 16174686383) (lf 1080981569252753494) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 78067875889166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662547) (lf 1098993765584617494) (lf 16443662547) (lf 16443662547)) (node (lf 3424633) (lf 15972810802) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 581647) (lf 3473791) (lf 9224317900536851087428) (lf 581647)) (node (lf 64324987297813) (lf 5829873768000938803216) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 8781343811501069385742) (lf 14027448465) (lf 14027448465)) (node (lf 9298262528114529304756) (lf 9076536759274302636058) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801155093) (lf 900827138327379996) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466222637210) (lf 7895981169550786134046) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415303) (lf 134149948997646) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606975676) (lf 1107975676205809700) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 720662262378037388) (lf 963864889196724268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1515697) (lf 1318934) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 1107966880112853012) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 13153894438) (lf 3490077) (lf 3490077))) (node (node (lf 1342130966965370923) (lf 918844286085726280) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535388921925) (lf 9002749775282748817420) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621449416) (lf 108856349114390) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227987) (lf 14093533226) (lf 3227987) (lf 3227987)))) (node (node (node (lf 42334217805837) (lf 900809545336029200) (lf 9224317901636362715206) (lf 42334217805837)) (node (lf 31339772796967) (lf 6862891440528599253016) (lf 31339772796967) (lf 31339772796967)) (node (lf 8043744303020015894674) (lf 891790796242862094) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144050661371822262) (lf 10335109146) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 954862087519273109) (lf 783715955963707422) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107373) (lf 7822257243650597011486) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 9932292116) (lf 8120901717) (lf 8120901717)) (node (lf 140204578693311) (lf 8781541981979301953572) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 999887088878043278) (lf 963877534318641198) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1026932878649893058) (lf 107760797122602) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17114587355) (lf 9003056024455457079316) (lf 17114587355) (lf 17114587355)) (node (lf 3522857) (lf 1044950569250865190) (lf 3522857) (lf 3522857))) (node (node (lf 61026184060971) (lf 963882481382768716) (lf 61026184060971) (lf 61026184060971)) (node (lf 114362968211596) (lf 107761535320076) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574767) (lf 134148203626518) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473761) (lf 945863679390810162) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5301854223) (lf 878288798956634136) (lf 8781695125257353756746) (lf 5301854223)) (node (lf 1515577) (lf 6198817663272125448220) (lf 1515577) (lf 1515577)) (node (lf 134704738771155) (lf 1071934784022069262) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641238713) (lf 9224254827052323602458) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14564139161) (lf 981891931754414110) (lf 14564139161) (lf 14564139161)) (node (lf 4228309023) (lf 9298113888429124780108) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 7748371182666264117268) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 130852890460196) (lf 2105585) (lf 2105585))) (node (node (lf 160531650773029) (lf 963869287243235380) (lf 160531650773029) (lf 160531650773029)) (node (lf 12101532535098593321030) (lf 1108013059601661985) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1827025) (lf 909811792090447894) (lf 1827025) (lf 1827025)) (node (lf 3424565) (lf 1108019656671526950) (lf 3424565) (lf 3424565))) (node (node (lf 3288719401) (lf 1144027565989544014) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 9224470992137856385036) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161131920359472) (lf 1107994367903711254) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3506545) (lf 1071967769371164722) (lf 3506545) (lf 3506545)))) (node (node (node (lf 97316511015053) (lf 963859940656201752) (lf 130857453863016) (lf 97316511015053)) (node (lf 12416622745) (lf 8043591149838238384156) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254343) (lf 8781541969884674048014) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204713140443) (lf 90163309232164) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120409073901723) (lf 954870334661230632) (lf 120409073901723) (lf 120409073901723)) (node (lf 516157) (lf 1098956383061966862) (lf 516157) (lf 516157)) (node (lf 138003407855819) (lf 81367216242708) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522833) (lf 130849266024486) (lf 3522833) (lf 3522833))) (node (node (lf 57727112241189) (lf 1116992774085738550) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 666609713483513868) (lf 15638077641) (lf 15638077641)) (node (lf 1089999767986520226) (lf 1098968476816801814) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3424585) (lf 13153894442) (lf 3424585) (lf 3424585))) (node (node (lf 11879653521) (lf 1144031964036055126) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125265038) (lf 891790796242731022) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 1071984262045827094) (lf 2007157) (lf 2007157)) (node (lf 3539321) (lf 1108016358136594482) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 11342651537) (lf 878285499884830736) (lf 7748542346939895201862) (lf 11342651537)) (node (lf 101716973625493) (lf 6420178585559972954128) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 738668407570071566) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 882790193923670042) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86321931657363) (lf 954852741669879836) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548349) (lf 7379481342685233922078) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 9076870019049658892302) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 945846087204618276) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1135001675037114412) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 738675003700289562) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 9002893894868871446548) (lf 6376087639) (lf 6376087639)) (node (lf 3440927) (lf 1126007667169984550) (lf 3440927) (lf 3440927))) (node (node (lf 33538124898341) (lf 954873083104755784) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 945832893064986636) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 344086) (lf 1925227) (lf 1925227)) (node (lf 3375445) (lf 1071984262045827114) (lf 3375445) (lf 3375445)))) (node (node (node (lf 112710479126669) (lf 954852740864573456) (lf 130855172161606) (lf 112710479126669)) (node (lf 30239992635415) (lf 8043483061248158040088) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 9529769998) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 882790193923768346) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447000599) (lf 837759151492251678) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 9297969755648862617644) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 1125981278890541076) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099734106334) (lf 7748542328248197529636) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1318945) (lf 1080971124630487086) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 115454224252961) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 135249863294996) (lf 14967038111) (lf 14967038111)) (node (lf 3326251) (lf 1108000964973576230) (lf 3326251) (lf 3326251))) (node (node (lf 61026049777679) (lf 1080976071694614604) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534087) (lf 9224263826554996965388) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735759) (lf 909834881834975254) (lf 140203907735759) (lf 140203907735759)) (node (lf 3162467) (lf 1107993268392067122) (lf 3162467) (lf 3162467)))) (node (node (node (lf 113811198713999) (lf 783715955561054232) (lf 137452510462026) (lf 113811198713999)) (node (lf 8120639543) (lf 6862900449926877265948) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 909805195020877838) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302812360888) (lf 9224263834251578359834) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50029859676187) (lf 1144003926154002462) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 882782497342234636) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 9076536755975767752724) (lf 67626072694859) (lf 67626072694859)) (node (lf 3416479) (lf 9076870031144286797860) (lf 3416479) (lf 3416479))) (node (node (lf 810742502202319010) (lf 1135006073083625524) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 128106595147973) (lf 6051171644292049518604) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777825) (lf 1107970178647539734) (lf 1777825) (lf 1777825)) (node (lf 3506491) (lf 108856349179946) (lf 3506491) (lf 3506491))) (node (node (lf 3288702993) (lf 981901280086278228) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 666610812726706190) (lf 113813078204559) (lf 113813078204559)) (node (lf 132506789224625) (lf 13556596758) (lf 132506789224625) (lf 132506789224625)) (node (lf 3309941) (lf 14093533234) (lf 3309941) (lf 3309941)))) (node (node (node (lf 114910844559503) (lf 1134996726496591896) (lf 134156391448686) (lf 114910844559503)) (node (lf 16711622809) (lf 9298113862040845713436) (lf 16711622809) (lf 16711622809)) (node (lf 47834326425623) (lf 111060204470286) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372081034555501134042) (lf 1044925280483065892) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 981886983952621714) (lf 1116985077504344104) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 499761) (lf 1044916484390002708) (lf 499761) (lf 499761)) (node (lf 1126021967331868874) (lf 9932455956) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408153) (lf 107756703334438) (lf 3408153) (lf 3408153))) (node (node (lf 11879653541) (lf 918836589504331834) (lf 11879653541) (lf 11879653541)) (node (lf 50033081294923) (lf 8781316788803793485836) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547845) (lf 107756703236118) (lf 16443547845) (lf 16443547845)) (node (lf 3162443) (lf 909835981346619434) (lf 3162443) (lf 3162443))) (node (node (lf 1378133375436881971) (lf 1144034163059310682) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 9529638926) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 16509747222) (lf 68727329169461) (lf 68727329169461)) (node (lf 3277179) (lf 7453376426261984362564) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 11275534480) (lf 756694357259911184) (lf 9002920943954426413126) (lf 11275534480)) (node (lf 134702859460773) (lf 7526983229984559317008) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 8560027918612425900046) (lf 1728595) (lf 1728595)) (node (lf 1684412239320891446) (lf 1071941381091803162) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 99516339658901) (lf 1080953531236483100) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107771) (lf 6862999530218191224862) (lf 8389107771) (lf 8389107771)) (node (lf 1108007568621101254) (lf 81366410772500) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 115457138711704186634616894) (lf 1107975676205875236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798358) (lf 837765199141748782) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 891802890870751265) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 108861583835156) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 1071965570347876390) (lf 3178789) (lf 3178789))) (node (node (lf 846773498580074636) (lf 981894683016511560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082885) (lf 9395585036) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255266891) (lf 137447141097494) (lf 8255266891) (lf 8255266891)) (node (lf 3424599) (lf 1099009158747635754) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112160656195725) (lf 1080953530431176720) (lf 9076870049835984470086) (lf 112160656195725)) (node (lf 65424633159703) (lf 6346391613663047041048) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 1125977980355788814) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 1044919782925025306) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5838921751) (lf 918823944785068062) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 8043618180232095678508) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 8781343814799604269076) (lf 14564384921) (lf 14564384921)) (node (lf 9445881518900173848766) (lf 115459727441956) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 270353) (lf 1144009973803499566) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 945863679390810145) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 9371950412022486253726) (lf 9076897043945958047764) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162419) (lf 1108013059601661990) (lf 3162419) (lf 3162419))) (node (node (lf 131404458745999) (lf 954876381639639118) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556239) (lf 8781596011980690964492) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788374734) (lf 1107993268392067094) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3309923) (lf 1044943972181000242) (lf 3309923) (lf 3309923)))) (node (node (node (lf 113261375783055) (lf 837759151089598488) (lf 8781695129655400267858) (lf 113261375783055)) (node (lf 3825541145) (lf 7895918118056491204636) (lf 3825541145) (lf 3825541145)) (node (lf 134704470204565) (lf 1071934784022134798) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 8781695098869074690074) (lf 2056315) (lf 2056315))) (node (node (lf 1270064576834289691) (lf 810740302842593320) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325179) (lf 738668412871671822) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357961242) (lf 882786895388786708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 9224480012531250675748) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 918834390481076278) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 7453124193896525578252) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990885) (lf 90163309215766) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 409642) (lf 3440961) (lf 3440961))) (node (node (lf 7583703057) (lf 1135023665269669972) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 8781316789903305113614) (lf 131406606491847) (lf 131406606491847)) (node (lf 9445818464106941382832) (lf 1126010965704917014) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3277175) (lf 1126015363751493682) (lf 3277175) (lf 3277175)))) (node (node (node (lf 7674638256168252850316) (lf 756694358065217564) (lf 9224480056511715786868) (lf 7674638256168252850316)) (node (lf 32439015923739) (lf 7379454321087469649950) (lf 32439015923739) (lf 32439015923739)) (node (lf 65427317907479) (lf 8781596013080202592270) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072701) (lf 1107975676205776932) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 810742501865848876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 401441) (lf 2550407190) (lf 401441) (lf 401441)) (node (lf 1126020317460381850) (lf 882786895388885012) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 409638) (lf 3244315) (lf 3244315))) (node (node (lf 15637815465) (lf 963872585778118714) (lf 15637815465) (lf 15637815465)) (node (lf 1486246157188972619) (lf 882782497342144524) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 66528037642313) (lf 127550328455190) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342667) (lf 1071965570347876394) (lf 3342667) (lf 3342667))) (node (node (lf 1482805) (lf 1144046257687216240) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 1125977980355657742) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 1126030756914511894) (lf 139104933028053) (lf 139104933028053)) (node (lf 3441021) (lf 9224263857341322543172) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 13020446866) (lf 3383707) (lf 8781596042767016542276) (lf 13020446866)) (node (lf 29140480991253) (lf 6346364587667236257808) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448525) (lf 7453178238191565750286) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618513076) (lf 7453223280784909303834) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220629) (lf 819744752848519196) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 7379472335485979164702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215052822) (lf 9003056021156922195982) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025498824769596) (lf 11006197796) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 103914386186389) (lf 927836092177694764) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564833) (lf 108860308766742) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 9932521492) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 891820483057057830) (lf 3391773) (lf 3391773))) (node (node (lf 58827831877675) (lf 1116994973108994106) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173263995074) (lf 84671790792716) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136905372803241) (lf 137447141064726) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440975) (lf 13556596778) (lf 3440975) (lf 3440975)))) (node (node (node (lf 24740957921293) (lf 819744752043212816) (lf 8781596043866528170054) (lf 24740957921293)) (node (lf 1098979476296204436) (lf 5829873772398985314328) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 185823505596499) (lf 78068144455694) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310421719) (lf 891797393312661530) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 954848893111279762) (lf 878294296917508126) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8389107757) (lf 7896026205547059920926) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 909808493555531796) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889919) (lf 9002893903664964468772) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 122608365592731) (lf 954858789453594670) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111747322053) (lf 2105382) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 8781596016378737475604) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 1071967769371164710) (lf 3326247) (lf 3326247))) (node (node (lf 1433647) (lf 927853684363739212) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 9395650572) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16846250187) (lf 127550328553494) (lf 16846250187) (lf 16846250187)) (node (lf 3375457) (lf 1126035154961088554) (lf 3375457) (lf 3375457)))) (node (node (node (lf 25840603766799) (lf 734172511369134104) (lf 9076743951245441122378) (lf 25840603766799)) (node (lf 16510288055) (lf 7896017195049270280216) (lf 16510288055) (lf 16510288055)) (node (lf 102762974726248130400632852) (lf 945833992576647182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 7453367395972985421850) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330573028833030774804) (lf 963859941058854942) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228341791) (lf 8043618184630142189620) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 7231862348601457147924) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 127554355527716) (lf 2105599) (lf 2105599))) (node (node (lf 1351843) (lf 927840490224205876) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 945866977925742625) (lf 57729259987013) (lf 57729259987013)) (node (lf 663585) (lf 84665750994966) (lf 663585) (lf 663585)) (node (lf 3326259) (lf 1099009158747635750) (lf 3326259) (lf 3326259))) (node (node (lf 130854635823246) (lf 1080977171206242382) (lf 130854635823246) (lf 130854635823246)) (node (lf 131405666967755) (lf 137448349712396) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 13288128534) (lf 1974385) (lf 1974385)) (node (lf 3441009) (lf 1126008766681628722) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10035389090458612408334) (lf 927848735823216664) (lf 9076897078030818508882) (lf 10035389090458612408334)) (node (lf 12416639129) (lf 8043555121041219354652) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070629994644) (lf 7748524301755060109326) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13946297033705294348346) (lf 9224443978236673507354) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120407060603027) (lf 927833893154439208) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 891790796242821134) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 1098959680723795988) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440913) (lf 115454224187430) (lf 3440913) (lf 3440913))) (node (node (lf 1384489) (lf 963877534855512118) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 666609712141336588) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990851) (lf 1044925280483049494) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 891820483057057834) (lf 3178821) (lf 3178821))) (node (node (lf 11879686313) (lf 1117010366271782998) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 78068144324622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846348531) (lf 1108000964973576214) (lf 16846348531) (lf 16846348531)) (node (lf 3449251) (lf 16375513138) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 319511) (lf 3506559) (lf 134153572876356) (lf 319511)) (node (lf 93089501971846011145191444) (lf 7895909104260166680592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432137) (lf 9224065669270903930894) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040562678857908) (lf 9224110711864247484442) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46732801187861) (lf 918823944650850332) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705696443) (lf 8043555122140730982430) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976631495) (lf 135249460641806) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606975676) (lf 1125990074983727140) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 846764701413228692) (lf 981879287706239020) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1450145) (lf 2105366) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 1125981278890770452) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 1071964470836232230) (lf 3522845) (lf 3522845))) (node (node (lf 1417261) (lf 918844288233209928) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 9076536751577721241612) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621449384) (lf 111055640805398) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3277139) (lf 1071972167417741354) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1207006484530069517) (lf 918823943845543952) (lf 127556637229126) (lf 1207006484530069517)) (node (lf 65424767508519) (lf 7526974227183351070744) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 909805195020779534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1117028513516011702) (lf 1071941381091835930) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 30238650343447) (lf 810737553727979550) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 6862999537914772619308) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 1071938082556788756) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388959) (lf 9002902910864219226148) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 999903581619609754) (lf 981880387217866798) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1026937276696404162) (lf 344097) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967070879) (lf 9076843000750429503508) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 14093533222) (lf 3244331) (lf 3244331))) (node (node (lf 25841409253391) (lf 963882483530252364) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 9076680866765797359628) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 135247849472022) (lf 62129856700463) (lf 62129856700463)) (node (lf 3490145) (lf 13153894450) (lf 3490145) (lf 3490145)))) (node (node (node (lf 43433863667727) (lf 756694357796782104) (lf 130855440597066) (lf 43433863667727)) (node (lf 3825655861) (lf 6346391615862070296604) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530389) (lf 1098956382188945422) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641107641) (lf 7453376403172240179226) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878685320454292) (lf 1080953531370700830) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8523341879) (lf 639588115115261964) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278219) (lf 90169885884436) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 134151425392676) (lf 3187075) (lf 3187075))) (node (node (lf 160532187643941) (lf 981883685752750132) (lf 160532187643941) (lf 160532187643941)) (node (lf 12101532535098593321028) (lf 15972810785) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105567) (lf 945840589646282774) (lf 2105567) (lf 2105567)) (node (lf 3359031) (lf 1126034055449444390) (lf 3359031) (lf 3359031))) (node (node (lf 3288719377) (lf 963886879429279828) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967695) (lf 9224479999337111142412) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074449) (lf 1126008766681628694) (lf 132507192074449) (lf 132507192074449)) (node (lf 3539313) (lf 1098989367538040882) (lf 3539313) (lf 3539313)))) (node (node (node (lf 114908697059469) (lf 963877532842246168) (lf 135255500439656) (lf 114908697059469)) (node (lf 16711622837) (lf 9297996768450533867548) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 9076689875064563744782) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204713140411) (lf 882795691481808932) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 837756402579759250) (lf 963862690173468712) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516145) (lf 81372517810196) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 882786895388819476) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293461) (lf 134148203560998) (lf 3293461) (lf 3293461))) (node (node (lf 10920724719606218145828) (lf 1135007172595253302) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15638143177) (lf 666609714020384780) (lf 15638143177) (lf 15638143177)) (node (lf 16443580645) (lf 1107975676205760534) (lf 16443580645) (lf 16443580645)) (node (lf 3457353) (lf 1071964470836232234) (lf 3457353) (lf 3457353))) (node (node (lf 16174686377) (lf 1144031966183538774) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 909805195020648462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 1108013059601661974) (lf 68727597867093) (lf 68727597867093)) (node (lf 3187075) (lf 1108019656671526962) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 13490135185) (lf 734172510832263184) (lf 8560199086184591867974) (lf 13490135185)) (node (lf 134702591025317) (lf 6641539514444890226704) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 7305649321597894688782) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 909811792090546202) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516071190675) (lf 963859940924637212) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124085) (lf 7527055295275178770462) (lf 4094124085) (lf 4094124085)) (node (lf 999917878962176198) (lf 9224443971639603740686) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827243729007) (lf 1044925280483164196) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 17044242358287) (lf 1144008874291871788) (lf 17044242358287) (lf 17044242358287)) (node (lf 1663171) (lf 90168610832420) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 9076680871163843870740) (lf 6376087631) (lf 6376087631)) (node (lf 3473695) (lf 909835981346619430) (lf 3473695) (lf 3473695))) (node (node (lf 24741897609229) (lf 963880282359513160) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458639373) (lf 9395552268) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255299691) (lf 130849266024470) (lf 8255299691) (lf 8255299691)) (node (lf 3391829) (lf 1108013059601661994) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112711552868493) (lf 963859940119330832) (lf 135253218738246) (lf 112711552868493)) (node (lf 65424633258023) (lf 8855139800492854706200) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972369477) (lf 1071934784022036494) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950943320) (lf 891797393312727066) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691241495) (lf 878304192522305566) (lf 3691241495) (lf 3691241495)) (node (lf 16980091061) (lf 6863008545114027376684) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 6051225691885624573972) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099734106302) (lf 111061680865316) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 270367) (lf 1116988376039227438) (lf 270367) (lf 270367)) (node (lf 5302198343) (lf 127550328553505) (lf 5302198343) (lf 5302198343)) (node (lf 17114587343) (lf 137448886583316) (lf 17114587343) (lf 17114587343)) (node (lf 3359023) (lf 1126015363751493670) (lf 3359023) (lf 3359023))) (node (node (lf 91277957943850287122169870) (lf 1117004868713644108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197556295) (lf 111060070252556) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735727) (lf 945863679390810134) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195235) (lf 1126007667169984562) (lf 3195235) (lf 3195235)))) (node (node (node (lf 113811198828687) (lf 878297595049787416) (lf 9076870052035007725642) (lf 113811198828687)) (node (lf 3825639465) (lf 7379409283991684235292) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 945833992576712718) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812229816) (lf 111061009776666) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738724379) (lf 774711505823563816) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 891789696731193356) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 9224110708565712601108) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 9224443983734231646244) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284316102818) (lf 1144013272338382900) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490512069) (lf 639588115450806284) (lf 13490512069) (lf 13490512069)) (node (lf 1153043564894748832) (lf 1125984577425457174) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3350935) (lf 111055640870954) (lf 3350935) (lf 3350935))) (node (node (lf 7583703085) (lf 1080980469741125716) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491851) (lf 666610813532012558) (lf 131406606491851) (lf 131406606491851)) (node (lf 1153054011731804368) (lf 1071967769371164694) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3342709) (lf 1071972167417741362) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11879456909) (lf 1144003925751349272) (lf 135256305746036) (lf 11879456909)) (node (lf 9150418326558640242840) (lf 6346436652957855711262) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426781003799) (lf 8781559984283183562766) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034555501134010) (lf 11006165028) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1286173) (lf 1134999476013858856) (lf 1286173) (lf 1286173)) (node (lf 499745) (lf 1098959680723755028) (lf 499745) (lf 499745)) (node (lf 999919527894007962) (lf 1071938082556952596) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424537) (lf 108856349179942) (lf 3424537) (lf 3424537))) (node (node (lf 12416524453) (lf 927843788759089210) (lf 12416524453) (lf 12416524453)) (node (lf 12175328519692063703115) (lf 9002677717688710758412) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16443547813) (lf 108856349081622) (lf 16443547813) (lf 16443547813)) (node (lf 3244363) (lf 945864778902454314) (lf 3244363) (lf 3244363))) (node (node (lf 168228903354419) (lf 1117024659922944112) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 1071934784021905422) (lf 7583965263) (lf 7583965263)) (node (lf 1675407239156768820) (lf 16778215446) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3375485) (lf 7748524331441874059332) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 13423018128) (lf 774708755769425936) (lf 9076707920249398837318) (lf 13423018128)) (node (lf 134702859460757) (lf 7822131135164449013776) (lf 134702859460757) (lf 134702859460757)) (node (lf 50033618231379) (lf 90169483231246) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537855774774) (lf 1107970178647638042) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 117108525703317) (lf 1116982328255512604) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 7379508364282998194206) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568553951430) (lf 81366679207956) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138711704186097745982) (lf 1125990074983792676) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664369572614550798350) (lf 900815593925050414) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857270853) (lf 1044925280483049505) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604055) (lf 8781541973183208931348) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 1107994367903711270) (lf 3227941) (lf 3227941))) (node (node (lf 103365905588388) (lf 1080973872671359048) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912724082829) (lf 1071933684510441484) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255266859) (lf 107756703334422) (lf 8255266859) (lf 8255266859)) (node (lf 3359067) (lf 1108016358136594474) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112161729937549) (lf 1116982327450206224) (lf 9076897071433748742214) (lf 112161729937549)) (node (lf 93696104730989123407757334) (lf 6420178589958019465240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 78068681359374) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 10335174682) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 918841536971112478) (lf 1253401) (lf 1253401)) (node (lf 9298010295745849426076) (lf 9150539918246993887276) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368585) (lf 9002704743684521541652) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 8781596025174830497828) (lf 1056895) (lf 1056895))) (node (node (lf 1319071) (lf 819754099167117364) (lf 1319071) (lf 1319071)) (node (lf 113263121064130) (lf 1098986069003108385) (lf 113263121064130) (lf 113263121064130)) (node (lf 778273) (lf 9224470996535902896148) (lf 778273) (lf 778273)) (node (lf 3195187) (lf 15972810790) (lf 3195187) (lf 3195187))) (node (node (lf 104465417232526) (lf 954876383787122766) (lf 104465417232526) (lf 104465417232526)) (node (lf 61028197523471) (lf 9076842996352382992396) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374702) (lf 1126007667169984534) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3342691) (lf 13288128562) (lf 3342691) (lf 3342691)))) (node (node (node (lf 113261375897743) (lf 878304192119652376) (lf 130855977467986) (lf 113261375897743)) (node (lf 8120639529) (lf 8855148809891132719132) (lf 8120639529) (lf 8120639529)) (node (lf 1098997070630109380) (lf 1098956382189010958) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827377979483) (lf 9076843004048964386842) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 87421711769747) (lf 819747502097350696) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292335) (lf 78073982926862) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357895706) (lf 891794094777745428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 3355787302) (lf 3178765) (lf 3178765))) (node (node (lf 3154452519) (lf 927841589735833654) (lf 3154452519) (lf 3154452519)) (node (lf 14564270279) (lf 78074720927756) (lf 14564270279) (lf 14564270279)) (node (lf 1876163) (lf 882795691481792534) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 130849266090026) (lf 3473729) (lf 3473729))) (node (node (lf 11879702701) (lf 1144030864524427348) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 9002677718788222386190) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011328954544) (lf 1044950569250865174) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3342711) (lf 1071984262045827122) (lf 3342711) (lf 3342711)))) (node (node (node (lf 10403094675) (lf 774708756574732316) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 7600815249972386922526) (lf 67623924949035) (lf 67623924949035)) (node (lf 65426780905495) (lf 9076743918260092289038) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227619420) (lf 90163309264932) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736280084) (lf 819749701120606252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 8657354774) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 891794094777843732) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 130849266090022) (lf 3277083) (lf 3277083))) (node (node (lf 15637881001) (lf 981886984287633466) (lf 15637881001) (lf 15637881001)) (node (lf 120410416455883) (lf 909804095509020684) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 311318) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440973) (lf 1098987168514752554) (lf 3440973) (lf 3440973))) (node (node (lf 31339638579237) (lf 1135043456478969976) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 6051225688587089690638) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 1108019656671526934) (lf 139104933028021) (lf 139104933028021)) (node (lf 3473789) (lf 7748542345840383574084) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 188431) (lf 3408255) (lf 9002956971651933814852) (lf 188431)) (node (lf 64324987412517) (lf 6420151563962208682000) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 7748326143371455447054) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618382004) (lf 7748371185964799000602) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 29139004497941) (lf 837759151358033948) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 7527046288075924013086) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441748167) (lf 9076842997451894620174) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245757) (lf 1071946878649974820) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186381) (lf 954857689941966892) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548473) (lf 111055640731670) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 1071938082557018132) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 909834881834975270) (lf 3440925) (lf 3440925))) (node (node (lf 1342130966160048171) (lf 1135009371618508858) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1053962173398212802) (lf 738667308058443788) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506789159081) (lf 3355787286) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457359) (lf 1107996566926999594) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42333143965709) (lf 837759150552727568) (lf 9002956972751445442630) (lf 42333143965709)) (node (lf 1098981675319459988) (lf 6346382606463792283672) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 120410953392339) (lf 78068681326606) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 909811792090578970) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 954862087250813074) (lf 774708756708950046) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8389107741) (lf 7379535385880762466334) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 945837291111366676) (lf 5973401625) (lf 5973401625)) (node (lf 140204578824415) (lf 7748524313849688014884) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592719) (lf 954870335063883822) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670172896167502018) (lf 130849265991713) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070935) (lf 9002956945263654748180) (lf 14967070935) (lf 14967070935)) (node (lf 3424553) (lf 1107996566926999590) (lf 3424553) (lf 3424553))) (node (node (lf 26941189349415) (lf 927853686511222860) (lf 26941189349415) (lf 26941189349415)) (node (lf 114362968260748) (lf 1098955282677383180) (lf 114362968260748) (lf 114362968260748)) (node (lf 1957999) (lf 409622) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 891820483057057842) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43432789811215) (lf 878287699444989976) (lf 9224317903835385970762) (lf 43432789811215)) (node (lf 135252682408119) (lf 7896026202248525037592) (lf 135252682408119) (lf 135252682408119)) (node (lf 102762974726248130400518164) (lf 1044913185855193102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775325369) (lf 7748515301152875118618) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416393365) (lf 963877533244899358) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 9298113875234985246772) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 7305649324896429572116) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 8781695104366632828964) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 927848737702264884) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1044950569250865185) (lf 57730333745223) (lf 57730333745223)) (node (lf 106390194915959185433296928) (lf 882790193923571734) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375413) (lf 1108016358136594470) (lf 3375413) (lf 3375413))) (node (node (lf 1450033) (lf 1117005968225271886) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 9076870017950147264524) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323012656) (lf 1071965570347876374) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3457393) (lf 945866977925742642) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10035389090458612408332) (lf 954852741401444376) (lf 9224471030620763357266) (lf 10035389090458612408332)) (node (lf 16711622839) (lf 9297933718055750565916) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 8560181040999756775438) (lf 1761367) (lf 1761367)) (node (lf 13946306040904549089338) (lf 9224480007033692536858) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 120409073885339) (lf 927848736896958504) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 1071934784021995534) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 1107966880112754708) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457297) (lf 127550328487974) (lf 3457297) (lf 3457297))) (node (node (lf 26940786663461) (lf 981884785264377910) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270277) (lf 6051198665889813790732) (lf 14564270277) (lf 14564270277)) (node (lf 1990819) (lf 11006148630) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 909834881834975274) (lf 3293509) (lf 3293509))) (node (node (lf 11879686289) (lf 1117010368419266646) (lf 11879686289) (lf 11879686289)) (node (lf 8781587041621250719886) (lf 78068681195534) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577880275) (lf 1126015363751493654) (lf 16577880275) (lf 16577880275)) (node (lf 3473785) (lf 16778215474) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 581655) (lf 3539327) (lf 137452107808836) (lf 581655)) (node (lf 93091568025198314593337364) (lf 6198817656675055681552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948557) (lf 738668406764765198) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 84665214222362) (lf 2023543) (lf 2023543))) (node (node (lf 1243039680132481045) (lf 927831143905607708) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 137451571470490) (lf 9150359766565317345310) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804653068499) (lf 137448483930126) (lf 135804653068499) (lf 135804653068499)) (node (lf 140754468946108) (lf 891802890870865956) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 846764701413228684) (lf 1080958479508570156) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445588753034933305504) (lf 134149076582422) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 107762072190996) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 1098986069003108390) (lf 3359007) (lf 3359007))) (node (node (lf 26941055131685) (lf 927851485340483656) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 882782497342275596) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 115454224187414) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3293523) (lf 1098993765584617514) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1207006484530167821) (lf 927831143100301328) (lf 8781695123058330501190) (lf 1207006484530167821)) (node (lf 34638307680295) (lf 7600761203478323494936) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929206032956583854226) (lf 945833992576614414) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144050111280234678) (lf 1107970178647670810) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47830836387863) (lf 878300893987373086) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 7822230229749414133804) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 1098959680723664916) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 9076689887159191650340) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140627843104910) (lf 981891932828155950) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276964839618) (lf 108856349179937) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967038159) (lf 130851816718356) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 1071972167417741350) (lf 3260715) (lf 3260715))) (node (node (lf 61026049810471) (lf 981896879892283468) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806795) (lf 9224254819355742208012) (lf 61028331806795) (lf 61028331806795)) (node (lf 61030076637231) (lf 137447141163030) (lf 61030076637231) (lf 61030076637231)) (node (lf 3514795) (lf 1071964470836232242) (lf 3514795) (lf 3514795)))) (node (node (node (lf 96217938927759) (lf 774708756306296856) (lf 134153975529546) (lf 96217938927759)) (node (lf 3825655849) (lf 6420178592157042720796) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 1125977980355821582) (lf 134704470319301) (lf 134704470319301)) (node (lf 136904835801273) (lf 7748524308352129875994) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 1116982328389730334) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 76974471168012) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978123) (lf 8781388850795878055956) (lf 67626206978123) (lf 67626206978123)) (node (lf 3252619) (lf 137449960325156) (lf 3252619) (lf 3252619))) (node (node (lf 160532187676709) (lf 1080962877555081268) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614661) (lf 1108019657409740916) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 10334978070) (lf 1826977) (lf 1826977)) (node (lf 3359035) (lf 1126035154961088550) (lf 3359035) (lf 3359035))) (node (node (lf 7583703087) (lf 963886881576763476) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 666610811652964366) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192074417) (lf 945866977925742614) (lf 132507192074417) (lf 132507192074417)) (node (lf 3178869) (lf 1107996566926999602) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11879456911) (lf 981874339165716504) (lf 9003083092232709718120) (lf 11879456911)) (node (lf 12416524441) (lf 7822338307344378200092) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254295) (lf 7748542316153569624078) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105067032763) (lf 891802890870767652) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 981871590655615122) (lf 981877088682983464) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516129) (lf 882786895388745748) (lf 516129) (lf 516129)) (node (lf 138003407855771) (lf 909808493555695636) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326229) (lf 135247849406502) (lf 3326229) (lf 3326229))) (node (node (lf 10920940896786848227366) (lf 1144014371850010678) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8560262142083443769540) (lf 7231790286609372577804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 2818883606) (lf 15638241477) (lf 15638241477)) (node (lf 3490121) (lf 1098986069003108394) (lf 3490121) (lf 3490121))) (node (node (lf 16174686353) (lf 1080983768276009050) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 945833992576483342) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 15972810774) (lf 68727597867061) (lf 68727597867061)) (node (lf 3219847) (lf 1126034055449444402) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 13490266257) (lf 734173610343907344) (lf 111063962566726) (lf 13490266257)) (node (lf 134702591025301) (lf 6862900443329807499280) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948497) (lf 7453223274187839537166) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 945840589646381082) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108257235091) (lf 963877533110681628) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094124077) (lf 7822203200455068467230) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568621101266) (lf 693635708220522516) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827243728991) (lf 11006263332) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 86440483642843358226989070) (lf 810743601377476654) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1728707) (lf 90163309215777) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 9224254823753788719124) (lf 8523604059) (lf 8523604059)) (node (lf 3490079) (lf 945864778902454310) (lf 3490079) (lf 3490079))) (node (node (lf 97318390243469) (lf 963880284506996808) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493458500) (lf 1107962482066243596) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449960523) (lf 134148203560982) (lf 7449960523) (lf 7449960523)) (node (lf 3424597) (lf 15972810794) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112711552966797) (lf 963877532305375248) (lf 137452242026566) (lf 112711552966797)) (node (lf 65424633258007) (lf 9371648634557661675544) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995625029) (lf 1098956382188912654) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 909811792090644506) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838725143) (lf 900809546275553310) (lf 5838725143) (lf 5838725143)) (node (lf 12684992669) (lf 8043600165833586163756) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 693635709831168020) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 8781559996377811468324) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270365) (lf 1135002774548742190) (lf 270365) (lf 270365)) (node (lf 5839069255) (lf 135247849472033) (lf 5839069255) (lf 5839069255)) (node (lf 14966972575) (lf 9003083046053221351444) (lf 14966972575) (lf 14966972575)) (node (lf 3457327) (lf 15570108454) (lf 3457327) (lf 3457327))) (node (node (lf 91277957943850287122137102) (lf 1135019267223158860) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 43435743043599) (lf 9076707888363561631756) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191861423) (lf 13153894422) (lf 132507191861423) (lf 132507191861423)) (node (lf 3228003) (lf 909835981346619442) (lf 3228003) (lf 3228003)))) (node (node (node (lf 95668115996815) (lf 810737553325326360) (lf 9076897073632771997770) (lf 95668115996815)) (node (lf 3825639449) (lf 7600770212876601507868) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 1044913185855258638) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854497302006923448) (lf 9224281848650087874586) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738740763) (lf 783718705078321192) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 693632416597884942) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 81366679339028) (lf 67626072694811) (lf 67626072694811)) (node (lf 3482023) (lf 9076897052742051069988) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682362613922) (lf 837769597188259894) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 128107132035271) (lf 639588115719241740) (lf 128107132035271) (lf 128107132035271)) (node (lf 2900074) (lf 90162503909398) (lf 2900074) (lf 2900074)) (node (lf 3375425) (lf 115454224252970) (lf 3375425) (lf 3375425))) (node (node (lf 3288670225) (lf 1117009266760155220) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 7305577264003856629774) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011731804336) (lf 1098989367538040854) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3211639) (lf 1098993765584617522) (lf 3211639) (lf 3211639)))) (node (node (node (lf 14026940557) (lf 734173611149213724) (lf 137455329034356) (lf 14026940557)) (node (lf 1531963) (lf 6420223629252828135454) (lf 1531963) (lf 1531963)) (node (lf 65427317907527) (lf 9076707889463073259534) (lf 65427317907527) (lf 65427317907527)) (node (lf 9298289549712696230074) (lf 1071946878649942052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944730714125) (lf 1144006675268616232) (lf 15944730714125) (lf 15944730714125)) (node (lf 466993) (lf 1107966880851607572) (lf 466993) (lf 466993)) (node (lf 1126021967331868826) (lf 1098959680723828756) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490073) (lf 111055640870950) (lf 3490073) (lf 3490073))) (node (node (lf 128105521160357) (lf 954865386523361338) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486246156383649867) (lf 9076464693983683182604) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15369543845) (lf 111055640772630) (lf 15369543845) (lf 15369543845)) (node (lf 3260747) (lf 1044943972181000234) (lf 3260747) (lf 3260747))) (node (node (lf 168229171789875) (lf 1135039058432458864) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 1098956382188781582) (lf 5436465169) (lf 5436465169)) (node (lf 1675405039931916340) (lf 1099009158747635734) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3391869) (lf 8781541999571487998020) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 13423149200) (lf 783715955024183312) (lf 9224281872839343685702) (lf 13423149200)) (node (lf 134702322458773) (lf 7895918111459421437968) (lf 134702322458773) (lf 134702322458773)) (node (lf 1522266157846528083) (lf 8781388847497343172622) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672215) (lf 1125984577425555482) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117110136316053) (lf 1134996726765027356) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074909) (lf 7600869293167915466782) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 81367216078868) (lf 1777753) (lf 1777753)) (node (lf 115457138711701987074490430) (lf 7305793448880598712356) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664369572614550765582) (lf 918829992434565166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178125984563269) (lf 11006148641) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054815) (lf 9002902902068126203924) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 1126008766681628710) (lf 3260709) (lf 3260709))) (node (node (lf 96768634421388) (lf 1117002669690388552) (lf 96768634421388) (lf 96768634421388)) (node (lf 112713566560397) (lf 1125976880844193804) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 108856349179926) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 1126030756914511914) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112161730035853) (lf 1134996725959720976) (lf 9224471024023693590598) (lf 112161730035853)) (node (lf 12752191671) (lf 6641539518842936737816) (lf 12752191671) (lf 12752191671)) (node (lf 64327403610133) (lf 882783596853936142) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554777) (lf 1098962979258777626) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10330428900450345598996) (lf 927831144039825438) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564735) (lf 9298113870836938735660) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 738671705299648532) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 9002956954059747770404) (lf 1056893) (lf 1056893))) (node (node (lf 1319069) (lf 837768497676632116) (lf 1319069) (lf 1319069)) (node (lf 117661167575234) (lf 909835981346619425) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056861) (lf 738675003700232214) (lf 1056861) (lf 1056861)) (node (lf 3227955) (lf 16375513126) (lf 3227955) (lf 3227955))) (node (node (lf 130854635831471) (lf 963883580894396494) (lf 130854635831471) (lf 130854635831471)) (node (lf 100949364644900102929465358) (lf 130851279847436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913600174) (lf 909835981346619414) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3285391) (lf 1071965570347876402) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187857) (lf 900809545872900120) (lf 134154512400466) (lf 1187857)) (node (lf 8120639513) (lf 9150296715071022415900) (lf 8120639513) (lf 8120639513)) (node (lf 972894631594852500) (lf 1107963581577969678) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69827377979451) (lf 130852219371546) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102815008792731) (lf 837761900606865448) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 78073982959630) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 945837291111497748) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 107756703268902) (lf 3326221) (lf 3326221))) (node (node (lf 3691323431) (lf 927848737836482614) (lf 3691323431) (lf 3691323431)) (node (lf 15638012103) (lf 8781289767206029213708) (lf 15638012103) (lf 15638012103)) (node (lf 1876131) (lf 891802890870751254) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 134148203626538) (lf 3506497) (lf 3506497))) (node (node (lf 11879702697) (lf 981902377450422358) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 693632409685639182) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 14093533206) (lf 16577896691) (lf 16577896691)) (node (lf 3375481) (lf 1099005860212703282) (lf 3375481) (lf 3375481)))) (node (node (node (lf 14161191059) (lf 783715955829489692) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949019) (lf 7895963155152276619294) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215151174) (lf 9224317870850037137422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020102025499227619388) (lf 891802890870800420) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127663781805736280076) (lf 837764099630121004) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 2818842646) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 909808493555761172) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 134148203626534) (lf 3293467) (lf 3293467))) (node (node (lf 1044936280432255140) (lf 981891933633462330) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 129207314784459) (lf 945832893064855564) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 130849265991702) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457357) (lf 1107994367903711274) (lf 3457357) (lf 3457357))) (node (node (lf 33538661834789) (lf 1144050655733727352) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965257) (lf 693632410490978318) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 1126034055449444374) (lf 136905641074869) (lf 136905641074869)) (node (lf 3506557) (lf 111063828348996) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p43374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb42a583e68383070418181c48e6b201439a471b8e36052a86cc4d52139421e27683868fb71efc3ed47f38f7e1fca842d08521b11c6e2ab91510e351fc633390870fe1474626b87b8a39f06540c450df8cce437c21247b98f7210928e3c59d238d47362ce908aa39708cc85247bd8f7a155a8e4c03b01ba015a8e3c281211547162cf9080a1df167c8774abb81a62aea8cdc0c506961be68cd86f88223154c1598110a387079c03d51c18a561aea8dfc0c7014d46f615d868ea24b1014892470f823a1c3c40286e10e06018c17980fea37710342aa45c98d8617228dcc41500f51a36300868ca36f04fc08851b583ce06828d9c2a70d0546c63f786f0a2c715bc8b151af84ca467a8d6c4b70a5e101c2aa51ab8b06161400f51a986360fe41cc516f8a8e45bc08f4e4381ae19840f88e42869312a418d8348a34f129c05780c0a34b04dc15180250201468e103820b19f946862f1831700fe114c217519f897603328cec3a706511bae375919b8ec61dc239ec0890a121cf28ccc7cb0dd31ebc374519783b6100c0314095812a00128bac56d0ad51ed62ba87b48db304dc153850f0db245d28a7c137229d465618983550655464e09c825f096603048bc863aa3231ffc385c7af0e15463e1aa80208e330c4c2b546db8db61c628c6c57d04ba438687085caa3170a040c447c7826e1f1c07e5189854e143c34091570c6d0cb62bb832c8e7b04e439e518785fa030c3ad86f58fca1bd28c2c75b05f945168a282fca3070c94232518182720314033917f8dea1f94372474d900a1d328bed11301fd45ee12f8637018a45e63f486f78f5e1bda8bbc07d000945d61538100a2e701fc21651598bde45628b8c54700c61b5c3d5516f8fde1e92373c06907c91b5e36b86e6a2db1f043f7c8050e1d1cf606287050201187630e873d0faf1fbc3eb474b8e96083a8b5c58b02fd45a619b83208ff71fec1905167828a15d40ab51658142180a8b1c36906552c9619187fb02992c365868b248e5b1b6c37546cf8d9e1cb287ec13721f9458611790e2a2bf1d9419147b38f66155a840c55721020dda3e3c0c50e0b1c143fc86f28edb1b5c3e3460d8fce1f243b646078c1a156c303515d8ed61f943e2472b8db61caa8adc1db0806172a8acc2a10d09455e3f087f78ff21fda8aac5ed0956141c31d84450f2a1f82366c5570d9a1eca3fdc7210ecf1e8c3b3474b8e961f943fd51538db61be20a8c15102fd1d962ab876522a31fb43d9514f8a1e0a9c07e86d98e161b643ff8684a29b09f485e514b851a03ca8a4c081000929b636285350aa9299e536829b052e299a536ca63054a29b28a3c2fd0c72451636a875aa2870c4c1a05141a2260402071c0e30009443e2a3910f088d44fe35e84fd0cc644ee2a3913b0d3544f62a390e7227744243d2512b827e44aa89cc3170929447612c86c12239200e40188050fe9447614a8663223944de09f82ad05aa0c3a89ac2dd047d44ce21584f4a2630c2c18081bca25f15c40ab512d8bc215aa895c5290aa944a625e8460a2370c442038529223615541be84bd065d177636584130bb915362a6854f061d449e36585dca24b0df41f2512380fa028a3acc75905f9420e2ab9083030d446e203911b0aa910ae215842d0bd213e2890c37d074d447e188832ca23b1a6c885d10b05f9446e1a883e4a2330c4c002420d849a083288bc23319cd44562f2862894931af43608a488fc71b6c3d846d58daa1f8a889c5470e0a1fe43d35111827e00dc087510f8f4e1e563fc87948f5b1b643d685469d833abc2398ec0a21b15241f2510b8eae44264028802a20f0df427a4ec39d86135475c47498ff21d22882c4c30cad1f6606d878b0df71f6437d510384fe3d42880c56f065943fe0f282b102a2066a106c29f041943f608082110e0e1f943a550fb8bca15aa29fc2b1044508360f882c10a7e083287cc2b103ca0c3a094c13d025143de35485c2a1eb0b5414550f38dfa43c63df872ea1df0ddc84dd09b031143b63ba878a8d3f1af428e869ea1d71a84317474f900a1d3a874c5a10ad50cee189833aa1cf1af434f50e58ff21c12871c6c30b92438617e87c70f921d7286fc78b21bb1f643f84799900a1e6286dc7c10f0320143c047b5843e0562369c7b50aad14fe3a4874b0da61b543ac870705fa14fc08050d9835a062a399c3ad21391b463688732a1af167c1bd90d5a136062a392c6d10e491dd63ec8774a1a710e486047238da21c8a868c5992115433e18a839f065d1b36366871b029d43360ce803ea19710e4864c423218f0c8c862d08f0f1142ee0fb90bb08451e3e3d1878e8f731ee42ab50c38be643062ab84230f731ee43c6c7bf0f1942fe13d90a4a17b10940fc90bb8f1e1e8c3a150b9846a42962ab90a503f103de07b8090a16f08d40fc50b58f72155a859c14f0e7642c63f6871aa15f42ac856d0a50aad42ae10381f68dbb1fb436e5081a1021dd2854c209214f155c0fb90a58f72428e3df8740a14342140c4509f8712426284ed09506f5426e39887798f461de284cd09506f1425e2cc907ea12b421c3ba4b0d801a2c32849c379064642463b9908f8fda1d92846c06900b51cb63968188a117155c841818aa1131f6439650878d9e1ede3db8556a0ff41fc842c55721071cb4840c7d90f6d41fe0d7818aa0fb0ffc0ec857f0b91) (q (ReplayFast.packedGroup 6 0x4a66156810ea52f0adc0d0529583c61762949c2e3025d4a462f484ef010210ba947c2650481485e13d9216a51b14d41f1528b86860cfa944c29b0d021fdc3ac528785b20a2a8f7d1ef02b14a16277808124694a0e11d8be6a50300447d3527f851619e2782c00b1e0949f611b81f8a2930c5c8a4527b89de19e293cc2b103ba0c3a93bc33d096e125a93ac3c121b61722939c5d90b1949c621c85f8a4df08d40fa526d881e449a935c3a3007549a621c8ce4a4cf1304066526583d21762931c00d1e2d49860068db0a4bf102419e525da2161a728f5c4d50f6e155c3ba878f23d5496e8ce9158a4b316fc0f7805aa4af084c0ab4215842a459a92ac4330996108a901d2030e621d0c8e05253884249461a18467067d487e90f877aa49f3c5c0078d78a49b0f2490c524b8cf249263399247855e1a42922c2b50d21490613386548e3b490401d435786ae0cf2367c6cf0e3909261aa833e848b09241808244a16f09ec85b524380760774920c2b7033948fe11b90a4a17f08dc85f52378ae648da8cdc343233548f62c7858b04e2195291dc19d114d13862708554a47315cc1955237889e0cba91ac5e9086101ae0358038a387085c3044789a11e0c7a18ec4210f161e243ba908f06ee470c18e51758b4245d2840c3b5210148ce20785d8a463162c917c4090bb148b60f2803ca4570dec914d0ed0845489e21e8420a2eb17848ba5225a1da0dea36fc3690d9500b618f802d0dbe1da2911c1e1037d48860068d5ea43f1b440c3521d86aa447a90dc25f0ec148661a7833ca42f08d487852158e2e0bf2909c0111abd484611a8d5aa41f1b5440447538e2e1d4a116c239045a1d82906c7870f510d4e1a9833ea41712e432a52098ea21d62903c20703e94816034801ea4071e3c3bc84d523c6108c1c48433234d480631985f6a3f747d48fd5193a326155a8ffc7b7216a422485191c0a3fb1db42e451f5850e47d28fdc5e10b4219e433b86a90d0e0c3a8fcc20903e947de2bb8158a3eb0a2418751f3898e029a3f0c7e10fee1a028f8c2df026147be0fd81f6a3db11c423a8d5ea337466c19e51eba2b20dec8cec467233947a626a833d067e0eb4233837b21da45628f3c3df0679479615c8690a3870d0c1d6833ca16742cc0fa51c184f61f5e0fb818903f606340ac46d38c66186e36987d70c3546f678c800f1af946ce0078d70a3530d0c19e51a78aee0cba8cec3ad2285466e1d68376a3271e3c21050c7a18e10828c6c07d020603c2848c37721220c728c4c4d504f60dec0fc87450ef545ee26a837aa2b3135421251558eda1ea28a0c45b0ae60cba387c1370e1d44fe258919aa24b07648c6511d826e450287ec2c7227d43e6163911c900b0c448ce47f98d7e46223f6c29f21f91f96360917a8fa3098c89a442b862e10aa106c13704191cf6256873c8f9f1afc8aa47c98d82464a1a4c3f906911efe09c91a68f7714148d447af8d7e46ca3d1c6c122b11e8613490f88ec7098c11f463b8d8218ea31cc6c10c7118d6360863481ff04dc07f40fd826e03f207cc13701f103ee09b80fa820304dc080469b8d7a1a6a34ec6bd0d391a6635e869880c304ec03046378d8218da33fc6bf0cfd019e09d806680c704ec03145cb8d86172a062c1390189030609c80c0817f04e405f40c38272030a340c6bf0d011a1635f86848cfb1afc33e46838d7e1a0a2e3c6c30b8d1ce63b187388e1b1d8c386476f8f5e1e823aac7af0edd1c5e3d787168e8b1d543a247018eaa1c02377c7550ddd1b7e3aa86de8dff1e8c37f46ed8f461bb23c3c7c90f0d1dfe3e4877e8e6f1f2439b479b8fca1e6a3cbc7e50f2d1dae3f2876a8f3f1fe43cf47518ff21d423cec8050f391ec63df87d08dfb1efc37e47ab8fda1f3a2abc7bb0aad151e3d885468f531eac2a347a78f52151a3d2c7a70a8d1d7e3d2854685fb1d7c17e475d8eba0bf2882c3110009046609a8118823704d408d411d826a047208bc135022d019609d8064823f04d408f46c78a524492362c6c523811a36363868c8d931b2488251b98d8e46f28cfc1432385465e0a191b8828305048cf512f828a44ba8b9c13b232d456e361915aa2030c5c8b946cb86224402086c13f02190cae188832a80f7050c03d410b827e042a087c13f021d0e0e18a8382826304f4098412d827a04b22edc6cb0bb5176636585d88baf1b2c2eb45d58d961752194c31106510cbe188832e885b0c5c2164429862e10a28f1c59f06f141f6361907c864f0c44193433f86260cfa19ec313067910be18b842e88630c5c2184387862a0e1a066c14101990e0618a8380870b0c541c246918d8e1a4232cc6c90cb11aee36286ba8caf1b2432b46558d921952329c6c90ca51946364865082ab05140aa4157828a055a0a9c14502a505660a28158825704f4095412f827a04ba35cc6c50d711ade36286b68d6b1b1435a46b38d8a1aca347c6c70d1d1a2e363868a8d131b1c34451638622458a8d7c141235d444615b91108eb70bf43ad87278fca1c9a3f1c1f90e8206223b0c2fd0a8e1f8c3b047578eae0bf28f0c00d1bd1477e17e87630ec143c60fc818b0e8343c43a051dd801a359a8edc00d1ac54766034803c86830c4c1ef8340a3af01a402c51d5830e05740a551d38b3616747c2515180d2015a1f6c47109a60dec876842487cf06cc0d88ee0838b) (ReplayFast.packedGroup 6 0xcaa3dac1450f69505613780cca827102c03d54118aa2101c19583290ae61182a07c44f223d5036181830b047d502e201806323324faaa04c307061205faa03c4af0af618e2a02c1dd03791d6609c82570eb1500e0e785c8a8030a54126875c98e316b42e44c6798ce320c1da8c70a7ff077c3a6c2dd037908f616884a70166185c0ad80c3047a1d3437853fd8ce24fee29586b8a7f3097c31c53f781124fd606284470f2a1bca9f9c6f50185461e259825f230d456e2f4856aa1c3076c20190e0a2ab100c8aa915a94d7034453553f1846a255a366c1950d99420e2cc9082a7df179c2488430a7db0f649d353eb83b6171a90dc4b324354fa613e859d21414b7e96f8066a7cf140433084dca7cb05e40aa53e38ada18f42c553e18ada18f42c653df89a642629eec2570e79451e12f84b3228d4f6e3d287f70d054f662d985d8a5df149497747e18fc218ea3d7c50f0f5d4f5e37a80c4a7ab1e9c3cd8482a7a71b5c3ae53d18eae1d3411e53cf815a094490a811e812f025c06653cd835e485a9e5c4eb08524dc69ba830e9d4b0cf48a1834308ce4dc20d1c1a3193133469e58cd108763a929e5c439087a33120a5c1950295295609b813b026a282c00a8a54a793149c24a53c78022003c57d53c5857602748db53c381c2043a9e0c53302594efe251851b0a8d4ef601b91b6a77709b42ff865888ab115418753b9867e101c8a15391856208823ecd39109ae1f629dbc385080a0e1a9dac4090bb54ece21980a8a763067c48153af8a721ada9d6c5990aad492e2d2924aa7570d4488f5323880a17a491a9323085d4ea62489142a74f168c1c3432d86220cb29d2c52907091d4e16282850ea604729d1c6a10b754e86239939f846642f209ec143027a0f4c02c539d840a429a84dd1e30b3e426a9cdc0fd02361fbc38153998dea46129cbc52505a604729cac2a70d014e4e07f92df00c54d962059364a5cf149c973539189ae10925e8c35f0679068e5e881151969067e0cf8309034500b61c7802ca71f0c2c18382610342054a9c6c021003612dc20a830ea71707ac0ef805aa713076c20185c8a70f0c4c18a85b308120f8a8bfc2e30a7216d435d449d84be12cc061917f00c9126624e854909314e1602282cf023d4e0e1898315080e0f929c0c3fd0a0a1e9a9bfc38b071a1e9a9bec311062a0e8a9bdc25f0c6d4de629c8130a6ef135c2115375897a12d419f4197832e0664148537388724dc621090c506414dbe17085310c4e1aea346c2b50d194db61e98382a6b70c4c9ad525fa696497c2ed536ba696176c20b801ea6d3168c1ec83829f971bbc3b44fbf8aee055a628cc511f7e0eec1de8fb69f7f3f2c1db8fbea6cf0b9c29c812e98a717bc6d54c5198b631441da8c52a6cb0784029807aa6c714ac33886b6a53b0b9494e536185c21ada9afc5bb0b864d760f19126a6b744dc297832d26b312d41875357867a450c99cc52726714d561c7831ea6a7099411f522b89a648aa9a8c17502a94d3e0ba8156a69b1c043bd534b8826176a9a4c1550562055a9a3c2a902b14d1620283e8a68718ac31784b90cb14d0629a86b8a53b14d494e533f8a5214bc218533d8a561ada99dc4eb24691d6e3ad816ca67312dc8d6533787760dea99ac2df266714cc098533185be14dc098532f85b204c2996c5370a72170a995c1e505560a42994c4090b6e078c2ed5327881e176a992c53302554c8e25a93218a5e0c3a954c59d25514c7e3508628a63b13ac1c2531b85b214b4075812ca63301a48ec803b262f0adc08652418c46490298ac4b90cad4c4e25a8427092d4c4624b845301994c3e04384a701814c36160824d0eb14c2e287802b01fe4644341530984b217bc31b530783aa171a982c02701f54c0e29882e10c4e1ada980c14500094bfe15c868ea5fb131c06652fb8212028a382c70501814be62638658a5ef0d942c852798abe16328fdc2e50b752c365869278a3eb2c348fd44e1961a13828ddcb0d23e946b658691baa26f2c348d6511b961a446a895cb0d22551e8658687a08aab2c3489b430f961a1552148cb0d061d0a3e13e8281196d089e14782ff05210896113830704492a9608a823715494bd613e91cca5e709f485352f1873e458a89dc52505a644ea977c2d30d394bb610492a4a5d7442434e52e9810213bc0774a83949a2a3406a8a82a5cf109c27a52e58ac6159c33980eb0ce94b8e034801ca5c303fc8b992df8dae1c2296ec25f096618e496dc5c925b31db43f352d788ce1cce3999142a5ab0a040c552d3846607d2968c62b092d1bae375834aa59f42c40a652cd8daa1e9a965c4390641425685181f486eb42541ba52c9820600fa963c1fb258b040c03e80a8a58706c484552c1873e0e0a95fc2370c354af6368818aa57746dc076517d826e0a8c015917ca5731b6c2a350d58bca125a1bbd0d506ed4ade105814ca1e3167c878521f8b3e487a95ac74521554ace2cf908aa43f487c1bb525182ca06340a5441f8f1e1d9c21c832124a2107a958c8f111ee16ac46b52af927616a449852ad8fee1e92955d15b233245ca3b2c76506414aa613e90a4a54f134c21247b989a61ee23edc6330d2a18643ed90b4a54b42b40fa52a386fa13ca950c65d0ff1420e0d79082a53f1db4405471b832a1c6a3f1c27d0fc54a762dc86baa537042c08782b3014d))) (q (ReplayFast.packedGroup 6 0x3ba2abcc00d1ce955de20d8083019e10ecabac00d2a3d55ce0068ce0aae3165c2ab556f89e20e12ab6c78f2759558eaae80072ac655a2ab5c599288555a60068f22aacf0824ab2c08f016207d2ab1d55928a555865ec807d1811557e7ad93ad1fc55576a5c955b801a3c62aacc5590ed1531e20294c6aaaf01a401d54a5a93a1394a525555801a3362aa9c00718b9554613e81f8a123005c19e431d863a119c19f914306860eb4848554f86be47a23c4d45f23d21dcc1a18788a93b0e1ca4e8384aa9b122ca435519801a30d29abc1bd0b7d1da609e935686431e443b48320a4a710ec92954438876510ca8c554b801a32faa21c343288555260d8818aaa8f14e4096554584fe3e02aa1c62d2a830b849a0553f89160cfa9abd36d07a64d5aa9ec55107464c62a9dc4f50cf154e60f781ed003d54de1338658aa6b368c0408d44aa67368c03f8c9e9a7f358c0408d3eaa633ffc2bb8eb4aa5f02046da552d9b1e01fc64e552b9bba01fc65454dfa9be1ef2a94cc9d00fa350aa93cc9b00fa3502a92c00d1dd1548e0068f3eaa4301fc79654838b3e520aa8fce1900fa33823bec34d0ed61df2a66c6910ce91d0613d94cd0e8242aaa8ec069297d546e75a8575209d546621d87648e6b1cd40db5517a2f2030aa84d2432119325e64b807f2a11545626a8557213a1e3c19c9158aa27329403e8d4a995732ac03f8ddeaa23333403f8ebaa99f533c6b3550f9bbe02046a75049a09215c475a4c97992e033c0409508aa1b1e5c2224fcb9bd215b46f840f79f9603da724ce491c11542e75185731d995426653807d1a99541e29b812caa0b1a8433c550382d6052a724c5771c91540674b85771f5953fe1058fe4a9fb0b6409654fb83d6504aa7cc01b232e0082a77c43b29dd53de21d84391a611dbe3b787fea2a7454c40054f5801e2e02a79c20516e953c6103820519ed53be21c8cf6a9db12f426092e2a9d71d0c0fb54e984125202a73c011236553960078da2a9c713c433b54e180223362a6fc72329b553762788386a9b708140a654d9801e361aa6bc20519e53ed626590c29ee33dc4725827b1f69535613f87d8a9a701a400d54d180d200e2a67c5751be1533613d8188a997353c03e8caaa99302d485e461d846e1872a63c077298e024c01d54c780ee5316203801ca56f1c8c95b505f8886417aa61c2ff060653060ce94aaa82b505400f524380d2490c8ec4fcb9f960c8aa5fd4ad003552f60f08290a97706348ec54b9801e52de0088d7ca96b01a4846805929670b8c09654b19d5252be0078d66a95b0334262801ea957043401c54a98a5213e28cdc7670ef2466c18f52538ece1e3c190d2530641529e08180a4a94b29ac18783c30705528e20283a2a94307a40f7803ca93f0e1c29384f6a93b0f3c535549b856206720a1c2230566029209fc13f028600e2a4cc4b508c9525e1548222a4531354914544fa89e31caa4ac0770079524e2cc87bca92309ec3a280bb03f1523e1b5801ea91b039ca42548b85ca18aa562c3a3007d2a8e16a829094d70e741874a6994d229ac52880d5154529ae06b8a6a94d329a456280d3153552261808130a90f0d7419f5485855a0432a41c27b215d51fea3f8c750b32310aa40c27b03ed51fe2cb859f189551f61c393b7264151ee2a48464a8f315442324ac385c6170a54cc33317d5290e5618a99015e290aa3bc52d025551d628587aca8e3301460583b518052916a388aa1015a2912a39cbe717ca09ec5ef5471817202cc51f546f80760adc01e546d88ca10b2a35c3b518e5518e171813097bb518c5ee820518b951a60a69095a12a1c7aa33c2e50d71519636d87eaa8c7081c1058bd4a8c31a84315545f89aa0de2a2ec00d179d516e1ac833c991f32242ca8c8ea8ab515461a5459890e0cfaa2bc1af1889510ea21833ea8ab00446355453801a30caa28c45d0982028a945c5972515513e2cf8c48a89b00345fc544b87a2450aa24c52b0b75511e25d80a6a517155c3b3944325154d5e9ab8386a64713ac98e9323070d51161a18764a887119c8c9543fa87e303aa20c35f067d50fe0068be0a5174a2c190543d801a2fcaa1dc00d1aa948a69148378a8730d143b2543789a6166c860543584fa167485754338c6218b2a18c6430c5150be1038c4ca85b09fc26b90bca857003c5f15429801a2faaa13c00d17dd50961e8833d22860e0ca11d339070d50860f181bca1930e0c1c383890996432290dc13924354f3e09c93cea7ef12b49fb51558d8645528c3c139230d438609d90e0a28f04e48a3531189764c4289dc135227545f6286917ca313167c8c4513f827244fa892c6c1224943f628b90fca1f3145c87c54018582500211ec24f04794efe1f993bea70304ec9c0530d852a4c323f2c1390fc950462029410a817076ca054c71839e31c29c7c263271d4ec60a293b0a83f168487d53058a1a4c12987c257261d4c2e152930aa5ef15bc97b514f8d7e453a9fcc4b327f14fae20193eaa72b143c9ca40978982025aa0ec57308b6447a9d1c5a127454dee259937aa837099406653138a4e4c4a98ec5a5263943ae2f290eaa63f179498f5087862e421a9fec2db27f9506616f93c0a77b0adc9de53bb897e4eea9c3c535270d4ebe17393aea6f30b9c9bc52f984e64be2920c4b924814bf613992fca6c70b6c9b154178aee) (q (ReplayFast.packedGroup 6 0x548a921d571083e023c00180010e02566c9218f9904fe472c7745243801a47447a14701883e1c04ab851d1a4864742969c27f1f311c06ab484d5001a001c96987010e8a55d4ae7c27b1dd155d60fc80b501b555c6aba841eaabf0e3c0ca909a8ccf16c43334d359cc201f469a4ea589a62fde13e90d6961f3e2c8cd8f2c8eeb1e6424246d989a64b5c3dc441f9bbe35f404780030002573cae880cf01060214aea856b0bbe107c3b480010006023c06790d52b62135c36c85951bdd1b6600490d317ed107e20f827f0db216742cd8d8c8db3135c3de87b721a61c043ba90dd1bae2c3c36c945e883f376c6ff84d50872107c8698ea52ae2167c004955eabab164c8cd8d92aba3573cae855d38b36134c86955d19bea2c2ca6594430b2a166c6f7939d1ba5573e6be808f00060004acd941f0bca15ac2c98dd31bde364c0d795cf04f6062c00486d125a5573e0008003011e17942b585932886532aae6c4d51e51571eae38deeab9716642ce8dfaab930e3c5c046d98cca0e3c36c80d8ab8f16546fa55c58b32167c6ea55c383ce526aae0d1450c6d55deabb800d1bc556fe0068d8eab7b14c435c55bb987a001c6c355b9846e49c2adbc233046e3cca84ad09529b556d61e99142ab6712446f355b180122feaad7cdd70bc2376aad6c00917f156ae0068d8c9cbf0cf48a1834308ce397aaa1d5430c5156a631e93e30b2207b491755a797be01f45e755a5801a37e2ad1cd5300fa32c2ad0c5a5070d567e0038c24ab3b001c6bf5599800e3032896c5a12259508e2ef9598a1bf1624364413d80820f4c09e833d22864e7423394230b2616946ca8dfb09ae0a046d490df217242f43ec82cd0a4a1b6e873811f0c4b1b6c407455388763a922a7c00917c90c360048bda860b0f442d1939d228615ac182830d0a9e154c09e81bd092e18942e1559b8b4a43eaaccc63d0c11508e09e83d328464db286ac3d10b464e748a1856b293e153c2a990d4ab2f32b403e8d50ab2b0024602559380122fb2ac8c63d0c51563e13d907eab1b13641bc558b801231baac4c3df17a1561e13e8e1eab0b08cc976558385c208faaa0c62d0c5255048a1558185b61aeaabfccad001a338a10dc21b02b155f60069534aaf7182c301826d262952962d294a4aaef30bc0038d78aae7358c0068e70aacf00346e754e3819e02140414eeb801a3baaa12c00d1e8d4e762d19424a57b09fc8e552719aa608cc70e4ead8cf63ab2929c00d1ddd456e13d827f1d193f2e2d2915a9d5b07ec30540f78922020a047d4b901ee023c6e247d39b8201fc65146ef9aea00245f5418584123ab2048c0091df5023e04780f71b4d023e07b92bd299649c4102939d0dda1d140fb81f505821c8ca6d814f03a210ec377808f01220a6492987d301ee06147e585f7299f1b048c34185a4e208149ce86ed0e8a07dc39194db029e03dc0b58d6f030a510a9d6cd430102363a938c0f71b264e74a67820924a6021421d8ea50dda1d140fb92710b3e510a938c7d324e219ec20d80f704ee156c2ac80831b264eb413e94e307a2374aa71cdd529c637eaab2c2e50b724d02aafcd9507be2f929ced2bd01ee543a95ed39d257a03dcaaf8d932ac7167c8f5539da57a558c13d859f21524af4ab1859f04f64e74a67556381ee364aa67c0f7299d557e07b8caa97e700245f952bda57a556407b94eb97e600246be52bd81ee374a8cdc27b214a1ef40b092bca18b00245fa4e5f884a431418f46ed88760c8207bc0f72a490c7611d8d0a81ef003407b831d00fe338207bc0f71cbe39d207bd4b91e3215d4aaf831d01023cfc70c8efb000e110c1048c330dda03dc79e8b9507be466c1a046ed8b3e4eb43de86ed29d555862cc904caabf52e478c955d9e465564a91c007186554260038c1c8c1b18e4306834aa9d71d14ab340f7871e03daa5ad1d916d14d362cf87bc99e3110c678525b801a3bea72fc00d1cbe3bea8cdc48d2969397e006934d24b646f403f8ce1000e30ccaac8f23040a033c774827b0b3e397c8cd94ea9cbf0e241c78e5ea8a70c1c06653cb95da0bf29a6c00d06394c661ee83cb061d0c7618e8f2ca4b7003492d528ba2864ee42ad83cf2795496e70c831d01023cb27f1c4d51fc5472619082050dde1d14ab250d9a3c64d3406d4fe38b2e496a72fd3191729322e181819c863b4364aae8ea5075a001cab1831d010a01f464584d5084600348e44c8b9d4a55841ef928b1cbd0c76006831c97b3165c2cf8f96863b557486c8ea52ac6001c190831d19162f641ef87450dde514c69795671fc52f663a286ef17b2559c62c5453aaf63382645c5751a62322c92983df2ae241ca86cc31d0aea10e4a91431daac6003418e87898b3e3ba218ec31d2ac6001caae800d0f120e241c794532a12557c86c83ad2286119c8ac878f2ae1557e0068f3caa130f7ca848b94a5a713541b887910ef645642339143075a0dec2cb944f0b3e0d047cb431d863a01f4969525baae21e3c92d909ca5a7003470c5243a9221ef28e4c78b0eea0dec2cb8c3307be3cf218ed55d000e558c20d80832aee3a9419086ef0e8a4b4c2cf831d07120e3c8e49253248631641ef955ea48755941028c1d07be55c476551c997b22dc4921806923914b4eaae957706423a9400395632ae64b4c62c83df1fc655ee2cb9442a5a71d14742820525a6) (ReplayFast.packedGroup 6 0x58b257ac31b083a2cea578c2ff047d2bbe5778b3b15e2110c5a44aef95ea2bbc21e8b3c95eb10e421d8af496132d045848473168d59160a48e0482e705cc0aa564380660eaab1cc2b705220794b1c564183ca4a5ab1fc1e703d6054ab1ec0df2c770ab487a563983ce006a09fc13f061d3b0e167811c954709845514e4b8ada114cb1585e3085a508c293961b0935291608780a2948729145214e478a560c3a722c09f019931be6038c6f09b231fa703ce071c8a135426b90009c8b402c26c8ffc9c0f392c72384d31c8938167598e0d1c0e134c7024eb39d86136426b8eb2ab9b3b046b65371a6e20faa79acf491c3613647924e159c2a3cd470b84d91e413856ae684d709a63852ae6d5cd1c3d49a61be84f89e63386c08a8d7e9e1f35a4769847d1d55337e66f8f091e1e10f466d4cdf9e6249a466f4f31888610ec7985277a4ee1262a83c0572a0e016ab1bc2952c6558d620b85daac6709543ab563181360432b17c53700a204aa39cc739101d58b60f7807aac57178c217562985ba078c148562789861942b12c5e3089e10b2b11c4b528f958864bd833912e9587e25a8527061d587630182b504415826b04911eac3747cc3044379871e0de2b0cc2df0481585e9db8a6d070d585630286030c5a0acc13080a10441584e13082670c0942062cb9080ac23089ca2fc28d05b203ba876d15921da517ab07c0012c1b040c077560b8a6219e2b04c32f267210bab03c27f1de158162af826904da1642b01c941128a0ccc4a55601a6b2447a91ec55f247957fe076852d01e157f61cf832aabf73db40d98edeabef06b40d88f2e99e310e46784f5d835a06cc7ae55f184fa42ea8b3c21f22cd566e1e994dca79f0b2c9e753f78ada57da8aac50927ed44ee09d9154a1c31b0c87050bd8d7a44ea3f1c59d0fc52f665ec90bc9f970c547e55569862a566a991c5a52645462e2ce918aa5ab167496a4c7187ea31c2a07c573281d55860d68c1eaab7040c07654c984d6088aa48c2451231494692891d8a85b139c1c351d184fa3c7a8cec00f01753096034834107be01648468533296502ee61280ba9e87079415c81a0817755a405d827b2a491bee155828a817713547a180db0df61cfc3c581f9017645627a1c0b729913b86207935c984b3094aad800d0b4a1da4a914c259dc200347a1800d019e4f3420d8007184a4674a48859d0f7946768ce942c984b57c46124ee1aac20034770859d23a157c6af88563223157e60068f40a1e309ec87855f797a20d7cad455f58a5e18baaf9c115119557c61e9949f2b6957be18a8004abdb0984ac155eb868a3f82366c5990d99466e2cf919aabd300446c155e784f6364aab7c5a52add53762d294dcabcb1d3c14255e3802235c28b4c43b22d1578621d9436abbf12d431655dd8b3a464aaedc40f2bad57662c895d783da1762aeacd4900fa328aad7c00d1b99569e3fb8684a79b4f340078d7d00224f369e68dc5279a556a8e8cd7523a23b82ad1c00d1b3d3ab685187f303ee3ab43325575a14655d2acfc4d51f1145a63d99193211e45a2acbcd8b0b3a3732ab0c00d1e3d407e26b901eaa4f00446e554eb801e3c62a6ac00f1e394f3620d91c8a4df55a46e951ddaba253aa8e4c13d23133bec848c00d1b4d2fce7f385a51f91107e29886b2827b2fcc006813d29c6107a09ec13d2a1d375613d8599247d107e20f800d17e704f479646ed8b2e167c7c6441f995604f68c4800d027a462420f91c9040a37cc376926e8db3098c120454f85ce1aea190c59f0b2e3652182c59b0db104f68c4800d060a46245f9823529964244190813d2baa0f446c687690a9d0f462cc919a827b375409e90c48643532c047800300020f44aea856b1b1a09ec95483212b5d424611a94cb2122364a5f9d189083e3664ad1919b17e6167c6ec4305a3120c148ee52d7804200740f5817ea3930c146b35189860a35f48c4843b239239d2896c003000244b28c4cee91afa547c8c4823708ea4244a16800725ae3c8a8cec0b529a9397e851859921690f462d183d1274e0e0c26583891cbd323e0048c488e0316649e64305a33a00343808c8f0b261da48ce83052b3e16640038c88860b023c00180010609510e0048c00a33b35f43808c8f17e7164c3b48bf2991f323c006944323394b5e6198f43248716943b4519d991e4624a8f90bf1dd1462620f8f40991f510c0478c8ea17b55847c247018e0255a485e4701a17a00343c48700a17b374c380859f1b251c0685e800d0e0142f67919443217a1c0286ac38f172942f620f951f1dd23d0411b90908e03510c380509189aa09ec8c4919d21791c0620f85570f1e435438087bd0e8a1b4404795a32a4e54a4937800903f6569c0ac8157031a420c0c39597034a0f7c848805aa1ab023ca8991ff1b19323ea6591ff1b251c068ac84d525ad107e20f90d48aa73d0c2ca8f3c883f1c040008003011e575cacd841f2486164c2a9876907a2323aaebd0d5083e023c00180012486164c2b585e5001a3c8c006859b1e851bb63a286ecaae31c9c0b75243a8861c02823d0471f06166c7c850478b3a167c82347018e02435620f800d1e591c06ab892430002000c04780cf0e0243542c987690002023c00185930ad6179420f8c8f800e323a8e9d5d723a63e62aebc59d0b3e414a190c43921561d1419055d1801a)))) (q (q (ReplayFast.packedGroup 6 0x4ce1c080e501c604dc099813b026a211c03b8b4114b612ec99048138e9a0574527438181ca038c09b813b026a204c4238b41002a295419e8381026e04d407180e516820cd452b484794164cd4506481388ce450c07280e3026e04d40748a5514ae0ccc1c0cae5000e2c0a074cb4101cb038c09c8137027604d45128a0105be039499a8a3102624de4094854b0a5a14dc5198a2f102603a45138035145a0e041b98b07108e450c59f4847827204dc422847322922d12074c13901c604dc09a8a2501ca0b7c0948b2d26f204c42a58537102604ec500807501d206f451440e9827204dc4228135144a211c0c080e91455204e09b8139145e28dc09d8a01167a01ec51a81e10b5217045a640e5826e04e40718135144a0b7c11f81370272038c09d8a01026a28940278a29165a0394513818114562114423830721ea03a6074800481cb04dc09c813b01c6280403480e5060e2152072c1370272038c09a884b1449038e07280e31026037416f8aa89027204c071884b85be08fa409c85d102603940718b2d0616098ca7c884b01be4a62425c01b009e04e4194c1530652212c002485d9026039407182df02660adcb1c885586164e3c0cd485182de1cac3f548139682038a072c0e305be4d4c07182df027204ec07280691026006c408800501ba04b429b87d12119039607182df0266039403a88510522041c0944851965a038c07280752c5a00c416f81392c8e03740a98851000a06f41944851a262212e427818110a50ca6428818110a9054e42d885d0009039607182df165a04e4099813b163a006c50293ff140e0604b1e8a0881c704e407281350276280c0a98031147601d403488a51096212459680e3148206043a68a3c82a704ec09a813901ca280c0a98a3b056e46d20a9c135027203944258849114a2cb40a980e314821f44b244153831a0ca4596938f027604d409c80e51406212c42488a50266054c1598243147a06040718a40865304d409c80e5165a0ca440c8a3b11520ab41598a41147e060451e87d1147122a645280e5026a04e4425884901c62cb4072813502720ca440c8a3b0276280c0998a41030228f4121826104c628e451f4819856e066a194c13b026a04e40728a03165a079c0f08a3b147a060452088a5026a04e4072884b1092038a072c26501ca0c0c11f40e5965a229407283290206041456c813304ca090c04e809b0192024c2aa88b901e61044895805d00f51dbe0f2819a8653039404988bc85eb0b5411f424385ba52f2088c4110749039617a8013115e044412180e52c7e4a5c0a9424384ca499a072c1110ede0bd400a8013115e229409a80e506521b7c88f93bd0ae629d45428a8125f22bcc2c08a8e81cb46bc1328135236e0bfc15b88a711520394121881908220eaa507c1e70335206609a8a8b150a2a1c5468af515110446457826502211dbe45782650ede044608880cc8edf063417a8015002622bc8d78b2d026a054c50782ad10322a745508a9b03022a449b28a9f06761dba507c8af236d2066156818d02a604d440c8b1f14f120660c6815303022c7c09a8a7b14ee29fc9b2833b14fa1dbe1998ad5032a2c6a17ac8af235e0994452813b026a287c8db82ad05760acc50b9267026a04ec50a8a231032205c067854105ea28742f980e514421984507876f0d0103960728004941f150429e8661083a136a457c8a504ca46bc50c8a11165a04ec09a88af102e206407194ad142e1f440c08a12915f229413291af14322844083813300d2005403a80330aaa0a4416e8135165a2a4c5078265115e499c54a48af88660c6c19488ae942304ec09a8a11114e22a45458015006645240028a85150e039404b8a8d15120ca457a4a19914a46bc132813b026a00dc0188a1b102e287c06684c5098228641949149143a0c6c5808b3b08e60cfc59c48a5827604d44528a9715a62b645718069262e2842571ca9715a6042c56cc13501262d1c45e82b7006246d2569ca97027204ec09a8a032ca228ea555c2b32c612a5e4528139027604d454b80691406015c45e826501261f44a564a9795560994578810e917b04ec09a88171032001245cc18d026a004c00a815306522a5c45c88c3063622ec45e80049187230c4608004917322dc45c8004955704d409c8b2d2c7629040c08a3d05ba2aa60878aa7860e08fa549caa703022a4a54bcad3032a2c6254acaab03022a5a507ca9503022aa2457cae3000e2c02452d6532c9e283c009941b0136054c0498135168e2c4c4528ad9115d2c4e09a96532c9e283ca0d8093168e004c04d815304ca2cb400288ad114650340a4855516262c5c13d88b4a837593c9a982ff02192d1e45388a9000922d645988b50009090e21485e70485283e09a813b141e58ec50b4a0faca604ec09a8a112c9e2cb40c08a1327fe283c00f84c52836026c5a38a14aca7593c15b9651027604d440c8817021a024c002564f827204ec09a8a032c9e594615b8031021d593e09d81350272280c5968a3b2c7629040c08a3d05ba59360f081bcac970ab4145519f8062467ab24c18114792cd6019810e963b006c131963895e72c7457982051669591e16f8128ac5b0b7c06f8128a2af455c31d4a3994722c7e0a48b1e9693104401983a6968f054c56cc14915b12be618d8e0695b32be40038ad896830b7c9a94b3d882e) (q (ReplayFast.packedGroup 6 0xe741c1840b007546ee4fe89db0be2254a8dac5670abe0514112826b2c3946b6000897d01a622d2516c40d06de28b41d151918abe1034207858aa2f7000406480a4a2af23c4479857b11c128b6206830f0ac60f3c5168a23228544de4e38333133d13a6000812301de017407684e905ae446e157828c9d4326242d8891a9c1b00040a28e0c8dd705143754e9d84123a5a706ce05168a03c2375c6eb1c1933466688ea11d7e110c6654e0d828a3a748ad8e0ca1df464407e509584162db2827c4d9050225f280fcf5f041633aa7efd4d71eb533c66788f69087a33b27b7c02b1735397ea778f6e997b32f41028e3e9c9f1cc437f80d89757157c197803f17562f042218b709c8f05140f28e469c9b0514723c2ab033534ae009803a9a07340c102820b1fbd340e69582071a05391625787a384b21e8c2f791569c530ae4704c14503d20672687cd0f29ee348a686cd0d040a53fa686cd05040e34c25c2cd0d040e34f25a6c14505562a4401d81e703392d160009610968300ec0cf4b3f87e20dcc1df4b3b84160a0449f4b3983ba06fa599c00d195d2c9615580f0964706545ca4b1f8e9a24b258ec5670002157c30580a919c92c6e72f81f69633167c8564b17801a3562589cee9161b00346c94b0bab3e3e42583ce2709a638a2581d19127292c0600082a92c212bd67d6838f1f912bce199834895cb2e9413d8b9a95c725cc4dc865f150b05145518a851d9d2b66004811e95ab05ac3f04ad385fa2b3638580fc9553403c7b5827d1f592a8e5e28ba504fa2e6a54bca971c112a860088132953f295c7144a9d930e26142f689769537224c18d888c952f2e140ca8e2a952b241c01589a8952700940138902952305140cf4a8f8a261074250950d0f4d039628a83f101c92a360a2803b2b8600fa545c145151206547c2838f1ed52a26751838f1d692a1e5ca800d17012a160ca8f9895030514184830b044129fe6578ce50466342253ec25d0afa18e253dc1db00c9114603f84510d9d29e698185c294ef450c9dc8529061d29d607782ad051929b682782071d6929ae15d810c94c317942d0950486c310141b0832a94bf14bc195840514a12976a54843094b7178c22786ce94b30d7c00f4a579cb209f471c4a5594960e1401980a494a725744af80048d9f1b3c216498d880e104c9d1498b931626342b546cf8d9e5822121c6cf04852946367960088af1b3c22b4a4f8d9e4d62526c6cf2c51292e367962294831b3cb0b4a3f8d9e51f251ec6cf1c8d28ee367961e94731b3c5514a378d9e4dc251ac6cf2c7128ce367931894631b3ca524a2f8d9e4a2a516c6cf293928ae367932294531b3c5354a278d9e4e7222ac6cf08a9065e3678196944b1b3c9c64a238d9e4ce2510c6cf26b5287e367932a943b1b3c5864a1b8d9e47d2270c6cf09c1286636791ba942f1b3c8d64a158d9e44da509c6cf223528463678a6c8f431b3c3d0430f8d9e0c3a148c6cf0521283632f87f8941707ec8fb4a098bd210a2502c49104911b3e5028b0a86ef167c1bb414b832a1b3c0a54a078cbe17e23a0c1950e81045e8d88116940b00345914a03840e51a2500c59722f522f60ca90ee9173081484a48af8b3e061a454c0a503f610cc592445788ae0c3a452c26f028121e629c86ba90bb15bc2c84855897e47ca423c79f0199200e25f842c8f3f12ec260842c8f2f13047224755985a30d41da8c2a817f04d40568251273202fa375c28104fa380a2a2c57127c9150e18082ff0441150615a868a8a7b18b435b44dd84d6026c066434b8cda4eba17dc24d03e2083a17cc51d0cbe1a6c401868085df117c91c8460848f02740a041c3895e16043758064826704cc726901f202504ce099902b09b2393a099c4d509a6394a072c37309fe1e94071c79f09b90256072826510960394071809481d30ccc1a540e385ba4d4a04ac13701c604d4072813b1416004c52580e900e201bc0348a55165a15142a182fb05f2293c0998a5d0386025430794b904ca0d2c3b8872b02e2051c12382ff05aa283c52981811499025e19983c0812b02544048135026e038c59680e514aa04ec50580131496293c2a2854305f60be4177853d012e4f1c1a5409784ca1dc4395816f035e439cac18a60812b04d409b80e3165a03940748a550276282c0388013149604cc52e806f026e04d443b887904ca001404b8a590386025419ac60f0489070e2bc9126812b1e5c3b587270daa04dc09a887710f215142a1854105f60be40b8834d0c724f3452f92fd010a025403f844514a2081c5994133826e04d452785450a860bec17c857f026605bc0d785c90f961d54008834a826715fc394875529720d2a074c0e501c62cb42a282fb026e04ec09a813301d2282c52a8013167a292c52e857f0386295ca09936503ce293c52683350b971c9c3e285ca866b0bec17c816f02e206b40ca8acc838715fc09d8135026e282c2a28543066a2984170884718e241f452785a703c2070a423c2e104ca1f2c3aa834b0666296c3138246866b15fc2a2854305f616a42e487cb0eaa0cd41a54813a53e1a721c0c1e10b8104ce1c0933101ca038c09b813b026a282c52a801300ee01d452581330af215fc8938a5c826704dc071813501ca04ec5058013149601d452a8133102604dc09a8a4b0a8a150c17d82f902de1ca43aa83370695) (ReplayFast.packedGroup 6 0xc2c05984a70176030c37a87ed0a16143c471888d02b646dc48f806922611fb635f87a70bba1fb44d283f513651fb61f883fb13891d2642c895b12da258c4ae81390a160fc435f82a1094e569c3d244e98a22159c0008563060e0c0429485370a6a19cc1c2828d01e6043444c874910b224644ad888512da258c4b388b10a160a9c04382cf015e13a23a4c00101e61d243f6489980a644c23f6c85310fe24dc494892d11560a9c287808701660b2c274c0d32735083e010801b082a0c3c000830706160c0494f918f041e117c04280a301ea1fb446b891910a624dc35f82a11132450c29b83dd282622ac27482cb03a202fa44cc9370ace158c29385330a6219cc49688ab127619740568df48fdb03d494f85670002158c516852f0a4e14cc2988673070e0174146807b233e03cc44c8a6902b61fb2534cee91c2a24340c0897c9133051444c4a2d81ea4a7c2b38563028a450c29485370a6a0f74a0983cf0ce6467c01992c9051a1d2444cc8dd0eb259144b347498ac6159c33987490fdb23d447788a31c86237a3a4c15b1c2a27cc437823d13bd0836010801b082a0c3c125893d10ae236c4a9820d06de083c48b815b0422450c4a58535047a2552108c91712a6159c2b1852f0a4e14c42e189450ce625344aa85b10cba3d22107c4150ac60c2c1809131037e014c1a0853126bd083635f8857027224f4288832506aa113c4a184990a16252c05984a701861bd405d87a702b60fc41fd8917128a4ca44a740bb9aea360c2388d78805b193413982710042006c20a830f0c82192c2f585670002157c136826704960c1c18583010c164c6405387ed065e00b4034913101760844107820d127a245c46d888302b600c47748ef311f6060c0c090a6841b006c3a48859041a23723a4c7490eb6022c68a823519f51d6e426815b10a51d260a28e6d19b608147794211828a03d4866420f8042006c2f58563041e24f448b885711b6220c0ad8031021a3ba447d8181127e0a3406f866d115a17742de8955015a253c2d58d7e841f006c10888dd109a235c43d8139095a022c1648031018a235437986f7053a07243a482fd041e2bb411a8af6842305141068859108a214c0ad8031109e052465f843b1ce108360a28139095a022c06286f30dee1d24106829d09d21d640ad8cd903fe32fa106c211029213a40e5820d0eb323f4018888489d323e4018887e841b056c16493ca8177008c00080a7003605144b0894911d2219c4d489250272072c0ad82c90176224c018890702920a7458a875a81770a7c043850d02022bb48728758805b192c13982710042006c20a864d0abe099c13686410fda0cbc1b783310002029c18793190ace182c2f58563028a092c183830b0602465c0cd91b726da0f74a86914309d2013c2938531051619e4106873d005a252448388e90176274239ec87d110621ec44c80bb82923832016c509155a00b442b8a69095a02243e3402d955a00841a1801b00be00048fa8a2d0e7a02ec01688fd168e213c0568ca4945b142442688df114623bc25680d70f8d02ee8fa8145029232646658cc3017632d2106c55f065e570c7038967121a25344d7897d13a222640e88149005647d410647ed8002029c010801b082a0c3c98c85eb028a092c183830b0fda465c0cd91b7145a0c641aa95c3093245544e689611292241c43388930166021c0a48c98a2ab0514af49155110a21f44418895029247d40598c98abd3051442b884f10d647d40a48cd323da332a516c56306de1da41d247ed8042006c20a830f0bd6092c0118035006601a489895e914591cf62848aad0e7a1fb2556c29905460a7c55655e98002029c98c802106320d54ae184992bd224944b0894910ce2734449815b010e5802af4d5e910fe22144418895108a056c8fa96018166326aaf4c50922aa1fb642b884f23ea05243f655c391d221348aa887aab3f0c1c348550da28614cc02e550384f21494a81538f84c64e3aa82c1ed028a12ec137830f0b9a05faa81c27b04fa189608d86250d3553fe36181d90ead53de28f852513d553be2f882590c6d535e0a2809b0441529600894a50a5e003494c833f1b9552f62399062a94b003494c833d293b57a46e5541b80223f0a878c001044e0b5c53a4e67a646159c00085632836149c2998531293a06940e085bb03c61d340de82d70cf203cc7338e01209e354a733c5670ac619e400080f31cce4c8c7f8904f1c81399e2b385630cf24c8c119896712de255c87886631ccd5276a0d853100224c8c2b185c3294a31b462f8c93067a06bca4e54a58ac6506c29885c300224c8c0d68921077640ec7f5833d293b4a64122947d84662462a0dc0112286002463653ff8c4a439a9acc56700024d629f2c457223d4f1e2b38001089a10b29cec0091dd12a0654081450a8606fa9c7c2e104814e3625a929102594dc64b1833312b14d6e0ef81bca6b312f425b842ca6730cfc19e852f26630f24187532b8b3e4c8e7749321801a366294ccd832532549a98cc567000210b4293842ea53f159c000848d228614a421852999b32167c94c8d83028a35b40048bf914660d641af9143061e37b429980590f6601a4858950317054a666c1801106ba372a94bc3fd0a16018c34187f70dc54a2e0d681af28151fee3fd814ea473101401e51f5811a022c42251f38ac6))) (q (ReplayFast.packedGroup 6 0x22642c1845d0b7a08f442c896712de258c48c896912c219042d5841d1bc108f62b3862f028a08f40ad875b122e24ec4948641214d1cae2618407061d172613882732736569c187429f82b6245a108c237222d05be108816f2b860e44016827104da099c139830b0042130cb13830f224e0c1c1858301041e17240df829f10ae25144a789170b5a056c6bf80ad016622b4299894a853f083c0df81450e561cf414f815b1dd206c46138207186d1cf60a2873d1dd239ac607859903e24b0a39ec5670002158c0a2815b2c3a24c42d4893b0d4614c42958539051a0e1c496843101e63812395c7271cee3a641198d688e4f193c0b5906f040e3f72327c64f1e8908460b795c3005a0514138826d04ce09cc1858301127a257410880210986589c187820d12d2083c0df89190b5a3d1473b864f840e3bf2108c27304ce21644ae826d02de570c1c8802d028a09c4125830706160c0400d80210986589c187820d12d2083c0df8919042205ac2e485ad2ac23a1a2e4c30b0602083c0df85672bd2017429c862e841f158c35685ba841b0c2c893416f84e209cc0b781718b0600820b7c16f04e6099cae1864f26da19141c8802d04e209b491e830f0a2215e42b380010ac60514125830706160c041b481710b4e16fc2dd91310a6214ac29c86a7008201a421883870d160a340cd845d074a03cc053810d0e7a083c1068aad0c821afc2e585c9127a259c4ad8d6106e625722e5c1d903a2243a2e4d611279e23320b8c1bf0eb65874108815b126207641fa85c90b9605c22e4c15b122e0a7e0a2819d13e108460a2893d12d224640ec8c710f961f34385872b02e2052447e819b006a008c3ac895b053e021c286810082df15e41c8827104ce09cc125830b060208444ae80210b0625a40ec83f502de1c9c3e285c918e2169c0df891884234db4ae1864f061e19141c8802d0ace158c138826d04ce09cc183830b060200841b4835f0b06587ca3685310a4e57a424c85bb070e44c403d931908ca583c14586790d220844b148f352c5a58e649089c50b56272ab16cc5103e23a82b14c563070e270c65a8c50a8db0c3cb0f85670002158ca3681bf0b7614ac353838708620a3422e80f3014e385466f89d0a8db0c3cb0f8ee90ace00042b1805d0b7e01ecb14852b047a1384a36828d014600c419486411af90ca60008328847b000411e562980ba159c0008563070e10c422e80a719be26ec49288c32c4701343aa561f8ace00042b185330a7214b42dd8431037e08f622e80a719be219c4ee8925047a2732b0ec95d02b624823adc75b10b1585e2499142ac2304e43618001279e22fc45a83f50582438ab04c2950542261ab00c80d0e2e4e5aafac5b5037d45b68b6811eabd3158c18583010a6214cc2dd81bf00b9570e13982712b4f006c20a8020aa1b157c2e6858ea7cf303c8578c36a79701243aa50cd835e2462721c96925562092659c5630b9a16fa3d3c5630b9a16ea1c8c02d04e209b4133827311b632cc9cd86511c861e9c2a58a2507211e9e1388e4311ca32cc016939b0ca209cc426813904da236c13388dd0ac60514125830f0a2200842c188f10d860fd486688ed0e92129c73880c30c2e1bc437a88f70fde1e9c2958539070e23bc4518d6109a20b2c08d50cd91e2239442688dd0ac60514298853311ee16ec45185a9015a36a46bf82351ce1390e9cd8cb304da09c446d802d0abe099c1398e4321994e6e138827309860082721c551080e10242c78650996709b413888db04e600b4133864719664334205801a9967191c136827111b6099c46e802d000209cc183830126da008420a830f19661a8c29585390d160a3447788a311ea237c0798e429967191c9b6827304e2008420a830f11ca191413688db109a099c46e802d0ace00042b1814511ee18bc24985330a4e0dbc451838711de02b46b0837311c6567c19288f50ce6029c474865d011632ca6b0cdd71ac2081c6d0536d84e209cc00d43918af223942a583ef109a04e446e8563028a0c0447687490a36129c738861711ee1aec2d385cd0b7e23c491e91310d86105420680411036238c0ed93890f821f2c3c086e90f5a0efc1c88062a65308d48c7cd9f08e2368a8aac2351afd43361878567142257d442688dd028a0c3c50885370a5e23dc32088ed214f185c738cdad1ada081c6fe4e0d931e10544174d15828a0672571c90315c626da65ac967129a07c44be4b1586e64f9a57bc5310ce52bb625684b1132529a694f830e945b03446a249f191ae052447c47ed846608d4658474991ba02cc4764685920a0ccc48546418c82258c05688c48c8302bc05988b089d3222444a8333111d0e6604580871125083e000885910ae2184433886b1092054c422850523ea0b2c05c829901a24e6a106c96d12a621cc4f888d1130e227c28182cb015a0a640688087273500b6320864b0c9a17ac138826d04ce09cc125801b004210541878511005a17ec106820f06de0c64192844f08b612642748749073227a443988f50166129c05d80c302b61bc449b87ef2262013c02088d10596047a1ccc02100360c1c18582a1145a1fb443088630a160fc4534868507321dfc3fe4a69828a008c0cd91b7109e00ac4224a2d828a0c1c18589bf1356142c1f886850ffa1dfc1cc8023033646dc485802b11291fb609c824b060e) (q (ReplayFast.packedGroup 6 0x16b42bf902eadd3044c233864101722162b73c4b927915b9635e96e38a4a41ba752c6bf07f2142c3d2867d8fee19f24fcc13b09463a92420c9f923322102ab0d5610bb55b86293830eadbf130c1b756dd88ea08ec4b156db97fe309c5f1919d18515b665f68bf517c62fac1c88be4a4c711f493156d79e66399c82251078a52441ab6acdcb1bb20edc5fc4ba78c2e2e9c34f56d380223702b68c00d1b8152ce6aa86a11aa145e69fc84b322f203029d9cb8b0412081c5b353338c424d82847c72b067d1e5e13587969d7f01a4a834de3820600e252dc0592966016a36ec57314b500be36e908f005e0c8c07a93b29b730b8c9994db59d7e08247494acb99462b2c6584ca7994e32bc6dc843b1bc5329eb668ca7088636d2b67cd6b1ab6082464c56cd887a10e465043978a0a0e5a34fc6170d3d5b2e0288130958f5b2c55f829d158d5b2e15282a1155d4a8e2a492a29d4b10043d24c6d8666011c6364acb88e2329a539c3b71d490e5e1fc839694e31474b5e4a6f94e629bc283850914e129be5398a6f0a1e2b2a539c5050a161434539439786360e5ab64c2870ce95b1e078812cad8b0c4c18a805107c95b0e2fd845cad8307bc00f56bf840a082c6d556bd8d7a44f22fec2b50bf95aee35e96b9826a41bab5bc9170db70b3c36d56b5810e02244a4567783da05faa79c7ed193d497612289a3132625044ac885f132a022c0598617196117562b1935f0ba9443e18d8505095941be1fc8505221d416e35e925c9f1f131c13986568f7709c40ac817e8eff141425487a90efe1eea72fc1af03662f922fac7ab0be934a68378d29087a416a678ccf11cbe3e3a680cd011a1210e467d4ccb9996349c1038d008d3f0b3434f4ba7acee120a5c5cb8b29e62e9a975c6bd058e4bacb1b56b38d7a147430b913c8bfb09b42fe8222ad630b4c34d4b03960603fa95bc38309ca1caa900c54b0aa212523eac20b240205ac95b87d486770f2c1a7833aad5f0e6c18756ad8a5214b402e562b889e58aab55c3c3243156f6316862b05b656f2b54c103014555d6246830ea34b074c8d253f58eee1bf4aba531780764c5c01e44ad895a4fd2b53c407082a0162b52d11f27c6103c22a56a3878e0e0ab50c53700aa518ab4fc5e908a15a76867839f0ab20e0a57fc00f15fd59f62718666a6630f6c9985349849259f419e41a1a6920682b4dc487061d5a6629384f8a5e7167497950e98bd20c5c874569789ae13647c1510d8aa24432b4ac52d09ed4cde2cb9336ad2707740ce530d8a5a4a4a7ebc431085a450c9dc852926ea0c3a7d8c2051fae10ec7d84751852a07c498687510505201626284c10aa220141d2569184a202cc060568f81a603f2b46c1d30a1e4692b28c2d7143d28c6ade86c507d659442458a3094730aa451c568b8ebe1e6424056898a525a1e202830ead0b130c32a56838a5e29421b0c56f28821b7c5e884b50a5e0d8418755df897e577ab40c0111ef15046a089218acff0bfc18481bc94c3298470a51c38bc2193422c91c2acfb14bcb3a567b8bce10b4244830e8fb3045423987d8acf30c44002855f26ea447a859c207032a42ca7dfc26104820bfc111432d9f7e00843cb832cacef1e6c40456758656447c2028456ace7008400d841506dd050e0a180a6ace303bc99780f0acdf0c241858222829709f40a5566d9bb212446df566b88a64a42b34d29b0149599e525842eaccb12ec052566380e20162b30d14327722842b2fc5e308a610b2aa3c2e72a8d51b628e946ca14f1474853565d8f7e0b1428f80af0de21fbc08d47058112142438280fca5bf1a2c2a082bb015146968d2802525bd596e35085a10b794a2635f82c52511596601e810eacaf10049c9409787e6025ab0fc5f12c3d49d6028937890a315f44288a7c8db7149402685b10db51ce68738739036d45b6638804d059e45b286dc3f524e90f061fa85ad18e2436c1e0520f8a2e0b34309869b241e18e207fc50f054e03fab2ac2cb0a46047ab29c3550679594629483e884231fb41088c9aac9f0b9435b4e519c32004472856499e32591e0068dc4ac8b12dc1875451862e000c1889451015158fe18b83152c7b14ac279563b880212c412b8087230146669c491990fe558b62ae858f0b16077c1388290a203178c2299100ac531af42d583fb22794ab609b850f255a1eba887c4a90636443ab13c5830d911b2e15d8b34870307bc1c0436586ca1b2ab0fc2590c7558462fd8658abd3009c88e55c38c860c3aab0c649061d53be162811ca8db184434d539b8bf61952936d26d0dbe0eaa9c9c045039a01929b6c0ad25870944061523d895653ba915c1fb0c6210cc2f88607063602346894349a7021dac1a442eb85da0bac9c95121a3b20adc01d51178656007cafe8b48a1bb131c1398654a14f185c34d4e9987f6171a04bc51b012d358630f920a94f71b0c16385a90cbe148492e47f3880629ea3e6cea91ef206545d847c58a2602bc08c478b89760c3a3acc40522411cf605780c28ccf179c24784308ccb30bcafb8ee48ca306cc0d78c4e8c3b0aa416b82908b93428c3c687f303ee108c2f9866487230ed40d790d6847b187493e416f89a6167c13e922b08461e2c84490dd0cce062a016c5c90a9200b4133816f0a6a159c297862f0ca20004294843104e614dc1c8856304e209b400d802106d2) (ReplayFast.packedGroup 6 0x44cc07681190e8607d40fd8187169e334c8fc8ed70c120044757833f0e56450a5a7c14503f6158c2b386790002029c0088eaf03f30cfc2628a76830f53dc2b185670cf2132c08c874303f20b140fa829503f61cc499580010abe07f410282071a66040c0c3961b14ee108e0089034830f04d45a78bc9032a061c00481a7242a3b0a08cc78f084a108c006800900221284b258118968709547a047338002159c2169045265600042b3842d1e66132c008873320512cde2b185670cf213c42238255165238740068d52965309ec588c24512ad111e12a932284b30304a7b82550ace158c32d8447162219d4573896f12c65ac4404880d101e442436a87172646255c59496e90f2e24f414a82d30d7a04d413d939700820964125826f2262477c0d4970884b31e5c49e84c100020514933939b013a25ac07684a504b2382c10386369653540c6cc4b11888e030412a83938cb609144b180b7072518960fe81ff20b50e4ea7b824512de5ac4406871705a6360c6cc8625023e033c02081ad07262462223c0c104aa111c4f580b91be52bfe0508224888f53dc32d96b1100e43942238433028a02b405c823310d639ec3cb894b040a081c0ff82111e96114c22d809d2b6e3c4444a919d218e143407e4447a9ee5ac4406871705962b646c1439385ae59fc14540c184aa196c46288d3048a22c416690a710121bd406088490c82129c96142c785520882060c25511a60304460839315fe231432d824511620b34853880f0c2e1af42b38563028a13043cb88ad049a111c11982c71dd239ec5948f1d03fe29dc8ef8673038e063c157923a888f0914458824d028a2c446c18d6d03fe477c6cc81a7031e059c45588a7114609bcb2842c7918a09144588617028a08cc2398e7b088e0814103821108a60b1a57fc277118a196c12288b1059a429c40686170d7a14740008b371b5a3d84320884909821e547e1847308da111c942933b246a13847208fcf099619bc1f790d928ea23423cacf012772450c18794a5079e3f3a1c9c8c50cb6234c12a824511620b34853880f0c2e030446086bd0ace00042b181450cea22d41c9864110921e5c4568295049a07c459b8f011ec23a6c8ef818f02ce229c4518e29002623340ed88168727000445a8245116205146d68d9903e209ec4568d530c02089405080ec8183234c46282550ace0004219842d07260304464841d048a111e46288b10c2e3f6479982331bc90e4e46988c504aa159c2b1865b0cea23441c9802d2dde22c41668617214e201c40487f70dea111c2f585f3292e22b2223d6ef1162234425084330ace157c0a282c70c160aa49ca822110ee021404d969110910e4e4688433118a159c2af8603119e17b430882c79fda3d2c1228dfd046622c2060c0010ace10cc21688c50942234c35e851d04aa196c33788b5058e2bfc467861128da201c404880d21ca1e5436a86f5247a22b41c98849048a19049bd825f1bca10f40604393856a10cc0a291b504d6021404d822310ee17ac09b82990a121eb4080844707de008c1c98319075622ea57fc8d3118a095457f8617048a22c257fc1450bfa22b4000866f116a159c219842d118a095457388b103e236b47ec864108e621247e18af3a8823e3a573c25504892b761e283c70381095688a802d0ace18bc5789115005a159c31782f5222a3b3456e83c104aa158c2b386790a520c3c88a872b15ce18ba574c4a12e0e2652573c40b005a0514a068adf82fe007a56ec63f0d211dc62638020878318f43484255a22a00b42b3862f0ac6095417a867884ab450c0a291151d9a17f42b3862f0c1e00042b1865b0cde5c3415f82ff06060b742e1805d04aa22d446288d3117e22b4455851d0d3616c4405876d0782228c0e592eb16862bfc57381ad164d0f06016814502fe15e42c28c71119909562b185c3005a0514a7b825502fe15e42c48585255e0f04b588809101620343b5876d0e2e1dc4490898f138a0ffca0147718ee224a448e84a307e603a23b8d71118e226021e0d4f713d6272c49d89a313f601341e04255a9ee04d42b185c3028a17f4b8789eb1312272c4aa88f712760a5412a81cb009a2b74b1b91df05fa1fbc3b886e929de047c06780d1015e228443a8a6b021e027401189dd00c2210c00a86cb13462bcc4dc4add828a2b6c56f8add15d20524841570f826a051435e96b1101a442438b970f2e1201342d89711183e30d462d893f11be07fc0b381fd0ead5c2648b88d72e1207640e889311c5223e2b88c04d0b6253bc625827b18b55c3e4ba894511ca24840e59636ae1b445401685672e1708fc3175709923658dc46b564b890a1e6c3894ecda22a00b42b3862f0ac60bd433a4e9d81ce592a3bac4a306660fcc3ba875e8c4b53dc16986249a1b05146868ccd1d3a3b32b1cc40b003d4abeb1c92af0b6216b44fd542fa85e30f2b82c5cd2e09525e0a29496ae0f12a425189ccae0b596c9d181bd0a525c0e1e6830ea35b142c286889e81ab46b406a80d111915c063b693eaadff26dc481968d11195bf636186c113e94e962b183eb274a0712b7dc2e505ae19d2b7cd31909315bdeb6d8c2eadeb14b416c80eb025d5606298958099bb003c66e56f382b616b461a56f1828a00d450743c186660f02b77c2d504815b66a3996d8addb0b9c02e56eb913613a4444887f111e))))) (q (q (q (ReplayFast.packedGroup 6 0x137404e860a89b73ba408c88c5016e0b6c33889df0cfa19b44f485670abe17ac22289630c8208cc11d886b1c423d84143862d0d4600b426392f905220c3c1b5817b0ba6163a222c245281a188451c81a793ca17bc4a54119918a02dc16d867113be19f428c866d13d214040008567086209dc0a2865b034e363c6c38d591a8603bc22285eb023111164f485670abe05146cb844512c609143109614888b0b2c22241a7918a02dc16d867113be19f433689e909b6069c4b185eb0c4919f606780d305160ab444a462585961464280865b0889069e05b88c509b6258c0d3866d13d219c416d8001028a36ac312894b292e0aa4112802d0516279407785ed01422732312c1451ab636ac00086711ae219b44f482770ac607ecb5f85ef193e279442a802d0caa290435095c520fe36a226dc67113be19b44f4850105b604d42b3855f0cb60914a06823f0c421a8451c81bf049627944a58605125217bc15082cf0c4a36020d3c2cb045219c44ef866d13d21404000856708620b6c09a81450cb60d4c6be822b034e136c4a58e7105421a8431282070be6358c6b4956d0841189635f86811bee20040d791df1252071c0df44db8ace0514a4b8225005a09ac13480850c5a279443588ed1ada05ac8bc41a78a3227a428085eb034e252c154828b019e111608d867d0e21069e2f589e90d7e04d42b3855f03f60a843028681005a1fd440087ef23be047c0e381a700820956148967f1251046610390ab12961d0ca4b878f005a10842f689e4816f095408c8a77016e09144b1823706a708d46be40b784aa091405b41f3931218444c240c1abca1d5a05bca77023202dc7748235018209542b380010ac62d3c5a1802d06a612fc32a939b0bfe19d4339893d0e960ec40f992852cbe211ca4296e910b222140438c9c876311c423a8d8a86a7159c000842d12c207cc2388475083a362c3a5896683e7363c23e96e915e63dd205bca7702320304a7b82550ace00041228b4f168602dc1a982d30c2e07cc0fd8cd30bd60ec433785fb0862259c4b084a1083a13f426d8793088a021404592fd10b1136e32d91090f3a1a7426d87011e590ec61228b4f16860d4c30b81f303f6334c2f5802d29ee159c2af85630cb619cc305896d0e9612fc150862507620334a4696e910b222149ca9153261d0ec62f580012cbe0ec2312c7110fee19fa1d8c4330996185c16982450cb618943fa87f722121a742cc90c1076211bc2358dc08c4b09149ca8885013a5ba456c80ba8763021430b82d30d7a04d432d88070de61a741d887a50a1e221404e885904ae1efa1d8c3ef061e14a44ae92630762047a0f9c61705a609dc5a78b43005a53dc2b380010ac6051432d893d03e6525c2fe85ff0e7e17ac339896d085a2584844874b0c4a201c388869d0b32552408f847524c51896283867c86a709145a78b43005a159c0008563028a25bc11a823706a62554a4b85fd0bfe19cc216874b01750d4e0a28d57005a159c000856303f6081410382111b02597c42a80bb0cae2bcc3a58353014e5b0c33940b7823209541228b4f168629dc2b38563028a19d42fe80b712de26240f88954816f046412a8245169e2d0c2b185670cf21d2c0a286750bfa00b453b80c129ee04d4000865b0d7a0b4c30b8957127a09ec3128cd30bd617ec21689611c96195c70592fd010a02a405b869d0b4e07047668041038e077c08e88dd0fde58da05bc80d0e2e02dc08d4ecd83823b34b53801522560162766c55f12b241bc4ad968924660164009858e9c1709144b0893d00025ba442c80a71c15392e122893d0002131c42a96e910b2382e0458aca99a700b412285670002157c86e86552d0a5ba442a84bf223e10b465389608c4b09142b181451232060447e8e290b7a25a40e785ab0c4a3c3a663c985030224d20c2c185040a081c68f4185830a331a573c145199636d40a28205199529de08c8a7719a62b9a699c9550c222542669c47d2bc52b9e53b8119018209541228ae7169e2d0c57996e91b4d2d3e308861512dd2d0e4ff861712d52b9e12285670002367c3ca84752dd225bc7dc8611085a25ac3cb8f8f21ba392c97e4a7782320954a7389eb048a258c309879513ca0cfc01694410d911e566cf823b1de91d2e19f84c314ed1cce04285eb0bf617fc04e89e91296225412682a10e964e52236d283184d096613494968233030412a81191b5a02d412c4393882e16ea12cc11904aa2b9c6d680c112c65ba412c8e41250a3f642398fc3067e13143ca425984aa030408c8ae7000236b412c865b12de258cb748567019e045462f8393110a034c4b3866f03f225b47e1850f08e611b485e8fd907de1e7c2704393855a043c14582d722a109664b196e90ace00042b186750cf2255c0fc8fc308e63f64942842d1c820344442809d14d50466060825502320e4c0608255016a111c6c185630022372c3b495ac8233096406094f704aa196c08c873324e22ca46cc8d8304f625ec4c4897709425ac4404879b090b00442424b37a94a3762594c0b90466573c4bd473384aa00042b38259018204642b1867901da13c4399897b0172111a399c1f1088e02b405c886b1296026c97e91b4888f376494c8d83030f0cfca934119966e0954828825504b2158c2b38679088e2cdc399800109960304a7b85690abe05145948b43294a) (q (ReplayFast.packedGroup 6 0x1744ae804d15312b662b3862d023229dc00080b70abe05146b68d5b1aca08d4458885912d6237428f84a704be1cf431986f11ad61fbc56a81eb002e05fc19f826923da18146b1866b24692b564588825270a2464172929d03be01640de41698ace28b4316811914ee02dc0a281650036008456681691ada356c6ac8d65046a25ac2be896903de4dac2d985b5123201740d68be082d3059453b80210ace18b40a2816b02d237b46d28235116221644b584a70e7a1bdc3f4863b0bd6081c49e822515b20d749ac8ad51b852b660b285670abe5984b398dc308a22b562388ddc959b000408c80b7159a598418780bb0a5648d2566c35d26b202ea53bd6e90c822122516c119016e0b84516830b049600b4131826104ca091430786a30d420c3c0df8a7726b2008253bc55f14ee0db42c84a778ace00042af81450bb629dc0108367097a029c3048acd15022b5466f8cf1035e34a40b58cd095ab23040578866959b157c2b38609028a329c4a489d713aa5b3c2be8d02950322ac057885294ef0514451884d11ae02bc53b8d591ad206bc6ab4a77909a236c47985670002157c53b9157097a029c30488e92d7e17c46574a779b4a08148bc4a2dab0602da400c55f0b22104c93c47a580e6015a33ec1ad03623ce21d0c67d0742309a33ec1ad03623bf2212c4251dd106a60d481be84ab01040d881a7838224a208cc8c5016e09540d386a5047e258c05a8118888f01c402b44259eba30f21d0c1af18b506a603c81c103be5a9c00f411984aa02dc0d386a5047e258c35088c5023225ec16281450352361c6ad8d711b5206bc49481bf1672077c0f081e3121623b441a89e30326093c0b590e08353159c0d38255016e1a9411f862d12c604644bd88c5028a196c0f8894b0bfa27a40d4827b01a23ba444a822b074106a60a28567034e095405b86a5047e18b408c897b12c607c44a585fd13d22314000865b03523ba46a1822b074203b20d4c11912f605142b381a704aa02dc352823f0c5a258c0f8894b0bfa27a414d86bf0ac619dc3a586a1118a0b1409a80010cb606a411583a101da2254a59850f035e24a40df8a81038e021456943a1826a0514159822104460a4405085eb038e273428392888353132c6a08d751afe4a1427885991af235dc21283b52449069e12a811912f6231409a80b70002051432d824512c606a44f281a70cd627a41d0867d03e2252c3c9827b088a03b427882b329ae0884111886b020602842f58251139a111c283819f046a4a24485818f1aad1e4e7748733846a366233ec65b023206a44f280b7034e19ac1d0874b2bc6367a1d0c97b13d20a6c1228963118a159c2af80ad10d6437426392fd0bd602141d08733139a182c28384dd0d0222543ff80d115990e86462824512c602b4435897b000208cc11b81f1165238744a584dd01d9069e122896312f6231400089df01e6069c3c9867c835309144b18255023225ec46280b700020e840d4866b13be03cc0d3879381ae56e20d4c631048a258c4bd85670abe27a43c9894b0c0a07c42f781a88f2727a4462824512c602b4435863112f6159c000855f0f2e1cfc4e6860301da22542f680d12b7238fa1d0c63104aa04644bd88c5016e000433e866b0f260e8439f80ed145a22521d0c9e90c62159c2af83a112951e4e122896312f6231400081f112961cfc076889501a2111239fc5670abe0514159822122ca088a33ec24512c625ec462800113be03cc0d380d7088b350411a8d5284ab231408c897b058a02dc0a2830106160c1c01689e504aa21ac222894b04c209a432088ed09b6533c14c8297112a242c0cd80310035136e0e581d9125257d44f1444584aa21ac01689e50d820c2c18088c5023225ec16280b7052a111412282630c1e1a8447681bf1252072c8a385790afa16044f1934b132911160fd825510d600b44f2811912f602dc2b3855f12c6190431681f1034e19ac4f483a18c0a314a12ac02d13ca04644bd80b70ace157c132826b12c618b44a581f1034e19ac4f486050bde36ac0d4ceff04763fb20d3c97b118a00044ef80f301ae39046a2823b1c21046605b866d13d204640d484450c8221ac12a802d04d6069a12ac119016e19b44f481a9088a190443585eb118a0b6c33889df0cfa00042b38431028a525c4a585f30bde27344f284bf08ba499c97c90dd22c6027435180ef061e1bec1d08a97121506a626d8119118a02dc16d867113be19f428c866d13d2140432d825513ca00b411f89630c820b2c435873f12960a8412681a88e7f000415494d70c4b03bc145425589b6046446280b705b619c44ef867d0a3219b44f485010cb618944b186410596094c435873f03520a4c15082a71296535c44a41a98d7e04d434087f510021fbc8ef811d038e01040d482548e7f1afc09a826b04de252c47682a10d021fd440087ef23be04740e581d1008224a4a02890a8c4b19b44f486bf05b604d4122940d047e098c30786a1147206fc125826511da252c494886b05420b3c0e5914526f5136e08c88c5016e0b6c33889df0cfa19b44f485010ace157c0a2865b1dd2136c31289e50e22258ca06823f04c628e4125826511da252c302886b05423a242598ad48e233ba42b38229046608ec3168f608c4b3ba42b380010abe00b411f89630c8208cc4358e211ebe131c97e80ef0ba7) (ReplayFast.packedGroup 6 0x15ec0ef8f3b10a3321c7ca81ad12311aae355855f1162233c45b825310a2162c466857b18463cea428c3ef028a1024b3b88bf0af20ccc30647eb848a200461e87eb1162233c12984a518ca22ac0ad81cb10a23cec4668581082622da632c25305ca07040de85b5038e23342be8851184708cc7f047eb900202e44b584a518461fac48c82e5038206f494e85a70b6a07844ae8969104a314e2be804723311fae12e854b034a072c3f5829318a61aec181936b12d215f44288c87035a3e52629c5630d520a442e880790b7e101c00f47eb83960b3c12e86c1026a0fbc3ae91df0dae1fac9c98a7d104a105c4b44c23828a0c2c183826b2262246449e8d1511fa052473d8c23035a3a2a516c1690a9628b405b4c3d91ba02e44514a2d888e0b9451683cd2cc5309e1628169277252740b480b70ace1f2635287c897df36646c181ad17f128b62b386bb037e503431647c98c5a1e8e11f879584c60994ad346ff8a0613fc44646ab894a128c4cf4477add621ea237c57b0f4511ae35f8951129222b44a085ed2d710d9628f851b117d0b16307816927720fbc08c80b70ace0004122836508364a1499d9235085a132c3358671058a29dc23e847b08de11ac23b87951c6a22c44ab80d1110911de32d823712da1afc956888488d70274086830724cd0b1630783ef0cb60b143558ee91aea35dc6a08afd1ae211ac23b859f0aae09ec37f8987255a0362355c2351b4d0b1612288b112ae0b144ae929d08162464412805709030114a3942c591620b142409473009a1f22240c8b10a3e0104b53811f12b21c4c25183330f3612021b2c60f048a05a49dc8119016e051405d87dd116200341b2847107621aac4ae8a2d00b201b43e6819f11f928b65f581ad0f93011c48c882505ca5932355c245253a102c48c8057035a2faa1b2c0bb048a363c6e0836512b20ccc4ae929d0816246402b81ad17dd0d9645896a7082a101c5f78825008e25720b4c119016e159c0008a2d02d21f2419f8365098e1e7c31680bb0d460034353c56700021e7c05d87dd0abe130488f84c72da625842b3855f08e210746d88967087219ac3018dc88d47159c263862d00021e7c19f80bb0abe130488f8145001a36b46b68de51b76032456591b5087608144a444cd8c1203248da40bb8176309c78e84731e650d963e4833f0002046405b85670ac60c3c50886a30a561aac353843114821f1402e84cd01760d94613c47508fa3c5a1b2c3652dad133605b8a11061e1aac35387c500ba158c2958a410002159c21886a30f920cfc08c84cd166e5294b6b8473203913360008567016e0c3c295843114221f2419f8a2d02321f7445884cd12b91f7611a823b231d133605b8a11061e1aac35387c500ba158c2958a410002159c21887c9067e28b408c8c51046a256448c84cd06660134b6e8c648f9305a45168119016e158c2628a992cc20c3c50886a30a561aac3538a410f8a01743e488b112ba24640268755099a1f74b6e847d18c91f76a528c768f930d6c05c88bf18a208cc11b95b706cb11cc78e435b81764ca456a4169816e05a41b2833f06b659821b2c0b7145a05a439e811914ee1f2461387c906ca157c0b487dd0b1602dc516873d023229dc0008cd3187a02ec6298d7499a70d942af81690fba162c05b8a2d0e7a046453b80011b5a367c8c78c53a26e4cec2d9928c987b08d43c98dcb226e4a742d98935035e37e2613c61529391f261b281690af204645168a77000202dc2b3814510b225ac6139235085a19ac270896d08964f1c112893d2d9e17bcb5f87c8984f28b442c836512d6097c08c84a71162147c3ee895902d2157c2c8858b02ca02dc39e857914ee02ec2668549184e257494e85b312320fac1678041023e4fcc3894c27828a0ccc6cf8d5f140622e43e444cd861e284426647dd816e05a43ee852b0c312c162f687e095f736ac11a8dfc8fbb04645168a77016e05a439e8a990ac61f741b68a408fbb02ec56a918f046a1f741b68a1095ab4a646ec4acd9bca08d46d147dd8176133430cc36d061d13364ae88b10d561a9c3e2891900ba013472f8bf486cb02dc51681690e7a15e408c8a7700021a4c2b385630c6200b41b29661061e2844288852b0d561a9c2188a4101762cdc8c78235116218644ae89670fba21643a284cd12b2589c4b4916d12321f160df81c103c20162266c13507e6128c1998b051b82362c6df8009216e133495c87c486cb00b42b38001028a130c25f83650c920cfc21681431596089465389492d7e5b3a39ec5670d46570c3164169816e05a4016873d0d460c3c3eac4c3030d1cf601686c9030f051496b41698ace28b4316811914ee000405b81450cb605a47748afb1b0635c46ab8acd067e02ec6ba9285267648d423584771a8235dc265866b0ce209ec2cf9099130e520c752897082d3159c516862d023229dc0b481870ace28b4316811914ee05a405b8ad92a4d05a60b48567145a18b408c8a77016e1f5454c8ad9231e08d4458885912d6237428f84a704be1cf400b91b115a92b661ae96609533000491a935909c11f56516816915b2046453b8001016e159c2af8145067e008400e81eb02fe09a454c8d9f1b4a11c46d19235085a19ac27084330c0a4f1c6d587d5193d2a6611a88b110b225ac4ac893d040a081c3e4857b12d258d42da85b31232))) (q (ReplayFast.packedGroup 6 0x1ff43ff874f0eda1c2c142879901fe2a4c0c8881c8f33226c9c488148ebb158c2058113009e16fa3a8c001069619ac0784747828a20fc4db8231122506a601481a885f722140b4896c85070b0417d81f10e8e1d3c14146f9930e25cc443930b11fd1aae4a9894311f64c2c441448392ba27144ba894504731b0c160875081b702dc06d9378846300a43e681a9978611c45dc41138ac6102cb2685be81b7154432b81a9016e0b9c120854b0a9e169c9dc8113028a01041e6827902fe0a4414984db034a45fc0278877102e5bf4584848312d627d441e80db233204ec0ec824f0ac615fc4cf840d07065c043ae82c1046208e477492b31ded036e4e38563233215fc4cf840d070626d43558ee91e023c9c70e859f06e609ec0c590f301b51aae09d81d9049e05140b58e9b0fe608bc9e9448387de1be424186ab13891be612e8825107618542be81d916963cec8b08fe089070fbc241840d0df21aac4ce46f983ae0ccc0e144838ac60e0c24186ab1365120e09d851b094a152c1f7865b164227bc33584f50836120c30a89690df225b2241c4a527aa120c285879913ee1f7c53e49ef8d5627ba584d6fd07de196c46e88f311ca23c440d84a50c2a146c09d8b09081a238c37c88f5164219ac4774b21967e13fc9064b0991c2455c199903090ef01042a8865727724a14a6e8817017621dc46e835b0fba455c6f648778aa231c4ad3801f019a103456a835b020a44844ad8471104a22140138b7e902f279447689e3106a1aae2be919889b70f342b1805b082e16fa13cc3cd09b506a62a580b70a9e0b9c9dc8551025a4de41e681a90cae09e414884db837201cc02d4279816e4a1406782e70482051432d830905260a1c0bf827912c625ec4f288ed04a60b0436084db08f208ec11b82831642482223cd4d5028a08cc74d816b1fc109e60a280bb08f24c8c760847b046625ac4ab88dd0d82129412e827902d6059c31c8b09228911ee7e184731fb111e60a296dd08fa1f74753902102d623720d4c3cd008202dc2a5812d250a09042d393b90aa2196c2bc85cd1966013c0dc8291043a19542f58a1b0d0e038416280bb03521f7423e847b12d220944ae81db21b50b164f1883513d24e2444a87c30fee4e5210ec5cd0abe0dac2c541a9a77228642e680cf0b4e154405b865b0caa286c34380e106d604662f582930af2007497e8085043a04640b489f7233220fa0b4d3950a1e43ba08cc8871106221427481f11f8502de2af80b7023205a42a893b9058a1aac01681a9048a195c32a949d14ee4bf4632836b0b1e004c0bd847905ca4a741b24479810a0fbc2b3855f028a196c22384790d5232cc148840505261a1c10e860b013a00ec0cf8bf1102e234443b968d114d2fc609a851f017225a44ac895b12da128c37c4481923202e4455436583be598c0de41a98d5600b40b493b9023202dc35286a10c42308c63281a906ca12045f5c1df037d12062058407080a0fbc00085630cb6111c0e293b72ade19ac3388481116a369caf38d4e89032fc42408c6d17d6246a636c51f026a51cc022891d123e24dc251829b0df112064c0848112612fc628f8135105a20ac41f882709460a6c41d86f98a161b0c9ed43658f8a111c1b288bf1242271436181cf0df220bc5f5c04517c72f945f181af17e91be64ae8921059204d402f81eb1c1a0a4425180130526218c9b6825127310d963e2844707de05141b28477082a07ac0bf8291002615e41498beb009a246448e8853094603a437c936c97d722c445588cd10920b240e785ad02720944871447798ee22ac024881686cb158c5f58be317ea0ccc1da8e5f17da24742068382835305a49dc86ab016e1a943508621184631942b181450352111c1b2801f080e10341b58c6d07061fac63884770eea31dc5f0816b17e131de0268047103d1dd66bb83b717c511de41789212c3a01145f143658d5605a408c93b9016e1a843108c230d4a3194ad392fd010a06a4223802d058a15442b3855f028a1054208840b00f201dc2c7836505221964343821d0bd6182c0cf809d057a11dc33881370eea1fac638960318ee0ccc342961d0292355a63bc9991342034c8a74c71828a35d46af816b1b851dd647088f111ca238c36191ad0ee931b60e088a3103623c447288d70b5a011c5fa4c27805a05146134c65882e00b40a287c9235659da611c0b70d56188435086a5005a05a49dc8119028a29dc0d48447184600640098479184f1614b3b4479984e22ac45b8817119a128c23c88bf0b5a0ccc0248c6a88f31b0c0e6813b07de00042b1865b080a071445d93b70cd619c446888b50a160a6c34187fd0ffe1b5c3b687ad00ca3a6423c83e6984f0fbc2b181350a3e02e448c896912b2209436184a3008a595c37086d70f021ea4613895d080a07144ad93b70a1619ac4b64c278b5a025a611c44707de30f43e487eb017224644b48c23003e256420584a30afe2574074915d18e1308e2b18145082a101c206882512ba0e0c02285ad23321d54516c16b183d1fae2b188b11156056c3f58415080e103440b88bf07064f2a3f5c8cd1dd2157c45b858f0afe19f461847c9882e104c00f46ab82d202dc2b387c9145a309c16281692772046405b824514ee1fac137801900261aac05c8959104a308c2048c6d12b9308e4ac896b0abe05142c5896902fe) (q (ReplayFast.packedGroup 6 0x33c9858905009223e23e5c1450076067c41689a5111a4ec454987958f9a1d1e5da83b5177d01962b385630cee153c06d86a1277202dc0a2865b0e8e1014205803b033e1e54020805500ca1f2c4168973111a247c9d88a9303022e6a3e5c1450076067c3e087cb10fa299c44f80290f851f2e0a2819f15261ebc489898715ca2a5a3d7c145033e2a4c8d682a70f8623fc57287ae8f87074c94b47c1828a067c40f8827102a20740c08f6e80cb02dc3a393b901b61a842b385630cee1e5402081450816101401d819f0c5a153c17383ef0cb6033cb1c801d25fa02143cc8065107e2054985881c80cb46b4016855107de05143e0817f0cb2071c2f580650dc61fdc872930514ce1a0444f47c1a35a15e40bd829105261ebc01491a52556226a3d7c90f10fa1ea654992e08f335bfc4164795a6ce13c40e24747816e1d1c3aec07126f11d1e05b93b905ce036c35086e98dd203fa074c4a301d1019e03381db039a24c2385c14510fa13a43e646e9837e070459c81df00d60bca33fc14513d2244c08c89a08a9f036c35080b705ce102420b81a901fd0d2e0f687c885e7051447688d511ca046447041a983c606fa07fc05b26f1036e05b82e70a96153c06d81a901fe104c37c87c881ff02dc07f804126f103fe06d802d01fe0c1c185814505e6067448842f381b600b407f89f505e602dc173854b0a9e06a42d381c3136a0d2c2069389133e1be483e9156838700a4a0540ff85e604ec06d802d2dfa02dc173854b0a9e06a4183830b07de00040a281c30f961db4374870b07121d3c02083cd0f2a03fc2529285246a19ac0ce803d021e46b43cc40ff81b60bcc0e187cb0dd21c2c3a780410f2a152c05b854f079a0e243b6802d2dfa0b9c0d480ff060e0c2c9dc855107de1d743a38023007a45cc0c6867e8e8f0e2409d814503361a443a3850b0f331ea428d8905138a00a48b94795860e0c2c0a289e322e6008c014819b12151d760a284a5096612ac4f1886b139a45cc2308023004e00a404e819b10f91d3e9bc80b68e17070c17980db016e0b9c2a5854f03520c1c185814506961c2c0ce89028e171f2c37487c10f02169c1f78563080a10342df913100821c2c37c874f11d91c2e0eb806486971f0c3fb87cb0dd20bcc05b82e70a96153c0d480ff01b60c1c9dc83ef0ac6196c0e9834b080a10342df91310082018c01180250e151d3e472809711c11c2e05b85670ac6051434887cd09d2043c9e1868381be19da1a5c18d007a1a444db82a50f5e1a0c4468501278626ba0e1c2f3016e152c2a785a703864fac4f141c385e602dc173854b0a9e06a406d83070616169c0a2834b038606744878903271210342bd89008387169c1f781d3260e0fbc2b189b3080a10342df89c5133a44c41998041038623c437cc26f00390d2e17980db016e0b9c2a5854f035203fc183830b0b4e0fbc32d83890df206340e98029069600f43fe86d700c64fac5cd8b95008206b40de89308df34fac33fc307061605140ce890e86970e240a2818d005200f434893eb17362e244fb81930a161a0a179c0db016e0b9c2a5854f035203fc183830b028a196c179819d10390bce016883d10760c1c2d383ef05e61a4441f42f3828a0a9498387c30fee19fc3d785ef0bda20544118aff106506a620b875c81ff036c18380b7277203fc204840f082645fc704803d00b64d9c94282850352242c4d589bf125200a40248b5c835306a4480890511f21a140248c688353157c2b18567028a1f340d4898b06662692142c145106a2074417882b02330ccc3e640ff8bd6036c016824b060e0c2c2a580b70a9e169c9dc83ef0ace00042b18145023219ac21893b7033a03fc41a883b107a207425281d5050a15f42bd881b1056098c137882510220b16059835a850b4b6c31d40ff823219ac05b834b0bd6036c2a580b70a9e0b9c07f865b0b4e0514183830b033a0a1409d802d2dfa092c05b8245058a129417986f912d22604487894f0c2a0a5416081d32b811be6142824b005a0b14252813b03b61be430a86372e021f9a37cc02d2dfa152c4b388dd04de04b400e80cf080e103424180e512b50b16b7e896b13ea2614162895085e7051417989691302243c4a781f10c2a052474d42f3894a15f431d92d927110a1609d802d2dfa0fbc4f1897b1216076c14b828512960b143ca8962858b076c09d970128010a1601689e504960984134896311da0b042be90e28233036c01685670abe181407fc26b04d2569a06dc0b72a8e152c05b854f01b606442f582e70b9a1d742bc82410b4e4ee42af85630cb6033c94280ff080a10348c885bf0b1e077c1488a19143606f400e82930d0e038402082c50176046497e87dd010a0bea07fc54b016e153c06d82e70b9a1d740a280ff04f20a44141c2b7168109e60ee81e51966101ca8640ff8a9602dc2a780db032203fc0708a1b0a96153c13c9378847320944118827052a0a0a10ec21d121508c64ad89b312e608e44a1421d921e243448189070d8613fc54740ff8a9602dc2a780db032217ac173875101fd06462a88655043903fe01f85cd250a033c05b875d0af2169c9dc83ef028a196c162874701fe06444468815046221f20c8cb03272a2a4c3fe91fd107503fe06785cd0af2169c2a8865b038e0bb417982911432087415e86f90caa17fc53786810fea) (ReplayFast.packedGroup 6 0xe42b3802d0c5a02dc11c812f0f460bce5cb800d170504be2b3855f028a196caa380cf0ea21aac30293b3171642545c34065825e105c209801d025e0d2c20b84090a9602dc17983a900ca1a4417f884b0b9a108a425c1451095019603280b70baf159c2b18675263619ca1d4c2f3025e102420b8065016e05142eb83a90f4e212eb3b87c88baf0bcc097834b082e103c03280b71c521a1c2eb803d1119175e20784171c1208e401e85630812159c14882df05c618bc2e1805b0bae1f242c287a3172e00245b142f3825e104c20b840f081201949dc80b70ace05141858307005a0994137819d0c521e8c400803d05e61f04348888d04722e345cb816b17791f0618383010ace158c33a867301d60a2a374c1452991108e0df805b02610ea62b385630cea0b64425412f80ca4ee42a8854b016e157c0a284230dd204bc20a841108161f0419592af11aa17f41d4858f002601c403b812b250a205c89196c313df3d0c38581192d6a34ba08cc11910c50ea603280b7084600b42a885670751235603280b7025e159c2b186750ce601c4b7a412f816e0194211802d0aa2159c097857907530ea432b487b902e29aa425c5670ac619d433980eb2dea4a1c02d8685861206fa1d4c84b0c5d04be1d4840d080a0e2405b806508461ba401693b90abe04bc1ce86850072063443b889f1672163c957805b10f5227e2b38563143e079433a82b9052121ee641904b1f2640bc1db867d243d21de0a282ff19151a16206840500ca152c05b88170d0a016c0954685816e019440b84230dd200b42a8854b0ace00042af856305c606fc3ae83090b1e043494386592cbe54ea097c3a9081a02dc03284230dd200b42a885670abe04bc171875d0b1e5c2c32b412f816e4ee403286e9075210142068877028a067c142854b00b61a14012870b102e043c17f812e8d0b4abc48a890b121e241448088f90a3a076c342804921b521de00f875d255e2efa1d4c0b700ca108c374802d0aa2159c0a288770c5e195c32a887b033e223411c8bbf028a4ee40cf823907521f342b3862f113e2f0c5ca8b9b174a08d4866489f8ac607043fe804107062ed41da882f255627121d4c5670c5e2454485890f11fa185c5e387e70b521ff4482423984720ea4481489b828a08c45b5488d8ace158c40b810f0d0e0ab433a487b8a96157c0a2803d00760adc40b819d060607940ee812f0b1e101c02d4877884600b442580b6902f159c2b180e101be19e2374c54b0ac616f42dd83cd28c5108e03280b70ace18a437487cb0f464ee42118f408fff271c2be89c48ffb01540e047f780221f323f3c915121e16ac47c47cb85be4a3a3d1c7a3168627923e1c1451fd63b4c81d8d390f5f0814b0146e9816e157c37484150b161ebcad347c185c6488a3d7c54b028a07ac0bf807129111ba6032854b016e158c0a295a7003a0dac20385bb0eba1ba40988301060605fa3d1cb4f13d6184c4b1479585be1b623aec2e317d51d1e3a389f50afe267a3a3c57d0b022672374d4c500b5019603280b705ce1e8a341c57d25b904660a2886b10be0464427454f80122e52241c0010cd619b407843a984721ebc43e407398e631841c78b5c80cb02dc173854b00020194335866d00e65b1a11cc239004a1f0211cc81500522232118cccd032a2dc210ec82503e2209a039c0730e9d036e0e289c512d226044a781f118a101ce2b380db0c5a00b405b82e700ca0aec1488073043a46dc97e8231081a0072118c073005a28d401e421d8a9e159c06d862d00ca000415d802d016e0b9c1488239028a17f42a8855f014e08742f58230847317ec348421d8ace036c316802d016e0b9c03282bb052201cc0429547019e040c0e3809d043908c632c836b02f6163a10ec65b028a159c06d862d00ca17f433682390276158c33593b70a9e1a841f7855f033e120c88f83a9043a08c40148a86890705140cf813b0ac64edc9dc83ef080e1034241821d0e8e08c2032c0b705ce152c032812d00db159c2b180e10d05019605b814500ca1ba43ae819f007601b49bc475d80ca1d74203840b0f291f063d7882c8f2b059400f475d8cb602dc06d86a10a9e0194374803f2772158c0a283830eba10543e58795102a21f4447889f0f9a00a41528bb5076e1f0a3cac56307061f2c3d7803f028a1e54a7a87cc8f2b158c1c187cb007e196c40e89050f2a19c45da837312191ebe549802b10391d7605b854f00ca1ba43ae84188dd30594234c40d0822007a032c0650ce2159c06d862d0a9e1a8405b82e72772196c2348405081a1044374467f828a067c33f89c888d300042b3843127720fbc0a28b4d007e1d743d7882d136626ac4db888d135e4ec43618a930a261f345dc846925591ebe01f875d0ac64edc000856708624ee43d787c1038a010402a87e710fa227c0e98029054a4a5a3f3ca930fce243c48981db054e4a5a3f3c1d305462efc5cd8b95252e06bc49b47c1807e1d742b193b708321f04472887b11de0dcc5498bb48f8300b40a2858902fe077c07f47af907e205441c881d00562ed498584d5177101962b380db0c5a153c35080b705ce4ee42b1865b0cee019420a8407081a4adc01d87cb0f2a206c5f587c08f2b05140cf879510fa223c3a3c7cd00521d1a3cac145033e2a4c3d789130f2a27223d7c145033e1ebc02081c126ce)))) (q (q (ReplayFast.packedGroup 6 0x1a42284c0b726f214223e1c1b303623ba2300cd0d11b5142603280e5061e032c2849115098e190c3ea454d87325ad442b45098a9a02dc40b806501ca0c3c06585670ac60514b0c8131265e0afc17f830305c619d428487c311aa180411148d580ca039418784bd097e158c2e180b7102e448c46a47c3861e159c000855f028a029411087c309862b9e304884c8f87000405285630b86450c18784c90f862a4c9574509893e131426086a3132a273444a89eb137e24a409b850907e614842d896bc8a9b02dc40b928500ca039406585670ac6183c2a680eb0cea58641878a8f0c1e450c0008563028a1e8c09885fd097e2154171884b0b860e6457392af19c632b4b6e8d2495cf0c3c2618a93984e0082547c60f098e1f2c3d1454d800259c2072c0cb00ca02dc2b380010abe158c0a285490a6e14b429c8a8f22860e1c218867305b20abc14580df0a9a048c0e3823f0c5e03943d186550bfa17ec42580a925fa0e64186962703de38a488f925d00720e8c3858285023208e4b1d430d8ac616ec0e092af061a338a072c56301ca16ec0e092af069503960f78e29007203941d3823881cb2e5c7338bb68197019405b85670ac60c04185802d01ca09943168a930196131418785370a72048ca6e87a3037a4cb41a585d9255d0d2e7a38e6720a9032e54980e504de09ac132802d06160c0403280b70abe158c2c880cb018e0c3c29b8539024606f41a5932d0bb52a4e18380b706022a4a572cee919be25dc483818112492a660a28d371fd2081476848e9a4f2051454c88e913ae24944ea857d1a0639cc74181ad18352a660a28cd119e2337c6818bdd02d606b446b42f384720bca426c5670c5a1f04426887110ae219c42c85f1073229fa426c84d12d624f44b085f1011634ea426c1450166360ca798e712d6a220a3e0c9e512c627344a585f123ea29fa3a4c2c512d624f44b085f10116347c657847d1a75161e1ec94dc84eb159c316886b10e2215c4338859017617c430a903d20ca11cc57d412f9b9639c4b0140e5805a0c1c185830100ca02dc2af81450cb6067409782750bb2449c98f87c10a7245fc2d98749061e098c1348587093e04b49bc80cf250a038406f806d29ba016c3488b49238621ec09c80e50f5e2132072c96b12ce256c36080e512b91ebe8a180bb028a1f740598dcb1ada36b43d794f290f7450c435885f10c6216419483330e22362a3e0c30700ca02dc2af87c1102e21ec348928723862a3c187474980ca00b42af830b04ea449c2c88a990bb24c7c0978307016e159c32d853922fe16cc1879143093e12f497b9547019e038403694dd0d220e8c30482610e922b94435875b01752b968a1813915ca21364f289df137e21344d54ae5827202ecb0e82c512d6259c4ad884d8d82039213ac12f060e02dc13a86910f8201b4aa34275825e0c1c18080b704ea213440b8a92909b157c2b3802d04d218241838065016e14e49bc830f238612f497191b684eb04bc18380b704ea098410b810d15ca205a3a4c84d11ba23b43a4835a95cb14e41808567005a18b435d937914fa49d400d4a7d8ac616fc027801a911b27942be89e284eb00b493c812f0ace157c302860904ea450c0108065016e12f41b7830f08b614e443d42758abe159c016860900ca02dc29b83a9061d04be183802d00ca02dc2b3855f025e09d4130888d0a6e0c3c53e87c10d220ea43044a7d911a09d4130812f0616019405b865b15ca29f42d9922e94fb14dc1878021097a0c1c348849f0002028c0a2830b033a00b41258d0d11f6254444188db12a625244a782a30afa29f2572c0b7111a14dc13a8261005a0c042b3855f0c0a120c096488d860e0c0405b888d15274a1c0968a8f8ace158c29685390cf129f62848b0494cf00b4125889313b6275c28785ef0fc10e668fa839910cd2236000827504c2028c185802d00ca02dc2b3855f0cb62234187849f14ce445435084830bb21814b7e8d0d12962514441894f12a6146c1fa92ac94cf091413a488d8ace14e43a8c629048909d6016830706160c0403280b70ace158c31682750a6e14b429c86790f460a2c09181bd265a176495795a51e8d09d60978065061e09d41d4c4bd004109d60008301016e04c4446804f025a0ea4a6e8065061e04bc01682750ace18b4185855f0ac6051426480a5044a180c3a887a30b862b542ec92af28492236097801a87530c0405b8131025e014400d412f860202dc09783a90a6e5b2a1d4c145060e0c2c0ce80b700ca000413480a3025e0ea401f8263005a0c042b3855f0ac622342968539070e19e43e083a305161a440918609037a0c9499688d58bb20d2a446c0b700ca000413480a3025e0ea41808069026121e6b5f8c9e88470514b6784231cd65b747494423828a5b3c57384232dba32fa425c94b127a1f7405d4423828a36d4b6782092dba39e21d4c567005a098c316826906160c042b1807b02fa005c0278051224e16fc43c834b8ac616fc19f85670c5a1e8c95787c2825f000413480a304c6159c016862d02ca0514183830b033a0c0403280b700720d2c29b8131075208e409787a317522e345cb8b8316ee08cc45c43a9805a0c042b3855f0eb20eac1d393ed0d76492c22a860886970514183830b033a00e41808065016e158c1a583a7070e5374272812c86970514183830b033a) (q (ReplayFast.packedGroup 6 0xb1413a884d06821aec3d14423811a0cfc08c80b708f2144a046c1e900ca039418780cb028a1304046917b2721023603280e5061e131419f84c1098e4a1400080a9058a02320f4c06501ca0c3ca4381e885f7159c2af81450b0d07a60f4806501ca0c3c06585670abe051421184c5098612f417d82750b0f089411086870c0509d616280cb016e144c090823f250a0194072830f0ace157c304884d04ea1e8c2c386ba8847046405b81e90a260144211451382320394032800107ca13c4b38442388460072284c75906550bee0f48119250a033c03280e5061e032c05b8001028a196c05180a5097e11641628223292e586417f8293056a03c409884f100a2015401c8a7d0eb20bec43d82390a7d108e0f4928500ca039418784c709820b148bd808c858b032c2b391150d4a08fc316408d80ca039418784c10abe159c26391b50c12447c06580b72c32023405d86a3058a1a9c547408d8abe159c30489e512c622544e6894b011a0d6e2f88a7e83d30194072830f019602dc2b3855f00da13a40f484c70982535c3048690858b0514425842304765b74665820b1f6225820f4c0b7102e4de403280e5061e142425e84c3016e205c17380cb09d20a440e380df01c2046494280cf0ace196c0288055047e18b435d8587068216cc53e96fd03d20b141ad886a858b097c28982c5121625ec494829705820604060451392c623f44ab891912d2259c4128961052e0b0c28984fd0806486a1adc5670c5a2164194871106b514fe57f80ba83d304ec0f44509816e205c08c874f08f3014400e41e98272204208cc06501ca0c3c06580b70a12048411f81e9098e130c23c81190522235435d873d030d046603280e5061e07a426184c70a12051408c92e3033d046605b811909d30aec0364119a9ba157c03280e5061e07a426184bf223e0e8c143829308f2131c8a180cf0002051432d8483014a00fc15e867f02321c2c11285eb160605a40448a9488f3157c03280e5061e07a426184bf223e131c05b85090242032c11f94dd2286159c0008563028a205c31792e5014a17f423c830905721a1c32983a3007e00842c285bb037e4abc4f7447980ca039418780cb0986131c34883b18c92061a158c1e703ba016a0f4c0b70a120484065823f29ba4a14067806501ca0c3c24f865b076207a4158881708f20a4403583a709d2279444a89eb137e242c3e089aa88f3159c2b186872d910ac60f483b10bd6159c05b85090242032c11f862d22864a1403280e5061e127c2af81450cb61aec46a8a190522286c149868701c2180c26084bd056205fc2bc858b25c60464385867f22fe143c53e825f0fc10ac603280e50762159c2af80b70a120484065823f0c5a1aec46a82910d0e180c18784bd098200820f4c3b10ace02dc2848121019608fc31680e50abe07a435d88d505220ae4158860483d302dc28481210196158c0a281e90b762ce43a443b18ace02dc2848121019608fc3169143250a0194072830f093e158c0a2865b07621e8c3ea889f0a7e11e40f485bb16724abc81d94bd1bf107a62b385631c5207a450c867488f3159c31687a3228605144f2896313d626fc476894b04a60b342908e710d36202423c86d50af218e23eac0b70a120484065823f07621e8c40b806501ca0c3c24f865b0faa27944b1889513d626fc48586c104a604dc166852105461a6c404880f0daa477c31c81d50af217544f147d5816e0ec440b85090242032c11f94dd250a033c03280e5061e196c27494d1074d13a68a185670c5a02ec3d1849f007e1f5457d8239009e13a4488889d005626d2274c03f228602ec57d849f0d82094c274890510fa23e448189150a4204dc16485b107e2143489e44e9a28605143e68b0509d213141628844960b04dc151802b134a247c4dc8521059216c40e4905a8fab25ac4ae896f110a23f44ad87c18d8214841f8917c8763159c05b85090242032c11f862d29ba450c94280cf01ca01942b181450cb61aec3ea806d11aa0a4414987c1056208941d885bf009e00e41d3823910f602ec57f82fb12d52bfe3ee8afb970608cc5d4487b912a27a4485930b13550ec60a287c1044a021405b85090242032c0728567047e18b435d88d505220ac41498a190faa01b48a19285019e45fc53e86c10762258c44a89e912f624a44858253026e143c160870583922b4a1d8d285228602dc2848121019608fc07285670c5a1aec46a8a190f820a44158917f14fa051411285630faa19dc265829300da53740678065061e196c05d83b105f6185422bc23308f50bee042888512da23f417d930b0bda256c4b0845707450ec62b3862d22861c144ab891911fa06046cc83b11b1d1c168a185670c5a02ec53e849f04a618541ad8acd1b96376435184e9265621ec38290c094fb159c31689e512d624d44c28911017606043ee87111b311f063e0850901ca02dc0908567019608fc31686bb11aa1f540368065061e00042af8563028a16fc0278a7d098a13042c580a902fe52b253ec509016e03940908567019608fc31686bb11aa1f5403694dd22864a14032830f0abe05148918275097a162c0bf8a7c84eb159c316827509911f0605b80cb0a1204840728567047e18b435d87d500da235450c8291057a05148bf8749a11a067a13ac2750e921f0246ac563037249623eac4830576) (ReplayFast.packedGroup 6 0x159c2af8605107a25442be8c80907b2bdc2be883d14ce27f257bc14518ae306c1038c849587245c49b881f14ce247a393c5670abe181423b84e90e4e1f0c50a8917126e247c49a891d0e8e142c72244e9a4f2007c50a84e8951f0514548889d00760adc0ce81dd061e01942b185bf2cb629f61e4849a91eb228c40d88d711ea238c46d804514cf0a8494b487d80ca12dc43e4a1b880a0fac4f7c48b061d275652883a4913b01942b385630a4e2bda43ec0650ace158c2068a2315ee0c3a43dc145030e00741838a0e902332ec6888d07233a32b23fcc477117e20bc02289208f833244631937318f51d6e4598827008a246a393c4770baf1f0c49044f1992231d46259483183d13a60a289450ffe1c9c76343c18aa20d6424a40cb80da0004336866b01e501b6032806d264a0f0427880650a66032c1878415067a13a42778494819713c4274806d019601942b384b90bae13bc3ad46f38de61bdc87287e901f6220c44e961f11251d6e299927726f218aa2ebc06500da4c92278c06d00ca4c940328533078201b42058513142a157cb4184e90ac613c407083e924ea175c6dc85bd1c522b122c3c99313aa2b1c4a489d70af6299a289c30f0976144a274c06d26f213a2289c07b03d62892274c06d00ca158c2b386790a664cba241c233194e25240f8897684631d6c289406d80ca161c25d84b725c605140cf80650b0e12d42b384b90abe120c301853310220b9c9c684b70aa2294425d83c100a200042b1814500da0c1c0a1822509d2153415e87c1102e19c41c3811104624ec44808907122221f491588fa80db01942c384b50ace12e42af84830c0614cc40882e7271a12dc2a88a510976127c06580010cb601b405287590f8221ec42788fd1226241c488887d11f609442f78cdf046a1fe243dc0650b0e12d425b85330abe1544528881105ce4e342b384b90906180c00084bb00da02943ac87c10a9a205c0a28230902f05146608cf129e22522036c06d021d1f062b3855f0c06000405287590a9a1f02241c817078220441738483056a01bc1484483902201942c384bb096a120a40bc0650b0e14cc40884bb096a2894134848389d2120caa34811878201440328587096e0cf4299855f097612e425a804f0002158c2e18a2500d220442c592af030e0c1c13491bf236e153467180111a3920461e0806f0b0e01442b1804f0b8615442ec47c18e92340448346ab83de17622c3c3c100ca14cc038830e8a270ca477443c1819601942998567028a196c28987c109760c3c1e088110b0e023424a849b0c561a84aa380cf25221e5c40b805b080a007c13788a502fe091cb3581e50076120c11c86ab10e72e245d282071781205e3ae801e8b0f0f0403287c10976032c29985670b0e4de496848118782019429987c109760c3c289855f0b16200420485cd067a1d7424a805b0b0d0f0603285330f8212ec1878513028a00b400f88110bae205c992812d011a0bfc181849b078205fa438c8232556253a40bc14500ca1f0428984bb1022175c2fe801f25fa00b42b380010abe158c40b80a90bf658440bd8a190cf213bc9e4934908b9204629982e71022211630f849a902314cc187808d02611f865aa8b59046a2d8a3eac33d09290a7e14f893c8e9f12d43a747c18a2600723acc5670002157c0a280a50c0608923a7c42725ce11741cd832a81fb444c07e4749828a2db4661819519d513a6000929b014e13a48db473d884e44a2365c1cf03b6207a2a7c54f16b915361cc854d11051a9e30f86ba8a27019429984b7061e10342898a15060604c4158803d11aa016c3ae812d061628941ac84952522091c31a451380ca14cc25b830f0a261a6e1ac849a8c6b08e4543458780ca14cc2b3856302564de4997927a8a27019429984b7061e28542b38563131a039402d812b26f24cbc33c84ef08470d6490040e585c606fa065c06505be08fc1328533016f098c512408d87960cf2032c0650196023407280b70ace158c095954729fa108c1ec953a8847158caa38ac302590196046806501ca0c3c05b85670002158c216844b025a551ca7e82ff29990bce0c28fc123463a3a162c145044a21ac438885710be21cc43185ef066606147e0427580020a2c15682a9014507a631a825f2a2d032e05b806501ca0c3c04694fd0ac6159caa38675025a0bfc18182df0cf2032c00081e92676132c13a962f220e0b1431782f310ee5962179c1450076066c17942c5aa8e2a3c3d184c3003909d6aa38567025a0b7c31782e3060604ac187856314b60e0c36585d9255e09d416284231cc50b160008145151e1e8c25f85fd014a0b12211cf47207637e47ce906304f64e82162c5670c5e2a3c3d1884b097e0e64abf42759fd636a47ea96dd1df907a605b808d2a8e159c072812d0ac653f433c82ff0cea01941878569000213d4899844b0d2104664ae89190b6225ba065c5630ace02dc046954701ca53f433c812b00ca0c3c2b4800126ea490c899408d816e023440b82e7019607a415b829103ca079c0a2819f020652b451a408d83d20194072830f019602dc2b380010abe05140468423098612f405293910c1209d408c931f2c3221349bc87a2823309d403280e5061e108c08c835d07d509d603280e5061e108c25e855f0ace130c06581e9028a000404680a52722182405b8121047e))) (q (ReplayFast.packedGroup 6 0x1b402e806700ca157c0a280db04ea1c0c39d8747255e0b6c353828b06120c1c15482ad007e20048cb858b02fe097441d84f10f8627c4762483b95ee15f448b4801807e01743fc823916b91d1e02e81450e8e00fc59e87f904722d645b08b5316ae2d44a418b5a8e8f000415694850516043c180803d292e105c18784b5288d1c0e381873ba48e2272381c0db04ea01942af8703061e12d425b8707a23e0e8a381c1450822103420792af05b61a9c14591912812007a13ac0650ace00042b18a2b07060e1c272867108ca4abc20796e081b701b402e80650ace00042b1827501b628ac1c384e50ce21194b7084110ff23222232c4b90c5649da06dc27501b60cf4036805d00ca00042af846b08ca1fe42088703113a0c3c4ea84b5097600cc25c875901461c1a381c05d067a11ac23281450e760abc1458301292e1c0c278473b80163aaa381c207001640e2278c917128a01344564465828a13c4605427581b601b402e82750d2211922fad0ab040e17d439d446580da017406d8563070609d41458301292e0b6c03380650ace000444e867325ce0504a42810f014e00f425d8077061d09d6033806505fe0c2418382af05520ab401f8bbf047201ec59e82750283000405481410e0d09d62a8855f0ac60cac03285670e9e119433982751ac2004c400825d20d5036e033806d0e060c2415782ad10fa036a381c06500da019c145830106060b6ca4b870310761d1c03285670ac60e0c97386910ce520ee03380010152029c0878747002a00f23a3c69110f91c0e25b805d08ce158c08680db071210345119183061e28fc98c87030ff20054383c54d2afd1c0e605947f18ea43b463d40db80ba00fc8cb87f904722d7a033c0650ace158c5488067006a00c406d84b7082a1c0a0f3c235046e35fa080c8b112ba013448c40db80ce079c0a2810101b6061c183819c8bfb0844aaa8c9e81b72a440338031006a157c1958077020217f4034806d00ca159c0008563097634ac187852f0a4e14c444e838301b619e40778e29057216fc87a92af04ba18ac8258f931e723f746418e5b20e2167c33e92168bfb01940008145005a12e498a8187061e123c44e81412d8617f405441019522019c03b80350abe00c403285670ac604042c584b90e070c3c2938531169a19e2080ca9100ce01dc0f381010bb111ae628834912410406548806700d220ec2af806500ee38a444e830f097216440be84bb006212d43ac854d0ace182401a8a6f22f6127c2bc802300da21dc7048b4d113e0a4c2d98101128a22b44a189530a4611aa080c55f065605143818101198a33ec1038d128e07217c44493dd1325040654d81010e061c1c3f786d50e8e230449289bb12ee013429180d129dd1d1e18d8746907707042db80db81b607023f5c8e5009a228a393c72719b51d1eb0f89b48e4f34440d78cec89d306bc61f4477985606bc6204425933a16b44c7406780ca019c211c4b70976007213cc5d90b1509763a3915681b7159c2b194052df61aa471485ba80cf051412e8e290572019c06d96930ac605142df85bd142209e40ce4403982206bc60743c1834a1f0c02b83a1989a06bc61b43498742109210ec8ab1262207c49d891d123e249429286c309520d2206dc06504ba38a42af806701b628540a282b90196163a06dc0670af2097415c8e2900da051402c81c10ff2036c9578c3518b621dc0ce91e5061607949f08241192608d4412919912d1036e033825d1c5201942af8531043a036c2c5421d80ca14c4187836b00cd036e43b86a680cf097415c814500ce032e0f2819c80cf21dc12e82b9152201b403285670002158c00f801b0196019c01b8a2301de49fa033c83d16720974714872710762a4415c806d003e006c06592af0686015c011806508ce159c2af856300760e0c06d830f0a22149c33c86fb019e040c8d780672c2e12341aa8f8f08be137430484e908ee1f02033c21d00ce1b843f783c1124222fc0228ec28783015c0a284770eaa28b4641421d80ae207c10e882e80cf019c1fb84031389036e548803b1672097471482b9003e006c06580650ace05142a583630782036c04e91af28f217ec0ce862b06164c4210ec82502b611dc3aa40db803e0d641f78563070600ec9578343003601b402b80230cb64a4414593172c62031c148823f038e1fac06d81350d86087403386e10dae4424977896f12aa50044c4421d9046383410e8c508783108c00f40cb80ca159c00085310cd6032c187840d007604341e0809d085d20ee41d8064907b0974714806d00ca158c43b881b280a16fc41dca15003d206e02c83e12e051a669778699119e184c458472784ba0ae47148a910046051440d969311e2100c0ed806d1146196c46b804500c61b8488487ef0e4e19b433588df11de146406b8ec28e4f4ac497788f68afb30c464181af188d09765488145113a0c3c12e840f29421c7212ec89d061e01b4032856310ee097443e840500b250142df857d005a1a9c44f801e8afb05148c8801f03ca1be40bf425d9522227443b830f07de008c0368065028a196c01d82b7033a071c18581e503ba2a3c15086a70e7e0972150c5670ac619cc74e867484bb23d402b85670abe49e430287271586097441e89b5128615f457b425dadfa23344fa883b129e27dc09a82cf04ba018c15093d2907b) (q (ReplayFast.packedGroup 6 0xc3c24583e283a3019406d8a150abe1014b4183ab03a2019406d852f080a0c3c25d8a1504eb00cc00e423186fa0e8a0e8c06501b628542978405061e06d42af9683075601942978405061e12e450a806700720744180806900ca14bc2b3934514360df435d924a83a307ac2af8145246205fa0dac4bb1449036e03685670ac6036c3e2818585fe1a44b7d4141a9c233f206dc06700da051402e80db019e05040c281b511f222ac4908919103e04d4165852307ee074c08e87150fde1b5c031802510fe07441528917053a09343ab8aeb15c2081c56d41d1923222ac42983a1015a06545f241b58282036ca6e806d00ce196c0da827700ba100c1cc41b580ba0e640ea82750692033c000814501da07440da82b3044609a4152823117c60ee411980ad1dd2060445341b5927e251445681b511f50a9615986e8830b050406d94dd019e01b402e806700ca000432d818501e603b438184cb0e760cf423582fd054a0e6217ec1451232246c0f88917044a0acc111826901362892152c73b067a51fc0ea81d1054a1d5484e8c2c854b51fc17e428789d2318a0e8c8b111fa25744ab81b58a460a5c0c08752830b01b402e80db29ba05040678277050e0614125802d054a06d437483a103a2100e13a83b980ba0d24a3f90ae83a301b402e83a100ce23e445589211232074449a88530a461b0405693cf03262f921d0c145181e304c1cc947d17c10a9613b806d00ba036ca6e814128fe05141528c110732422a152c185005a050406d806d00ba019c0ea88f91156248448c81d1126a27c414e85230d8209bc9e7885283ab0d241038274836b01b402e8067122e2514456893d11f625441cc81350596148c0e486c11d861c543f787370eae0a940c98953036a19b42d88954830b050406d80cf00da01740339497143207ac0f7818503aa09d41cc8207129e251449e96f311b50e660a28403183d09d61d08c9083ab23e445589211232245c46b8931026a0b2c291824d053a53fc3f7811c830b0514609834913e2245a0a0c0db29ba01b402e80650ff20504235833d0e76060e44e92470e050506036810101b601740008145028209dc0f880ed09e20894b3782b30dd2088c081826929f1050603681010ff2036c03381411156248448d82cb030a074413a818304960934a4b84f083a3019c47c81c703a2075450c88d7126205f4b1a418580da248448d87f929ba01941de83bb030a227439d833d21a23dca0c2c06d0ff201740a2866f0cda4abc0f78b3d2c6a583c5e88225030a13c213ac8f9054a0a7449b924509e1060e03688ab0a4604d4032865b20b624ec29895810cda19c430f873b126e24b449a891d0d7e14041f984af0ec1050603681010ff2036ca6e806700ca051432d87c3059205040c188bf114e072413a88a302b6093c7748b271e4a39dc1db83b903263c6c82d833d11a614c439d427580ce01b445387f900ca196c0f58a19049600b41378269119e212427886c1027212cc14e8757230a442436a869911a65604336860f261223420c1c7c300da04043fc80db00ce01344828183138a09d450c802d073200b44e38017002605f44c788630af602b46f543998abe23942c6815b0ffe3ce213ac7c30ff205140f5966f11ca13c40ad81491ced060e2af841703de176c50c802d02fa1644472801502b6218c0568d7e8283060c45940db80da050406d87f9082e1aaa0c1c04d12e9036e036805d18b2036c036805d00ce060c13a839911f222ac49089190a4616b4774823328e516b61658135052e051413d8bff17fa2b5c08e822b031e48521cccc4904f606bc5ff42fd8f66056c9674275828a246c4ba85af04ea06bc62690af182109d60a293e6830705140c1414181b601b402e8067028a050413a85f50b5a0bf40c1cc0b1896307c648827b040e07dc47f891b2146060c85a42fd87320bf4482892112ba06040f88ee9128a056c13488e48beb01b402e8c588b5b036c0a0827500da0174033814519120e6417e8905124222fc4ae818103e230044a280d104460acc44742fdadfa16b446689f5121e25a449881350a460b2c12982970392060417e8ee90e2e08cc08f45ad828a16b447c88ab126a246414b81d5026a148c165825303e20bf49e789170e2e214c112811d0136034443f43999302246c2d6897484eb01b402e80650ace158c0a28631005a358433a92af0cf6302c62d8c4b183e324413d85f48283036c381806d00ca157c3fc873b028209d401684b91ac21964174858f03d60a4213ac1410d2201b4032806701b61c0c3fc873b028209d40f5855f0b1605140bf826909e200040098301067a040402e85670ac6196c33b86750d8a0e64208807707062914235800b03090e66000855f061e294451d849f0912029c0868ae50b0e0e642418d0084eb157c2c5810104ba09d427886e90041050603280db0e0601b43fc873b067a019c2b3855f0ac6051417f8309060e050415a82b30cee19d4353858b02fe09743a384112dc2200625d80208e8f051401f906b0f8623e449083bd0f990506183806501b61c0c03687f90e76040403385670abe158c2788747097235841878675255e19e43a782bb02811d1e18383090abe05142c5817f04ba09d239dc4b7082a0c3a381c0650ace158c293960a84eb09d433ec7c30cfa3e4a13ac145123627c40f88e9481b7) (ReplayFast.packedGroup 6 0x19ae1228145044a00fc1ad866b12ed0d6e01f8245028a0894362874911fa24441ad88fa8e9309140a282250e92084449e888500564eca335c907129225840f887488b0f00fc4838893135200ac44d42bd800201b4381818301b6019c032855f028a196c35486a10db21d54187849f096a12e425d84b7223e02941128783057a227c00e866b0b72161c44788b31456121c1f248b380122b9240bc145044a205c6754587860e0514112855f223e00040768ebf07b20f7c08884990d2222cc2c3466b83060514032870300da019c06d86a90d421d5418784b90abe12dc44f84bb000212d40528783044a1b6400e82bd223e127c07685670ac6196c93b85bf145610bc0de866b25c6161c08888b38d8a21cc65c88ad1106034449f489f80ca1c0c03680db03061aa43508755061e12d400086d9097602942d985b500ba223c2fe8100911f51745e942bd81b61a8435487030306019c03285670002157c0a2829102fe0af42c5866b0b66222621792768f0707ac00e47558ac6154434285d18ba2077c53e85be8d0b1544178c56307e24ce424d4191828a06440bf41858d7e1b044fe418380ca0514000806d030608940c286850ace158c11182b5292e19dc06d86750d421e0c25d82ff05e259bc1f887548f074c4c0a1468583060bc4032826b14490fc650a84b70e760c3c02c841326ad0bc6922889c81c7038c45d89b92c024bba0c1c1830d09038e07182f1023a1c5438b8787101a1a744e58b3f13e5038e45f88c909fe2cfc1b980e30f050bc609a82f105a60b2c4e589ff13e625bc1f88b2104ca12cc43a468580ca1a1425b8a1501b6169c033806d0ac60c3c39d83ef081a5a9c209898d070600f42dd85bf0d5244c4120920b1112223c43988bb1206256c4da89b311c604d4165829d224921ce2b3855f028a3434228887315ea2a245368207071e4032439c14510e5223e45688fb1046253c4a28943008e070a444c0650d0a12dc1878a1501b6263493b478b8be646ea342c78b2d821a1406d80650ac621f4400c801061d21f629785310b7506d62a481b490ef4a44086483d91f20a7448b46858f160c2c342854b0aa21d523c5c68500ca008425d878b060e1d4c3aa483b91fa052449e4113803e1f240388112902316f43ffc4090b851e2e342878b00411f9e2b3856329991e2e06d806509764ce42af878b060200b43d2849b093222743129319278a027488b947a8f4b159ca30462580da019400085270c491e2e06d80650ac61d54148852f0a621c0c3b0c2d70b851d5606d80650ace4ce4187849b2a1a1a849a14753913a0abc38142a185760a823a7c69111391a1606d80650002158c0a2874f06021aa416e82d50b7a170c38184090d0a46bc010474fa6a600823a3cce50e7b004468f41d1a672122c12240db80ca036c0e8826304ca1cf444e8a248e7b567c0e84727928a16c448b46258c4a1c0a0e8c06501b64dbca0680db0ace158c0e8829105aa5332342c30f149e12ec0a146278e7a1d3c51d45ad90223492274c525023d074657880da830b01942b38563028a59bc1308fbf1472088c31382b50ce9036e03380650002158c0a280db142a14bc0e88185007a00fc205830f096a12ec27483e92ade0e142d680a7028617e613480208b5b0194297810d14d60bfc51882a089d3019406d852f00ce07440c2803d08160c3c25d8a1525c50f061058fb08773241c49288c112c2219c4eb89dd053a072416586130d82451a152c8ad127a252442b80ad194d0a8e02981c0830b051415281852cde0ee20c2c65b00ca019c06d81d1030a0a941518a150abe0cac03685670002158c05180a90976117421392e9078219dc33c869105ca1a121e0c2d70d0a0a2a151c1c100824d9411c8a150abe0cac0a28225054652641e08bab12910f060a293b31716082c5c342a3828a089411c855f06562dac5b68b7516e62d9c5b78599276642d447d88231282220c4a187b10546063c18d92970bf10a960c2806501b628540e8852f00ce01b40a282a5061e12d425c84bb22f6007411285130a9a0f042af832b09d21c9c2d68a950d8a0c6c01589008d8b0514112894312b60d6c4da45ad95362222274c8f910fe00ac48f43c1a96a00345b242a5828a0fbc205844704722efc13c88f910fe207c48f850d234a02146868225122d09e63e18b55035e2d5a10ec6910541061627485670ac616b40bd818500ca13a406d8a15028a157c000806703a209e4205801d04de10242d6858b1ac21544152806d00ae091c362833107820872362c0650a5e00040e28a2b09290f062058057028a0f045df8c890cf61a9c35dce87035a39da353c1951f2d19ee453804510390f062058057069210243f387c307820e841038823128600a45ae45ad89d2019406d8a15028a157c000806703a209e4205801d04de0a94204855107de14bc036865902fe0c0c18481df021e46dc34887a52ade027415081c50d760cc430785ad0cf61a9c1a487c307820e845f18207115a02d449e46a7923a24d42bd89308cf72efc64485af0cdf23e440f8029123d16be2d785f5835a56722d7cee9001a36522d6c83b0cfa246448e8925126a12a4129860c84f314bc50a830f096a12e425d801d03d609e40bf830704d246fc8db44e980ca036c2978a150807007c512840b0f150ee62b38563030b06140df42fd8a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60e0d2804300da01942b1818305420c3c1f8854f942a58e21f8c5630b7e105c3fc42a18a5e14c42e14183830606b43e18f3c83070bc43e1804300ce01b40c1830f0542102c202803d0cf61a9c5df42a19dd20bc43e181a50abe1fe43f58415082e05ac2c78f9283073ba417887c3034a019c03680650a5e1c0c3f5815b0202060c453804d1209060e3fc86a7177e052427880751471010e03680650306010c0d282a10a9614bc298805d2bae4abc64487f9002e0cf41adc5f500163dea178c7c3028a1aea0c8c399191209e40c8819518910a860c1804305421f0c2d742a180da060c021830f034a111c118cc33189206bc644419180e6240a021c06700da019400085630322010c5158a3f09ca0c3c2238563147e23e411889212d12102c48f881f007a00a42a74231861e158c1d68383081a1f52021c06d032222ac03388f90306019432d80430a9614442978531124224ec16995d712624abc1fa869d10161db4983404380ce06440c1806d061e111c02184150816248419e821d843a08c481983bb202d08c61de83b72099010e22388ab00864d1420689210ff20cf410ecc6928d63222021c81f11f200f448f802900862d720c8c183017e01b4032855f028a07040ef81bf06020b5c0bf8703061e5a9c046807100b256a424d418380da01942b181450cd6060c297830f072610242de81df226205fc50a80bf00ca4ce49f1849a830719ac03685630b86077c0c1830f0e061d4c16b829102fa4d7a0c1c5630b76170c0a283930f4e44c4b3b40db811a126a05fc06501b6060c10e80bf0a621a84118830b032102fe05f821d0306036c03680650ac61d242e1852f102102fe10e818301b601b40ef80bf04621d2431288108463087406d806d00ca14c435486a105e102fe0c181df043a02fc04280db00da0194118810d05420d6c29886a905e10d6e0c18231043a036c03683f0854308740c180db0d421d2450c802d04c61e92118c21d0306036c03283070ea60a843508190843b051405f8085044a060c06d80650a9212d425d84b70a9a087435486a1003a07ac118929d037a49dc0349291021508c603380bf028a02141128065096a12ec2e8806d01b6087435081830d521b642a6855f096e447c118835b054a0a4c43b45d191f6213c04589068b0f04d409c884886b7036c10e86a103061aa436c8065097612e40a280bf010a08940368231115a24f44a88857122e0b2c05686c10392461a118c0bf010a343210ec145017e02141128065096a12ec2a682a104620c0410e42318ace019403684b5028a02fc042822509761534150810d252215241188465236e12dc25c80db0abe061c00e80750b160a4450c85b705d108c611881830ace158c13196ef113619d2118c145017e02141128065096a12ec2a682a10972060c06d85670ac61e94a0682630aaa533205fc231017e0a840c180db00da0d6c1f8c7490e9e2042150c2ff05410d6e3488065097612d405f82310306159c00085630ce619d4a468259014d02fe118818301b601b403280010abe158c29886a90d424e3c05f830b060e09bc1348685061e0fc425a8a51014e043494882bc817f019406d86a106b6060c9c786a90a6208c4033806d0002157c0a28191096a12ec25b8143044a1e0c0c382910b160a4c15d85b5030a02fc69885098f1646ec2f68950817f241c460896110ce249416581c9017d06462b1830f0ba206421adc02d24150af668682a48463060c06d806d00ca159c000855f028a0af43b082310a621aa435086710d8a03bc25a84b9096e0a2c2178783060e49dc0bf85b30b1508c615e818304620b5c3b1823100ca01b403380db03060af428487610c4a204425b855f0aa2294444782d72c9a014c25c84b50ace00042328a2b25c604441ad85868463019403680db03060af431288110972159c2b185c304620f7c44f8301060e098c145862b25d2126244fc0db0ac6170c11883d900ca01b40338183057a14243b08625102212dc2af855114a2223c25c84b525c604442c382f506b7159c315835a8463158c06d85c300ca01b40338183057a1d843128811096e157c2a88a51111e1e0c2b3807b007e227c17f86910461227e033818300ca01b406d82bd0c4a204425b87610f0615442af8a51111e01ec01f85630b7a170c2b3889f05220abc118c2310ce5227e0be9126911f12dc00e48118ac60c3c1c9875510210e4e1e6839310351d8615e818301b601b4032856309761b14009881b0c4a54142de875585ae4d6a312c0650ac614bc3a987610c4914260c182bd04b20194000862701461424362c18301b619ae03680650a621aa43508755061d14260338183002600e406d800100ca189c335855f0d8a223c29384271476541422e898d0a124e8a447c5670ac64922362c0650cd6159c2b19313249119ae00080a5015209aca4b4627896a599215ec06500020af43a484bb0c4e12d4052462780ca0af43a484b90ac6159c33c8675000201b407687030306019c2af8627111e226c335889f0d8a13d244fc0650ace0004515837d08c9226e36c82ff0d21223e03284b7097612e42a8818301b6019c2b184890f4a1f4427a85c307b20df401f87e78a2600723a4c5630ace19e4381818301b601b40328145061e1f9c17f8309060e1a14b82817e8d8b00042af85670d9e154425c84890746) (q (ReplayFast.packedGroup 6 0x1d0c3c7824908ce4564aae4229840e05ac0a6800d02d6081ca348229046a156ca65871f2146579c855455b840e156c21e94db0e421c7c3c787b1244e17dc3ea8df290c31e2c2b791e11e6d213e3c5856f109e47844308207001a05aca348cab2a1e08d404280cf01061e2ca5c8dc5140a37ca430c78b0ae621760068df0909f54842a94559acda41022a9cce10f1615cc42791bd1e7e3cf42a98f2d087a15642cc8ee88ab3464c23382488aa7020470c885d1e7a15642cb85531e4628bc2758487147d21763c585731e7e573c857484fa9723c643c58d7d06aa479ca914849801a362240bc2351405204e03e8d468fd716742cf90008f171fac3c5480baa1615d480647eb811e1f860068db68fab119ca1947a7801a36ca3d2c00d1b391e2e0478f0a8f07003466d476d801a39b23b0c389245102ae05380ab00fa44423a9c5912bb6162a3a7d5d90b150a1e3a7828718511d3eafd81ad03623c323a4c63d0bbe18b417093fa8e7312f451e471d90264faa0f0c1dd03c252aa387c24906aa5044b41833c8e0f0b4439c4703826a4a2214dc29b14f50be614d82f88db31164b0d46c588c6205a0eac1d5073111ae0e2846a888b56e422246bb8a3a2e9a355c51516291a9e1a896788d37166c9ef4699881e49b2284c4330a1105a6153816884ab169c12a415183ca0542343c35526911a16281968e87db166c1f644e985a613a233dc43315d119d603e96a88ce74a8cb4446718a6e5b12312c40f0745177e2ef95908b9712fc9cd45c7897e58422c3c2cd214d153e294926889df15b4a1144ad897a285a175c2eb0e1d108e31685310c550fc60cf81e50e390bee19596a527c618f42a595d710b9064e317862b240214cc05fc4b9061d019e1028c1e80cb14a41be84f3010249a2031c4110e0d010e2af856700ca02fc0218549096a12e425d860905f6019c03180bf00ca010c25c855f096e12ec8e1806d8abe00740c382a30b6e162a033c063017e159c03280430972157c25a86030d0e18240338549096e154452884bb093e00042b1814500da23e449a8853123a097c0c9891f07460eac1be8023043a08840428a55103e10040e991808327019402184bb096a12e42af8567017e18242a4819305f70bec10ec2691449064e0328043096a01b44928505096e247418d84bb10a612e449a825f017e17ac04284ac80db018c05f856700ca010c25c855f096a180c343806d0976161c30480670a9212dc2a88a51093e17ac00081450cb6064c1348221010a189c00e818703d615e42c5922f0522169c2d982bf2c8608c410e82d507e2240c45d89b5137225cc0e492ef0d8213ba1f8c3f1134627fc21189dc87e31af41f888b71202267c4b892ef039213be12f829722150fc61f888cf1182108e12f910e87e31af429292ef20de20244eb86d504be18ea118c5871092217c4338a4910ea5b8c430421d836a031437886f722121fa434c863b13fd06d6128825f12d5064e03281b50085060e2a48a248123064c8ef406380ca010c2a484bb144a018c0328043017e12e42af8567096a18243018687084612dc2a88563028a09a40f5817f0522162c87b95d680c701940218551017e152425c855f0ace12d430486030d0e108c03180410a2612dc19e80010ac605140d281c122620784b2682430c3a088435484650cf2189c0818a2b099603d49ce80910b3e49ba048c091043a3942031c065008602fc2a484b90abe159c25a86090c061a1c25b8551097600042b180630b161644b0281ed2bae0a4435485c3034a293430e81bb08ca1e9433c8a2b09de513c0c1421d84f6393c0c5418398b230cc6248c8d242e3022031ca2504d2061a021c06700da018c1f881830086087420b8413007a0cf4118824088d3269445d8047105909064538905008e207210ec18307e2018c020806d00ca158c18787030cd60a8435587f88087060c1f88043017e01942af8563081e5b841878a3f0a6222741d185d50dbe0da42fd859083070fc403180410306010c033806d00ca158c32d821d061e14c443e81c111ae22ac4908931255e24ec2e583f525de202c3b685c6843b0fc4032854b043a4e8c34d83f10a9608749d18065067a126a118c14500161f32031c04300ca018c50a852f01b758e4187406380da019406d8063043a14c4381823100ba0b5c3e24231838208c210ec183008601b418784692cc6158c1c181c11242516c10e40638086153c06d818300ce01b403281450a96144429887030ea64a542ec88f911560174490893b0606071c0f782d30516207c06783f7023a1c5436b80630046038e2fa8c4881b701b4032856301b6038c207830f2dc214c43818625054228fc16b8b4903c6206c0de40e381b6010c032856310fa16ec18786a9081a044a06dc06d00ca158c120881b01c621f49d1830f0e76036a071c06d048201740dd881b11aa169c032865b082e16d418785110a4e1c0c3a9828b0522033c01680e28483010c032856304820c3c381887d054219ae16b94208483019c2b185a700da05143e493a30b7616fc35491312cfe5934120803d189217d44538905103a243c47e85232e021f84165871504720474067810e8beb30740ca8b5c8307010c0328563034a0fc40c182a10b7e153e3e4830e84634abc644418380da06941f8805d030608c21f8c04300ca14bc187854f00c9) (ReplayFast.packedGroup 6 0x70449645f7808652a21b7c26700863edc1b7929f09f2271a133c7ab0476159c00080430bee297429784f904cd17de02184fb06de099e0088b42847721d42e3804304ce13ec1b78b43002208ea1b7c04309f6089c71b85fb0bee25f211dc8750086089c5a18b5112fa2acc19e9143096e119c1ac830f13de529412290b512ce1e3411d92a71b45099e1b788750b8e010c11385670002099c21788bb138e2cc44ba897d09b20dcc71a8973253e12b419e4b4390ea010c1138e11209e3ba2598c0010ace10bc21980431566511419e49c78086089c0008ef71f6e17ec9f78da1048a3f3c11d89569177099c43a8043044e1844a6c904f0f57004477b4611802238422fdc8751c6e0a047aa45c78b3a166c7aa426788360dbc43a8043044e132c27c852b0a5a149c94f93190866099c71b8f551f6e16741408975169625ea133c43306de21d402182270b36099c4f5897b1566197ca1c89e908fe0e2c2ef85fb168609143d1447f90ea3d641408e3a84cf21d42cd84330a22152c1b787ab0086089c2b3800104ce183c314802d1176171cb6f838d138e1afc30888b512e204d419984a308fe1e6c9bf9092938f010c113898713420ccc55948bb8bbe0e2c021822710ea0e341b7859b16963ef2308c04316962aca1c6c9751396197c4e4438b80861a22133c43310ea010c1138b43071625d44e5865f0c2e18444e4895d138e099c2e5438b90ea166c1b78b4b165e3bd459890990eca00341c5838d11752d2e199876496875294780436f8f5621d402182270ace158c5248e331f523d447798975209e13ec27c852b0a4e152c2a4929f12f63e9c1da83331f5e25c42dd836f0b0607cc31494a4968302ec12294a50fba259a375c55f223e0cbc25b8a16851f1bac43a901f05022d2c14746eb808605143758e7c967705141128001127e22d44bd8153015e327cb5f8d5a8f5721d4021822716861eac59d8b4116a22d344be4b5189a6136471c4b4d96861eac59d88750086089c5a6904f1dba0044b298ab2969f00445594b4d9c220044b298e34968321d402185670002157c0a284512c562d041128b4d169e2534330868912a52d3e5a088750086089c1058f5f209e32f25a6c8750086089c4be893f09b22d2e1058e3e967721d402182270ace00042af81451c6e3d54140897d0bee1144b158cff044a2d2c7e647ab968621d402182270ace00042af814509f613e4295852708a21b3c94f9625086608945a487ab1c6e3d5467f8b3b1f992d2e105893e969305141128043044e2acc503c2f3127d1eaea6c88750b3605141128043044e5884140828f1c7e082c3d989550f56281a5a1c043044e051473e86eb168625d427d84f90a4e4a7c4bd83391d1d2d0e43a8043044e05147018e7d209e3a425a0c8750086089c65b904f19d52cfe0a2801d00360da40bf4b278ac6170c2354b218abe158cafe839f25820e1450983670fa921d602188751e052c5658a8b2125a638aa590c27d04f6398258acf5b1fce0a0471e4b098b9242d2582c359061d2c0e31495370c5d2bfe0ee81bf05fe067257ec5e72cf6137c2174af785b61ae2578c27f03ed2bae2038a108fab0f1c3ea41b195d606cc0d88ee295d730b40d78c428ccb169c33281b328ad2ba620b805a95c3168c1c18385078a299a56dc04321d12826afb8c7a85070a0c0ce44e189c22822215c30f097212fc2154ac3809e4a4a3c2c76b0f092b062248a66957f4bfc34782b523ed2ace5598f532a8a3892559cabf15660a047e24abf9c6a09f47294abd889e178c2144abb881a0dba559c27f04f63e02558c8a72bdd0d3e52d873b06790c9e1a78327080a48624f7c49313dd2abe1978a23223d2a6e1b1830e952b023c88f4a8f8e023dca53ed379032529eeacc8d5494db31540038da294cf137c1874a559ee22926524828104fa38ca524d1031c4510ee687843b200610f4806443b8876417a068ca8301a22aea522c20b1b6928f60048c60947301a48904a3195fa4f42517c195285d28b6230911e940b12cc9eb4a039e26134c78449f7897a0c3a4facb7b2b922df2369c59d0da526964d28b809377023c2af95ee934b003c5d8499397b247a24c6c043283d253e25d96e0920312e447ac4112dc123c625196b291b3236446b800491df0c4c89c48e38026215c00248db8a46047245dc51b0666128cb4548b9896e125243ec30310f91c3e343870e91674ebcb1e80f2914f023c1cf9194913f023c86795fd258212f43eac3d7061d1e2e9108e6e86a31f54b0b830e84530d44a2c408f84521e2c2bb8d672a1208a4047878b0aee227c666807d1c9254046b3951129723aa4aac8eb51fc6135476583411d0a39d4233827b273d227e3c5808f045215dca8088a729723aa444f8c1d2ab23ad4a858e851cea167cac248a78f1615dc1148d66913f1e2c1148577113b001c6b3405f80be541a44dd32d025521f60f5950690ef21dc43e8abd0be62b0243ec5f10bde2afa43bcab3156217b45574875801a36ba430c00d2b2521760068daa909f00346e847d586a254fa3d8c4bb25c508a61148efb04524242390d325025614dc8a145f78bee3f6c26c8fc68bef135426b8fd08ab752e46e242298f1615cc114885d1e7d154e11a88b88453213c43082290aa60214a8f855b2b9e42aa2adc84f10c208a43c58553010a35f4a8f94b91e32))) (q (ReplayFast.packedGroup 6 0x91431482e1047e07be131802083474dc44ae4141828a08942b1838709be04ac9ac83830002109c24481410a9a09d494d4141848a0514112804300960844458893d03462e1495494f0811b4d6419e8563070e012c0218227000205144b8815312ea02341128b49127e0ccc4bd8427091225dc122808b0422255a046c5510096010c11385670002157c225842d15fa25dc25c82450c06255c53582110112221a025c043044e159c0008563011a0dbc02581a5028207bc1a4828f070616fc2e1840f0a564d9c18784f711761e7c9e3842d08962cea147c04b03de0d240a0836f011a010c113856700020514294854f09ee2b84216879f278e112c095822516760a3c4a58857115a02bc6b88d87035a2f9a0f7c04b034a0dbc04680430ace0004b5684f703de1f543cf814106de010c02581a52d5a13dc0f780010ace10b42e38479028a05041b7804300960694b5684f7011a07bc3ea93c70002159c216844b044a12fc1ec95430d66089c1228b3b0f460a3c5218dac83df0504000856706de010c02581a52d5a13dc216808d0ac61da4113838300b622ec256841112e225d44bd830f06664f1c2258b488283012c0d2836f011a010c0008563028a149c27b842702820df40f7805d00b6551c20888f50b86253c09682ff06022cd43138221083d07be046836f02820df402580430a4e13dc18f8427034a159c000855f0ac605141a485bf0b86103c4a796e115fa1adc17f830103de088c11086032372189a0f7c04b000211fa0a0c56706de010c29384f7084e0004025808d0ac60e0c50a8437061e1e7c0a0936903de28940c3830704d211fe053810d08fd07be0218227011a0dbc29384f7084e0004025843715fa0c3c12281a502824da409585630706157c50a831f0b1616cc17485cf0b22159c3cf817d003a0a442898611233e042415981ef2b7621d62e881a503020ca4401c977011624fa308c0010c4e2a3423fc54d03df33ac66c81ad17a90506046836f0086149c27b804b086e0c3c2438563070606949d2814103de176220fc54d19d633640d78d0683df0c0c0f79506828302341b780430a4e13dc2138001009610dc57e841f0ac60e0c1878487274a09142b3879f142a0c7c0d282270abe162c00e805105d211fc12e8ebf030e59a494d82690a9a050223fc8750086089c23f8fe11fba1a544c444378ac60e0cb5183c506910c7e293856309720c3c18f8ae12d460d2218fc52709720c3c0d2856306fa2404207805b0b7e0d22025c36f011a010c1138563028a22ec02585270c220e0c18f84b9145210da18fc8bb0086089c1b7804b011a158c3088383144625c42938145130a200cb708a29081e46440cf898111fe15ec18f8e94900718441b7804b011a158c1c18a23067a010c29384f7044e22ec48d84892c9e09144c489570c261b3ea0d8f008c23010c11388bb06de012c29384f7084e25dc2b380010abe1b3c48d808d0a9e285456e897312e20c3c18d848725023bca025c043044e22ec48d836f011a159c0008611009614a456e84f70e97200c187404b8086089c45d897b12ea0ce40254437833e23fc74b831f9eb606545d2404b80960d0c046856307060e241b786110e9622ec43a8043044e157c0a28e351ea64b5439887670f1e0c7c5338fa7219e27da025c8bb0086089c4ba808d0ac60e0c4bd8a491312147435e836f0c221d2c43a85670002157c4b884a306660fcc5978e351ea63bd496a87310ece1e3c533911f085a25dc7d396951f7210dc45a82d3009600348b74a67871210cc25f937706463ee47d3839b14cd29261b786110e96010c11388bb12f6246c04685670002158c0a2852b2aca13dc1c18975085a12b425f897114520ccc4fbc7cd138f067c47f46118086089c45d897b12360dbc04685670002157c2b189850c2214acab294670b6a13dc1c1914312ea260421684ad12e2162c199857b1f7518460218227117625ec48d836f011a159c000862903e6271c2948add09ee0c3c2168ac126b21e7c9ba8fb312e21844af58fc2938f25ec8a1897506723f0a4ccc5830bb918462af858b0b6e0a8e151801c8bf7247c492831b1239171e20389f686df010c113836f117625f21b7c875011a08ec308836f034a471c71e436f9176023411d86110ac60e1c43a8043044e246c1b784d71df206bc0d68fd507b231521b7c8bb0086089c2e3897b011a08ec43a85fb06de38e42398d449177010c58a461190ea388426b8f568bf7158c1c380430ace1da4a2583cf067e0d240e0872b125a246caa186630d6624ea2e3c08d0ac64edc43a8043044e17ec1b78769144e27bc2e345fb811a08ec43a8043044e18442fd897d050253622fdc4d729c90dbe046823b10ea010c1138e3515663ee4133c4d712f908ee2b380010ac6599c218408d90ea010c1138567000208ec133836f0bee023452e85fb1c6a413c7a945fb8ace000421784b500864fbc51993310b8f107c1a481c106eb24ec49686631235023611d85f706de099c43a8043044e2d444be8ab3138e28541ba808d079217ea1bac87506de2d4411d85f7138e28544cc8043044e25f445d83ad0b8e157c528830f149212d44e8831b06e9271e1338043044e08ec2fb897d156622ec9dc833f06ba0c3a45dc23b0bee0dbc13388750086089c2b380010a5e10c45a8897d15660f741ed85fb8692) (q (ReplayFast.packedGroup 6 0x12ec04f8531061e0d9448d804d08fe1acc35c861f06020c0c2c2837312e64644208840d15bd16160d88c7488ff12ec18785630b7e54143e443658a62000445a8975008607042da964f05ca169c4c0861f2c9a0d944c28839104d027e0a088630976010c113897d12ea000439088b50a46159c4c4847f05a60704b3f9131094e169c4ab85cb100e43942c280cd085e02148d0809f013a1a2c49f88872c121a122e5c043044e25f4025856700021a74873865d0c1e08d430989871c2a26142e5842e90c7000439085670862161241ccc5311bd1c86021822712ea012c2b387d9083e1c84992812912f60b7c4ab8a7d04661f74b6a46bb808614b427c45438096010c50b827b04fa3992253c563038259fc8988a4d0b7511fe021822712ea158c48d85c31d4201346058c75192a413c62541418282010c11380010ac611fc20d87d90a86054c4ba88b5107225f427c8775253e14ac4bd8989015e129c35d891b0b860134b6c46bb838224042d386bb12ad21865f28d8b076e363241cc0010086089c3ec88b512ea20e448d804d10c2313c60084d918852186021822712ea00043ec88b51072246c0268567099610c443188bf12ae02b44308999a09e2fb245fc043044e25d400087d9116a246c02685670862158c122930327de170c7509471209e31d2431c97512360134021856317f630ec05681af12ae29e464a48398996000402182270fb222d44808957015a1d3443088392b623612430c04b0002352c2228bdf076e4fbc6a448398086089c82788611aed1d360218d8d1a8613646cd454388fe1f640a0804b008600042a184cb0bae1d3448088391dd208cc4ae88b101ae389c6008e31076e198c559896f253e4fbcb2748398002159c2658431085e12d4025804304f609f472b8c0d1c3e08cc4ae88b106e60edc023895b156620942088a688e9b175c26587d90096010c000883904f609f472b8c0d1c3e08cc0d6810112421d3412248398bae00042b384cb08621f6402580430ac63ba4119883904fe198c60081012606170c49d87c31c5920e62eb804b1dd208cc26587d9008600047c48c4f1c62040406b8245117e1d369f783b71565175e02580430bae09ec13f8d9a8baf012c0218d4304fa35522a1c47f0fb205043a694730bae1dd44e188c9008e20e42a1804d1259150e2b181c10a8647ecb264543a26259fc0258043044e05140f18a4d037a32d42a191a104451dd602196988baf51cc23f841b0282012c02185670002158c218914309f22acc29585d7038259fc89885a70b76293443180090ee9218e00089bf14a6272c43184a70d75175e2b185c311ea0ef42eb48f5808637ec13e8d948e9b11fc3ec81410096010c2b188f509f24a7c295852715662664774831f281a1d342e189f7142e19440d9827f1801285e02580431c5a09fc7cf49f7950224a24ccc47f0fb20504025804304f609f472b8c0d1c3e06b41db831f12422406a06874c91eb11fc3ec81410096010c2b380010ac610c44e1886f119202b44b38245281a4c0c9f7874d13e6170c496804d0b6251c413d8c4a8fb3159c0009477264a10c223fc1410086158c27d841f0b0a1c84992936702520b7c17185c30fb212b42ea886f12ce277c059847e8fb3107c02184fb044e00044be815312f6255c48d85d5016606b45f14585883e010c27d8227000216144be88b50c221d2426c84d72acd1d263a484d518fe04546f3474998f204546ed46118086089c27d897d083e50ec308800d1a991846269800d1a95175602185ad160e38c22d6d69700862c2a2c2c04309f6012c256858504fe3e247c88d9b189e135408a88c88b0b12b420f804309f6012c54f8e311a86389c60084d30466270c4648967009a503458f44ad883e012c021827b04fa50ea20fc04309f6012c1138e151dd225f41b7c27b2b0d05060258043044e159c2b18387028213dca4f852b2286107c317836f1dd202ec4bd896304f611121b7c41f06de010c2b18141293e0e1c27b852d00960c7c256441f86de010c2b18141293e00041c384f70a5a450c29585490a96132c1c1804b0ace0514122940d0c521d3401689990b8608fc95782ff04ea1fe459a807b073e5b7c3a4841e895b010c2b1949f22860e1c27b852b0996012c2b3847f034a0704b3f91310b76078c52689990c5e1e8c6a98d991c0209ec8e6447f8086089c2b185c308fe397c490891b15660ef4a39447f8096010c11382751bf6365413e81ad12350dbe02185630282527c1c384f70a5a450c295854b09960e0c0258567004200740f5807b073e00cc1b785bb03824abc13a837d08fe18bc080831f046a37e223fc001008613dc2a48567028a09141318187047e1d2417f841f88ba088c053854d0b590df602580431e923ba470d8f1b1e5e35fc13e87d886df158c1c1801d070e010c0a084f70a9600840f5807b073e527c29691430a56012c2b385d50b0a18a412287a306de3c447998d83233a38721b7c2450096549c18fc641046629dc523428fa89a5bda13ac04318d6325463d8bf5189630d413e93a08283158c1c3838309be05041878a17082200720a0c563070600049ac8141278e189c226966902122cd400e41418086159c000855f0282112c21684b90c12180c15a868e82834d6419e8043011a2acc0258567000205141128141085a580c25f81f10346) (ReplayFast.packedGroup 6 0x22d21e4c56707ca27bc8478628872b02442fb8043044e175c48d897d0e9a06b45f68bdf09b22fea1b9c243012217dc02182270ace00045089367221a4dd4217841f06e6175c45a891b12fa18442ea8749035a26621b9c567012217dc0008243142244349ba842f083e012c021822704660dcc981895706eb259c25685d486e72b6419f4347872a0dda13ccee90096010c34e4243828202440e1c40b2989050604881410a6e04aa0d9c4090b7905060e18091028209e41218c0103660f0c0058e248367010c7188ee9044e158c1b9834714820c3c1ea8e2d03660dd21a3cee90976131419f80111c4909e60a081c30122012c02185670abe0704ab28add0b6e0f5418784bb098a131c2c58629120211144b587a312d225642bd8e5c848705040e1809104f2090c00483768487010c113891b0eb606b43e1840b1c360dcc1ea823b12fa0c3c70b84bb0982090a13cc1c30122012c0218227181a2ffc13e891b035e302c1ea83c506e60c3c11d897d09761304603824392f610744bb41418386024402182270ace00042fb8243028222d44be891b026a146416783c907b63014606811d17fe2b5c26984cf0fde06bc6378c0b03f2297413c8651142a300c1f7840b081225c43af882713020d1c8cc43db8792090c02182270282246c048875b035a102c20f81f90ca10f260218227012217dc0a0897d0486070c60085d50eb607e420586508283070c1bb94430086070c0a0439584fa06b460642438386024402181c1048609e4559801106ef012c02195871dd109e61ed83c90ca1090e0e085a7012216dc02195652cfe17dc1138001116a25f44c48981026a1464169837709fe0fec12188270e3a197413c43778086089c04885f712fa06940e183ad12e6101432881f9083e17541bb95948487010cab289890382169c898967f08160054121865112e2255c29788f112f509e63478986838702440258043044e159c000855f04f209ec23f83950bee19444be840b080e10144b8832b12e6199406a888703861d6cb3f810d013a10bc57c89768387010c1138279009609ec1ca80910bee25f423f8651081610244c084070abe101419589730cca16142d38001116a146406a888709fe209c0ed86c302760fbc2b381c311fe0adc086810f013a008c217897722e2381c21a8c6e8b0b209c02181c112361d6c1438585071e13649458c3a872b1994025827904f6010c113809108fe159c00086850f3e0c3c20389710476153c4b983c50abe0cac56e891b050e0c6c4bb842712f6128c20489810816209c1e188b50eb6147c34f87210af24aac1ca913a8e430e640258043044e4be49dd857d220224fc1a2820517ad1a7e4b889810abe26142c5857b0af91a1623f804b04f209ec02182270ace157c27b836512fa0c3c25d84c1098e25ec4bb8985083a199406a888715561a1430485f12aed1996095847f809609e413d80910086089c2b185490a5e14a429b81f912f625f406a888708fe0f541c281c1123616b420e8977013a117c1cf810a8b5b1994504447f8086089c025827b012214a44be81f9083e11fc82784d72b1511fe04881f9083e010c113804b04f614a44be800918f2135463742798096024402182271dd209e423f85f70b5a25f434ec27f0012313a328c30f07ca12ec262833e88ff3ba423f800d0bad11fe048827906ca0dcc7748043044e25f423f830f07aa070448d869d09ae19447cf469d8cca3e3223fc2790086089c25d84c1098a0cfc4bd8977083a31140058f7486e714a414243658086158c2a584f7276d09e6048804b0086089c2b380010abe05143cf81f9061e1024203840506560dcc26584f915ba0f141e1847f130225c44b9891b04f20a1c18d897706ca0bc46084365840a081c1b2869d19ea114c7cd469d8b2a16ac3f8427981220f1456e84050816010c113882712e624fc48d8aab110e47cc0138279173911fe7748043169d0dce048856700021e7c0fc830f0086089c2b193b70fb2035423f83730d0a2aac58a88868d0b24fc45680d7129911fe0258043044e05148ad8e8d1d0213644be43738ace0004217804b0086089c102820706ca09fc4be888709b202746774365808633e42298fa283f3159c000933e831f0514b3f913104410506025827d14f5024645d8090813f000448588fd01722d1a048c1410086089c2b1814512ea027c1c183870122246c0fc8365050a0e740c789c686cb010c113814112ea027c2b18383070e024448d81f92286132c025800109be14ac29685c31d4222d40268274850b010c2b3800109ee1e7c187418f831a450c2b18383028a0e74208840d031e0a120fcc145129e0e74208819f104e23fc0c7c04901c502462b1809f070e0e0c021822712ea05040a281c12cfe5a4c47f818f0b760244207894e831f00040218227261a22d42b381450a560b9427b964d0f3e209c514804701c50246021822712f600042b1809f070e4c3445a8135028a59fcb4988ff0382169c02585671312129c35e82d312ae18bc05c86170d3e1e4c6c18d6d101e063c1158090813f010c11389750282159c0008721116a027c27c877503f214ac4bd898906ca129c4ab862f0172185cb6a4365813e010c27c852b02821dd40fc8001044e1c8445a89750ac6246c2e18ea1009a515204fc0010086089c39088b512ea05040a2897d10c6)))) (q (q (ReplayFast.packedGroup 6 0x15c09981af00d211cc0cd810f1776410c47f8887005622f20d5c2450ace551c16f862901ab00b411f40d381aa0172046c043044e012c05b823312ae02442b1808d01a60e1c27b852d2d5a035616e87c481a7010c113804b016e08cc4ab8245016202442b387d52a8600b4263823f05be0f6a046c043044e012c05b823312ae091405880910ace0004216808d0faa12fcaa1408d8002159c21884df0122158c04640b78086089c058897b0122159c0008563016e034c06a8431035602361c18a5b08220c3c14293c7011906ae05880010ace02dc06a842d0086089c4bd80910faa1e7c25f81532a8602cc58840d5812202c4021822712f6034c00085630ed2159c2af8145017613dc1b28387061e550c01684bf0c7e131c2618977223e050c66f40d38ac61da42b383d7070e137c296852b2d5a02ec3e282dd0c5d02de0218227016225ec04885670002107c52e843109f21aecb5688b50f8a02e416e89568163010c11380b70a622624299852f0162246c3e283030a9625d406985a90bb22602069c043044e02c448d80b70a5e14cc3e282dd12ae0c042988989000222d4169852712fa15242b18a3f0a220244020804b0b963cd440682330e2e13a205bc091016e0c3c03880d314b60242069c0b7061e0fbc02182270162246ca3389890d7a024402080010faa28542058409080a1ff427c8971104e26044b988b512fa04ec0ed84ff05a61494069885b025645c48b984af0dc226143f7802d023a035444384a9048e25da095c973028a00a457f88fe81a704ec25885470e5a1fca05bc043044e02c448d84bb096e0a8c0218227000212ec058891b28ce02dc2b384b90c5612d4048856314b649dc561842f0f8a13e417f808d07062cd431340b78086089c058891b05ba506405b87c4816302c412280b101220694a0c805d038602dc18082ff0086089c00084bb02a612e44c2825f096a25dc45a81350a5e4c0c4c482d10d7a015c2238563028a122417e84f7070a25f459a96f109fa029444388ff0442034c0448aad0e0902de25d852f016e08fa058c1a50122010c11380b110b612ec0d581c30a664f0418782e70255070e02e84470a5e0c3a0d5c043044e05844ab4141808602f499181af20f2136473140bd9f0e06bc82a40b18086089c4ab80b1017904ae021822713120694048812b09f225f479a8ea10b5625d420489808257158cb5183c70822016a05ec2c9009605847748d7f03562c6c0a28d5704a204e405e804b0002158c0fd8207040a07fc6c08c9b146204ac053860f083e4c4c525412b828a355c00081fb040a326c22980a68123010c1138001028204ac99281d102a622d413c8957015a02440e0891b17c61f0c1478f3081230504021822703a204ac0488a150a5e070c1e2830f097208ec48d913100d908ee021822703a204ac048852f03860f1418784b512ee12e42af8a152d06289c0a0800102a64c9445a827912ae02b44b8804b066e12645f7823b046a153c6b9831b12e50cde4c285a70ace183c31585b31302073c1e442798282010c113800103a2054c048812b142a25c42589325116a14bc0e193031202091431189891236183c4c282d10a4a097c13c85a7078a439c1878809096a1b544bb8637247a17ac54e8541127d09e60e88043044e240448d8245012204ac50a89710a5e070c2af856314360e14195897309ee109c143831b12ed074609581c30122012c02185d707f609ec1a38377046600445598a27078627bc0e094908257070c0a08091025614dc1ea81c1066e175c0e889f7068e09e460043378122070c09583d503820f3c0fc85370282010c11383db12362f8c3e1837d051f06b46ca412b8282024402182270ace0004095828f06e610b42e383e912f60f6c19b897088ff00245f444358b3a421219bc3370ddd0ffe0088d8a87f754942eb43e980860a3c1f48ab2868f012c021827b068d0fa600785d686e70a3c0a0812b0086089c1b983db001e2aca1edc00107b6054a1b9c091028204ac14781c306ca0c3c1b98375281a24042b1804309ee0e141f58227028a175c48d83e9073e504c0cf875b11fe17d45f243e98002054c30785a70ace157c1ca8629130a16cc3578981047e073c13083c912e2171c8df89770c12329a1e4c3ff0af64b721cac001028a00b425f863f12ee050c65343758ace18b4016872b0c86061a1b9c04309ee0a3c0a0812b0096089c122831f0bae25f44ab897b088a02ec566823509ae380218fc64114ee21aa147c001028204ac0e180910086089c2b3855f28960f0c19f81c1146e0c3c39593ab085a550435982450f460a3c0e88153123619045f741d1838205042eb85430f8627da0e1c0910282070c0e84243881600720e8c1d1012244c40a08243142a14bc18784b900d9090e1b9841f008602440e895650282012c1138567048614dc480831f0c5e175c9f88b3684870dcc20f804301220744ab2814100960f941e4812b067e0914395831f0f462b520e8c24306e6074420f43738122010c2b3800103f22974b4d83e483a30dcc12180910bee05040258043044e0e5411983fb086a285429783e5061e0fa424381d106e910d60218227012205041218373072a012c11983fb0bee159c0008a5d095a1754437896713be091405783c90a6e23221fdc00102a6255c12283c90a5e14dc1edc97b015e) (q (ReplayFast.packedGroup 6 0x445a82cb0172047c38a8787012e25c426196a7061d03560218227005602d42dc89750b6a26041fa86c3011a1ab405b89570c1e169c04880410002187c4c2825301a622d402c81350a460b2c39d8971280e12bc3ef87e90f021fbc3d683bf023a0dc426884f912f9034eaa380b58086089c05b808d005602442b389890c5e02d448d81bb2782010c1138989016a246c05b8567011a18ac31784b912ae0b34307802b0b4e0244020804b0002158c45a881b07261494029830f21ce25d4247880d293e1c5c20f82332ca902de046860f0056169c048804b0086089c00080d305da0bdc05b898501aa4c0ca0c8989116a02d4292891b21ce06ec40486d5047e09941308153127e2814104937a816f023402182270c4202dc4c440d581a602340158043044e159c318862901aa55942d9891b039e260206ac08d0056159c31886290d5e034c0488043044e06ac11f805d04c616d446f81d91301034e021822701a62624aa38043044e0234069898900561abc11f80010086089c45a808d01a6262431089850d824c0c4bd860f0056169c04880410096092c132826104c6054c1ed893f11be0354167891b0b7216d44ba898107ea1a0a06ac51f026a047c38987ef0dea1d5c10087be81a70234307802b0b4e02440258043044e159c00086930d7a02d448d81bb016e26143149419116a04d429282d321ce202488486d5047e092c13282610eae054c49f820326f502de01580910086089c05a891b0376035205ac693011a183c01585a70122010c1138563034a0b4426d85c30b7a0f641f085f7061e25f428b90e710121b5405a872b184e1dc205ac043044e00ac04883d90bee25f41f0830f07be023430785670002157c4c28629142a12ec528848912e2054c7038133068a4fe2046c02b0122012c02182270ace00042b18145011a4ebc4c480b512364cb426d85c305a20c3c1ec8051093e17dc413897d0276073405b8957283258644bd8a5d049600b41308e05130a07cc087893e816f010c113808d275e26240158563016a170c04883d90bee25f428b891b00a2209c0e6813b265a136c187849f05a216f435e85a70096051405b82350456056c87388df1012203c61381ed0daa477c4c286390c6e15e4101817f04d224fa05bc043044e02349d789890056158c05a85c301220f642fb897d0a2e246c0288827039a136c99685a700820004383841f0c2610ac4c240b5811a00ac048804b0086089c2b3800105c602d4122812d12ae14cc296823312f60d0421880ba816b010c113808d012201544ba804f104e0fdc0208001016a1f2cb0c879502a600b446f898503ae127205ac043044e02340488055009e255c52d8043044e02349d78989005602442b380010a6614b44bd834108624e9c30b8b3701750236015804b0086089c2b38001116a02344c480b50b72593c2a485310a5659844bd824508624e9c4ab80bb017208d459b40b58086089c0468989000222d401580910096246c02e8057088e0f641f085b3142217dc9b08981093e25f44ab81cf0a3202c4adc80ad165212ec42d40b18086089c4ab891b059e00ac2d380910082012c000811f0e261c5437a8737036e08ac0ad88df0026030c0a9408d8086089c0468b110002010c11388b505a61494349802b0b4e0244020804b0ac608dc30b861309d225ec4c28717097200b440681c310360e4c029830f0a4e4e9c2e5408d8002010c11388b505a6149401585a701220104873880d0e2e13a412280b512ad00ae0488043044e02c44bd802b011a25d48a180b702561acc4c4814101a6255c30b83391b9505060218227016e04ac3598989016225ec0a081f30c2e00b4b0c8956828302dc021812b0d66089c0468975005637e409682e31d4104ae05b808d0056010c11380b112f602440258567000204ac4ab81411312185c11d852d086225f42228e0109ae379211dc043044e02c44bd808d0256255c04880b70282262430b89750056012c00088b50f261b6cae5908a8283010c29c86b505ca017205bc08d016202442b380b7025618bc29c86b10f8a0172095c12b012102de04680b10122159c05b862f025706ac06940b780861ae4a3396ec811b02c404880430ace023405b95430c5e559429a934105ce111c18784c706e902de0218227011a255c01580b112f6024411d89890c2e02dc1eb81f9166e107a05bc043044e02c44bd808d12ae08ec4c486170a3a1af405b809100821cac4b884a304a21f5418785f702820fbc2058409080a25f448d8827130225cc095813b03b613fc8b842518086089c4ab802b0162012c2b38001097e10b42228e011bca13dc133423b8a6a1aca05bc043044e02dc4c241418162010c1138567000217dc52e841f028225f20e8c1451cf63b4c0d78e8a821f1b0410381ff2b8102de0218227016225ec04689570c2a00ac02587931b0637e4ae5907e811b02c40d580430162159c046824501aa550a046c043044e02c44bd8001116a147c015809100820afc17f830106060b8416e811f12361fbc38b880d048a262435e897b0a3e04d40218567028a183caa190e70b5626049da8c270bbe237c111868b039624fcb0496328057010c11380b112f6024402585670002051405b823312ae0914a06808d03560f6c0698265075a17dc52e9543047e25f426382ff05ba38142ea8a331236) (ReplayFast.packedGroup 6 0x31625a84b9093e00ac0678043000203bc2a6815314de06dc37981b5018906ae015804300020a4450f82ad01de00fc0a9c6c7090e19ca08ec02b000203b4174811c82670354048804b0a5e010c18081310d6e12d42af84b90ace09a430491310616154452f852f0ac605f489385bd07d6121c15e40d5896a12e42a880910096157c52f852f0056010c2b38001028a1224245862b07d629f4ab285b30b16061c00e810f04d2144c0768609014e00c457282a5016f004417940918096157c52f852f0056010c2b48567000205144809335048a503431180b504c603cc076860f02fe15e42c58409061e27bc51d849f09761224363801d0a26467c8dc94a70c061cfc572801105e62504471895112860fe412f860c809700ac0218001028a02440d2804b048a50349818623016a183c05b80d504c608fc04a847925c60bfc0e180f301da127c25a84890ce646dc04281430bd608c43f289ff119e267c4eb96e51369035602582450c46503405b8020809714bc20180d5012206942b381330096309ca9c93d90c55050619487e5198e2442099c1330a5e157c0a0830f097212ec2c58186828303540998091034a01042af8a5f0056010c2b381450aa20f341e384050796102c9008447003a048406693410c56050432c817f2342079407091d904722e6c5ca81af177d05062b3862b010a102c20283ef005615e40bd863d052251bc0828141143e096415782390f3221cc4384141881610140158043000203c421392df01521e845718239174a27d45ca82331c850476083829081ab14bc08e830f097612e40998091034a010c2af818708f2162c0a080d505d204d62d986b281ab0bfc2af830f097212ec0c3858b004205ec2bc92e3096a127c020802b019e051416d80d504b208842f580850d3208c40da80c50de21bdc3f787e90c7627fc9cb88ce81ab0c3c25a84bb0972127c020802b019e010c2b380010abe029c30491b70d1603bc2a68135083613b44ea81b7036a03140d586f101aa1fbc9cb896e828314bc08e830f09760084099818702f615e49718479096a12e424f80410056010c000855f0d6e0a44149814105520abc15680ef0a9a04d420d84ed13aa29bc0a981b790ce142411841538056033c0da81ab0f8e03544424141826614bc08e830f097600840c3817b0522010c35b857925c611e425a84b9093e02440d280410abe297c01580cf000203cc0768a3505660aec09a841b09da27545718141036a06ac06a896b127a25840a9896c8357000446788ad118623440a9c08b0f9d050600e80210ad2000442d885f10b2219c4718329063607c47a841358086158c24c876909e504ce04881a50a5e00ac0008301060e00b40878133023a0c3c25d84b508f2008497180ed04d2029c8db41338a5e00ac0218567000218ac9a084db07b20c3c25d848908f2047e27980f2823b14bc2a883cb0935045e3f6831d29e5034e021880301a624f44aa8953046608d432f8e0081a707c40458960816b043c17a409181222474020802b019e02d423c802110a622ac25880d51232034c16a876281ab0b2c056811726d902d604880410a5e00ac06784bb023e0c3c48d80d30812101420589191262247c40f801f0d86076c3f9813b114a1b8c36b808521ca50049828917013621fa048c0910022024419880d500a6015402195650a5e00ac000855f028a047400e801f04ee12ec13788a503be03b43ea849b2d1205fcb3a955b020a1374123881909de1a2c5718f2315520e3c55140918086158c0488ee9016a035409987691dea3c7c13e811c8267132c774852f075a010c279812b1dea3c7c5fb8f148257121c51940d580aa00ac00080d501e502d60488ee9008602d425d811f1466246c8e88ef4816b0244774852f0086157c0a2847925c6214c22381c311565a0c05a8ef51aea3c7c7378b91015a06543f140b5896a010c2af85630ed2121c4ea84f30bf624b45018f06812314bc02180010abe158c05a876914660f2c1ef848713de1a9c0489375097212ec57b84f3048a11e497180d5123222ac4ea893510a624ec05686130bf636ea05ac0b5028a047448d811f0042007497181eb1c9a1f3447c410f8086043a08fc0410a5e00ac067804309760c3c0e18409080a102c09080eb01be24c400f881f051a24b443f86ff04de287c14987a8823b14bc0158001028a0154029801d003e12ec13788a503be05fc18787d5092a126c40d81bf0812101417f82d727c625ccaad822310e624fa087c301060e0a3206ac04300aa43c2069d40d048a188c05b860f00864c0c020802b019e00040a284790042007407987d104c605fc2058a3b126a214c49d88ab0af22bb412f939728ca18e205bc52f0abe051425d8265061e01c4204916b003d02d613b8091001a02c60218d9f1b1609f46e640918a5e00ac02180010ac61da4519848709e612ec23c80f2811b0ad4159875880bf1c9c4aa402b917600aa025c40915d100ae0488043044e00ac05a80d3009626042d9954700b9012e0218227011a159c05b802b016a1ab404880d309b60c3caef849f12ae246c02580010ac617140e785bf07b217dc4be842f083e08cc02f882700a222d428c80b080bf00ac04880d3011a02d4357805e81a7034c0218227005602d42dc897501aa25ec28d808d0d5a159c05b86af0a7a255c2d380910082))) (q (ReplayFast.packedGroup 6 0x18a40bf80c5057e0bfc16f84c725fa309c04a857927c60c3c07684472ab616f434583ef080a027440c81c506e22b8c543814b0cf604cc0888994829720cc0148906826712842828111123a268c4ce85ab14e104461cb831b0ef9036e04880530096047408880b5018a036a088c1330122159c025862f00a6047419f802b008600042af92fd1f1e437400f80850b1e17ac880941d081654e418785110a5214dc06290f12c1e03bc03d8e4d013a1f541f081110296070c05d87dd12b225bc4b0895b2d7622c20e1c99513d6273446296bb1355052e0a2811f013e02f47748b97032a39ea05ed4a51f9e02f4a3e41338122159c025862f0f46157c2c8804b00a6024408e802b0086000400f840b061e14a429b80c501de043c15680cd051a040c181807b07c24dac12e906c823b159c000855f028a131c3cf84c10b2218a488f82450f461a8c06488ed13ca26544e691b50b0218244a58ec9078234b2048c053009600ac00085350122047417f830106060b8417382db01da535c09984c70abe130488f85350086000401580f30ace1e7c2799565028a18b409a86b307b20674064855f0ace18244748601053e2b92099c5350122036a08ec0430ace1ae408e93530a7904762638113061d024629a80530096010c2b3826f01222844263811d047e14f208ec5350086159c2af814506060b840bf862d026a162a048c09100a609bc0b280432aca00ac00081450aa2033408e82e7088e556c54395d11bea364c6d38d670b3a052a08ec55f080a0cac029826f0aa2033404880432aca14d4025802b0ace000411f853d0d72136c1e2813102660274076409180a609bc00980430a6a012c0158567016a0b6c50f853d051a131c97e82ad061e378c202863480a7012c0a280210122007420581eb02fe014c08e853505b6070a08ec053016a075c025833f075a010c2b3862f023a152429b831f03da1f5408f8dc51bea377c1f68dd283db014c05a804b023a14dc18f80430a5243c4015800101de159c317801d0816008419f856329f600cc1c293a50b7a309c0ecc7a3023f2cdc6c1411d80a602d42b3804b0c5e02440108145003a07ac0bf840b03ae0c3c08e932f063e07cc0ec411d80a602d42b3804b0c5e02440108145003a07ac0bf81d7067e11e418f81f300db1e8ca4e4053812200840a2801d03d605fc20581d70096157c062830f03da01b41228053023a11e40f9811f0e9d07ce0368245063e00042af8145097e192488f8143044a07f208ec0c503d604c4a7d81bd023901b62b3943080a70bfc0f6801d081603141878091004205140f5817f03ae012c19f802b0086159c2af824500a601b42c584c905d204841f28b3d16421a3c0f9860508b208820f9c02b028a088c33a846280a7091417f81ed003a102c062830f012200840a281eb02fe075c025833f0002157c61384bf0c92447c0a1822303e6014ca31831f03fb0a946538e71139a258430b89dc83e70314015856305d216f409083ea83db007420580c5061e0244010814503d605fc0eb804b067e00ac02180010abe559493a80f301da19cc19581c305fe0b841ba831f026a1acc2c5811f097e19248cf81430446329c57282a5139a25843ee8e708387010c2b3823f0a7a070c35b4091804205f4048802103fa083208fc0c50056010c000847907b2047a048c04b005a043c062802103fa0c3c264826300860c042b3862d0d6e1e8c19f8563028a1be444c85bd01224b8c23c81ed063e11646fc8e711b3235b43668b8283af00840eb81f303fb102c37c41f38ace012c0eb8001086200ac27681f9067e0f9418793c703db043c183802b00024b8c23c92ba83af075c000804b0ace10c401584ed03f20cfc2af8187003a162c20583e507c611e42d98629048a0c7c0ecc7a31be5075e02582430393159c00081f90e95070e2b3862f0c8628420d5c27d086903562b3862f26f20c7a062c02b000214a429b80f28123010c2b3856307d614f42de404b809614bc40096390097012c2af8a5f0a5e00ac02185670002158c0a28091018a12ec1378013061e102420280d5035604cc2c5817f06060c240f28131051a00f407980ed237213cc26e8607150e06dc4c58943135226dc4da89b30952141c23741b7951621cc47d413384de101420480cd0056051409984dd020a040c3b7815384de004c02185670abe05148dc860b25f215e40bd8291057e2a1c0a98a8b15ea2a2448788fb103a07fc0fe90e0835714bc187802b0ac60f0c51f84ed0929054e4ad8943276226cc416824d053a4382099c4050026000469580a921fe18d206ac52f09760c3c01580430002091cb388427092a0f0c27940c58a5e0314121830e818b012c297802b0002154425a80c5294e1f9a062c0d5096a12e42a880910096157c52f852f0056010c2b38001028a04cc0c3801d00da15e42c58513026a03149978131057e0bfc11086090d1606acb3881531c1200fa0d5c1850abe159c304802b000203848cf8033085e12645728331035617440458cf1124a27744eb886712c22b1c0e48613228d022e43a8329124a022c48b41ab8d8a045c194895912b606d41fc913e818b010c29780d50abe12e409981870b1604d40258551003a144c011817b0af201b425a809114be159c0008145023a06ac17f82210c121a2c062948d233e10bc152843b0771) (q (ReplayFast.packedGroup 6 0x43c404889188097009c2038a15012a2374044804b0f4604cc07e830f0a6e006418f40fd804e285404a88dd0112012c3d1813300524d641ae800d0175012e20380430a6a284402586b6812b00a40138407142a010c04a8537275e0c3c07e814b02670244099414ba6b2046e1ae80db88ae02ea04ac029004e285402180950236559407e80db0267010c6cc8dad25ea380208dc02b019e000446c84811156022428f82cb023624d438984a50c2a1e6c2428d82812b00a40138a15012a14d406d809101fb1e8c30b808911ed036e18f8019187902560148027080e2854021872b061e131453b80910f46185435b804b11e502460138d991b062fbc56a81af07b237e2025c14506020c0c0484029804e101c50a80430ace05144b1802913d614d4ab28a110e5624a4262862d0a7a21ac09a93af06020c0c320804b11da02461b6817e8097157c0b2815b111a16346bd4029804e28544b180430ace158c349862f0052012c47680910f4600b439596270a6e03144f190f1125216f40ad85ab1afe08dc77e4091804e285402588ed0052159c349862f12c6101c021809100a6131418780c50a6e43c44628015125220d402b815b008a30e2048c9df0056010c000814501e22c045a2894b05560abc48589e90292197476d404b8052159c0138a150d2618bc02580890f4600640294089805a437a029c9df0ace1a4c31789630086014c4bd86631fe23d3c1198e0080a7277c28b85670d2618bc4b182cd0056033c02180df063e43c44628d991b06046c49481af27fd012e203802b008600040a280f1168a03bc08783090a6e18640bf40298ace009c50a86930c5e258c20380010a521cac18787a3098a12f443589cd0052029444a80891a161fb467340298ace1a4c317802b01ce03844bd831f118a3664a818dac804f00ac067804b00a6024406d8013012a009c07e8e470266052c4ca883513d626ac48583fd0d7a00a40e1852901d6039c462889529ee14348be82eb093e01040228811034d070e1378013106a26ac01486bd07fa04ec4ef851709fe1dfc4e69267013a02148d288948297391c2b3862f00260cfc000814b12de26e44d18843122a0fe42518029038610c429f41c38056033c07580e711a6228428f80b9159e45f20a5ce470ace18bc1378013067e00ac0e186170296039c11c8afb172d052e2b380010862052a0e1c51d0d7a00ac0678959104a256c47e84a307f204ec014917d0efe074a099c0db01fa014c137802b0002157c2028133019a0c3cb44853701de027488f83aa829702ec30b84572a4d03f602980db04de00ac07e84050266033418796890a6e583a099c09500a6036c00980910096010c2b38001093e131c3cf84c101921e8c33991b50d46265441a89eb13ca27344a589df080204ec35e923d09fa145c96640fd804e014c06d826f0026012c19f802b0ac634ac01e80df01ce040cb288057070a4434066402780a6036c009814501fa009c088c3f1007903f6062809500a6036c00980910096010c2b380010abe1014187849f098e1e7c26080c90f4619cc88f91b50d46277c3048995106a27ac4bd89cd15de100487e40278122159c02580950c5e014c06d8013067e00042af832b0222009c219842d017603f40e1814b1056209418d86170265070e05d896f13461f7418d8fb3046636ea0a5c5670c5e0cfc0008433085a02ec33d814b038625c20a5c13b0cf60ff428286bd0a3a1eb440685670c5e0cfc0008433085a02ec0e189590c2e161c0a5827d046636620e1c51d0d7a4e043b583fd0ace18bc18d81c30f4604ca0e1cf8f0af20d32099c00d1b7503f6048856700960254317833f000210cc21680bb0cf6031402980db0026010c2af85631316256c41689731372100430b813b21fa1a8c4d7830f09e61f5456e891f17de08cc21b4027822202442b3804b012a18bc029802712b625cc4d489b90c2e1e5c4a181f11e0200346d640278222014c06d826f0026024401580cf004e20ac42188271066128c1fc86bd0a3a1e5c933809d1046021440a8295026e143407e4027818a025402980db04de024401580cf0276070c4b789dd131213043cb9267013a0b041878955010a228420481f1049a0a54013850d13f62b4409941c3822202442b3804b012a18bc02980db04de0cfc02181c30a1a074c30b86a3019a075c44391ad1126052c34681f11105075e04d809d12ee25240f8814a83a72584442809d24cd070e088851d0d7a025402980db04de00ac06781c312b225844fc9267013a439404293051109070e088851d07fa04ec06280910ace012c04a862f00a6036c137833f0056000430b82cd0d4603341878409038625c44c08977094623c404e96290b4e03b43fe891a838709bc066814b03e2070c04d809d1291070e13780cd010a0ff40e1879721fe241c8d288928387147435e83fd1282220c25182992bd1052e30b86ce82230314048856700960254317805301b609bc009802b019e20d44b189eb135625ec09d86bd059a04444e684c10f2e499c187894b010a0274204824d052a22544f1850d0267076c5694111906a265420089ab0abe0cac0a2867b0a0a0c6c08883f11215044635e813b008600a40e98297175a2e3c5d786970459025602980db04de004c048804b067e00ac02185670002158c0a28245281a1f4405a823f0c1e) (ReplayFast.packedGroup 6 0x317c61c823317f102de0158043224602dc187813501222c0416d81250a4e06c209ac02b000257fa05bc001014a10cc01591230a92189c25e8459089a02dc2fc81451f7e07ec01580430ace0004111949705fe03c429e84cb0f4608c4990800d1c0236b4af88de4816f159c31495ed2bbd02360f4808d016e0c3c02186b70ace04d4aef820b047d04d609a81e9011a02dc021800103f200ac0fe80ed0d72009c09888d50402082e183868e8403010c2b3855f05220ad4304868883ff159c25d93530c5907f602191b883db159c000855f042e1b6205bc5390a5607b2046c13503fa07fc100820b0a660c3c25b84bb004e14cc2b3862b0056000493b842f01c2029411680b7011a008205bc001014a009c19e85670c56157c0a286090a9a045c05b893c845b00040528027067a0084046854d19ba326a046c145011a09a4110420b8402159c09a81ff0c5607f40f481f9000210b43d182310416056c11d8b36841707fc09a87a30402159c2af830f041608b4121860880a7014c4f5424380860234347422d8086000434585410576029c426420b808606bc344420183fe04d40fe82010f46009c8a180430d1a159c31581e903f205141058e011b3236b46e5827d12f625d449f83331ce225c4116815b15a9082e0ff813503fa08043d180272286010c34685670c5607a40fc802b028a08ec187822d097a130434582bb2246080c106960304163c0473d82071e95082e0a2811704663fb41058e9a8477159c000852d08620034118c0272286010c77480bb1e023d3c13e897a845b009c8a184330086159c000855f061e1b6425e844b04060834b01822d1b5a3f647f88f6108f65772116c0272286051410881f1040a57344bd420d9b963c741198fc28407009c8a18145127a068c6908fc3040a3aba0ffc1fd03d204d42b3823f03fe1d44100c533149d07fe02185670abe0c1c13086090d1507f60218001005607a40fc91b901d907e6021911a83db00ac021800101de03cc15d828c83d3010c17f868e83b7074c236823717c50766013811911fa2d7c0ca8c4a8363159c31482450361075e01580010a560b6c0794067804e01740a2893d0232040403341d3927624d4309891883a308dc0e4c2051279070e0ad8027028a0d2c08f805f017a3c0473d820519cd06c62b3842302b60c7c0ec41af8ace157c26084cc826b010c09a868e835b009c27881af040a27c467a81ad19c506be02181451d6e0bc47558ed51d7a29cc74341a78056010c00082db1165019e0338bda82b7009c01585632859052e013802b0283048c02c4135871600b4015800105760abc07680f10a5a0c3c26184c7076104ce47e88ff120607c457a411b85aa0a3207ec50901122522062c949127e245c47d818119e102e653a80f2813f0c0c184828c8123010c154828c811314248dd85ef13ad01460a28cf71ebe0814744404b80863fb483d827d1f4100a64a5893f1292245c699895512a61424161850705f1009e01482450ace009c50a80b5018a1cac31482e1047e0c1c0218407061e12f41308001098a029caa185b304c65594025854d236e12f4262854d0abe159c3048001014e4d641b3801b006201a404588e919e22522025c04b005209142b38027142a02d4062872b0c520b8411f83070086157c203830f097a0984304868b0002131405382632aca4d6424f860f00560d9c00d86c524ea03b44fb83db236e060401888770281012e01482450ace009c50a80b5018a1cac31482e1047e157c203830f097a09843048001098a029c131824b26b200ac067814506ce006c653927512ee23044a488672d9e5afcb2e89cc8053009c50a8567005218bc31685350e5500a60148027142a00ac02180010abe012c0b2805101121524262935909861e8c35b81350d664ebc16d858d063e22cca258c7108e2377a044c0510052009c2038a150086158c508830f0f4614a429b81f9018a00b4b1390f10b7a022423e847514ee120400a8af300ae16b47ba4089804e101c5088563142a01443d1802d2c4e0c3c0628537008614a487885bd0d9207e40258029011225a44b789190b563784a2084711b8d02260628537008614a487881f90c2e24ec4f9815b017636146bc8d7f079e0f7426981b080a3012c0148027080e28541a180430ac60144016872b0986589c36481c90a5214dc29a80c521e216f404480911b323794ae5892d06d210743b28dba8113010c015800101de0ab4146830321e229dc24092fd09ba2bcc0e8960f01b6393441d4051809600a4013805101124d6408d81451b0635b40b5836d1bd902260258027080e28540218145061e14a429b80c521e209dc044831f012236646c18dad1c0235b442989350b3a05ac25990af03d102260138407061e031402185370056000429480ef055a0a34181810f21e2014401485670abe051406684dd2c1e02743048e4d0112120473889168113012c0148027142a0514048815b0172027c73d8149115901460148027080e00ac021800100a20c3c294853703f20314044896701de43c4458810f002a03d448c8057104a074c022841d18f9014602581650052009c2a484c526b20db41ae801b0176549c01480bb0096009c50a814514ee3b04028816b28c6214204ac02b0086159c000855f01d6037c58080a515cd02260138a15008614a429b80c5063e))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac32f8ff080db21644b5896d12de255c44281b51419014e01b80b7011a00ac02185670002157c0a28053044a180c036830f097a022c58080f0811717e439f406d8056159c0928539084602441004053806e02dc04685670002157c30280530a9214e4299842308621e8c10084610129014e01b808b011a159c2b18027070e02dc0158043000205141879463009e03149d7821701a6450c21887a301be014c0368ad5097a036c23d8ec103920222062c567111e18b2045c08d0abe159c3028037016e022c062830f01a6577c07e854d16662c72069c49f0abe159c3028027008600049d78217228610c43d1884d22520b1403681b513ca27a44f588951296277c2f792a0818b00ac2b385630a7214cc0918423265a1e8c0e1408b806e00ac2b380df011614e42118200811700dc01580df011a157c2b38605016e009c187808b0c5618b4aef89ef09124de407e86eb00b602c4028873d15c902c60a282b70062283a045c02b01be158c01383870086159c0008145275e085c8a184310f46014c0368ad5097a11ec7608029040a0222036c0272286157c2b38605058a1ebc1014037816e0234013802b0086159c000855f0ac600dc1c380ef01e643c408782ad00ba1cfc146860505b60b5431585c300da070c1878217063e2b54097406d804e158c2e1805d03a60d2403381db046a13c417887c30c9d01460a28225018a022c0284037828a02dc2af8567011a00dc51d8603044a07f4293830f01fa01b4058854d004e010c2b18245281a008424487d109e6017400e8383006601ea058c027067a1d1a036c037147602340a280b70abe159c301822501fa01b45998ce480db023405b8037147607f4293830f00da157c2b38603028a2abc11280fd004e00ac02185630a9a039c08b80b10042122427982a5070601449de808b03be0b940de964300b102c60a28225004e010cb27804b00ba02c406995531b55034e0698145044a08d413e80511279034e0c18ee880db05142af85670c06089407e849f155e149c0c280270056010c2b1862b08ca421c0368089022e034c7748f4d030709f477f41179006216a069c04b10ba08d406988588163010c0a28fef1bfe074476c40898ace18ac0a2855f0c0608940218089022e25ac4b6895712de24f42f7865f1a7902262af85670c06010c7748ce519b233a413e8a9c80db05141128027067a132c015827701ce153403680230bfa009c4ae896d12de256444282a70a1e14841f9911c80db051403680b12a960224a9240b1828a08945b48b6d2766045c49e40898f06557c0078d1880db05146528c99193a2d94aaf8ca0806f02dc0138567228600dc044831f0c5a01b42b3862d0056010c00093630a5603b429e82ff236d02260158567000207aa01bc08d016e00dc01585670002022405a8245281a03b4314810705c21ce40f782908113023405b80370056009c8a185670002051418f862d011203b4087936303621e8c1878dcb196236b46b684bd040a0b1cb0140898ace18b418f808d016e00dc01580272286010c2af814501ce041c044852b0e7214f418082210c0a060c0588a068307009c0a281a32c065b3c43c96bf042104be0139143028a04ba044c5670c5a0c7c0139143011a010c0d887a3061e372c6cc8e011b5a12f413e838d12e20ccc4bd4037804e010c2b380010abe0514301842d044a07a401b831f0c5a060c04481b10f4613cc6f28e711bfa5a74b668948811300ac0738145044a009c02180010ac614ac459964f07065a7402e8033054a1fe45ee96ce806f05142af85670c060894000842d004e00ac0218563016a0914a0680ed0c52041c29582e109e60a441c1969d006e00cc02c91310ff203140448bdd184107a60158567000207a40f5c0b5048a03b431491b705c22a9a0f4c02b0086159c18f862d030646dc07382ff056e082a0c1c5670c5a0514112802b000203b442693630f4502de046802b0086159c000855f028a02dc082810303d2060c07081eb03da180c05381432cde0984180819b03fa0c7c316820b84164cf43d141fd8a4e59120f6c1eb005602dc0c180e1097a28ec39c81b1061d07ae010802b016e060c07081e90206041404680270ace00042af8145003a07ac507807b00ba07b451d8603014e09a40a141ed8086159c3e8831f0c5a082c3d1852b2c9d060e0f4802b000203cc0c1853905ce04c40218183000200ac0f480f30a720b9c35c830f275e009c05b81050ace235414881ed0c5a577c10e80a683db00ac05b8105004e010c0c1800103d203cc29c82e70d722354148830f04c609841d480a68307000401581e901e6159c0fe81ed0c5218ac299823f061e098c0c141ed800200ac0f480f303fa02dc0818105011a009c1228201061e04c410b9143278e1e8c02981ed0562082c0e3830b01b61cfc42c896b12ae25bc4b3893d027243e20f6c24500860514148819b03da082c23d8ec101b625b44ab896f0cbe012c7d290b31799085e0138567000212d4444420b808605147008d991b5a35b45c1827d032a23fa100c245000200ac0798563004e0e1c29987a30476047a0fec02b016e040c046800106020c0c09281210e7e0c3c03d80a703f312f400e41e9805602dc0818105004e010c2b38563028a037c073828d21e20c0c16d82d500ba170c0cd862b00f61fe41d081d903b6) (q (ReplayFast.packedGroup 6 0xac016823f063e00040769143011a159c2af81450a92056c29584e30c5e195408f811b0c160acc11094a7004e2c9c5488353004e257448c895711fa0604430411b805600dc016823f0ace18bc01387c522860174593831f000203b402f808d008617fc425811b2ab6041422d83a505222a440e38ae31afa08d442c896d12de22c44ab82570a16197c381411b828a019c11a8211040a355a057c02b006e02fc00080ed004e450c016856705fe02bc02c805d037602c416e82e50c5e0c7c08d854902b6138c32a8657023e05c421985ff109604cc22d8043028a37d46b38fdf1bde374c6d3816f1bbd04ce046802b008600040a2845f2ab60e9457189f51ace04cc0ca8d9282e3056c01b802d011a00ac02185670002157c0a2860b0442529c36f83a515c627d46e9838f1b6d046e0138059006e010c2af8563061e130c25f80b7223e13ccb218382815f00dc05f805f004e010c2b180af0a560b84172830f063e130c25f80b701a61acc08bca930b7d034e261855f097e447c021863f072a37fc6cb827d1b5502be01b80bf004e450c2b180af05ba070406985ba817f149c05f40d3806e309c01685670c5e0316b138020815f0c0c17f8001005603b402f8037005a023401385670abe158c0a285c305d202bc3fc919f00f6040c0198221070613c459385d9255e2a6430584bf061e138c12281ad0c7a1eea057c0270ac6170c181805f006e00ac0578c5d164e316c2739561255d02be01385630b860c0c2658037005a00ac057838309da139c18784c3097207cc13a9327255d02be17480270ac6170c18182bf011a00ac0678043000202bc6258c9518d631d413e838d076622d44c488db0e2e203419a90e6815f009c2b185c3006e4abc61381710bb501b60138145183e0e6460b8c15076a248202fc037005a009c0158567000217ac03684bf00a60c3c32a808908ba02bc33a809500be03cc51d852b0c5e503411f82dd00ba01ec59f405f8bd6010c02f8037005a01b425f830f0caa0254029802b015e448c0828675004e585c0ad84330ac609dc073828d21e20c0c16d82d500ba14ec2e18b2700f6119c3fc842107424ad43c8405f806e00b403684bf061e17ac32a809500a600ac0579123020a19d404480272c2e056c0218001028a017c06980f321e20a3402e830305b60312069c03700da12fc18785eb005a19540448053015e017c04a802b0cea009cb0b815b0ace051451d852b0c5e503411f82dd00ba0316593807b040e1fe460c40958112009cb0b802b0ace0252057c0a1292e04d2044c02b000259f202fc03700da12fc18785eb005a195401580532246041402f80272c2e159c0448095824a048c11f8a7c811324fc42b808d12a600dc25f830f0056010c00080f3115a28ec295894b12aa02bc32f8de680bf009c01580430002158c06f80e7051a43c433382db00ba13c42e1805f18f501b603685eb006e00b40008145028602dc04480951a4502ce0a282250056010c06f82ad02360a9204acd05028a17ac1128949087202cc04a8cf2816700b4021855f1a2e447c26186df0cb10256a1a81450086330466a92f31985022601b80b7005a17ac0a28001028601b404680270086157c6658089012a33046628cbf19aa330c88f827d09865a1418786592c2e056c2c182f31992083c2698391199d02562f58043028a02dc665855f040e2e146758cfb0b3a447c19784c307120c3c0ad93df19fd02262f58043028a332c0138563063210e436289db0112081c5c2859d22be0e241c1809519fe134c4e84095899605142f590c319950226021814519aa16747da8145008633540138563070e27442698cc880db17ac01b8145010a0894029806d1a1a2522036c0370bd6021402980b7011a0514112806d01121104221843d087e291401b80b7005a02540598654816f00ac2b38001085e138c05f842c816702344a986bf10ae00dc2b38095061e02cc293852b0c5d02ce3078027128a00b40158043000202cc2998d6101e622b44aa90f1015a5ada059c027128a253428a8563070e183c09c8567129618bc05993d50d5a373c1d78de0812b009c2af84c309720cf488f96031fe9022649e896d0be62582029c02d000212fc029830f08c2199c32a406d828a17ac0428225006e00b4013802b0ace00042b19241016a091411f91430c420bfc16f82dd01da03cc02e85c3236e014c08b842d00da2c9c1a4969d13ee329c492406d804e158c2e181450bd602141128209115a252c02f8857015e23d2029c02b097e0c3c2718460806f023401580b7006e014c16f80b5048a08fc183826304c201b4091830f01120ea407e4089893e157c2b386050c1e02541d48088812b010c6848cf71a7a09f44c287e510b502262a694d3236d01b61228567266a4de43144053806e02dc046802b0086159c2af805309960384296830f00da1814044862d2bbe122423380fd0a9a33dc69e8a7f1a124534693408980da00dc029852d061e00ac070931b016e023402193af012a28ec2a68088812b157c2b38605004e450c3d1884d097a0b140978203016625ec4f289e90117252c2f7804a80db00dc029852d061e127c01580e1263602dc04680270086159c2b18145044a1d642f58455089610cc51d93752bbe13cc9d787a3046201b40458acd219236ea045c2310086036c119897b13d2) (ReplayFast.packedGroup 6 0x159c305804f000210b40ad8051006e009c01581450c5e14ec86e80e700521e8c11880bd1ce10146027804b006e0234013802b0ace00042af856304ca014425385c3048a02d411f940d0c520b7c26392fd01da0c3caad809b013a056c03d860b0ff22c0c36f805280a3014401b4053809605141d28a9101c6064447c404f809e157c031911f00a60004015803709760c3c299852701e6043c07782ad29ae009c2b18531008643c42e1809f0aaa056c2b38145003e05fc02f95bd114a46acb078e4d074a054a031c03709760c3c2938533000200ac07980ef021e091a02fc027009e0cf401b84bb2df20c3a029c03709760c3c02585270a66000401580f3021e027c03d960f0199013e0298037000200ac25d830f0a66149c079809f00320d0c08780ef055a535c01385630a62010c87885c308ce012c04685670abe091c00a842f0c161fe424c921d14b2497c027405386860004015803709760c3c299852701e6043c07782ad29ae009c2b18531008643c42e1809f0aaa119c025808d0ace157c24795bd048e005430587f925f20da42c1804fa55e1f02025c037004e00ac0218001009612ec18785330a4e017487880f2809700dc02584c5061e00540a5404b806e023401585670002157c027804b005a131c1878135024603cc295805321ba174c97e4053804e01742b391350c5d012e01b8567009618b4314805184ca560a025c02700560144025812100b9012e02882dd05ca012a028c04f00a20914025c7a300950146015804300024ebc35b852b01e5012e0468051009e00dc2b3855f00a625ec4f2805f0f2e180c4e685ed0095017e4f285670abe181404540538056013c0139143006e00040a286a3061e056c09a81230296047c05884dd01e6004c2718c3d01b620ec7604051804e450c4e489e9134225b402f89fc809f0144027805280bf0ccc30a820c80a3014401b80270056010c02e805b05b2048c009830f023a07fc9d74053813e009c16b80e50f89013e028809f021e00dc04680270056010c2b3855f0ac602d431680530b861e8c16b861d051a181415682ab00be03ac091804f070e0c3c01c84c1100a03f411c8bc880bf009c2b1856700a202d431680530b8616ec01b855f00b2004c2c8935c80a7009c02193af26c643c402e4051821e00dc013802b0086131c18780c50246309c02e82d721e21f142da828d01ce0aac05a802b006e131c0139143011a033c2b392fd0c5e021432a92050bd619fc8a7870a806f009c0008145006e00b402f805100de309c04f817f17a2014c062830f097212fc3248643016e525c0a196ef1a1a212c83a4053828a00dc016806f00a2027c0bf8589003a009c5e88c2700be00ac00085630eaa16fc02984b9017e01ec18783870a6614c423580ef2c1e4abc15680330aaa08848b1806703ce0d2c044863d05de2a64059405380de00dc016814500a2027c0bf858900a6009c8a1803700de309c2b180510eaa16fc0168145013e05fc02f82db05b20b5405792af063e0c3c3248df680a7014404f8145006e00b4037801d00f6009c8a18c270ac61d542df817f0056010c2b380010abe0a340488a1f055a4bec01f80d301d60e1c218846b0746018c02984550c7a14e43ca92af0386079c186884b10b2021c44240d3804e158c2df802b000203bc05a93fd063e4abc8628d7e813f010c04f406f80de0082062c0270056010c2b1812301a60162057c051004e158c16d82d905ae170c95780c50a7501be01b84c3061e056c028802d011a009c01585670002158c0a2801b015e195c32c961701120254b6f806f022e0bfc18182db05aa0b5c8cb8b270b8618bc2ed8527255e03bcb0780b1044206b464441178086159c2af828d01220c2415682ab0c16465c192803e80df00dc01684c3061e02bc32b809500a2009c021856300ba01bc16b90f1037e14ac9af40af806e130c1878051004e00ac021856317a2160c1b480af0246034e02e806f05ae43c4a2481be815f00dc2c184c3061e056c028805f005a009c01580430ac60514057828d06060b6c16c82d505ae465c2dd92af08d60314b07822100ce079c1a5863d0112014c54c82a4818b056c2358037004e00ac2b384cb017e138c13a862f063e04048aa834a815f0c2415682ab158a465a028c05f006e00b40468027005600042b180af070e03cc028830f024a048c29c8533012a08fc8a1865701a600842c180c481a700dc02f80af00a200b4000802b01e60c3c04a865702460494078858902f60074148810700f50146000802b01e603c401680270086159c2af8563028a130c25c84bf003a061c0108431223e02c43248643184e050c9d785bb0eba014408b40c5804e158c2dd81c1164e4abc1a581e712ba21644b6896f12ae23744b489190272096c0e7829a815f02bc01b852d061e130c062803700be02bc01580e10a5a0c3c0698001097e0294261802d004e010c0a28187004219243218c27044a4ebc2a68117a55e34da069c4c3004e158c08b84c3018b518c027801c815f00dc05f802d004e159c2b180af047e046c069852b0c5e16ec61380c481a7046c01b80bf005a02bc11f831f00be009c0218563061e130c25f80b709e6034c1c186b70b8616ec0f98ee0823700dc05f802d015e010c08d830f0d72130c25f80b703e6061a08dc027015e1f1402e8037017e))) (q (ReplayFast.packedGroup 6 0x3e438693be804b00a42a8802b005a009401b803b0206014c066830b00a100de0168a91004b0004012402d800200a403b8a86804b00f45434001800200a40a28023005a009403184170b9a013c0cf866e804b00a4016836b006e01242bc85510a960fbc0138563081e10448c880250082016c02c80e50b4e16ec422805f233220ac417804b1069017e014836b0af20fbc013899d138a278c025c0970f0a03a2012c029081e00b401b80270ac6017c014802d06d6104400e9191081e00dc2bc8023000215442a580270086158c0a28931103e16fc03382bf05fe066c47c802510fe137448b883d00da4abc02586b326661fe49f18a2f074101b6000881f02761b2c014854b07de009c8cc90e30ff209348f8891880cf009c014840f0ac616fc2088001103e24c42a5804302621ae43fc92af233100b600080290a96009c0218563028a00b4031840d0822007400f826f02fe0c0c04f81df1236016c2df81310d721fe49578c5b192a09f4625406380c6000401480270ac6247c033807900e2017a033c023276205140cf80270056010c11c91b9136e019c02c80df01c225cc4d786611509019e9d88001123e00a42a58027028a518c23480e280c7008c0a2819f0712009c2b18383004600a401580cf0086018c20c823906c646e45458913120a20744878067008201643f980df01c21b8447f890d0f3a1aaa033c00111f2009c2b18389070600a42a5807328c60902031c5630abe0e240138383000200a420a807900e20cac54588f900bf07048fd81bc80a30514141404f8052105c013802b038206a409080588097009c07f92ae800300a401381a5000201c402d40498052009c1ab4001804e069401480011966158c0a28bd10096105c20787c90706458c1f8803d00921f0c0c8404b804e00045e8802906d6069465985510a96010c2af858f0b16013c009805f0d66211499980d517c61f0c025404f8002157c014836b0b16009c5e881a5196615442a58043003a012495787c308ee1acc35c88450c7a0bfc37481d52c05012601381a50052000465983490a96013c3fc932f0092014447a4049804e25d4024882680a3001c027c027034a00a40008cb317c6003c6354001834a009c2b1802d0b7e0002016c029028a104c20b87c9003a09bcb3b40018692069401485510a96009c0158043028a00042068411003a007c137817f019a0c0ca0681e502621ae46f187f9255e0e645f18c3504660762000c1a50052152c013802b0086159c000855f0ac60e0c031804f00a2105403b95a7030e0cac43d826906020c1c016810f0d7203cc34792af09e62b8c30281b7177d018e01381a500524de4957806308320d641ad951917c5018e0d2802726f24abc01485630706157c20a807706562a442d7819080a300a42af804f082a0cac028404f804e069401484190ff20d645f1800f009d017e0138029082a0cf403881c1255e3224025c0090095014e00e8029081a05141f895a680a3009c2b1838300521064038801300a216ec2df82e5022501462af858f004e014c1438051138a263c472857f0cfa15f2028c0530abe163c013833d00a2017c47088a3068a0134027405f8382009c19e805f116e10940268c3502d601b202fc3450afe013c02688cc80a707042af858f004e0cf44908931123a235c2bf805198ce014482583b7205d01461de83bb2029013e23b8c6a809730d40058f1a806f00a403c817b291d00a60288027009e450c02580370056010c2b380010abe158c0a2802925fa18b402f806726f2014c18786b70f3e130426281af00c60bfc16d81a7236a447c42580ed07060bcc8db93bd0066068c57287f9046a11b2029c54928a6014a033c05f009e159c028803700524bf4316804b004e158c2e187a300c60c3c066826b0385018e027856700a200dc01492fd0c5a023426084c5035e46d407e812f04063d2c1198fec80bf013c2b38051006e00a497e862d0096023402180010abe44c40c780cd24ce211c3028549098a03f4b27811d223e1e8c3aa82310406120c7f64029809600dc0138563018e03241878029038259fc02f853905c616ec0f1829080bf012c014967f038200dc064830f02b60144027808d004e00ac2b3855f0ac6014c317853b0b76138c33581350136027430590dd0f4603f411894a520ad00a601b80c9061e056c0288027009e450c025802b0ace00042b1802900be03bc29584e30c5e170c03180bb137e24a4b1188c480c701442b3804f006e032418780290056000402f80ef0a5618bc01385630b86138c0ad914300962c9c2658135013e1764957834b04ea08d4080405f806e03241878029026a056c063808500a2009c0279143009600ac06780430ace00042b180eb0a7202549968431168a2c9c149805f21ba17ac03180bb00de019c03d865d0a0205a434088850fea44242c3407b804e013c8a180010ace10c405d815b00a2259c5a0823504663762033c051009602344b68067126d01be028804b12de24ec033c23504662fba031c04f011a00ac06789e9112a27ac4ef865d02d1017e0ad8051004e013c8a1804b0f460d2c08f8119017a036c3888255187100a601b80c9061e031c046802b0ace157c04d8105013a182c01480df0a72025429690dd040100a6013856300a6170c01440538056010c00081d70a56452a014c55f011a) (q (ReplayFast.packedGroup 6 0x78208ec253241d036e06d8d3e823701f4a534117889255d200cc01922cd040603e955a81ff09a40a840f98b365632060c40b0ce101260a38048815f01fc0454079aa4635f2039c04923b5017e047805280930034024807301fd0126024800100e6213c008807900e6017c024800d010a54ac0458dc280f301cc8488049001a05bc654407380f201cc04ac317000901e6039800d00be00440458dc080e7003402f80732a5a01cc006805f275a4244a7185e902d6536c391808f00061ef42c9808680e7003402f8cab001a05ac848820529b61c7c851807300f20204a40806280f3017c0008dce80e742440b594db0e464d3202fc00d018205ac6d3814b00be01cc03c859f29be532a03cc08f000654a4a6f855302360c82039d19b09aa4f340478d8900e6165c190811d00f2205c6cb407380e6430203cc08f2259017e008805f020201e40068b81011602bc2cf812f1a36167c3de8153031a03e403480951bc602d203cc00d00f10406008805f0256022c7bc40ff8092364202fc00d0022000402f40af801a02ba07bcde3297d02be00880ae818301246f440b589aa018a057c08b1b3d02ae0b5871a812b167c84c87bd071252ec0a940798116362a02fc08b1b7d01260088049001a0d846e2404982b6012403180812122017cb68813d001a54ba02fc15b0092018c03e909100be03e49e680792b12498203cd3cd00f2167c006812f194101e632d8b2d1eda2cac05a8cec8093424402f8049161a167c13d94832c8e003404a80791be1025685c8df2809303e40ad805f2122012405583611eea000ca419027012a40943808135205102ae02480ab011e520c811813d200e44b40559483027a401c9fb80c081573dd409e8f68809301241b0800d01fe362a024d3cd0006012404a81450b3e520caa78ff8809301247b681011ec9017e00080af0336056c00080ab0022033c000805f0336056c08b901700fe04e407b944080bf0004057805e8157018c040956680bf066c0ad800100be018c040811680bf066c055805f02b6000411a808f022e01fc56d8bd921724a9413d94f0815f0d840c740ab80023f2202fc011000202ac02f80af02b603e400081170102018c08780790272000c04a8187151e406202fc00102b600449e68003012a017c09a93f71fe5017e0c893cd0836000c04a808f1fe651045e8852f00be125a057c15b0002066c00880af06c21b7c2279012815f196c08b8fb717e602ba08bc1171ff9066e0088001032200040ad93cd0f4d06461b0810e831f0044087418786be013a05ac597016906160088f6483070044b23417b8206555a0b8c2a111dd059e21992c6816b08143d990b5254a42c4851822f0456536c0a781f702ce02d20b7c2050b3e04920b1c08b1ea5057e0068b7882bb022c087415b8022022cb2341538e461b448ea414d8ab20d020a5c001027503fe2cf80fe81570d8480b40498b3e09ec26a80490156553c84b8ff6815702ac84b90728093178413d9097009240ca0a2d5891ef10126aa78593009104ee0068dd281ff1b7c07f9162827300346ec41378022568a09ac56d06d20bea099c38f219504963de8125254904be10294df02be4a92095c1950b3e1ef438d86d102ba22ba092c72302be0532091d2c524aa463208fc40507c9047604780031b2a046e4c68d9882330ed45004117a79a4102089c5a10d421ffcb2d410f801a36fa082c52f11dd04062cb954e81ff10cc3b040678d0e019a07ec45d014d03e6004943c81d3004491040278bd213ac2d2808f263a0e1c0138429142a447a073c0112da103960088fb881c7284cafe40dba79a357206ac083006d034e03e808a81973a7c8ce8d5e817f0db406492e2804f0e6c275802680030044000405f86ba154402f94408003591c2d287692c8e032c05f803700024f3451e40cb8196591c9218a27001217d48418c888197591c9218c8e818b0e7cb51889e8183402480287011ed102fe05f90230012490ca1340bf8136023c51540bd801a362a05bc009285101ce2198072816b0a5c06040b388e61ee2058c109007102be2f180488157081c21c90ba813f08140fa400180022ac204dc0011f95025e0009568812b00048ba409180024522046c00122ed022e0009118811300048824087800215aa03dd251240901e6000856d062e43ec31e85e50922177c31686a50cd2584c11f4073a13e0cba029c24906aa297c19e405180a2014a038c59b08e21ee2037c38f22bd00160008004809f013c19f406d8302058a031ce19001a353a00cc21f0f6a507400c806280cf0d5419f941109262942031c45b0156469a024c0010091017e25c874e80a72af491b82292d12450a028c48d090e15cc2278327061d013e095833c8097008486e8590809315b438c404384264d3a01bc0012bdd00b61b38a9a8057505400e4029898207e2013c5e907560e9c22784490b4a290492540258c860db42c54001804e00b40148025081a104400e8551003e09bc06680010056051454380cb1bc500b60148025081a104400e801f04de051417f83092cfe05fc2bc8066804f00a4012840d082200742a8801f04de03340428027067a103c000854b0056033c0218563028a010402d805903be0b8c3ae817f0522169c2dd857923220a4c082964f108a18f402f86890d864664415882f107e205441a850f026e) (ReplayFast.packedGroup 6 0x36348ff951302b9045e2a48150805b15dc0164099822e0262087c177042102ce02f810e815700445d94099843a088c0f980b302c605bc04c857308b6433c10b80aa813305bc059816303ce02640d540ab83f202ac4d241f9802240b204cc9bb006e0e7caab8099219d07ce1b4941d01664bc40b781e783ce07e40f981fd03fe08cc85941e78f7a1b4401b807d162a473c0f38ba4816702cc111c1632d0102ce8e98163016645041c482230aae1de410781c904263f22059c16f02c602cc111cfd303924182059d1d30622021411181c91b4e3ef40598fc884473f9c83b9053290634d400241ab80223ef463481ab206d08760a58182842f167410740b7802202da109c4d323c505be0b78053296105be0b78ecf1d763ad46b380b3060a3aa2108c17906d20cb2107c0112b5d08360068de6841700447c0402d841600b4a0b420b873600b49f241db8aee480a0c7c04f03b5038eb558350818b03140714067809e019a0bbc177031d04f6027813c8413134c58441b5a64a06d2039c3170bc601ca101cd63009e357a100c19b1ad107fe6c9859d1be9075e29684f28387075c742416f82de070c2ce8eb883fb2e6c2ce8bc483f3167483b41f383e63d6a0fac02f0ee507ce2ce8fe683df15cc22790ce83db013c8e4803681c7023c960839f01c60e120f5c04f1b8906560ca8b8083d352bc0cd8eaa83cf42bc5e041d78b3e3ad20a8c4e503ad02be0a880af1ea9078e3d58fb683c303cc2aa80ee83b7152c2a884970675066e0cd94b100be16943b481ac8337066ca57804f0f15014e4dd8052833707840cd81db03c62c5c73441e3aae655e4ab58c98833752bc7478eb11cfe066c73741e1a95e022404780530f15076e3b68d5c836f09f40db41d984f6135486b41d78faa56820eac5730bc6114209ac08109da58aa043c56f06d2458c09a87530c8628b2039c573010d01be21c806e80bf022c02f81d5036201cc04587a5279a55f20eac1b11df5074e0a395308363058c0d841d1831a428c8f740a9843e02a20d8c04f03a21f8478581af809e07420d1c38f0b3e155c8e28767075a46a49aa419184fa4282039c07302c7013c189870f011e0012039c0731f92058c0c8919d00e6374a0c8c0731ffd061e8ce8d7682c701cc027904080e701cc0b18355030e0644926833d067e47a4510859f0b363a140248f9883230d544c9418786aa1e248f44073809e058c1aa818700e6479c536407382c6061c029857306aa0cf4926833f14420eb40278f2d00e606440d8804f213a068c26c81ae836301cc0d841918b3606420d8d09d0346136411a9068830f06c40c341af846656ca0d1d0b5213a428c26c8eb3240e419a0b1c1a3035e074c19891eb0b3e058a0e9d5631ea1058e9e68162835f013c7e981a3809e06bc0d181d1827a022a0d1c1a323d5073e80581c9a5ea058495441af809e06bc58741b1809e1bb4796905d2b1e3e2a0d7c59f1f150646796807320c1061e7e9804f809e47749d4954d1465056e18581be829b16642ce87eb144e40420a2c00d1bb5045e03f808880a309f413d8d54809f013c0c391dc809f013c0288da6815f167c2ce8fd080a3496c027c0af144e47748f383df08360cc45898191009e014408b8145029a38042cf827d2116069402e805b275e0e042ee85c0828b47741a08467144e08d40a28dd1035e376a0a2c59f046a47741a0846723ce186c1aa834325524a946de8dff0be21d9208bc00d00a302440c8804f162602bc6be836f144e47741a080511c3a3d2c7a78f2703a2167426c8e7b036249340a281170ef2056c8d341b1944e3c9c70e81c91e2101461b78a27046e49f458c81b0809f178c02780af1626064451391d300a2003485a90a31be608d485b95511aa901462f1805123ba013c6be836f144e074c70e8f111e9e3c9c26c81c9839e07220e9c36f247d06460c880ae83a3289c793859f1c3a1d040e4cc25172d070e0b78e8082b70e2407c40af815e369c0068efb015f02bc0ad8d951afe37e404882351aa24aa413d8dfb21720764ae2415b812202bc0ad8d531b060f446cc415b9afa364c3808062815f02bc77581c302b650940f3800d1e8a3ce431992a91e924a140ec84671e4a167c95f41c383a2056ea1281d31dd6079c0068e1b1e4a09ec2cf90a4815f02440eb80af038600340e48f4b1c3a056ca49874529d2339c03f80368393003411b8599217e4aa470f41c3801a07542f48f4b1c3a524c3a294e90392339a057c1d7015e070c7778e2f1f4a165495e41c383ae02bc11b800d03863bc2057d253001a076477680af1dc507668ee83d309d65682057c2370b2e4bb40578cd683af54940e881d682b716647a78e1d1e4e09fc97a84d902b642720ebd5f903ab00346ea8e18809f020402741d3a3ba0f4cada848d069d074604085e3009f3f5c2468487009e47720e7d3f506f1013e582804e8393477403f8fd7009e121c2468b04838716547738eef0fb63bb20dbc695047906d69b3812905be18ba0d8cee325523ca20d7c6d31bad06b644e943e8353081457841a78bce021a0d1c59f1ed5066e13e909683232b6c047808a815302a40ab964102b1063e109912e82df167c2cd8e8c82b716c43f841518b3e166c7b1414b8aee014a0a2c7430e6209f40c481f7031a282a068c0f501a104e616b828c825f077c43e412b8612)))) (q (q (ReplayFast.packedGroup 6 0x2bc846805707ae0f1c06e94d12aae499401240af825601ac01b808f00d2024c0df82ff060204840ce951d00b2476405795d707ae00960128a28825701ac01b8069027e015c06e94d102560c2c0f2951c82570674183812a827f024c0df8301025705fca8e40938616077ca8e406b806e0c540468091017e01ac8468ebf298e0f5c17f8303033a04fa035c037062a023404880bf00d201ac0df82ff05c6067402c80af07ae04fa048c0931d7e0bfc18083030121024e03581bf05fe0c04048c19d02fe0244a68406b83ba04bc03580918126534a03fc069012201fc09594c31d7d04ae09581bf05fe53020aed1b31de9001e0038d74829b003c6c2407b8f7a1c8c8af876507120d0c03d41459d7e42340bd8141879a0e8a087c4fb021e13ca09dc011001a080a099c0e70aea065c10d80d2822f0b74a45410f80d20f840a040e782ea0852072c04f030502f688f832f081a0e9a016c02d01ca02f400881ed1f79039610e8fac80bb017405b40e380d206ec02b81212955035616b80d38522065c0b9409982f206842a2402d81a6017c029802d01a6017c006804f006e02646c440d3801a0ffc016c02d02c6060a016c18301c6034c016805f001a039402780d481cb566c23f40e381a600340e48dbc81a706bc0c140b387a6038a055c5a3015502be1ce9494805b01fc01640ab862e069a04ac04f026d01be1db909c80a30edc1dd8ff6805f0b7c0c9402d803200bc0168f6900323eac04a81ce805b00bc016808502de00b408780e7005f025400c8051005e01bc0a6859d016501be01780190f4a00bc028802d003226ec01b800d23fe204a028c06f005f00b49e68036805b01447e980af00a2025401687b5005e474c2ba8113031a47fc3de86d1031209dc0558a56815f56fc028c095005a1ed401791d30aea044c0c680510f7a1b440c48277162a02ae03e814b03ae0402028c00d00de4f3404583fe805f02ac028802d0f6a063400c80af005e045c5d18fab071e04cc71c80d301c9045e01680950156411c3da818d005e0644057402f812a02ac8238051005a1ed40c6821f003202145cc8f69071e0034a96802e815f025410680ab80a2057401687b5031a02ac26980af279a04ec02f811700222e8208bc59f0f6a063410f8144815f02ac016805102ba1ed40c680190276017c94040ab805a01440ae8095022e4f3402f80ab0b3e1ed40c6821f015d045e008811682bb0144016815d0b36134c3da818d043e05dc9e6814502bd05de00c805f0309057604a805f041505161bc838f03e904ee2cf819081d31abc4594051ab5600b43da818d028a16749f487bd0da2462c72a80d303c500b6016808f0aba0012016c02d00a23f4a016c15d005a09f42ce90b50f7a428c36887d680a303a40ae802d0276574c0e48fe4805b057404a802d208e02547ed91ff002206aa016c15d005a03a40a2809500a200346ff40518b3e02543db87bd21121d140288189031a05640fd81f71fcd014604a8fe704ee167c21c8095001a4304265918d00a1051604a814482bb03a40bb8f8b012a474cad584d302b905de04a8f9882bb00348698d968297040ca2f918c822708640cc8158816700447fd402d812a006401691d3029605740598113150e15c40bb85570ece4d5482c83450346408a0bbc69b012a155c3b380110646068c21c903e816741040a385570ece1e3ca8d809520a6051c21c92cb26ee41241a280b31ca9057600c8095005a052c8e981d32006025400c900f09a6051c00c90b51016540413e85c882973dac7c58f8502261a6c7cc41338502136484d40b3801a034c6df40af871e00ba037c019109100b60598011005a017c7e0402d802202cc074814b005a01bc02f8ba080df0254057806e816703a404a8011026602cc0ae81c920cd057604a817702ba0e3c0ed827d09a6084c84d81d10eed076e04a805f207d05de02f901a816703a40088133016602540bb41aba056034c72c41778392017c81540b3812a10e4059859f00de50dc02f8bb2826704cc02f8f7c826704cc02f8f748267025421c8177026650dc5cf4133812a04cc26984d51f02034c718417780be3dca0aec1c9179503a600c801101d2017c7d340e980220064074805f1ff103a6074801902ba017c7fa415d803202543f5811704fa082400c805f1fe5045e00c809500be3fea074c01900be3d9204ac0e900ff01fc04a40e9822e03a4042815d02df0034a99803682bb045c07480110297017c7dc402f805e1eca08bc14b022e05469e6808a829703a409b411780321f82089c38f150d03a60c180bd01d2043e09e803681d302f42d281830ed2006451e40bd80be060a04cd3cd1b1d025e08983e48033026402480192d3e15dc02780e88033026400c80970002017a04bc01900220264021c0491d5100660a580110032568a016c05f1f6d00660a580b70132006408b802c8033043c04b80190aee010c3298011017a057411a816f0b3e404c80d90150c66126412281511b7d05be2bb80430ca63dd47be8f770c6612641228d8b02a311d456440bd862202342bb801102a202f20aecf7f0b3e40720a8c00d23fe352204bc09902a215dc04b415182a2004402f902282a3054418880990aee26340088bd902ba076c02f8085001a5754044415d8022003402f8d8a82a3004418880990aee26340428bd9001a) (q (ReplayFast.packedGroup 6 0xfc491800b07ce3c6a00bc02506260c5400b801b00ea01a46198029004205940bf8579006600fe01f8f1507763c6a01fc3bd076e3c92019c1ad00a20c4c18a81c5186602144c8886500660e241fc831b137a00fc4a38257001644fa01fc0a1293600fa019c003134e00cc45480a280a307041898315038a30cc1888f07050e0144491402986260c5400d8069004a30cc0d6807700060c441a1806f074600a2037c18d0062028c05281fb0866048a014c01b00d20094964831706260c4403f401b8052005c1888313003a006c037817f157648b2037c01b022200741b5937c8053000c2a8806f0052007400d80a706da03fc9be803c80df009418b8313062a01a403784bd0236056a037c075002e01bc2a8855d00421d3c0bf406f8006130c25f8021003a050c03a864902fd005e001801700de09b442a406f802e152418b80b702ce0c04012856506260c5407e826904c20084512862d097a35f409880bb023601bc0c440fd802e152418b80b702ce0c1c1808025000615942ae8561062a19d436c8063051613d406e8e150d2219da00bc0b702ce03f400b4167860201a484681e300ae14dc33a812c81fb0c5c001831104da040407e4017804a0c5c1898315002e0084134867502b701bc796401786220c4c0ad817d002e2aec088415b86160c44189855d003659cc03b927282471fec782410186220c4c13882730c96040208bc31706220c4c0bb410f862e0c442b283130aba18240b741018c9a59ca071c0bb13c103766198d7d025257ca065c0bb118d02de180815a80930c44189807503ba007c55d803c804b0c4c012804900e202da03dc311062609c413986470c8a59ca038c3170aca0c4c02d81e70c5a108c24a88b90f61016e138827329a50126006807b062e091418996d3027e0c5c189849900b6367c6af82350092259485292a51b9a42d413b827f03f608143c6806302462b2a02dc47100e225940249210804b009402d807b801a0c4ca93405b827e07b40658317004a016c122831309320c4418a800d01ba01c46cf8dcd1abe36c46df82352bc201ec4b28acb02ce4a92038c31508e2259411a8da100e236ba06ec31706265b4a065c063022e016e02d806300920c5c1888313212252bc065405b835e01a4024831300b60a24090810100ae06ec0f4405b835e012407180cf062e01a4020865b0626009424c8311062a043c02d81f303ba287406e819d0b4e28e408382b9025e1544206840f240a00ac0bf808528a215e42f5884102d2225c44883331115043e0d78069021e1544203840502f600aa087c1af06220c4c18a812f021e02340a0c3a302f504be1888315074628e2087c1af0092038c1888315052206e40f281452a39038e034831106260c548ec94d11bc6041ca8e81e901c60a440a0938a804b0c5c1888565062604bc08781bd035a01a48468057024208fc0c9814b0d4200920a5c23f0006069c0a541bd821e04bc18b80030aca0c4c02481ed00d2423402b8121047e069c0c9814b83ee4d041e6823f034e000c18883150522052ca8e81e5074647620d3c3170aca0c54279963f0a4e18ba09cc311062600aca5f85892dbd043e09781ed005f0c5c2b2831300d200ba07bc3110626043c07b967f027104be0eb81af2cfe04e407b8063022f04bc848827b034d03de0e08117037a501403a81df01ed045e18b80030aca0c4c16e86af05c6045c31796e701e5075e188831303ae07d4087c025062e000c18a81b90376043c14881f7820e2c94a6841f5809252bc0f9c3132441075e18b83110626018c848812f04f6069c02480110197032c75341a7862a0c5c18984fb044e2a844bf412f862a018c8488317062204bc0d395bf044e0c5418b84fb062613544bf81d7156507b618980b683cf099413194d283c709ac13494d283b70acca6841d7827e54520e9c2dd05be015a0e8cc33000f0c4c00341cf9e123c5c1a28f2a83930c4418a94a32aad070e09f8556835f00b402481ac835709ec13f8f88834f36347aa8f67233a3e0a0d1c27b2c0d0686135826f02ad02fe02780be8333013c1074191830e35f20c4c2451df2385c6178aa51e65061e016800080f300b403c41859e42061c77b417788c605ba0b9c96510da02b4463416f8932337c05d89ce827f04fc016816f000201240e1416fa3a604fc00695c7144e0044acb413f9dd2167c09f8f2282bf003c78a414d829a3c7a09fc13f144e46f209fcee90b323cf2097c0110362010e016804282573c0c76e92d51c2104660058f16820b3b9405ace0f1ade467476f406f97b2155c3bc806f186a30ac616811917fd01be03780b51e4501be5ec85570ef23c8c03793371e3502fe003942b185501fe92796db000f002c0034025804a01fc046c069011a4234048c0570a6e0f8c2a8840700550236049808c80ff01a403f80bf012205ec6f180dd211a015c29b968681bb07740464091817e01a4048908d00ae3afc29b82ff06060c3c0ce840523b1024604681dd025e4764902836b0745023603481bf05fe0b8c0ce80592946476203fc06900fe05ec0468de30122528c846409180d62ce203fc07f00d202440028565015e00be02b8ebf2a8e00ba057c06900d606fc0ee812f23b2534c90280c9157501ae2b2830105ba0b8c172811700b24d0c317863f020900960358037011e01fc03480830256) (ReplayFast.packedGroup 6 0xc5c003802d003a02ec24c8d7d00d2005c0e9896500420b8c46380ad10da06ec00d831505ae0b941f185512d4e1014066955702f6027427a8024804301a400b81d300820c4c18b8007005a007405d8499062a008c84680571256049c01e85a7006600842a883e2803b005c00e80690092015c090802e80930074034801703a6001c2b281bb05ca01ac00d862f02f22854902403983660f9200ec079000d005e2ae8007005a0c5c00183110aca0c4c099819701a6005c00e8159043259fc159811708c6337c11f892712f2242453e818101da041476e4025862e000c18885650ac20c5433c801f12fe274c4d8899b0636295200fc67901e6385200ec0070aba065c06981db02b1006e034855d000e423402c801b05c6044c0694017800e15740cb934701a5002e2ae80072cfe0352003c00b004a001a005c0251866002c00b908d037601a402c801d062e15941898071047e064c35080f72a8d00760128317062635f424c8245017625940078ef5046e3c7200bc01d062a005c03180490016009418985611afa007c0178c33221a04540288171007101462b281b5062e0c4c2b08315047e0b8416a85bd08120f942948a61119500e618b8565062a43ac31784fb1c2a1abc06e401f802e018c024800b0b4e009418b83130046126412280bb1256007c02080690079007e1898317017612646be85611866045444d88c6803b005c03180490016009418b831306020c1c1458d7d1d7e30cc0948115003a1264065401d862e0c4c18a801d0a52025c27d401d862e0c5453080dc802f01240058025062e000c18883130ac20c5400b807700ea01a406083e5221a014415085290a6a117c2de801d060202e400f856500f618a200fc65b062e0c4c08b8245017604044b289e113da273c4f39127095615e408e401d862e000c2b2831303c218bc6be80cd017605ca00bc01d0092002c2d38025062e15941898023002e010402b8121003e00e411f803d03261a840a5403d862e0c4c24c80bb106e25940e6806105921cd43704039862e0c4402d94ed08bd007e00b804900ae04840058311062a051200bc04900160c4c2b08315002e040c028803b265a047a00bc0490016009418b8003062a007c17f83010606088400b82db0d5203a200bc313062a443418b8003062215942b085bd08120f9499682a10a52117c0f0862f002d007e024800b003e0c2c183819d06260c548868561007a1014508807f0b79007e024800b00060c441898561062a007c1f2932d0a5214d41d180b901e616f4a508a18803f1014203801e803b012400580030626158418a801d00720154079918d265a0234001801d00aa03c4083800b0ac20124079932d231a00e401283cd02420c3ca76937d007a016c14881e5297d016e0f1805b00e2043a02ac01d007201240058311062a01541e6805701c249aa02ac529003a00e418986c72706007e088801e8073000c189831500ee01a406083e50a5203ca00ec0490016009418b83110626158418a806f003a01dc03483e518664434150852908be24ac4978927083a046200ec049001600e41898561062a015c8868055020e024401e80930b7a0b6c575801f003a09bc50f4093a9420672048c3150622528a02ac00300aa03ba01cc0cf0626158418a802301824cb416c80eb01be208401c803b125e220415584050a060a341f2804100fe16f4499866d25c20a9c49c407f86220c54312406f819e012400583130ac20c5401180850206220402880c1265a03ac4108de3007624bc15584050a060f9407d80410e121b5c03081c7033901460818313062a0144294805500ee1b9a02ac3130076015c3634049875a002c1888315034a16dc02a804900de010403483cd0376050400585a7004a0c5c18883150046018c03f809301221bec058828a81270c5c18a818481230c5c0488ee51df209ec414940b130502461888091016a3b72048c1d91df501fe7848f071dbe0764779406f804a074202ac313062a0b8c06080550a6e501491c83e4809300940058313062a01bc03b806900920f92037c00b00060c4418a806f00fe152c1f0852901e60b5ca0283a3007901fe189831500fe02368869383005501fe00585b9004a0f340dc81bb103604bc14881e329da159402d81e70c56043a037c00b062a0c4c0128311009201bca9e881a80df59fc1f28405021a00ea024c3e103a1005e09c810e80170c4c18a800b038a005c188808c80670c4c18a81c500d20242005c025002e0c4c18a801b001630ca00dc069211a01641718093037d005e01283170aca0c4c2b08315002e031c064801b00d2008401983ad00b20b8c0df823f061207746f1812d2a8e4f04145852d0cf218bc70a80e2806700946be8313062a0124019815e8093009400b80c9003600840348041018e008c02c883105c606fc11f81c703be01244af806111ce15e412795710dc900ce18b8025002e006c064831500665a24294817b09e900ce09f8313002e009406483171afa006c01096a1034a0c442b2856100a2018c019837b0eee1dec37e86d1039203d408480d904ee01bc33c82e5253a2bac9c3962d015d01be0d1812a80a3000cb06403389aa00a60078f16804301a418b85650626158418a908d00ae14dc1f18495080a05ec017954729fa13d405d86791c2a278200dc313062a30cc0e2800b8382))) (q (ReplayFast.packedGroup 5 0x3642012c1870002002c20d950f000a1d14012820715e237d2012c0111b91001e0008019030e023c2d180ab018a369c00287230106033ca658205029e001c0ca8d9a800f08149798d92800336dc000808f000e0094040809b1aa900969e68de7030e0092003c001279a001c06d802d004b35040408d78800f4f3464b9535040a4bcc9d64001a96e36dc9e680251afa04f401680010fa6080c0038dcc804b368c0278d9e800f001c0d4401380ce014c8ca818f074d002e91b80270cb601cc2d181d5026a07bc085801308ce178c2b9844f009e0dfca0784b72d5e123c298853300162afc36f957a8017091432d822703d2067c0058137033e00943fb8044804b067c54b8445156e2ad43318ab88017196c113800b008a386c7088e1d1c1e06dc6a040138ae6113c55e832f0082113c2b985e3065e2af426580270cb658940328081009e13e4296803f1e46395432d909103560094397802b0026069402e402b8056363201fd6250102009c22785730bc60cbc55e8389099600fc03180f9004a1dda01fc095009e0572013c043004e013c0a64027808602fc2278573223e0d8c1b384e1009e00fc24d80270a6614bc8eb404581a22a0c53180d714c9010e0cc8011009e010a020c37f00e5009e36e8573089e009c05e402584fe009201fc6dd152a0d9c1b184e1091e0c3a01ec439004100ee03e8002807304fc0a94035827e0492019c13f22d100c609f94de805f04fc845402b827e472a012c13f1d59008e09f90d2804304fc8af401f827e42d200ec13f0f6d006e09f91c0802f04fc8544015827e4292009c13f0315002e5918ee8800f04fc8564005827e1ef2001c0050aba0c4418b8007028e00b40018301049605d40d0925726a2039c9a794d308c6337c1369405124e21a447589d9039612cc0b687290dee57440614003800e00b418b83130ac20c5400b801d093202ec00d8c3300064de4171800b038a14dc01c400b8626158418a89c10b8600fa001c007005a0c5c00d8c330626007405d8499002e35f400183110aba231c08a801f13820134023892b106e002c16e8965015a21b400a8013132e055c0aa8797006200d44e780ed135a0c6c709401f862e001c0168d7d003630cc189801d093202ec4638115062a443400f83e5270601dc202802b0076040c70c401f86260c5400d910d038a0c5c00e8499000e00b405d88c71866005c1818d7d000615942ae85610a9614a429a89e1003e002c16a892b0b7a259402280ad106e21b400a8013019a459c025912680370c4c18b8007005a007405d8499002e000c2b28561062a00840dd82e505c60b5c00d80230a52007c4f040238626) (q (ReplayFast.packedGroup 4 0x6012800100160022000c0250006001c0168ce100660004b244007804a000c0168085000e00ec011803d00423cfc2198016800f0094001802d000e3cfc2ba8b13005a007400f90892146386400d8efa800f0094016800680030c4c000400780323862001c00b005a3c8c02f800f005a59240e1876700062e4c1c7935521020d0c0e780071e5d009673a813b1d4605440c1400d801a46f200bc575002d004601c8004801f003c0728010801f003ca5c81ea8047435401d8ce080331354011400180024c0200bc0010151004e0008088801b0004045400b800200da001c001000500260168f22800f05e42b8858f0b9e0262000c001279a001c7858163000e002a000c001001a0022008c04f1e310026004804f001753ac0004009801206c4003802900010026000800d1df1001e00680019afa00446e2805f0002289c2ad400180020644003841b001637d46d3950f1956005c6f84007800e00b46be4007a96e35f400081910032369c003820100561ccc00080191b4e00143a280091ad2027c6564009800a1d140008019011e066c004809f19462f3c4538012802f09fc00b40079afa00040168007035a02cc90940078002023c0338007000200640c38137004a009c015c083019e532c10292f31be9009e00c8083019e54a4018816b010e) (ReplayFast.packedGroup 1 0x48c4800d162600143928003006a001c0a4806d0029001e000800d23122c4c01a816103e200ba001c00d00020044589400180260004012802d1e15)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43374 : (runProg 6 (evenMask 217) (s43374,get4 s43374 0) p43374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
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
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h69 h75 h83 h85 h89 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43374 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3879,Z7747,(R u65 Z31 65)⟩,⟨Z1313,Z4733,Z1313,Z1313⟩,⟨(R u48 Z2048 48),(R Z7070 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,(R Z7397 u75 75),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1486,Z5209,Z1486,Z1486⟩,⟨Z2211,(R (R Z7158 u54 54) u118 118),Z2211,Z2211⟩,⟨Z3181,(R Z7504 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z697,Z4330,Z697,Z697⟩,⟨(R u96 Z1644 96),(R Z6253 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),(R Z7241 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3449,(R (R Z7586 u83 83) u89 89),Z3449,Z3449⟩⟩,⟨⟨Z1044,Z4538,Z1044,Z1044⟩,⟨(R Z1919 u69 69),(R (R (R Z6927 u54 54) u75 75) u118 118),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2648,(R (R Z7329 u75 75) u83 83),Z2648,Z2648⟩,⟨Z3680,(R Z7659 u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3996,Z7776,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R Z1354 u89 89),Z4779,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7092,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R (R Z7423 u85 85) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z504,Z4186,Z504,Z504⟩,⟨(R u32 Z1532 32),Z5241,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),(R Z7178 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3248,Z7524,Z3248,Z3248⟩⟩,⟨⟨Z764,Z4390,Z764,Z764⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6405 u83 83) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z7263,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3495,(R Z7605 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4582,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1963,(R Z6983 u89 89),Z1963,Z1963⟩,⟨(R u113 Z2718 113),(R (R Z7345 u75 75) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3739,(R Z7685 u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z300,Z4044,(R (R Z7798 u54 54) u118 118),Z300⟩,⟨(R (R Z1408 u83 83) u89 89),Z4926,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2155,(R Z7109 u85 85),Z2155,Z2155⟩,⟨Z3082,(R Z7442 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z588,Z4226,Z588,Z588⟩,⟨(R u32 Z1573 32),Z5506,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),(R Z7203 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7550,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4430,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6577,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2464 48),(R (R Z7294 u75 75) u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3559,(R (R (R Z7625 u54 54) u83 83) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4628,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2002,(R (R Z7028 u54 54) u118 118),Z2002,Z2002⟩,⟨(R Z2838 u115 115),(R Z7363 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3826,(R Z7702 u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z374 u4 4),Z4086,(R (R Z7826 u54 54) u118 118),(R Z374 u4 4)⟩,⟨(R u96 Z1440 96),Z5072,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2185 u110 110),(R (R Z7132 u54 54) u118 118),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3115,(R (R Z7482 u54 54) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z648,Z4274,Z648,Z648⟩,⟨(R u96 Z1605 96),(R Z6127 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,(R (R (R Z7222 u54 54) u83 83) u118 118),Z2333,Z2333⟩,⟨Z3392,(R (R Z7569 u83 83) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R u3 Z953 3),Z4486,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1856,Z6898,Z1856,Z1856⟩,⟨(R u113 Z2516 113),(R Z7312 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,(R (R Z7641 u85 85) u89 89),Z3619,Z3619⟩⟩,⟨⟨(R u96 Z1235 96),Z4676,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2023,(R Z7054 u75 75),Z2023,Z2023⟩,⟨(R u113 Z2924 113),(R Z7379 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3859,(R Z7721 u89 89),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3883,Z7752,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1317,Z4740,Z1317,Z1317⟩,⟨(R u112 Z2064 112),(R (R Z7077 u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2996,(R (R Z7406 u54 54) u118 118),Z2996,Z2996⟩⟩,⟨⟨Z472,Z4150,Z472,Z472⟩,⟨Z1508,Z5215,Z1508,Z1508⟩,⟨Z2218,(R (R Z7163 u54 54) u118 118),Z2218,Z2218⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7509 u85 85),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z714,Z4344,Z714,Z714⟩,⟨(R u96 Z1649 96),(R Z6269 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),(R Z7245 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3455,(R Z7590 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4550,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1924,(R (R Z6954 u54 54) u118 118),Z1924,Z1924⟩,⟨Z2674,(R (R Z7333 u75 75) u85 85),Z2674,Z2674⟩,⟨Z3697,(R Z7666 u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z263,Z4008,Z7780,Z263⟩,⟨Z1360,Z4907,Z1360,Z1360⟩,⟨Z2130,(R Z7097 u83 83),Z2130,Z2130⟩,⟨(R Z3046 u115 115),(R Z7427 u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z510 u66 66),Z4196,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1546 96),Z5259,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),(R Z7182 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3252,(R (R Z7534 u54 54) u118 118),Z3252,Z3252⟩⟩,⟨⟨(R Z771 u75 75),Z4398,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R Z1760 u66 66),(R Z6441 u83 83),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2429 112),Z7279,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3514,(R Z7611 u83 83),Z3514,Z3514⟩⟩,⟨⟨Z1151,Z4594,Z1151,Z1151⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6990 u89 89),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2795,(R (R Z7349 u75 75) u89 89),Z2795,Z2795⟩,⟨Z3760,(R Z7689 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z310,Z4054,(R (R Z7803 u54 54) u118 118),Z310⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5055,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2164,(R (R (R Z7113 u54 54) u85 85) u118 118),Z2164,Z2164⟩,⟨Z3092,(R (R Z7448 u54 54) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z606 68),Z4234,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u32 Z1577 32),Z5695,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2292,Z7207,Z2292,Z2292⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7555,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z894,Z4442,Z894,Z894⟩,⟨(R Z1840 u4 4),Z6641,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2473 112),(R Z7298 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3564,(R Z7629 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R u32 Z1203 32),Z4642,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2009,Z7034,Z2009,Z2009⟩,⟨Z2865,(R Z7367 u75 75),Z2865,Z2865⟩,⟨Z3830,(R (R (R Z7707 u54 54) u89 89) u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z380 68),Z4096,Z7832,(R u68 Z380 68)⟩,⟨(R u96 Z1450 96),Z5116,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2191,(R (R Z7140 u54 54) u118 118),Z2191,Z2191⟩,⟨Z3133,(R (R Z7489 u83 83) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z656,Z4286,Z656,Z656⟩,⟨Z1624,Z6155,Z1624,Z1624⟩,⟨Z2337,(R Z7226 u83 83),Z2337,Z2337⟩,⟨Z3397,(R (R (R (R Z7573 u54 54) u83 83) u85 85) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z991,Z4498,Z991,Z991⟩,⟨(R u68 Z1860 68),(R Z6904 u83 83),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2520 113),(R Z7316 u75 75),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3641,(R Z7645 u85 85),Z3641,Z3641⟩⟩,⟨⟨(R u96 Z1242 96),Z4686,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2027,(R Z7058 u75 75),Z2027,Z2027⟩,⟨(R u113 Z2936 113),(R (R (R Z7383 u54 54) u75 75) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3863,(R Z7727 u89 89),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3974,Z7765,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1333,Z4769,Z1333,Z1333⟩,⟨(R u112 Z2071 112),(R Z7083 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R (R Z7412 u83 83) u89 89),Z3005,Z3005⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4160,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5222,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2229,Z7167,Z2229,Z2229⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7514 u89 89),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R Z723 u110 110),Z4358,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6285 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,Z7253,Z2401,Z2401⟩,⟨Z3462,(R Z7595 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z1098,Z4560,Z1098,Z1098⟩,⟨Z1933,(R Z6962 u83 83),Z1933,Z1933⟩,⟨(R Z2678 u115 115),(R (R Z7337 u75 75) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3706,(R Z7672 u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z287,Z4020,Z7785,Z287⟩,⟨Z1373,Z4915,Z1373,Z1373⟩,⟨Z2135,(R Z7101 u83 83),Z2135,Z2135⟩,⟨Z3052,(R Z7433 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u3 Z520 3),Z4206,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1556 96),Z5440,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),(R Z7186 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3256,Z7538,Z3256,Z3256⟩⟩,⟨⟨(R Z775 u75 75),Z4406,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1765,(R Z6499 u89 89),Z1765,Z1765⟩,⟨(R u112 Z2433 112),(R (R Z7284 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3524,(R Z7615 u83 83),Z3524,Z3524⟩⟩,⟨⟨Z1164,Z4604,Z1164,Z1164⟩,⟨Z1987,(R (R Z7004 u54 54) u118 118),Z1987,Z1987⟩,⟨Z2807,(R Z7353 u75 75),Z2807,Z2807⟩,⟨Z3764,(R Z7694 u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z335,Z4064,(R (R Z7810 u54 54) u118 118),Z335⟩,⟨(R u32 Z1419 32),Z5060,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,(R Z7119 u89 89),Z2171,Z2171⟩,⟨Z3099,(R (R Z7456 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨Z621,Z4246,Z621,Z621⟩,⟨(R u32 Z1581 32),(R Z6059 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2304,Z7212,Z2304,Z2304⟩,⟨Z3328,Z7561,Z3328,Z3328⟩⟩,⟨⟨Z920,Z4458,Z920,Z920⟩,⟨Z1846,Z6886,Z1846,Z1846⟩,⟨(R u112 Z2481 112),(R Z7303 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3591,(R (R Z7633 u85 85) u89 89),Z3591,Z3591⟩⟩,⟨⟨(R u32 Z1212 32),Z4654,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2015,Z7039,Z2015,Z2015⟩,⟨Z2876,(R Z7371 u75 75),Z2876,Z2876⟩,⟨Z3847,(R Z7711 u89 89),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u68 Z386 68),Z4110,Z7838,(R u68 Z386 68)⟩,⟨(R u96 Z1457 96),Z5163,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,Z7146,Z2203,Z2203⟩,⟨Z3147,(R Z7494 u83 83),Z3147,Z3147⟩⟩,⟨⟨(R Z669 u69 69),Z4298,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1631 32),Z6205,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2341,(R Z7231 u85 85),Z2341,Z2341⟩,⟨Z3432,(R (R Z7577 u83 83) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R Z1015 u4 4),Z4514,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1871,(R (R Z6912 u54 54) u118 118),Z1871,Z1871⟩,⟨(R u113 Z2552 113),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3660,(R Z7651 u85 85),Z3660,Z3660⟩⟩,⟨⟨Z1255,Z4702,Z1255,Z1255⟩,⟨(R u48 Z2032 48),(R Z7062 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,(R (R (R Z7389 u54 54) u75 75) u118 118),Z2962,Z2962⟩,⟨Z3869,(R Z7732 u89 89),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3984,Z7772,(R u68 Z187 68)⟩,⟨Z1350,Z4774,Z1350,Z1350⟩,⟨Z2079,Z7088,Z2079,Z2079⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7418 u54 54) u83 83) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z492,Z4170,Z492,Z492⟩,⟨(R u32 Z1522 32),Z5235,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2239 u75 75),(R Z7174 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3233,(R Z7518 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z746,Z4374,Z746,Z746⟩,⟨Z1712,Z6361,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z7257,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3467,(R (R (R Z7600 u54 54) u83 83) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z1138,Z4570,Z1138,Z1138⟩,⟨(R Z1950 u54 54),(R Z6975 u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2694 49),(R (R Z7341 u75 75) u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3716,(R (R (R Z7681 u54 54) u85 85) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4030,Z7791,(R (R Z294 u66 66) u69 69)⟩,⟨Z1378,Z4921,Z1378,Z1378⟩,⟨Z2144,(R Z7105 u83 83),Z2144,Z2144⟩,⟨Z3077,(R Z7437 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z531,Z4216,Z531,Z531⟩,⟨(R u96 Z1560 96),Z5453,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),(R (R Z7197 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3261,Z7545,Z3261,Z3261⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4416,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u3 Z1783 3),Z6533,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2437 112),Z7288,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3543,(R Z7619 u83 83),Z3543,Z3543⟩⟩,⟨⟨Z1184,Z4618,Z1184,Z1184⟩,⟨Z1992,(R (R Z7017 u54 54) u118 118),Z1992,Z1992⟩,⟨Z2833,(R Z7359 u75 75),Z2833,Z2833⟩,⟨Z3771,(R Z7698 u89 89),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4074,(R (R Z7818 u54 54) u118 118),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z5066,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2178,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2178,Z2178⟩,⟨Z3104,Z7473,Z3104,Z3104⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4260,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z6113,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,(R (R Z7216 u83 83) u89 89),Z2315,Z2315⟩,⟨Z3337,Z7565,Z3337,Z3337⟩⟩,⟨⟨(R Z934 u66 66),Z4474,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u68 Z1851 68),(R Z6890 u89 89),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2507 113),(R (R Z7308 u75 75) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R (R Z7637 u85 85) u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1219 32),Z4664,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,(R (R Z7048 u54 54) u118 118),Z2019,Z2019⟩,⟨(R Z2890 u118 118),(R Z7375 u75 75),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3854,(R Z7716 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z398 68),Z4124,Z7851,(R u68 Z398 68)⟩,⟨Z1477,Z5197,Z1477,Z1477⟩,⟨Z2207,Z7151,Z2207,Z2207⟩,⟨Z3157,(R Z7498 u83 83),Z3157,Z3157⟩⟩,⟨⟨Z692,Z4314,Z692,Z692⟩,⟨(R u32 Z1637 32),(R Z6237 u75 75),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2345 u110 110),(R Z7237 u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3439,(R (R Z7581 u83 83) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u68 Z1031 68),Z4528,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6920 u75 75) u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2628,(R (R Z7325 u75 75) u83 83),Z2628,Z2628⟩,⟨Z3668,(R (R (R Z7655 u54 54) u85 85) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4716,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R Z7066 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7393 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3875,Z7738,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R (R Z7749 u54 54) u118 118),(R u65 Z32 65)⟩,⟨Z1314,Z4734,Z1314,Z1314⟩,⟨(R u48 Z2050 48),Z7073,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2993,(R Z7400 u89 89),Z2993,Z2993⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4138,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨Z1489,Z5211,Z1489,Z1489⟩,⟨Z2212,Z7159,Z2212,Z2212⟩,⟨(R Z3182 u54 54),(R Z7506 u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z702,Z4334,Z702,Z702⟩,⟨(R u96 Z1645 96),(R Z6257 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),(R Z7242 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,(R (R Z7587 u83 83) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1046,Z4540,Z1046,Z1046⟩,⟨(R Z1920 u69 69),(R Z6930 u75 75),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2671,(R (R Z7330 u75 75) u83 83),Z2671,Z2671⟩,⟨Z3682,(R Z7660 u85 85),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z247,Z3998,(R (R Z7777 u54 54) u118 118),Z247⟩,⟨(R Z1355 u89 89),Z4782,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7093,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R Z7424 u85 85),Z3035,Z3035⟩⟩,⟨⟨(R Z506 u66 66),Z4190,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1533 32),Z5242,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),(R Z7179 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3249,(R (R Z7526 u54 54) u118 118),Z3249,Z3249⟩⟩,⟨⟨Z765,Z4392,Z765,Z765⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6430 u54 54) u83 83) u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z7273 u54 54) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3496,(R (R (R Z7607 u54 54) u83 83) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4586,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6985 u89 89),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2719 113),(R (R Z7346 u75 75) u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3756,(R Z7686 u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4046,Z7799,(R u3 Z305 3)⟩,⟨(R (R Z1409 u75 75) u89 89),Z4979,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2156,(R Z7110 u85 85),Z2156,Z2156⟩,⟨Z3086,(R Z7443 u89 89),Z3086,Z3086⟩⟩,⟨⟨(R Z590 u4 4),Z4228,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1574 32),Z5592,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),(R Z7204 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7551,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4434,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z6585,Z1818,Z1818⟩,⟨(R u48 Z2467 48),(R (R Z7295 u75 75) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3560,(R (R (R Z7626 u54 54) u83 83) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R Z1198 u85 85),Z4630,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2004,(R (R Z7029 u54 54) u118 118),Z2004,Z2004⟩,⟨(R Z2839 u115 115),(R Z7364 u75 75),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3827,(R Z7703 u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z377,Z4090,Z7828,Z377⟩,⟨(R u96 Z1444 96),Z5091,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2187 u110 110),Z7133,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3121,Z7484,Z3121,Z3121⟩⟩,⟨⟨Z650,Z4278,Z650,Z650⟩,⟨(R u96 Z1606 96),Z6129,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2334,(R Z7223 u83 83),Z2334,Z2334⟩,⟨Z3393,(R (R Z7570 u83 83) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4490,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u68 Z1857 68),Z6899,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2517 113),(R Z7313 u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R (R Z7642 u85 85) u89 89),Z3620,Z3620⟩⟩,⟨⟨(R u96 Z1236 96),Z4678,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2024,(R (R Z7055 u75 75) u83 83),Z2024,Z2024⟩,⟨(R u113 Z2927 113),(R Z7380 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3860,(R (R (R Z7723 u54 54) u89 89) u118 118),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3884,Z7753,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1327,Z4751,Z1327,Z1327⟩,⟨(R u112 Z2065 112),Z7078,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2997,Z7409,Z2997,Z2997⟩⟩,⟨⟨Z475,Z4152,Z475,Z475⟩,⟨(R (R Z1513 u85 85) u89 89),Z5216,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2223,(R (R Z7164 u54 54) u118 118),Z2223,Z2223⟩,⟨(R Z3206 u118 118),(R Z7510 u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z719 u110 110),Z4346,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1652 96),(R (R (R Z6274 u54 54) u75 75) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),(R Z7246 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3456,(R (R (R Z7592 u54 54) u83 83) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4554,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1925,Z6956,Z1925,Z1925⟩,⟨(R Z2675 u115 115),(R (R Z7334 u75 75) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3701,(R (R (R Z7668 u54 54) u85 85) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z267,Z4010,Z7781,Z267⟩,⟨Z1362,Z4910,Z1362,Z1362⟩,⟨Z2131,(R Z7098 u83 83),Z2131,Z2131⟩,⟨(R Z3047 u115 115),(R (R (R Z7429 u54 54) u85 85) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z511 u66 66),Z4198,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1547 96),Z5261,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7183 u54 54) u75 75) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3253,Z7535,Z3253,Z3253⟩⟩,⟨⟨(R Z772 u75 75),Z4400,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R Z1761 u66 66),(R Z6455 u85 85),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2430 112),Z7280,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3515,(R Z7612 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z1152,Z4598,Z1152,Z1152⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z6996 u54 54) u118 118),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2796,(R (R Z7350 u75 75) u89 89),Z2796,Z2796⟩,⟨Z3761,(R Z7690 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4056,Z7804,(R u3 Z318 3)⟩,⟨Z1413,Z5057,Z1413,Z1413⟩,⟨Z2165,(R Z7114 u85 85),Z2165,Z2165⟩,⟨Z3093,Z7452,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z611 68),Z4236,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1578 32),Z5800,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,Z7208,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7557 u54 54) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4446,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1843 u4 4),Z6665,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2474 112),(R Z7299 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3566,(R Z7630 u83 83),Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1206 32),Z4646,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z7035,Z2010,Z2010⟩,⟨(R Z2866 u54 54),(R Z7368 u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3831,(R Z7708 u89 89),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z382,Z4098,(R (R Z7833 u54 54) u118 118),Z382⟩,⟨(R u96 Z1451 96),Z5122,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2197,Z7141,Z2197,Z2197⟩,⟨Z3134,(R (R Z7490 u83 83) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z660,Z4288,Z660,Z660⟩,⟨(R u32 Z1627 32),Z6159,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2338,(R (R Z7227 u85 85) u89 89),Z2338,Z2338⟩,⟨Z3399,(R (R Z7574 u83 83) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z993,Z4502,Z993,Z993⟩,⟨(R u68 Z1863 68),(R Z6905 u85 85),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7317 u75 75),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3654,(R (R (R Z7647 u54 54) u85 85) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u96 Z1244 96),Z4690,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2028,(R Z7059 u75 75),Z2028,Z2028⟩,⟨Z2946,(R Z7384 u75 75),Z2946,Z2946⟩,⟨Z3864,(R Z7728 u89 89),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3976,Z7769,(R u68 Z184 68)⟩,⟨Z1347,Z4770,Z1347,Z1347⟩,⟨(R u112 Z2073 112),(R Z7084 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R Z7413 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z486,Z4162,Z486,Z486⟩,⟨Z1519,Z5225,Z1519,Z1519⟩,⟨Z2232,Z7168,Z2232,Z2232⟩,⟨Z3211,(R Z7515 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z724,Z4362,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6293,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),Z7254,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3463,(R Z7596 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z1100,Z4562,Z1100,Z1100⟩,⟨Z1937,(R Z6964 u83 83),Z1937,Z1937⟩,⟨Z2681,(R (R (R (R Z7338 u54 54) u75 75) u85 85) u118 118),Z2681,Z2681⟩,⟨Z3707,(R Z7674 u85 85),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z288,Z4022,(R (R Z7787 u54 54) u118 118),Z288⟩,⟨Z1374,Z4916,Z1374,Z1374⟩,⟨Z2136,(R (R (R Z7102 u54 54) u83 83) u118 118),Z2136,Z2136⟩,⟨Z3054,(R Z7434 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z522,Z4210,Z522,Z522⟩,⟨(R u96 Z1557 96),Z5441,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),(R Z7187 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3258,Z7539,Z3258,Z3258⟩⟩,⟨⟨Z777,Z4408,Z777,Z777⟩,⟨Z1770,(R Z6505 u89 89),Z1770,Z1770⟩,⟨(R u112 Z2434 112),(R (R Z7285 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3525,(R Z7616 u83 83),Z3525,Z3525⟩⟩,⟨⟨Z1167,Z4606,Z1167,Z1167⟩,⟨Z1988,Z7008,Z1988,Z1988⟩,⟨Z2821,(R Z7354 u75 75),Z2821,Z2821⟩,⟨Z3765,(R Z7695 u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z336,Z4066,(R (R Z7811 u54 54) u118 118),Z336⟩,⟨(R u32 Z1420 32),Z5062,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,(R Z7120 u89 89),Z2172,Z2172⟩,⟨Z3100,Z7460,Z3100,Z3100⟩⟩,⟨⟨Z622,Z4250,Z622,Z622⟩,⟨(R u32 Z1582 32),Z6061,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,Z7213,Z2312,Z2312⟩,⟨Z3331,Z7562,Z3331,Z3331⟩⟩,⟨⟨(R Z930 u66 66),Z4462,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1847,Z6887,Z1847,Z1847⟩,⟨(R u112 Z2483 112),(R Z7305 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3595,(R (R Z7634 u85 85) u89 89),Z3595,Z3595⟩⟩,⟨⟨(R u32 Z1215 32),Z4656,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,(R Z7040 u83 83),Z2016,Z2016⟩,⟨Z2885,(R (R (R Z7372 u54 54) u75 75) u118 118),Z2885,Z2885⟩,⟨Z3848,(R (R (R Z7713 u54 54) u89 89) u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z389,Z4114,(R (R Z7843 u54 54) u118 118),Z389⟩,⟨(R u96 Z1458 96),Z5176,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2204,(R (R Z7147 u54 54) u118 118),Z2204,Z2204⟩,⟨Z3152,(R Z7495 u83 83),Z3152,Z3152⟩⟩,⟨⟨(R Z670 u69 69),Z4302,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1633 32),Z6209,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2342 u110 110),(R (R (R Z7233 u54 54) u85 85) u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3433,(R (R Z7578 u83 83) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u68 Z1027 68),Z4518,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1873,Z6913,Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R (R Z7322 u75 75) u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3661,(R Z7652 u85 85),Z3661,Z3661⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z4706,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),(R (R (R Z7063 u54 54) u75 75) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,(R (R (R Z7390 u54 54) u75 75) u118 118),Z2965,Z2965⟩,⟨Z3870,Z7733,Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3986,Z7773,(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1351,Z4775,Z1351,Z1351⟩,⟨Z2083,Z7089,Z2083,Z2083⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7419 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z497,Z4174,Z497,Z497⟩,⟨(R u32 Z1523 32),Z5236,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2240 u75 75),(R (R Z7175 u75 75) u83 83),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3234,(R Z7520 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z747,Z4378,Z747,Z747⟩,⟨Z1723,Z6365,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R (R Z7260 u54 54) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3488,(R Z7601 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R Z1142 u85 85),Z4572,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1951,(R (R (R Z6977 u54 54) u85 85) u118 118),Z1951,Z1951⟩,⟨(R u49 Z2698 49),(R (R Z7342 u75 75) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3719,(R Z7682 u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4034,Z7792,(R (R Z295 u66 66) u69 69)⟩,⟨Z1380,Z4922,Z1380,Z1380⟩,⟨Z2145,(R Z7106 u83 83),Z2145,Z2145⟩,⟨Z3078,(R Z7438 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u3 Z532 3),Z4218,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1561 96),Z5459,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z7198,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3262,(R (R Z7547 u54 54) u118 118),Z3262,Z3262⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4418,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u115 115),Z6541,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2453,Z7290,Z2453,Z2453⟩,⟨Z3553,(R Z7621 u83 83),Z3553,Z3553⟩⟩,⟨⟨Z1194,Z4622,Z1194,Z1194⟩,⟨Z1993,Z7018,Z1993,Z1993⟩,⟨(R Z2834 u115 115),(R Z7360 u75 75),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3773,(R Z7699 u89 89),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4078,Z7819,(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z5067,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2182,(R Z7124 u89 89),Z2182,Z2182⟩,⟨Z3105,Z7475,Z3105,Z3105⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4262,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z6115,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2318,(R Z7217 u83 83),Z2318,Z2318⟩,⟨Z3339,Z7566,Z3339,Z3339⟩⟩,⟨⟨Z941,Z4478,Z941,Z941⟩,⟨Z1852,Z6893,Z1852,Z1852⟩,⟨(R u113 Z2508 113),(R (R Z7309 u75 75) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u32 Z1221 32),Z4666,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,Z7049,Z2020,Z2020⟩,⟨Z2891,(R Z7376 u75 75),Z2891,Z2891⟩,⟨Z3855,(R Z7717 u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z403,Z4126,Z7852,Z403⟩,⟨Z1483,Z5198,Z1483,Z1483⟩,⟨Z2208,Z7154,Z2208,Z2208⟩,⟨Z3158,(R Z7499 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z693,Z4318,Z693,Z693⟩,⟨(R u32 Z1639 32),(R (R Z6241 u75 75) u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2346 u110 110),(R Z7238 u89 89),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3445,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),Z3445,Z3445⟩⟩,⟨⟨(R u68 Z1034 68),Z4530,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6922 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2645,(R (R Z7326 u75 75) u83 83),Z2645,Z2645⟩,⟨Z3670,(R Z7656 u85 85),Z3670,Z3670⟩⟩,⟨⟨Z1307,Z4718,Z1307,Z1307⟩,⟨(R u48 Z2044 48),(R Z7067 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,(R Z7394 u75 75),Z2984,Z2984⟩,⟨Z3876,Z7740,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3881,Z7750,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1315,Z4736,Z1315,Z1315⟩,⟨(R u112 Z2058 112),Z7074,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2994,Z7403,Z2994,Z2994⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨Z1490,Z5212,Z1490,Z1490⟩,⟨Z2214,Z7160,Z2214,Z2214⟩,⟨(R Z3184 u54 54),(R (R (R Z7507 u54 54) u85 85) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z703,Z4338,Z703,Z703⟩,⟨(R u96 Z1646 96),(R Z6259 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7243 u54 54) u89 89) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3452,(R Z7588 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z1051,Z4542,Z1051,Z1051⟩,⟨(R Z1922 u69 69),(R (R Z6941 u54 54) u118 118),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2672,(R (R Z7331 u75 75) u83 83),Z2672,Z2672⟩,⟨Z3683,(R (R (R Z7662 u54 54) u85 85) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z261,Z4002,Z7778,Z261⟩,⟨(R Z1357 u89 89),Z4904,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7095 u83 83) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3037,(R Z7425 u85 85),Z3037,Z3037⟩⟩,⟨⟨(R Z507 u66 66),Z4192,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1534 32),Z5252,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),(R Z7180 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3250,Z7528,Z3250,Z3250⟩⟩,⟨⟨Z766,Z4394,Z766,Z766⟩,⟨Z1749,(R (R (R Z6432 u54 54) u83 83) u118 118),Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z7274,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3506,(R Z7608 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z1148,Z4590,Z1148,Z1148⟩,⟨(R Z1972 u110 110),(R (R (R Z6987 u54 54) u89 89) u118 118),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2724 113),(R (R Z7347 u75 75) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3758,(R Z7687 u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z308,Z4050,Z7801,Z308⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z4985,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2159,(R Z7111 u85 85),Z2159,Z2159⟩,⟨Z3087,Z7445,Z3087,Z3087⟩⟩,⟨⟨(R Z591 u4 4),Z4230,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1575 32),Z5603,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z7205,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7552 u54 54) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4438,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z6601,Z1821,Z1821⟩,⟨(R u48 Z2469 48),(R (R Z7296 u75 75) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3561,(R Z7627 u83 83),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4634,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2006,(R (R Z7030 u54 54) u118 118),Z2006,Z2006⟩,⟨Z2840,(R (R (R Z7365 u54 54) u75 75) u118 118),Z2840,Z2840⟩,⟨Z3828,(R Z7704 u89 89),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4092,Z7830,(R Z378 u4 4)⟩,⟨(R u96 Z1445 96),Z5097,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2188 u110 110),Z7138,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3130 u57 57),Z7485,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z651,Z4282,Z651,Z651⟩,⟨(R u96 Z1607 96),Z6133,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,(R Z7224 u83 83),Z2335,Z2335⟩,⟨Z3394,(R (R Z7571 u83 83) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z989,Z4492,Z989,Z989⟩,⟨Z1858,(R Z6901 u75 75),Z1858,Z1858⟩,⟨(R u113 Z2518 113),(R Z7314 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,(R Z7643 u85 85),Z3632,Z3632⟩⟩,⟨⟨(R u96 Z1238 96),Z4682,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,(R (R Z7056 u75 75) u85 85),Z2025,Z2025⟩,⟨(R u113 Z2930 113),(R Z7381 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3861,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3885,(R (R Z7760 u54 54) u118 118),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1328,Z4762,Z1328,Z1328⟩,⟨(R u112 Z2067 112),Z7081,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2998,Z7410,Z2998,Z2998⟩⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,⟨(R (R Z1514 u85 85) u89 89),Z5217,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2226,(R (R Z7165 u54 54) u118 118),Z2226,Z2226⟩,⟨(R Z3207 u110 110),(R Z7511 u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z720 u110 110),Z4350,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1655 96),(R (R (R Z6276 u54 54) u75 75) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),(R Z7247 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3458,(R Z7593 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z1095,Z4556,Z1095,Z1095⟩,⟨Z1929,Z6957,Z1929,Z1929⟩,⟨(R Z2676 u115 115),(R (R Z7335 u75 75) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3703,(R Z7669 u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4014,(R (R Z7782 u54 54) u118 118),(R (R Z270 u2 2) u5 5)⟩,⟨Z1369,Z4912,Z1369,Z1369⟩,⟨Z2133,(R Z7099 u83 83),Z2133,Z2133⟩,⟨(R Z3049 u115 115),(R Z7430 u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z518,Z4202,Z518,Z518⟩,⟨(R u96 Z1548 96),Z5432,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),(R Z7184 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3254,Z7536,Z3254,Z3254⟩⟩,⟨⟨(R Z773 u75 75),Z4402,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1762 u66 66),(R (R (R Z6473 u54 54) u85 85) u118 118),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2431 112),Z7281,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3521,(R (R (R Z7613 u54 54) u83 83) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z1160,Z4600,Z1160,Z1160⟩,⟨Z1977,Z6999,Z1977,Z1977⟩,⟨Z2797,(R (R Z7351 u75 75) u89 89),Z2797,Z2797⟩,⟨Z3762,(R (R (R Z7692 u54 54) u89 89) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z320,Z4058,(R (R Z7808 u54 54) u118 118),Z320⟩,⟨(R u32 Z1414 32),Z5058,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2166,(R Z7115 u85 85),Z2166,Z2166⟩,⟨Z3094,Z7453,Z3094,Z3094⟩⟩,⟨⟨(R Z614 u75 75),Z4238,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1579 32),Z6029,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2300,(R (R Z7210 u54 54) u118 118),Z2300,Z2300⟩,⟨Z3318,(R (R Z7558 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4450,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u4 4),(R (R Z6673 u54 54) u118 118),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2475 112),(R Z7300 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3572,(R Z7631 u83 83),Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1209 32),Z4650,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2013,Z7036,Z2013,Z2013⟩,⟨Z2872,(R Z7369 u75 75),Z2872,Z2872⟩,⟨Z3832,(R Z7709 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z383,Z4100,(R (R Z7835 u54 54) u118 118),Z383⟩,⟨(R u96 Z1452 96),Z5146,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2198,Z7143,Z2198,Z2198⟩,⟨Z3135,(R Z7491 u83 83),Z3135,Z3135⟩⟩,⟨⟨(R Z665 u69 69),Z4290,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1629 32),(R Z6183 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2339,(R Z7228 u85 85),Z2339,Z2339⟩,⟨Z3418,(R (R Z7575 u83 83) u85 85),Z3418,Z3418⟩⟩,⟨⟨(R Z1010 u4 4),Z4506,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1864 68),(R Z6906 u89 89),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2550 113),(R Z7318 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3656,(R Z7648 u85 85),Z3656,Z3656⟩⟩,⟨⟨(R u96 Z1245 96),Z4692,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2029,(R Z7060 u75 75),Z2029,Z2029⟩,⟨Z2958,(R Z7386 u75 75),Z2958,Z2958⟩,⟨Z3866,(R Z7730 u89 89),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3978,Z7770,(R u68 Z185 68)⟩,⟨Z1348,Z4771,Z1348,Z1348⟩,⟨(R u112 Z2074 112),Z7086,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,(R Z7415 u83 83),Z3009,Z3009⟩⟩,⟨⟨Z488,Z4166,Z488,Z488⟩,⟨(R u32 Z1520 32),Z5226,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2237 u75 75),Z7169,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3222,(R Z7516 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z735,Z4366,Z735,Z735⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6351 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),Z7255,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3464,(R Z7597 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z1101,Z4566,Z1101,Z1101⟩,⟨Z1942,(R (R (R Z6966 u54 54) u83 83) u118 118),Z1942,Z1942⟩,⟨(R u49 Z2692 49),(R (R Z7339 u75 75) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3708,(R Z7676 u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z289,Z4026,(R (R Z7789 u54 54) u118 118),Z289⟩,⟨Z1375,Z4917,Z1375,Z1375⟩,⟨Z2138,(R Z7103 u83 83),Z2138,Z2138⟩,⟨Z3073,(R Z7435 u89 89),Z3073,Z3073⟩⟩,⟨⟨(R u3 Z529 3),Z4212,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1558 96),Z5443,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z7188,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3259,(R (R Z7541 u54 54) u118 118),Z3259,Z3259⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4410,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1772 3),(R Z6509 u89 89),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2435 112),(R (R Z7286 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3536,(R Z7617 u83 83),Z3536,Z3536⟩⟩,⟨⟨Z1172,Z4610,Z1172,Z1172⟩,⟨Z1989,(R (R Z7011 u54 54) u118 118),Z1989,Z1989⟩,⟨Z2822,(R Z7355 u75 75),Z2822,Z2822⟩,⟨Z3767,(R Z7696 u89 89),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z346,Z4068,Z7813,Z346⟩,⟨(R u32 Z1424 32),Z5063,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,(R Z7121 u89 89),Z2176,Z2176⟩,⟨Z3101,(R (R Z7463 u54 54) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z628,Z4254,Z628,Z628⟩,⟨(R u96 Z1599 96),Z6065,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,Z7214,Z2313,Z2313⟩,⟨Z3333,Z7563,Z3333,Z3333⟩⟩,⟨⟨(R Z932 u66 66),Z4466,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u68 Z1848 68),(R Z6888 u83 83),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z7306 u75 75),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3613,(R (R Z7635 u85 85) u89 89),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1216 32),Z4658,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,(R Z7042 u89 89),Z2017,Z2017⟩,⟨(R Z2887 u118 118),(R Z7373 u75 75),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3849,(R Z7714 u89 89),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4118,(R (R Z7846 u54 54) u118 118),(R u68 Z391 68)⟩,⟨Z1463,Z5193,Z1463,Z1463⟩,⟨Z2205,Z7148,Z2205,Z2205⟩,⟨Z3153,(R (R (R Z7496 u54 54) u83 83) u118 118),Z3153,Z3153⟩⟩,⟨⟨Z671,Z4306,Z671,Z671⟩,⟨(R u32 Z1634 32),Z6221,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2343 u110 110),(R Z7234 u85 85),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3434,(R (R Z7579 u83 83) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u68 Z1029 68),Z4522,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1892 u33 33),Z6914,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2557 113),(R (R Z7323 u75 75) u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3665,(R Z7653 u85 85),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4710,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R Z7064 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7391 u54 54) u75 75) u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3873,Z7734,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3990,Z7774,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1352,Z4777,Z1352,Z1352⟩,⟨Z2084,(R (R Z7090 u54 54) u118 118),Z2084,Z2084⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7421 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z498,Z4178,Z498,Z498⟩,⟨(R u32 Z1530 32),Z5237,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2241 u75 75),(R (R Z7176 u75 75) u85 85),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3235,(R Z7521 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z748,Z4382,Z748,Z748⟩,⟨(R (R Z1733 u33 33) u50 50),Z6377,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z7261,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3491,(R Z7603 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4574,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1954,(R Z6978 u85 85),Z1954,Z1954⟩,⟨(R u49 Z2699 49),(R (R Z7343 u75 75) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3733,(R Z7683 u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4038,Z7794,(R (R Z296 u66 66) u69 69)⟩,⟨Z1385,Z4923,Z1385,Z1385⟩,⟨Z2146,(R (R Z7107 u85 85) u89 89),Z2146,Z2146⟩,⟨Z3080,(R (R (R Z7439 u54 54) u89 89) u118 118),Z3080,Z3080⟩⟩,⟨⟨Z565,Z4220,Z565,Z565⟩,⟨Z1570,Z5491,Z1570,Z1570⟩,⟨(R u112 Z2279 112),Z7199,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7548,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4422,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6557,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),Z7291,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3555,(R (R (R Z7623 u54 54) u83 83) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4624,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1996,Z7025,Z1996,Z1996⟩,⟨(R Z2835 u115 115),(R Z7361 u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3774,(R (R (R Z7700 u54 54) u89 89) u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4080,(R (R Z7823 u54 54) u118 118),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z5069,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2183 u110 110),(R Z7125 u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3108,Z7477,Z3108,Z3108⟩⟩,⟨⟨Z645,Z4266,Z645,Z645⟩,⟨(R u96 Z1603 96),(R Z6119 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2319,(R Z7218 u83 83),Z2319,Z2319⟩,⟨Z3372,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u3 Z942 3),Z4482,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u68 Z1853 68),(R (R Z6896 u54 54) u118 118),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2509 113),(R Z7310 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,(R (R Z7639 u85 85) u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u96 Z1229 96),Z4670,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z7050,Z2021,Z2021⟩,⟨(R Z2892 u118 118),(R Z7377 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3857,(R Z7719 u89 89),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1484,Z5200,Z1484,Z1484⟩,⟨Z2209,Z7156,Z2209,Z2209⟩,⟨(R Z3179 u54 54),(R (R Z7501 u85 85) u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z694,Z4322,Z694,Z694⟩,⟨(R u32 Z1642 32),(R (R Z6243 u75 75) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),(R Z7239 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3446,(R (R Z7584 u83 83) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z1035 68),Z4534,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1899,(R Z6924 u75 75),Z1899,Z1899⟩,⟨Z2646,(R (R (R (R Z7327 u54 54) u75 75) u83 83) u118 118),Z2646,Z2646⟩,⟨Z3674,(R Z7657 u85 85),Z3674,Z3674⟩⟩,⟨⟨Z1309,Z4722,Z1309,Z1309⟩,⟨(R u48 Z2045 48),Z7068,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,(R Z7395 u75 75),Z2985,Z2985⟩,⟨Z3877,Z7741,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3882,Z7751,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1316,Z4737,Z1316,Z1316⟩,⟨(R u112 Z2061 112),Z7075,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2995,Z7404,Z2995,Z2995⟩⟩,⟨⟨Z471,Z4146,Z471,Z471⟩,⟨Z1502,Z5213,Z1502,Z1502⟩,⟨Z2217,Z7161,Z2217,Z2217⟩,⟨Z3191,(R Z7508 u85 85),Z3191,Z3191⟩⟩,⟨⟨Z705,Z4342,Z705,Z705⟩,⟨(R u96 Z1648 96),(R Z6261 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),(R Z7244 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3454,(R Z7589 u83 83),Z3454,Z3454⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4546,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1923 u69 69),(R Z6948 u89 89),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2673,(R (R (R Z7332 u75 75) u85 85) u89 89),Z2673,Z2673⟩,⟨Z3684,(R Z7665 u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z262,Z4006,Z7779,Z262⟩,⟨(R Z1358 u89 89),Z4906,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2110,(R (R Z7096 u83 83) u89 89),Z2110,Z2110⟩,⟨Z3044,(R Z7426 u85 85),Z3044,Z3044⟩⟩,⟨⟨(R Z509 u66 66),Z4194,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1535 32),Z5258,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),(R Z7181 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3251,Z7532,Z3251,Z3251⟩⟩,⟨⟨Z770,Z4396,Z770,Z770⟩,⟨Z1759,(R Z6433 u83 83),Z1759,Z1759⟩,⟨(R u112 Z2428 112),Z7275,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3510,(R Z7610 u83 83),Z3510,Z3510⟩⟩,⟨⟨Z1149,Z4592,Z1149,Z1149⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6989 u89 89),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2787,(R (R (R (R Z7348 u54 54) u75 75) u89 89) u118 118),Z2787,Z2787⟩,⟨Z3759,(R Z7688 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z309,Z4052,Z7802,Z309⟩,⟨(R (R Z1411 u75 75) u83 83),Z4996,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2162,(R Z7112 u85 85),Z2162,Z2162⟩,⟨Z3088,Z7446,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z605 68),Z4232,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1576 32),Z5636,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z7206,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7553,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z4440,Z883,Z883⟩,⟨Z1826,Z6629,Z1826,Z1826⟩,⟨(R u48 Z2471 48),(R Z7297 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3563,(R Z7628 u83 83),Z3563,Z3563⟩⟩,⟨⟨Z1201,Z4638,Z1201,Z1201⟩,⟨Z2007,Z7032,Z2007,Z2007⟩,⟨(R Z2864 u54 54),(R Z7366 u75 75),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3829,(R Z7705 u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4094,Z7831,(R Z379 u4 4)⟩,⟨(R u96 Z1446 96),Z5100,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z7139,Z2189,Z2189⟩,⟨(R Z3131 u57 57),Z7488,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z654,Z4284,Z654,Z654⟩,⟨(R u96 Z1608 96),Z6153,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2336,(R Z7225 u83 83),Z2336,Z2336⟩,⟨Z3395,(R (R Z7572 u83 83) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z990,Z4494,Z990,Z990⟩,⟨(R u68 Z1859 68),Z6903,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2519 113),(R (R (R Z7315 u54 54) u75 75) u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,(R Z7644 u85 85),Z3639,Z3639⟩⟩,⟨⟨(R u96 Z1241 96),Z4684,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2026,(R (R Z7057 u75 75) u89 89),Z2026,Z2026⟩,⟨(R u113 Z2933 113),(R Z7382 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3862,(R (R (R Z7726 u54 54) u89 89) u118 118),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3886,(R (R Z7762 u54 54) u118 118),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1330,Z4768,Z1330,Z1330⟩,⟨(R u112 Z2070 112),(R Z7082 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,(R (R Z7411 u83 83) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4158,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5219,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2227,(R (R Z7166 u54 54) u118 118),Z2227,Z2227⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7513 u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R Z721 u110 110),Z4354,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1658 96),(R Z6283 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),(R (R Z7252 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3460,(R Z7594 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z1096,Z4558,Z1096,Z1096⟩,⟨Z1931,(R Z6961 u83 83),Z1931,Z1931⟩,⟨(R Z2677 u115 115),(R (R Z7336 u75 75) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3704,(R Z7670 u85 85),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4018,Z7783,(R (R Z272 u2 2) u5 5)⟩,⟨Z1371,Z4913,Z1371,Z1371⟩,⟨Z2134,(R Z7100 u83 83),Z2134,Z2134⟩,⟨(R Z3051 u115 115),(R Z7432 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z519,Z4204,Z519,Z519⟩,⟨(R u96 Z1549 96),Z5436,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),(R Z7185 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3255,Z7537,Z3255,Z3255⟩⟩,⟨⟨Z774,Z4404,Z774,Z774⟩,⟨(R Z1763 u66 66),(R Z6497 u89 89),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2432 112),(R (R Z7283 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3522,(R Z7614 u83 83),Z3522,Z3522⟩⟩,⟨⟨Z1161,Z4602,Z1161,Z1161⟩,⟨Z1980,Z7000,Z1980,Z1980⟩,⟨Z2803,(R (R Z7352 u75 75) u89 89),Z2803,Z2803⟩,⟨Z3763,(R Z7693 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z334,Z4062,(R (R Z7809 u54 54) u118 118),Z334⟩,⟨(R u32 Z1418 32),Z5059,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,(R Z7117 u85 85),Z2170,Z2170⟩,⟨Z3098,Z7454,Z3098,Z3098⟩⟩,⟨⟨Z618,Z4242,Z618,Z618⟩,⟨(R u32 Z1580 32),(R Z6039 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2303,Z7211,Z2303,Z2303⟩,⟨Z3322,(R (R Z7560 u54 54) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4454,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1845,Z6703,Z1845,Z1845⟩,⟨(R u112 Z2476 112),(R (R (R Z7302 u54 54) u75 75) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3589,(R Z7632 u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u32 Z1210 32),Z4652,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,(R Z7037 u75 75),Z2014,Z2014⟩,⟨Z2873,(R Z7370 u75 75),Z2873,Z2873⟩,⟨Z3842,(R Z7710 u89 89),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u68 Z385 68),Z4102,Z7837,(R u68 Z385 68)⟩,⟨(R u96 Z1456 96),Z5158,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2199,Z7145,Z2199,Z2199⟩,⟨Z3141,(R Z7492 u83 83),Z3141,Z3141⟩⟩,⟨⟨(R Z666 u69 69),Z4294,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1630 32),Z6193,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2340,(R Z7230 u85 85),Z2340,Z2340⟩,⟨Z3420,(R (R Z7576 u83 83) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R Z1014 u4 4),Z4510,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1865,Z6907,Z1865,Z1865⟩,⟨(R u113 Z2551 113),(R (R (R Z7320 u75 75) u83 83) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3658,(R Z7649 u85 85),Z3658,Z3658⟩⟩,⟨⟨(R u96 Z1247 96),Z4694,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,(R Z7061 u75 75),Z2030,Z2030⟩,⟨Z2959,(R (R (R Z7388 u54 54) u75 75) u118 118),Z2959,Z2959⟩,⟨Z3868,(R Z7731 u89 89),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3982,(R (R Z7771 u54 54) u118 118),(R u68 Z186 68)⟩,⟨Z1349,Z4773,Z1349,Z1349⟩,⟨(R u112 Z2076 112),Z7087,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,(R Z7416 u83 83),Z3018,Z3018⟩⟩,⟨⟨Z489,Z4168,Z489,Z489⟩,⟨(R u32 Z1521 32),Z5228,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2238 u75 75),(R Z7173 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3223,(R (R (R Z7517 u54 54) u89 89) u118 118),Z3223,Z3223⟩⟩,⟨⟨Z745,Z4370,Z745,Z745⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6357 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),Z7256,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3465,(R Z7598 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z1133,Z4568,Z1133,Z1133⟩,⟨(R Z1945 u54 54),(R Z6969 u83 83),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2693 49),(R (R Z7340 u75 75) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3710,(R (R (R Z7678 u54 54) u85 85) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z293,Z4028,(R (R Z7790 u54 54) u118 118),Z293⟩,⟨Z1376,Z4920,Z1376,Z1376⟩,⟨Z2141,(R Z7104 u83 83),Z2141,Z2141⟩,⟨Z3075,(R Z7436 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u3 Z530 3),Z4214,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1559 96),Z5449,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),(R Z7191 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,Z7542,Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4414,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1774 3),(R Z6525 u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2436 112),Z7287,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3540,(R (R (R Z7618 u54 54) u83 83) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z1173,Z4614,Z1173,Z1173⟩,⟨Z1990,Z7014,Z1990,Z1990⟩,⟨Z2823,(R (R (R Z7357 u54 54) u75 75) u118 118),Z2823,Z2823⟩,⟨Z3769,(R Z7697 u89 89),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4070,Z7815,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1425 32),Z5065,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,(R Z7122 u89 89),Z2177,Z2177⟩,⟨Z3103,Z7467,Z3103,Z3103⟩⟩,⟨⟨Z634,Z4258,Z634,Z634⟩,⟨(R u96 Z1600 96),Z6111,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,(R (R Z7215 u83 83) u85 85),Z2314,Z2314⟩,⟨Z3335,Z7564,Z3335,Z3335⟩⟩,⟨⟨(R Z933 u66 66),Z4470,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1850,(R Z6889 u85 85),Z1850,Z1850⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7307 u75 75) u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3614,(R (R Z7636 u85 85) u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u32 Z1218 32),Z4662,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z7044,Z2018,Z2018⟩,⟨(R Z2888 u118 118),(R Z7374 u75 75),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3852,(R Z7715 u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4122,(R (R Z7847 u54 54) u118 118),(R u68 Z392 68)⟩,⟨Z1466,Z5194,Z1466,Z1466⟩,⟨Z2206,Z7150,Z2206,Z2206⟩,⟨Z3156,(R Z7497 u83 83),Z3156,Z3156⟩⟩,⟨⟨Z676,Z4310,Z676,Z676⟩,⟨(R u32 Z1636 32),Z6227,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2344 u110 110),(R Z7235 u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3437,(R (R Z7580 u83 83) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1030,Z4526,Z1030,Z1030⟩,⟨(R (R Z1894 u5 5) u33 33),Z6915,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2558 113),(R (R Z7324 u75 75) u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3666,(R Z7654 u85 85),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4714,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R Z7065 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7392 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3874,Z7737,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3994,Z7775,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1353,Z4778,Z1353,Z1353⟩,⟨(R (R Z2105 u9 9) u33 33),Z7091,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3031,(R Z7422 u83 83),Z3031,Z3031⟩⟩,⟨⟨Z501,Z4182,Z501,Z501⟩,⟨(R u32 Z1531 32),Z5239,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,(R (R Z7177 u75 75) u89 89),Z2242,Z2242⟩,⟨Z3236,Z7522,Z3236,Z3236⟩⟩,⟨⟨Z749,Z4386,Z749,Z749⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6381 u54 54) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z7262,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3493,(R Z7604 u83 83),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4578,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1957,(R Z6981 u85 85),Z1957,Z1957⟩,⟨(R u49 Z2700 49),(R (R Z7344 u75 75) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3735,(R Z7684 u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4042,Z7795,(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z4924,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2152,(R Z7108 u85 85),Z2152,Z2152⟩,⟨Z3081,(R Z7441 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R Z586 u4 4),Z4222,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1572,Z5492,Z1572,Z1572⟩,⟨(R u112 Z2280 112),(R Z7202 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7549,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4426,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6569,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2463 48),(R Z7293 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3557,(R (R (R Z7624 u54 54) u83 83) u118 118),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4626,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2001,(R (R Z7027 u54 54) u118 118),Z2001,Z2001⟩,⟨(R Z2836 u115 115),(R Z7362 u75 75),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3823,(R Z7701 u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z353,Z4082,(R (R Z7824 u54 54) u118 118),Z353⟩,⟨(R u32 Z1432 32),Z5070,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2184 u110 110),(R Z7126 u89 89),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3109,(R (R Z7479 u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z647,Z4270,Z647,Z647⟩,⟨(R u96 Z1604 96),(R Z6123 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,(R Z7220 u83 83),Z2332,Z2332⟩,⟨Z3380,(R (R Z7568 u83 83) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u3 Z944 3),Z4484,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u68 Z1854 68),Z6897,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2510 113),(R Z7311 u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,(R (R Z7640 u85 85) u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u96 Z1232 96),Z4674,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,(R Z7053 u75 75),Z2022,Z2022⟩,⟨(R u113 Z2921 113),(R (R (R Z7378 u54 54) u75 75) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3858,(R Z7720 u89 89),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4134,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1485,Z5202,Z1485,Z1485⟩,⟨Z2210,Z7157,Z2210,Z2210⟩,⟨(R Z3180 u54 54),(R Z7503 u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z695,Z4326,Z695,Z695⟩,⟨(R u96 Z1643 96),(R (R Z6245 u75 75) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),(R Z7240 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3447,(R (R Z7585 u83 83) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z1037 u83 83),Z4536,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1905,(R Z6925 u75 75),Z1905,Z1905⟩,⟨Z2647,(R (R Z7328 u75 75) u83 83),Z2647,Z2647⟩,⟨Z3675,(R Z7658 u85 85),Z3675,Z3675⟩⟩,⟨⟨Z1312,Z4726,Z1312,Z1312⟩,⟨(R u48 Z2047 48),(R Z7069 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,(R Z7396 u75 75),Z2988,Z2988⟩,⟨Z3878,(R (R Z7743 u54 54) u118 118),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43374 ok43374)
