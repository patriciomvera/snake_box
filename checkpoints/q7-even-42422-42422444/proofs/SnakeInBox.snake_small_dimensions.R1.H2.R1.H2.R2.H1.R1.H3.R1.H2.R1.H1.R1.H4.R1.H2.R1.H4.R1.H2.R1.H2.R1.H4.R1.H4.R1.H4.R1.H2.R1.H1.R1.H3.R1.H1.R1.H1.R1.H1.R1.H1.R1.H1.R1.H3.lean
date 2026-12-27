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
private def s28344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116982327987077144) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 7896026217641687826484) (lf 59926672416805) (lf 59926672416805)) (node (lf 129756131049612) (lf 8781541969884674048014) (lf 129756131049612) (lf 129756131049612)) (node (lf 1144052860663447738) (lf 111058459639850) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 112710479126669) (lf 810742501865848876) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 8657993810) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 81371645755412) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293463) (lf 1126007667170099268) (lf 3293463) (lf 3293463))) (node (node (lf 30238650343447) (lf 981891933633462330) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 909801897023062024) (lf 8389107765) (lf 8389107765)) (node (lf 129757943210180) (lf 1125984577425539098) (lf 129757943210180) (lf 129757943210180)) (lf 3195205)) (node (node (lf 86321998758028) (lf 7600761203478323494936) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276964839618) (lf 76973599244300) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 111225898279995991999184944) (lf 111058459639844) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3506545))) (node (node (node (lf 1006706695) (lf 981874339434151964) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 78067741761550) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893197967) (lf 9076870019049658892302) (lf 13893197967) (lf 13893197967)) (node (lf 14093889002893577404478) (lf 1062957271447273522) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 81605370723245044522893318) (lf 900815593925050414) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 135802102669463) (lf 9224011622776840503304) (lf 135802102669463) (lf 135802102669463)) (node (lf 67626072694859) (lf 82466727837718) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440927) (lf 9224480031222948347974) (lf 3440927) (lf 3440927))) (node (node (lf 819742003801809042) (lf 954875282128011340) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341807) (lf 8707502790911056789516) (lf 4228341807) (lf 4228341807)) (node (lf 1117024664621449416) (lf 84670180376602) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244363)) (node (node (lf 10671546511) (lf 6420178592157042720796) (lf 10671546511) (lf 10671546511)) (node (lf 57729259987013) (lf 7453160223793056235534) (lf 57729259987013) (lf 57729259987013)) (node (lf 974931) (lf 7784972326) (lf 974931) (lf 974931)) (lf 3383707))) (node (node (node (lf 79791760605869319544422404) (lf 918823944785068062) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 82465788272662) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 81369363677204) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 111058459639858) (lf 3252619) (lf 3252619))) (node (node (lf 792713258540826760) (lf 918833290969448500) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12416639157) (lf 9076473698983914684424) (lf 12416639157) (lf 12416639157)) (node (lf 6241869853) (lf 82468875419670) (lf 6241869853) (lf 6241869853)) (node (lf 3375401) (lf 130849669234770) (lf 3375401) (lf 3375401))) (node (node (lf 101165338624136) (lf 1135023665269669972) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819226783) (lf 891789696731217932) (lf 12819226783) (lf 12819226783)) (node (lf 1639378441600868428) (lf 3355754532) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3539285)) (node (node (lf 1324087980348211239) (lf 6420223629252828135454) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1663051) (lf 78073110495246) (lf 1663051) (lf 1663051)) (node (lf 69827109511223) (lf 7785300006) (lf 69827109511223) (lf 69827109511223)) (lf 900809545336029200))) (node (node (node (lf 5033385995) (lf 878304193193394216) (lf 5033385995) (lf 5033385995)) (node (lf 8855234388183685070992) (lf 130849265991713) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1745092) (lf 909808493555761172) (lf 1745092) (lf 1745092)) (node (lf 3293453) (lf 1126029657402867762) (lf 3293453) (lf 3293453))) (node (node (lf 10182981059645553156100) (lf 927841589735833654) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 67623924949019) (lf 882780298319052808) (lf 67623924949019) (lf 67623924949019)) (node (lf 2089119) (lf 1044917583902031894) (lf 2089119) (lf 2089119)) (lf 3391797)) (node (node (lf 120407194820755) (lf 5829855753602429288464) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630403) (lf 909804095509250060) (lf 1630403) (lf 1630403)) (node (lf 62129856700463) (lf 130849266090020) (lf 62129856700463) (lf 62129856700463)) (lf 3211625)) (node (node (lf 101166882300040) (lf 7527055295275178770462) (lf 101166882300040) (lf 101166882300040)) (node (lf 51132458688581) (lf 78073110544398) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712122600) (lf 135247849472042) (lf 16712122600) (lf 16712122600)) (lf 878297595049787416)))) (node (node (node (node (lf 1335443) (lf 734173611149213724) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 74770146402312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523139655) (lf 8707773007988211138574) (lf 44535523139655) (lf 44535523139655)) (node (lf 114852675792889672658288700) (lf 130849266352170) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 112160656195725) (lf 918828892922937388) (lf 112160656195725) (lf 112160656195725)) (node (lf 12349513876) (lf 9076428662987640897544) (lf 12349513876) (lf 12349513876)) (node (lf 8120901719) (lf 9076870022348193775636) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 8707773038774536716358) (lf 3490073) (lf 3490073))) (node (node (lf 47832447049751) (lf 1144016570873266234) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 74774575988744) (lf 12685107381) (lf 12685107381)) (node (lf 62129453998121) (lf 1107970178647638042) (lf 62129453998121) (lf 62129453998121)) (lf 3342661)) (node (node (lf 1302559) (lf 9297861658262689251352) (lf 1302559) (lf 1302559)) (node (lf 47833655336967) (lf 9224434963340837355532) (lf 47833655336967) (lf 47833655336967)) (node (lf 132507192107241) (lf 135247849734180) (lf 132507192107241) (lf 132507192107241)) (lf 3424633))) (node (node (node (lf 1543626759) (lf 878294296917508126) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 882783596853862414) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 675621311321653268) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114816751) (lf 909835981346619442) (lf 17114816751) (lf 17114816751))) (node (node (lf 95668115996815) (lf 954858789453594670) (lf 95668115996815) (lf 95668115996815)) (node (lf 135252279746710) (lf 8559955857719852957704) (lf 135252279746710) (lf 135252279746710)) (node (lf 12765696388745191374922) (lf 1071939182068547606) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3178789) (lf 1107996566927065162) (lf 3178789) (lf 3178789))) (node (node (lf 1253401) (lf 1144026466477916236) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 666609713080860684) (lf 4228309023) (lf 4228309023)) (node (lf 1117024664621220008) (lf 882790194863439898) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3457357)) (node (node (lf 270365) (lf 7600770212876601507868) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 693632411296284686) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 5503336486) (lf 679987) (lf 679987)) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 963859941058854942) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 1107967979624341526) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 882786895388786708) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 129749620506674) (lf 3326211) (lf 3326211))) (node (node (lf 96766755176584) (lf 954870335466537012) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416622761) (lf 882780298319003656) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 82471157121046) (lf 8389369933) (lf 8389369933)) (node (lf 3506473) (lf 1126035154961088594) (lf 3506473) (lf 3506473))) (node (node (lf 50031738740763) (lf 1117010366271782998) (lf 50031738740763) (lf 50031738740763)) (node (lf 499745) (lf 1062926485121449996) (lf 499745) (lf 499745)) (node (lf 139104396091627) (lf 135247849373732) (lf 139104396091627) (lf 139104396091627)) (lf 3359067)) (node (node (lf 1384489) (lf 7895963155152276619294) (lf 1384489) (lf 1384489)) (node (lf 50033081278475) (lf 78070828810254) (lf 50033081278475) (lf 50033081278475)) (node (lf 140204444672215) (lf 130849669234726) (lf 140204444672215) (lf 140204444672215)) (lf 963859940119330832))) (node (node (node (lf 24740957888523) (lf 918841537642201128) (lf 24740957888523) (lf 24740957888523)) (node (lf 3959873587) (lf 5503336481) (lf 3959873587) (lf 3959873587)) (node (lf 14295793812) (lf 1071938082557018132) (lf 14295793812) (lf 14295793812)) (node (lf 3293455) (lf 137447141703730) (lf 3293455) (lf 3293455))) (node (node (lf 99516339626131) (lf 981884785264377910) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001528610971) (lf 891787497708077064) (lf 138001528610971) (lf 138001528610971)) (node (lf 729121) (lf 1107967979624742934) (lf 729121) (lf 729121)) (lf 3506487)) (node (node (lf 981886983818403986) (lf 5829873768000938803216) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 42336097181701) (lf 1071933684510507020) (lf 42336097181701) (lf 42336097181701)) (node (lf 13503584177088541343790) (lf 107757643005988) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3244397)) (node (node (lf 32438747504683) (lf 7379508364282998194206) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710733) (lf 78070828908558) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056315) (lf 1062957271447273514) (lf 2056315) (lf 2056315)) (lf 837759151089598488)))) (node (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 2483101701) (lf 2483101701)) (node (lf 129754989985965) (lf 76968230133772) (lf 129754989985965) (lf 129754989985965)) (node (lf 43435743043599) (lf 1044913185855520782) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980590828) (lf 1071984262045827114) (lf 16980590828) (lf 16980590828))) (node (node (lf 1171471) (lf 963864889196724268) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 639585916695986184) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385241) (lf 693636809342795798) (lf 5973385241) (lf 5973385241)) (node (lf 3293467) (lf 108859436449862) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279848181766) (lf 954873083104755784) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685058221) (lf 1044909888126124040) (lf 12685058221) (lf 12685058221)) (node (lf 1621357445551554600) (lf 84667898609690) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293511)) (node (node (lf 10551816850933027127318) (lf 6420178589958019465240) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1468220762757849094) (lf 666610813532012558) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132507124990128) (lf 1071986461069115428) (lf 132507124990128) (lf 132507124990128)) (lf 3219847))) (node (node (node (lf 4764917767) (lf 878297595452440606) (lf 4764917767) (lf 4764917767)) (node (lf 130853696299150) (lf 1044913185855119374) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465225) (lf 675621315750838292) (lf 5436465225) (lf 5436465225)) (node (lf 1056895) (lf 1071965570347876402) (lf 1056895) (lf 1056895))) (node (node (lf 1187857) (lf 1116988376039227438) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 675614713446580232) (lf 3825655861) (lf 3825655861)) (node (lf 16846119115) (lf 891795194289405974) (lf 16846119115) (lf 16846119115)) (node (lf 3309861) (lf 1062960570519355466) (lf 3309861) (lf 3309861))) (node (node (lf 84628054252200188107210760) (lf 1080977171206242382) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 675616913275142156) (lf 8523341855) (lf 8523341855)) (node (lf 16846282987) (lf 9076689881661633511450) (lf 16846282987) (lf 16846282987)) (lf 3457359)) (node (node (lf 24741763391493) (lf 8855148809891132719132) (lf 24741763391493) (lf 24741763391493)) (node (lf 128106595147973) (lf 78068144439310) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852433461) (lf 135247849472038) (lf 7852433461) (lf 7852433461)) (lf 734172510832263184))) (node (node (node (lf 109962438312073) (lf 1134996726899245086) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879702673) (lf 107756703219745) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 1107966880112754708) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 137447141425202) (lf 3514795) (lf 3514795))) (node (node (lf 84672462880915) (lf 1116991674574110772) (lf 84672462880915) (lf 84672462880915)) (node (lf 16711622825) (lf 74774575611912) (lf 16711622825) (lf 16711622825)) (node (lf 1794255) (lf 882787998121885718) (lf 1794255) (lf 1794255)) (node (lf 3244331) (lf 1108016358136643694) (lf 3244331) (lf 3244331))) (node (node (lf 10404369013426501148682) (lf 1144034163059310682) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564861) (lf 891789696731267084) (lf 1564861) (lf 1564861)) (node (lf 139104127393965) (lf 130849266024484) (lf 139104127393965) (lf 139104127393965)) (lf 3375457)) (node (node (lf 57727112241189) (lf 7527046288075924013086) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486237360290619402) (lf 1107963581577871374) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139654621749462) (lf 107756703334442) (lf 139654621749462) (lf 139654621749462)) (lf 878287699444989976))) (node (node (node (lf 24740957921293) (lf 963862690173468712) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834789) (lf 135247849472033) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 882786896328556564) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490065) (lf 909834882371895364) (lf 3490065) (lf 3490065))) (node (node (lf 117110136316053) (lf 1135007172595253302) (lf 117110136316053) (lf 117110136316053)) (node (lf 137451705688218) (lf 1062924286098292744) (lf 137451705688218) (lf 137451705688218)) (node (lf 1876163) (lf 1071939182471790614) (lf 1876163) (lf 1876163)) (lf 3375425)) (node (node (lf 85837127663781805736280084) (lf 6420178585559972954128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459208065542299652) (lf 882782498282045452) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 140203907735727) (lf 1044943972181000228) (lf 140203907735727) (lf 140203907735727)) (lf 3244399)) (node (node (lf 1342104577746755594) (lf 7527109338470707314718) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 59928551661581) (lf 78073110609934) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523833435) (lf 1062958370958917674) (lf 8523833435) (lf 8523833435)) (lf 918841536568459288)))) (node (node (node (node (lf 4630618117) (lf 918823944650850332) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349415) (lf 1062926485121409036) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758518798) (lf 8781695092272004923406) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980476092) (lf 891820483057057842) (lf 16980476092) (lf 16980476092))) (node (node (lf 43433863667727) (lf 1144008874291871788) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633159703) (lf 639585919380340744) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 82466727821334) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 8781713137456840015942) (lf 3490077) (lf 3490077))) (node (node (lf 118207768879251) (lf 1117002669690388552) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091053) (lf 639588115316588556) (lf 16980091053) (lf 16980091053)) (node (lf 128108474212521) (lf 84667898675226) (lf 128108474212521) (lf 128108474212521)) (lf 3490121)) (node (node (lf 10671579287) (lf 6715425574329711493144) (lf 10671579287) (lf 10671579287)) (node (lf 117661570228418) (lf 675618011847245838) (lf 117661570228418) (lf 117661570228418)) (node (lf 1007733) (lf 135247850012708) (lf 1007733) (lf 1007733)) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 837759151492251678) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719405) (lf 81366410862612) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 693635711978651668) (lf 7583965261) (lf 7583965261)) (node (lf 3162371) (lf 111056177938482) (lf 3162371) (lf 3162371))) (node (node (lf 82209907429036952849055752) (lf 878301994975412276) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639465) (lf 7453160220494521352200) (lf 3825639465) (lf 3825639465)) (node (lf 137453651968154) (lf 1107967979624415254) (lf 137453651968154) (lf 137453651968154)) (node (lf 3227943) (lf 9224480033421971603530) (lf 3227943) (lf 3227943))) (node (node (lf 101715094446217) (lf 963886879429279828) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 693631311247785996) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930637) (lf 84670180638746) (lf 68727060930637) (lf 68727060930637)) (lf 3277139)) (node (node (lf 1315079681447600132) (lf 7822194192156302082076) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 127556839325892) (lf 78070828793870) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727329169461) (lf 108857154650150) (lf 68727329169461) (lf 68727329169461)) (lf 774708755769425936))) (node (node (node (lf 1812062219) (lf 878300894658461736) (lf 1812062219) (lf 1812062219)) (node (lf 16174686381) (lf 7784923169) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045589) (lf 1071938082556952596) (lf 64327672045589) (lf 64327672045589)) (node (lf 3293449) (lf 1108013059601662002) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 837769597188259894) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 1071931485487153160) (lf 33539064422427) (lf 33539064422427)) (node (lf 2089175) (lf 909809593604456470) (lf 2089175) (lf 2089175)) (lf 3506477)) (node (node (lf 102814874558611) (lf 1135043456478969976) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548465) (lf 1107962482066276364) (lf 1548465) (lf 1548465)) (node (lf 9298226494919463764140) (lf 111055640870948) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3490145)) (node (node (lf 89464347826477860678582280) (lf 8043555122140730982430) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053962173263995074) (lf 78070828843022) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 113643749955258445950812216) (lf 127550328553514) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878294296514854936))) (node (node (node (lf 80999653353768227677749252) (lf 1134999476013858856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 111056177938465) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713690646) (lf 909808496374530068) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3326229) (lf 1062957271447388228) (lf 3326229) (lf 3326229))) (node (node (lf 954862087250813074) (lf 927843788759089210) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094124061) (lf 882780299258789896) (lf 4094124061) (lf 4094124061)) (node (lf 128658162860194) (lf 9224480004834669281302) (lf 128658162860194) (lf 128658162860194)) (lf 3506497)) (node (node (lf 103914386186389) (lf 6346382606463792283672) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907840344261) (lf 909804096046317580) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144046262788145326) (lf 1107994367903711268) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3375473)) (node (node (lf 33538124898341) (lf 8043699242826365239336) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871693) (lf 882783597793673230) (lf 130305886871693) (lf 130305886871693)) (node (lf 140204713140411) (lf 111056177938474) (lf 140204713140411) (lf 140204713140411)) (lf 963859940656201752))))) (node (node (node (node (node (lf 90117) (lf 1134996726496591896) (lf 90117) (lf 90117)) (node (lf 59927477723173) (lf 9298113888429124780108) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062962225558880396) (lf 891790799330131982) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135045110511911098) (lf 1107996566926999594) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 112711552868493) (lf 819749701120606252) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 1126030756914511905) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135254360244374) (lf 1107966880113115156) (lf 135254360244374) (lf 135254360244374)) (node (lf 3375385) (lf 8781695121958818873412) (lf 3375385) (lf 3375385))) (node (node (lf 47830836387863) (lf 1080966176089964602) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 909801899304763400) (lf 4094009373) (lf 4094009373)) (node (lf 1908841) (lf 84665751093274) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 103364630364308) (lf 7895909108658213191704) (lf 103364630364308) (lf 103364630364308)) (node (lf 1630279) (lf 1107962482066604044) (lf 1630279) (lf 1630279)) (node (lf 111225898279995991998988336) (lf 1126010965704917028) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539313))) (node (node (node (lf 1543577607) (lf 1134996726765027356) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810447) (lf 78073982910478) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 9224443971639603740686) (lf 131405532717199) (lf 131405532717199)) (node (lf 14093889002893308969022) (lf 1071964470836232242) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 96217938927759) (lf 918829992434565166) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505322647) (lf 666607514057605128) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 891795194289373206) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473695) (lf 1062960569982271562) (lf 3473695) (lf 3473695))) (node (node (lf 963857191877664914) (lf 963882481382768716) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341791) (lf 8781289767206029213708) (lf 4228341791) (lf 4228341791)) (node (lf 1117024664621449384) (lf 1107970178647736346) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260747)) (node (node (lf 12819095703) (lf 6641539521041959993372) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 675618014934253582) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 107756703334438) (lf 974899) (lf 974899)) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 927831144039825438) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702993) (lf 82465922490390) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 1071938082556903444) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 1107996566926999602) (lf 3260675) (lf 3260675))) (node (node (lf 79724123619464) (lf 918841538447507508) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639145) (lf 9224047651573859532808) (lf 12416639145) (lf 12416639145)) (node (lf 6241820749) (lf 1044917583901769750) (lf 6241820749) (lf 6241820749)) (node (lf 3408169) (lf 1108016358136594514) (lf 3408169) (lf 3408169))) (node (node (lf 1269787) (lf 1144030864524427348) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 1062926485121433612) (lf 17114325167) (lf 17114325167)) (node (lf 1639378441600868396) (lf 107756703236132) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3359063)) (node (node (lf 1324083581899038726) (lf 6862945487022662680606) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 50033081294923) (lf 78068681326606) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528440148023) (lf 135247849734182) (lf 66528440148023) (lf 66528440148023)) (lf 918823943845543952))) (node (node (node (lf 5033517067) (lf 900812295390167080) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 3355787297) (lf 32439284441139) (lf 32439284441139)) (node (lf 14295793812) (lf 81369363791892) (lf 14295793812) (lf 14295793812)) (node (lf 3326221) (lf 130849669234738) (lf 3326221) (lf 3326221))) (node (node (lf 86321931657363) (lf 954863187500105782) (lf 86321931657363) (lf 86321931657363)) (node (lf 67623924883483) (lf 74772293959688) (lf 67623924883483) (lf 67623924883483)) (node (lf 1144034166482518174) (lf 1062931982679949334) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3424565)) (node (node (lf 120409073901723) (lf 6346364587667236257808) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 76971317280780) (lf 1663171) (lf 1663171)) (node (lf 69826438094895) (lf 7785037860) (lf 69826438094895) (lf 69826438094895)) (lf 3309929)) (node (node (lf 127555698294953) (lf 9297942726354516951070) (lf 127555698294953) (lf 127555698294953)) (node (lf 59928551710789) (lf 882783596854001678) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712122552) (lf 137447141163050) (lf 16712122552) (lf 16712122552)) (lf 810737553325326360)))) (node (node (node (node (lf 1597587) (lf 878288799225069596) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 74775448141832) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028331806795) (lf 8781559984283183562766) (lf 61028331806795) (lf 61028331806795)) (node (lf 114852675792889672121417788) (lf 7785300010) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 112161729937549) (lf 918841537910636588) (lf 112161729937549) (lf 112161729937549)) (node (lf 12617949332) (lf 5534662808028219293704) (lf 12617949332) (lf 12617949332)) (node (lf 5973401625) (lf 1107966880113393684) (lf 5973401625) (lf 5973401625)) (node (lf 3522841) (lf 909835984165224518) (lf 3522841) (lf 3522841))) (node (node (lf 10256632915856673923078) (lf 918844286085726280) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685107373) (lf 1107960283043348488) (lf 12685107373) (lf 12685107373)) (node (lf 66527500509225) (lf 1125984577425555482) (lf 66527500509225) (lf 66527500509225)) (lf 3162439)) (node (node (lf 17044242358287) (lf 9371648634557661675544) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834057990151) (lf 9076870017950147264524) (lf 47834057990151) (lf 47834057990151)) (node (lf 132507192074417) (lf 137447141425188) (lf 132507192074417) (lf 132507192074417)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 774708756708950046) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 882783600947789838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040714383) (lf 7231799298206673846292) (lf 16040714383) (lf 16040714383)) (node (lf 140204578824383) (lf 108857154650162) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 113260302041231) (lf 963865988708352046) (lf 113260302041231) (lf 113260302041231)) (node (lf 1107989974287310998) (lf 666607519426314248) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12765561280206010400794) (lf 82471157022742) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195173) (lf 1126010965704982602) (lf 3195173) (lf 3195173))) (node (node (lf 13745439023113) (lf 954876381639639118) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341879) (lf 666609714020384780) (lf 8523341879) (lf 8523341879)) (node (lf 16040960235) (lf 9224254827052323602458) (lf 16040960235) (lf 16040960235)) (lf 3490125)) (node (node (lf 270361) (lf 7822131141761518780444) (lf 270361) (lf 270361)) (node (lf 99135164195684672269221896) (lf 693632413443768334) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8121131093) (lf 127550328553510) (lf 8121131093) (lf 8121131093)) (lf 3539327))) (node (node (node (lf 92369178460297) (lf 981874339568369694) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703057) (lf 84664811528218) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 81369363693588) (lf 48933972369477) (lf 48933972369477)) (node (lf 3350935) (lf 130849266352178) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 963869287243235380) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 891787497707962376) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 1107967979624480790) (lf 6241755165) (lf 6241755165)) (node (lf 3522857) (lf 1071984262448529512) (lf 3522857) (lf 3522857))) (node (node (lf 10404224882845128286218) (lf 1135024764781297750) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 466977) (lf 1071933684510408716) (lf 466977) (lf 466977)) (node (lf 139104396091621) (lf 3355787300) (lf 139104396091621) (lf 139104396091621)) (lf 3391835)) (node (node (lf 26940786663461) (lf 8043537107742221467678) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500821782538) (lf 1044913185855160334) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 140204444672183) (lf 1108016358136594470) (lf 140204444672183) (lf 140204444672183)) (lf 1080953530431176720))) (node (node (node (lf 42333143932939) (lf 927833893154439208) (lf 42333143932939) (lf 42333143932939)) (node (lf 1378133375436881971) (lf 8657715250) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1761367) (lf 81371645493268) (lf 1761367) (lf 1761367)) (node (lf 3375377) (lf 1126035154961088562) (lf 3375377) (lf 3375377))) (node (node (lf 117108525670547) (lf 981891933365026870) (lf 117108525670547) (lf 117108525670547)) (node (lf 104466222637210) (lf 909801896485994504) (lf 104466222637210) (lf 104466222637210)) (node (lf 663585) (lf 1125982378402660374) (lf 663585) (lf 663585)) (lf 3359035)) (node (node (lf 981886983952621714) (lf 7895909104260166680592) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 46734143692805) (lf 76973598982156) (lf 46734143692805) (lf 46734143692805)) (node (lf 1648386740299874350) (lf 1044942872669356068) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3309933)) (node (node (lf 25841543503883) (lf 7600869293167915466782) (lf 25841543503883) (lf 25841543503883)) (node (lf 59928820162629) (lf 1044913185855258638) (lf 59928820162629) (lf 59928820162629)) (node (lf 69827377979483) (lf 107759924707370) (lf 69827377979483) (lf 69827377979483)) (lf 878304192119652376)))) (node (node (node (node (lf 4630585349) (lf 810737553593761820) (lf 4630585349) (lf 4630585349)) (node (lf 129754184654988) (lf 891789696731193356) (lf 129754184654988) (lf 129754184654988)) (node (lf 61028197556239) (lf 1071934784022396942) (lf 61028197556239) (lf 61028197556239)) (node (lf 139105000063164) (lf 127551134302250) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 25840603766799) (lf 981879287706239020) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 639585917232857096) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901705) (lf 693636811490279446) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 1107994367903809606) (lf 3375389) (lf 3375389))) (node (node (lf 10256777044239291965446) (lf 954873085252239432) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058205) (lf 9076842994153359736840) (lf 12685058205) (lf 12685058205)) (node (lf 1621361843598065704) (lf 1062934181702877210) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342663)) (node (node (lf 10551816850933027127310) (lf 6641539518842936737816) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 963883583378350274) (lf 666610815679496206) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 132507124957360) (lf 130849669234724) (lf 132507124957360) (lf 132507124957360)) (lf 3375485))) (node (node (node (lf 4765048839) (lf 810737553727979550) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176731410574) (lf 1071934784021995534) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 9076473705580984451092) (lf 7583965263) (lf 7583965263)) (node (lf 1056893) (lf 108859436351538) (lf 1056893) (lf 1056893))) (node (node (lf 82208726765350394861289480) (lf 1135002774548742190) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655849) (lf 675614713715015688) (lf 3825655849) (lf 3825655849)) (node (lf 14698504347) (lf 909809593067323414) (lf 14698504347) (lf 14698504347)) (node (lf 3326245) (lf 1071967769774112842) (lf 3326245) (lf 3326245))) (node (node (lf 84628054252200188107194376) (lf 1117005968225271886) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 7453160222693544607756) (lf 12819325111) (lf 12819325111)) (node (lf 16040943819) (lf 9224263834251578359834) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 29140078338053) (lf 9150296715071022415900) (lf 29140078338053) (lf 29140078338053)) (node (lf 110514274869385) (lf 78068681310222) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727597867093) (lf 137447141163046) (lf 68727597867093) (lf 68727597867093)) (lf 734173610343907344))) (node (node (node (lf 1812045835) (lf 1144003926154002462) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 108856349065249) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158293) (lf 81367216242708) (lf 64327135158293) (lf 64327135158293)) (node (lf 3547567) (lf 1062977062656868402) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 1135006073083625524) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 74770146443272) (lf 16711622809) (lf 16711622809)) (node (lf 2089179) (lf 891795195094941718) (lf 2089179) (lf 2089179)) (node (lf 3309867) (lf 1126035154961088628) (lf 3309867) (lf 3309867))) (node (node (lf 87421711769747) (lf 1117024659922944112) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 76971317215244) (lf 1564857) (lf 1564857)) (node (lf 9298240007368016167116) (lf 7784972324) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408225)) (node (node (lf 57727112241161) (lf 7600833264370896437278) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 78068681359374) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654621749430) (lf 108856349179946) (lf 139654621749430) (lf 139654621749430)) (lf 734173610880778264))) (node (node (node (lf 42333143965709) (lf 981877088682983464) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 107757643005985) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 891794095583313940) (lf 65426781003799) (lf 65426781003799)) (node (lf 3178773) (lf 909834884653596740) (lf 3178773) (lf 3178773))) (node (node (lf 117110136348821) (lf 1144014371850010678) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 1071931485487251464) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 9076870023447705403414) (lf 1876131) (lf 1876131)) (lf 3408193)) (node (node (lf 85837127663781805736280076) (lf 6641539514444890226704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463588810756) (lf 882782500563746828) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1144046262788374734) (lf 1062958370958917668) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3285391)) (node (node (lf 1342104577880973322) (lf 9297996769550045495326) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 100344827939109294114897932) (lf 1107963581577969678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523833403) (lf 1071965570347876394) (lf 8523833403) (lf 8523833403)) (lf 927831143637172248)))) (node (node (node (node (lf 2483200005) (lf 927831143905607708) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349391) (lf 1071933684510367756) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893198023) (lf 1044913186661007374) (lf 13893198023) (lf 13893198023)) (node (lf 2089087) (lf 909834881834975282) (lf 2089087) (lf 2089087))) (node (node (lf 81604190059559036492267526) (lf 810743601377476654) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407855654) (lf 8559928836122088685576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 909809593067274262) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522845) (lf 1062958371496099910) (lf 3522845) (lf 3522845))) (node (node (lf 100615985504407) (lf 1135017068199903304) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 639588115450806284) (lf 16980091037) (lf 16980091037)) (node (lf 136905372803273) (lf 1044919782925025306) (lf 136905372803273) (lf 136905372803273)) (lf 3539273)) (node (node (lf 105014032031887) (lf 7896017195049270280216) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 675618011981463566) (lf 1646665) (lf 1646665)) (node (lf 958547) (lf 137447141703716) (lf 958547) (lf 958547)) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 878304192522305566) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719401) (lf 882786895388745748) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 81367216193556) (lf 7583965257) (lf 7583965257)) (node (lf 3195139) (lf 1044946171204288562) (lf 3195139) (lf 3195139))) (node (node (lf 79724190736521) (lf 837768497676632116) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639541) (lf 675614716399370248) (lf 8120639541) (lf 8120639541)) (node (lf 6241869909) (lf 882787994900512790) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 1071984262045827154) (lf 3260711) (lf 3260711))) (node (node (lf 84122707067016) (lf 981901277938794580) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819292335) (lf 693631311784656908) (lf 12819292335) (lf 12819292335)) (node (lf 68727060930605) (lf 1107970178647998490) (lf 68727060930605) (lf 68727060930605)) (lf 3342675)) (node (node (lf 30239724216359) (lf 7822338307344378200092) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514207752328) (lf 1044913185855143950) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023543) (lf 1107994367903711270) (lf 2023543) (lf 2023543)) (lf 783715955024183312))) (node (node (node (lf 2885804043) (lf 819747502097350696) (lf 2885804043) (lf 2885804043)) (node (lf 11879653521) (lf 108856349081633) (lf 11879653521) (lf 11879653521)) (node (lf 64327135043605) (lf 81371645427732) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326217) (lf 1071986461069115442) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 900819991971561526) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 74774575628296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761439) (lf 8560199059796312801302) (lf 1761439) (lf 1761439)) (lf 3457327)) (node (node (lf 120407060603027) (lf 1144050655733727352) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515697) (lf 1125976880844193804) (lf 1515697) (lf 1515697)) (node (lf 1957999) (lf 5503336484) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 89464347826477860678565896) (lf 6641611579735509680158) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053962173398212802) (lf 1044913185855193102) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 113643749955258445145505848) (lf 129749620244522) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 774708756306296856))) (node (node (node (lf 81000834017446539126980612) (lf 1144006675268616232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 111059332120650) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577650887) (lf 1044916484390404116) (lf 16577650887) (lf 16577650887)) (node (lf 3211543) (lf 1071964470836346948) (lf 3211543) (lf 3211543))) (node (node (lf 954862087519248530) (lf 954865386523361338) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107771) (lf 8560172030501967134728) (lf 8389107771) (lf 8389107771)) (node (lf 15906709733) (lf 84665751076890) (lf 15906709733) (lf 15906709733)) (lf 3522881)) (node (node (lf 103914386186381) (lf 6420169582758764707864) (lf 103914386186381) (lf 103914386186381)) (node (lf 954875284611965122) (lf 9076707888363561631756) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1144045712696787118) (lf 111056177938468) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3441009)) (node (node (lf 24741897609229) (lf 8043735271623384268840) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 8707745986390446866446) (lf 130305886822541) (lf 130305886822541)) (node (lf 139105067032763) (lf 1044946171204288554) (lf 139105067032763) (lf 139105067032763)) (lf 981874339165716504))))) (node (node (node (node (node (lf 90119) (lf 1135014318682636312) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 74769206878216) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756131000460) (lf 9076689875064563744782) (lf 129756131000460) (lf 129756131000460)) (node (lf 1144052309766652090) (lf 127550328815658) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 112711552966797) (lf 837764099630121004) (lf 112711552966797) (lf 112711552966797)) (node (lf 103366442524820) (lf 5534653800828964536328) (lf 103366442524820) (lf 103366442524820)) (node (lf 5973401685) (lf 1044916485195890708) (lf 5973401685) (lf 5973401685)) (node (lf 3424537) (lf 1071964471239229508) (lf 3424537) (lf 3424537))) (node (node (lf 47832447000599) (lf 1116994973108994106) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 1062924286098554888) (lf 8389107757) (lf 8389107757)) (node (lf 66528037642313) (lf 909811792090546202) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 103364630364300) (lf 8043483061248158040088) (lf 103364630364300) (lf 103364630364300)) (node (lf 47834058006599) (lf 1044912087149379596) (lf 47834058006599) (lf 47834058006599)) (node (lf 111225898279995991730552880) (lf 130849266352164) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1144003926019784732) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 78068681285646) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714439) (lf 1107963581578510350) (lf 16040714439) (lf 16040714439)) (node (lf 140204578889967) (lf 107759924707378) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 113810124972175) (lf 927837191689322542) (lf 113810124972175) (lf 113810124972175)) (node (lf 104465954168982) (lf 666607514997129224) (lf 104465954168982) (lf 104465954168982)) (node (lf 67626072694811) (lf 82468875321366) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490079) (lf 1071967769371230282) (lf 3490079) (lf 3490079))) (node (node (lf 963870386017198226) (lf 1080976071694614604) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341883) (lf 639588120685297676) (lf 8523341883) (lf 8523341883)) (node (lf 1080992018976014504) (lf 1125984577425653786) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3293515)) (node (node (lf 855771350710796430) (lf 7379409283991684235292) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729796874311) (lf 8781325797102559870990) (lf 57729796874311) (lf 57729796874311)) (node (lf 1007699) (lf 108856349179942) (lf 1007699) (lf 1007699)) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 954852741804097566) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703085) (lf 909809593067249686) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 81371645378580) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 1126010965704917042) (lf 3293443) (lf 3293443))) (node (node (lf 96766755192972) (lf 927840490224205876) (lf 96766755192972) (lf 96766755192972)) (node (lf 12416639129) (lf 74769341120520) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 1062931982679687190) (lf 8389369941) (lf 8389369941)) (node (lf 3424553) (lf 135247850012754) (lf 3424553) (lf 3424553))) (node (node (lf 32437673631771) (lf 981902377450422358) (lf 32437673631771) (lf 32437673631771)) (node (lf 516129) (lf 1071933684510392332) (lf 516129) (lf 516129)) (node (lf 1639371844329504812) (lf 108856349081636) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3424599)) (node (node (lf 1324087979945549830) (lf 7379454321087469649950) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 43435877294091) (lf 891790796242862094) (lf 43435877294091) (lf 43435877294091)) (node (lf 8523800663) (lf 137447141425190) (lf 8523800663) (lf 8523800663)) (lf 927831143100301328))) (node (node (node (lf 1155085) (lf 900827139132686376) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 8657453098) (lf 3691421747) (lf 3691421747)) (node (lf 1745044) (lf 1044916484390141972) (lf 1745044) (lf 1745044)) (node (lf 3211535) (lf 1108016358136594482) (lf 3211535) (lf 3211535))) (node (node (lf 99516071190675) (lf 963870386754863158) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 1044909887320309768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761945) (lf 1071939182068908054) (lf 761945) (lf 761945)) (lf 3359031)) (node (node (lf 837756402579759250) (lf 6420151563962208682000) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1613893) (lf 1044912086343630860) (lf 1613893) (lf 1613893)) (node (lf 1648386740367253582) (lf 135247849472036) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3342697)) (node (node (lf 127555161366664) (lf 6715425577628246376478) (lf 127555161366664) (lf 127555161366664)) (node (lf 42336231399437) (lf 891790796242960398) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708339384) (lf 107757643005994) (lf 136905708339384) (lf 136905708339384)) (lf 819744752580083736)))) (node (node (node (node (lf 13020446866) (lf 756694358065217564) (lf 13020446866) (lf 13020446866)) (node (lf 130304812884109) (lf 1044909887320236040) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139599) (lf 909805197839646734) (lf 44535523139599) (lf 44535523139599)) (node (lf 114852675792886373586534460) (lf 135247849734186) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 112161730035853) (lf 927836092177694764) (lf 112161730035853) (lf 112161730035853)) (node (lf 1499191) (lf 639585916293333000) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 1125981278891311124) (lf 5973385289) (lf 5973385289)) (node (lf 3244315) (lf 9224281872839343685702) (lf 3244315) (lf 3244315))) (node (node (lf 10256777031044749778950) (lf 918844288233209928) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12685107357) (lf 8707908112678497615880) (lf 12685107357) (lf 12685107357)) (node (lf 1621361844068098120) (lf 84665751126042) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3211591)) (node (node (lf 34636696870927) (lf 6198817661073102192664) (lf 34636696870927) (lf 34636696870927)) (node (lf 1468216364308684806) (lf 1107962482066882572) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 132507124990184) (lf 1071984262045827108) (lf 132507124990184) (lf 132507124990184)) (lf 3473785))) (node (node (node (lf 4764852231) (lf 878296495940796446) (lf 4764852231) (lf 4764852231)) (node (lf 104465417232526) (lf 891790796242821134) (lf 104465417232526) (lf 104465417232526)) (node (lf 1071970524325265550) (lf 675621313469136916) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114816703) (lf 1044943972181000242) (lf 17114816703) (lf 17114816703))) (node (node (lf 113261375783055) (lf 981880387217866798) (lf 113261375783055) (lf 113261375783055)) (node (lf 135252682399894) (lf 5682272789415183171592) (lf 135252682399894) (lf 135252682399894)) (node (lf 12765696388745191374874) (lf 1107967979624382486) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3227941) (lf 8707908148962381332554) (lf 3227941) (lf 3227941))) (node (node (lf 84626873552489231146975240) (lf 963883580894396494) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228243487) (lf 666609716167868428) (lf 4228243487) (lf 4228243487)) (node (lf 16846266603) (lf 7453376403172240179226) (lf 16846266603) (lf 16846266603)) (lf 3359055)) (node (node (lf 270353) (lf 7895918118056491204636) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 9076491716680959082510) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389566549) (lf 130849266090022) (lf 8389566549) (lf 8389566549)) (lf 734170311808974864))) (node (node (node (lf 109961364504713) (lf 1080953531370700830) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702701) (lf 2550431777) (lf 11879702701) (lf 11879702701)) (node (lf 51132995625029) (lf 1071938082556919828) (lf 51132995625029) (lf 51132995625029)) (node (lf 3449251) (lf 7785300018) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 981891933230809140) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 1044909887320260616) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 1125982378402398230) (lf 8389369885) (lf 8389369885)) (node (lf 3162411) (lf 9076870068527682142312) (lf 3162411) (lf 3162411))) (node (node (lf 10404368998033204142090) (lf 1144031964036055126) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 401441) (lf 1107962482066243596) (lf 401441) (lf 401441)) (node (lf 139104396091597) (lf 108856349114404) (lf 139104396091597) (lf 139104396091597)) (lf 3440987)) (node (node (lf 31338833174565) (lf 9297915704756752678942) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486230763086635018) (lf 1071934784022036494) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 136905775308983) (lf 135247850012710) (lf 136905775308983) (lf 136905775308983)) (lf 1144003925214478352))) (node (node (node (lf 42334217674763) (lf 954855490918711336) (lf 42334217674763) (lf 42334217674763)) (node (lf 1482805) (lf 7785037857) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1107966880112853012) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440913) (lf 891820483862380612) (lf 3440913) (lf 3440913))) (node (node (lf 99516339658901) (lf 1080963977066709046) (lf 99516339658901) (lf 99516339658901)) (node (lf 137451705696443) (lf 74772294025224) (lf 137451705696443) (lf 137451705696443)) (node (lf 12987084339227268874272) (lf 8781695096670051434518) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3391803)) (node (node (lf 1286173) (lf 6198817656675055681552) (lf 1286173) (lf 1286173)) (node (lf 46734412128261) (lf 1107962482066341900) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507192090831) (lf 1062957271447273508) (lf 132507192090831) (lf 132507192090831)) (lf 3342701)) (node (node (lf 32438613270539) (lf 7896017198347805163550) (lf 32438613270539) (lf 32438613270539)) (node (lf 59928820162573) (lf 1062927584633176078) (lf 59928820162573) (lf 59928820162573)) (node (lf 69827377979451) (lf 909835981346619434) (lf 69827377979451) (lf 69827377979451)) (lf 900809545872900120)))) (node (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 1409392645) (lf 1409392645)) (node (lf 129754989961356) (lf 76971317141516) (lf 129754989961356) (lf 129754989961356)) (node (lf 61028197523471) (lf 78073110872078) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980590780) (lf 1126029657402867754) (lf 16980590780) (lf 16980590780))) (node (node (lf 43432789811215) (lf 1080958479508570156) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258007) (lf 7305550239107557474312) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973286937) (lf 9076491721079005593622) (lf 5973286937) (lf 5973286937)) (node (lf 3391773) (lf 1126008766681727046) (lf 3391773) (lf 3391773))) (node (node (lf 87421443301523) (lf 963880282359513160) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091061) (lf 1071931485890396168) (lf 16980091061) (lf 16980091061)) (node (lf 136905372803301) (lf 891797393312727066) (lf 136905372803301) (lf 136905372803301)) (lf 3424585)) (node (node (lf 10551816850933027094542) (lf 6862900447727854010392) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 113263121064130) (lf 8781316789903305113614) (lf 113263121064130) (lf 113263121064130)) (node (lf 132506990739632) (lf 1108016358136594468) (lf 132506990739632) (lf 132506990739632)) (lf 3391869))) (node (node (node (lf 1122313) (lf 878300893987373086) (lf 1122313) (lf 1122313)) (node (lf 130854635823246) (lf 78073983565838) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436465169) (lf 9224047658170929299476) (lf 5436465169) (lf 5436465169)) (node (lf 1056889) (lf 1107994367903711282) (lf 1056889) (lf 1056889))) (node (node (lf 82209907429036952849072140) (lf 1144009973803499566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655833) (lf 675614714251886600) (lf 3825655833) (lf 3825655833)) (node (lf 16846119067) (lf 82468875354134) (lf 16846119067) (lf 16846119067)) (node (lf 3162407) (lf 9076870052035007725642) (lf 3162407) (lf 3162407))) (node (node (lf 84122774184073) (lf 1135020366734786638) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 8707538819708075819020) (lf 12819325103) (lf 12819325103)) (node (lf 16846250187) (lf 909811792627712026) (lf 16846250187) (lf 16846250187)) (lf 3195219)) (node (node (lf 1315075283132653572) (lf 9297870667660967264284) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128106595147913) (lf 891790796242845710) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727597867061) (lf 107757643005990) (lf 68727597867061) (lf 68727597867061)) (lf 878288798419763216))) (node (node (node (lf 2885787659) (lf 783718705078321192) (lf 2885787659) (lf 2885787659)) (node (lf 11879686313) (lf 129749620129825) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 882786895388819476) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 1071984262045827122) (lf 3178761) (lf 3178761))) (node (node (lf 29139004497941) (lf 1144013272338382900) (lf 29139004497941) (lf 29139004497941)) (node (lf 9150418326558640242840) (lf 891787497707978760) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1794207) (lf 8560181045397803286550) (lf 1794207) (lf 1794207)) (lf 3326251)) (node (node (lf 102815008792731) (lf 1135039058432458864) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 1062926485121482764) (lf 1564849) (lf 1564849)) (node (lf 9298240007368016167084) (lf 137447141097508) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3440993)) (node (node (lf 57727112224777) (lf 7822194193255813709854) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982156300482) (lf 882783596853936142) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136356019486902) (lf 111055640870954) (lf 136356019486902) (lf 136356019486902)) (lf 878288798956634136))) (node (node (node (lf 42334217707533) (lf 1080956280485314600) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 107759924707361) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 891794097865015316) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277077) (lf 9224281871739832057924) (lf 3277077) (lf 3277077))) (node (node (lf 810733705035423890) (lf 900822190994817082) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094124085) (lf 74774575726600) (lf 4094124085) (lf 4094124085)) (node (lf 1925315) (lf 9224443976037650251798) (lf 1925315) (lf 1925315)) (lf 3440961)) (node (node (lf 85837127663781805736230924) (lf 6862900443329807499280) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463857246212) (lf 8707754992490189996044) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1144046262788374702) (lf 1071965570347876388) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3309935)) (node (node (lf 1417261) (lf 8855364983772758523934) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1125977980355887118) (lf 130305886871749) (lf 130305886871749)) (node (lf 69827243499579) (lf 108859436351530) (lf 69827243499579) (lf 69827243499579)) (lf 927848735823216664)))) (node (node (node (node (lf 4630683653) (lf 954852741669879836) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 675618011645919246) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532717255) (lf 8781713106670514438158) (lf 131405532717255) (lf 131405532717255)) (node (lf 115457138711704186634747966) (lf 107757643006002) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 81605370651179753903570950) (lf 819750800632234030) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93696104730989123407855638) (lf 8781289765007005958152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 1071939182068531222) (lf 67626206978123) (lf 67626206978123)) (node (lf 3359007) (lf 1071965570750857286) (lf 3359007) (lf 3359007))) (node (node (lf 118209782161559) (lf 1144024267454660680) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 639588115719241740) (lf 1564735) (lf 1564735)) (node (lf 136905372803241) (lf 1062934181702942746) (lf 136905372803241) (lf 136905372803241)) (lf 3162443)) (node (node (lf 10671579279) (lf 6198817663272125448220) (lf 10671579279) (lf 10671579279)) (node (lf 44535120453701) (lf 675618012249899022) (lf 44535120453701) (lf 44535120453701)) (node (lf 958515) (lf 3355787302) (lf 958515) (lf 958515)) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 900809546275553310) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 81369363652628) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 882786895388770324) (lf 7583965201) (lf 7583965201)) (node (lf 3219847) (lf 1062960569982206002) (lf 3219847) (lf 3219847))) (node (node (lf 97316511015049) (lf 900818892459933748) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825541145) (lf 8559964864919107715080) (lf 3825541145) (lf 3825541145)) (node (lf 6241869901) (lf 891795194289471510) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 127551134302290) (lf 3309863) (lf 3309863))) (node (node (lf 101165338640532) (lf 1080980469741125716) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292319) (lf 9224065668171392303116) (lf 12819292319) (lf 12819292319)) (node (lf 62129722466349) (lf 9224434971037418749978) (lf 62129722466349) (lf 62129722466349)) (lf 3391829)) (node (node (lf 25841275035655) (lf 9298077833243826683932) (lf 25841275035655) (lf 25841275035655)) (node (lf 1044945627757707400) (lf 1062927584633061390) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121147447) (lf 111056177938470) (lf 8121147447) (lf 8121147447)) (lf 810737552788455440))) (node (node (node (lf 5033287691) (lf 878301994170105896) (lf 5033287691) (lf 5033287691)) (node (lf 16174686377) (lf 111055640772641) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 882786895388885012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3178765) (lf 129750157590578) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931263069331460) (lf 900827140072210486) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 32439015923739) (lf 1107960283042988040) (lf 32439015923739) (lf 32439015923739)) (node (lf 2089167) (lf 909809595886157846) (lf 2089167) (lf 2089167)) (lf 3277107)) (node (node (lf 120409073885339) (lf 1144052854756982908) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466222612656) (lf 882782497342373900) (lf 104466222612656) (lf 104466222612656)) (node (lf 69826572574799) (lf 127550328553508) (lf 69826572574799) (lf 69826572574799)) (lf 3539297)) (node (node (lf 128104984289417) (lf 6862972508620426952734) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 1062927584633110542) (lf 1679437) (lf 1679437)) (node (lf 113643749955257345633878072) (lf 130849266090026) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 878296495538143256))) (node (node (node (lf 81000834017453136196747268) (lf 1144021519011135528) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325524299813) (lf 1062960569982205985) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430036119) (lf 1062930883168321556) (lf 14430036119) (lf 14430036119)) (node (lf 3227927) (lf 107759924822084) (lf 3227927) (lf 3227927))) (node (node (lf 954862087519273109) (lf 963872585778118714) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094074925) (lf 882780301540491272) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 909811792090529818) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 103914386137229) (lf 6862891440528599253016) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026932878649893058) (lf 1062926485121810444) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1974385) (lf 1062960569982205988) (lf 1974385) (lf 1974385)) (lf 3457393)) (node (node (lf 59926403964965) (lf 9372062974519473537064) (lf 59926403964965) (lf 59926403964965)) (node (lf 129756131049668) (lf 882783600075374606) (lf 129756131049668) (lf 129756131049668)) (node (lf 140204578660539) (lf 1062960569982205994) (lf 140204578660539) (lf 140204578660539)) (lf 981891931351760920))))) (node (node (node (node (node (lf 141837671120900) (lf 1144003925751349272) (lf 141837671120900) (lf 141837671120900)) (node (lf 90673421238059478307651596) (lf 74769341095944) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 909805195557945358) (lf 1695823) (lf 1695823)) (node (lf 2072701) (lf 129749620506666) (lf 2072701) (lf 2072701))) (node (node (lf 94568470151309) (lf 900814494413422636) (lf 94568470151309) (lf 94568470151309)) (node (lf 12617973941) (lf 8707493781512778776584) (lf 12617973941) (lf 12617973941)) (node (lf 5973401673) (lf 1071938082960162836) (lf 5973401673) (lf 5973401673)) (node (lf 3473689) (lf 909835981883523142) (lf 3473689) (lf 3473689))) (node (node (lf 30238650327047) (lf 1135009371618508858) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107741) (lf 1071931485487513608) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642281) (lf 84667898576922) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 103364630315148) (lf 8855139800492854706200) (lf 103364630315148) (lf 103364630315148)) (node (lf 43435608825863) (lf 8781713105571002810380) (lf 43435608825863) (lf 43435608825863)) (node (lf 111225898279994892218925104) (lf 7785300004) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3408249))) (node (node (node (lf 4764803079) (lf 756694358199435294) (lf 4764803079) (lf 4764803079)) (node (lf 61027123585063) (lf 78073983025166) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893165199) (lf 9224480000436622770190) (lf 13893165199) (lf 13893165199)) (node (lf 17114816759) (lf 1107993268392067122) (lf 17114816759) (lf 17114816759))) (node (node (lf 113811198713999) (lf 927848737299611694) (lf 113811198713999) (lf 113811198713999)) (node (lf 135252682408119) (lf 666607517144612872) (lf 135252682408119) (lf 135252682408119)) (node (lf 67626072629275) (lf 1044917583901671446) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522847) (lf 111058459705418) (lf 3522847) (lf 3522847))) (node (node (lf 963870386419851410) (lf 1135019267223158860) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309039) (lf 9076437672385918910476) (lf 4228309039) (lf 4228309039)) (node (lf 1117020815994978472) (lf 7453367395972985421850) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342667)) (node (node (lf 270367) (lf 7526983236581629083676) (lf 270367) (lf 270367)) (node (lf 57729259986953) (lf 9076473702282449567758) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007667) (lf 111055640870950) (lf 1007667) (lf 1007667)) (lf 3473791))) (node (node (node (lf 110512261177481) (lf 954870333990141982) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 82468875280406) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846528083) (lf 81367216209940) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3318163) (lf 127550328815666) (lf 3318163) (lf 3318163))) (node (node (lf 96766755192968) (lf 954862087988478004) (lf 96766755192968) (lf 96766755192968)) (node (lf 16711622839) (lf 74770146426888) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 1071939182068645910) (lf 6241820701) (lf 6241820701)) (node (lf 3457321) (lf 137447141703762) (lf 3457321) (lf 3457321))) (node (node (lf 50029859676187) (lf 1080981569252753494) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056831) (lf 76973598867468) (lf 1056831) (lf 1056831)) (node (lf 1639378441399271468) (lf 130849265991716) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3473751)) (node (node (lf 1324087980348203014) (lf 7600815249972386922526) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 50032947060747) (lf 909805195020779534) (lf 50032947060747) (lf 50032947060747)) (node (lf 69826975031351) (lf 1071984262045827110) (lf 69826975031351) (lf 69826975031351)) (lf 954852740864573456))) (node (node (node (lf 24740152582155) (lf 918826693899681832) (lf 24740152582155) (lf 24740152582155)) (node (lf 3959857203) (lf 7784972321) (lf 3959857203) (lf 3959857203)) (node (lf 14295793812) (lf 1062930883168059412) (lf 14295793812) (lf 14295793812)) (node (lf 3244303) (lf 135247850012722) (lf 3244303) (lf 3244303))) (node (node (lf 117108257235091) (lf 963877534855512118) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001394393243) (lf 882780298319118344) (lf 138001394393243) (lf 138001394393243)) (node (lf 761889) (lf 82471157383190) (lf 761889) (lf 761889)) (lf 3473719)) (node (node (lf 981871590655615122) (lf 6862873421732043227152) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 46734412161093) (lf 1062926485121548300) (lf 46734412161093) (lf 46734412161093)) (node (lf 1648379043718479918) (lf 137447141163044) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3178861)) (node (node (lf 127555698237576) (lf 6862999530218191224862) (lf 127555698237576) (lf 127555698237576)) (node (lf 59929625469003) (lf 909805195020877838) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712007864) (lf 1044942872669356074) (lf 16712007864) (lf 16712007864)) (lf 878301993096364056)))) (node (node (node (node (lf 1409359877) (lf 774708756574732316) (lf 1409359877) (lf 1409359877)) (node (lf 103365905588364) (lf 639588115115261964) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556295) (lf 9076707889463073259534) (lf 61028197556295) (lf 61028197556295)) (node (lf 139105067180221) (lf 1062977062656868394) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 918828892453732493) (lf 954870334929666092) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339772698647) (lf 639585916427550728) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 693636808537489430) (lf 8120901717) (lf 8120901717)) (node (lf 3277083) (lf 1071965570347974726) (lf 3277083) (lf 3277083))) (node (node (lf 10256777044238889312262) (lf 927851485340483656) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091067) (lf 8781695088973470040072) (lf 16980091067) (lf 16980091067)) (node (lf 1621361844068098088) (lf 891797393312661530) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3227975)) (node (node (lf 10551681742394114621454) (lf 6346391613663047041048) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1468220762355195910) (lf 666610812995141646) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1085498367919587504) (lf 1108013059601661988) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 783715955963707422) (lf 2617434119) (lf 2617434119)) (node (lf 130854635831471) (lf 78070828769294) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436465229) (lf 8781325800401094754324) (lf 5436465229) (lf 5436465229)) (node (lf 17114783983) (lf 1062958370958917682) (lf 17114783983) (lf 17114783983))) (node (node (lf 113261375897743) (lf 1080959579020197934) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515577) (lf 675614713312362504) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191309338) (lf 82466727870486) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3260709) (lf 8781695125257353756746) (lf 3260709) (lf 3260709))) (node (node (lf 84628054252200188107210772) (lf 981897979403911246) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 666609718449569804) (lf 8523341871) (lf 8523341871)) (node (lf 15906726091) (lf 891797394118197274) (lf 15906726091) (lf 15906726091)) (lf 3408207)) (node (node (lf 29140078370853) (lf 8043492070646436053020) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 78067876003854) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8389566517) (lf 7785037862) (lf 8389566517) (lf 8389566517)) (lf 878285499884830736))) (node (node (node (lf 109962438246537) (lf 1116982328389730334) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879702697) (lf 3355738145) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158341) (lf 81371645394964) (lf 64327135158341) (lf 64327135158341)) (node (lf 3482023) (lf 135247849734194) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 1080962877555081268) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 1071931485487136776) (lf 12416524441) (lf 12416524441)) (node (lf 1794263) (lf 882787995840184342) (lf 1794263) (lf 1794263)) (node (lf 3195179) (lf 1071986461471785068) (lf 3195179) (lf 3195179))) (node (node (lf 10404369013426366930954) (lf 1135026963804553306) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 96718788214909369626001440) (lf 76969169731596) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104396091565) (lf 5503270948) (lf 139104396091565) (lf 139104396091565)) (lf 3318163)) (node (node (lf 22542605918217) (lf 7379472335485979164702) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360156401674) (lf 78073110511630) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 140204310192311) (lf 1126035154961088550) (lf 140204310192311) (lf 140204310192311)) (lf 734172511369134104))) (node (node (node (lf 24740152582149) (lf 954870334661230632) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339638579237) (lf 8657993778) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 1125981278890770452) (lf 65426781003847) (lf 65426781003847)) (node (lf 3457297) (lf 891820486144081988) (lf 3457297) (lf 3457297))) (node (node (lf 117108525703317) (lf 1116992774085738550) (lf 117108525703317) (lf 117108525703317)) (node (lf 137451571470490) (lf 1044909887320375304) (lf 137451571470490) (lf 137451571470490)) (node (lf 1925349) (lf 9076843001849941131286) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 15944730714125) (lf 6346391609265000529936) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459212463857270853) (lf 1125976880844259340) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 140203907735759) (lf 107759924707364) (lf 140203907735759) (lf 140203907735759)) (lf 3211631)) (node (node (lf 1342097980676988938) (lf 7379535385880762466334) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 59929625468997) (lf 1071934784022134798) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727731871803) (lf 108857154650154) (lf 68727731871803) (lf 68727731871803)) (lf 918823944382414872)))) (node (node (node (node (lf 2483134469) (lf 900809546141335580) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 76974471659532) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 1107963581578231822) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139105000063164) (lf 135247850012714) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 43433863553039) (lf 1135001675037114412) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307581975) (lf 7453124191697502322696) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901657) (lf 82465922514966) (lf 8120901657) (lf 8120901657)) (node (lf 3440925) (lf 8781695123058330501190) (lf 3440925) (lf 3440925))) (node (node (lf 100615582834835) (lf 1080973872671359048) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992669) (lf 1107960283043627016) (lf 12684992669) (lf 12684992669)) (node (lf 132506789388489) (lf 909811792090644506) (lf 132506789388489) (lf 132506789388489)) (lf 3457353)) (node (node (lf 87421577519247) (lf 8855193843688383250456) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661167575234) (lf 666610817961197582) (lf 117661167575234) (lf 117661167575234)) (node (lf 974965) (lf 1126030756914511908) (lf 974965) (lf 974965)) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 819744752982736926) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 81366276644884) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 693635709831168020) (lf 5436448841) (lf 5436448841)) (node (lf 1056881) (lf 1126008766681628722) (lf 1056881) (lf 1056881))) (node (node (lf 82209907429036952849072136) (lf 819754099167117364) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 7305586267904576503816) (lf 8120639543) (lf 8120639543)) (node (lf 138003407790235) (lf 1071939182068580374) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211559) (lf 1107996566927343690) (lf 3211559) (lf 3211559))) (node (node (lf 101715094462601) (lf 1144027565989544014) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325087) (lf 9076473701182937939980) (lf 12819325087) (lf 12819325087)) (node (lf 1941613) (lf 1071941381092163610) (lf 1941613) (lf 1941613)) (lf 3227987)) (node (node (lf 1315079681179164676) (lf 9371657643955939688476) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128106595131529) (lf 909805195020763150) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528305913909) (lf 107759924707366) (lf 66528305913909) (lf 66528305913909)) (lf 756694357259911184))) (node (node (node (lf 5033271307) (lf 810740302842593320) (lf 5033271307) (lf 5033271307)) (node (lf 11879686289) (lf 130849265975329) (lf 11879686289) (lf 11879686289)) (node (lf 64327403610133) (lf 81369363726356) (lf 64327403610133) (lf 64327403610133)) (node (lf 3211529) (lf 127551134302258) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 1144021519816441908) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1044909887320277000) (lf 1531963) (lf 1531963)) (node (lf 1761487) (lf 9076689879462610255894) (lf 1761487) (lf 1761487)) (lf 3457325)) (node (node (lf 120407194837147) (lf 1144046257687216240) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548473) (lf 1071933684510441484) (lf 1548473) (lf 1548473)) (node (lf 8855504637150434525356) (lf 108856349179940) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473761)) (node (node (lf 89464347826477860678582308) (lf 7895981169550786134046) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1053955576194228418) (lf 891790796242894862) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 139654554370230) (lf 5503336490) (lf 139654554370230) (lf 139654554370230)) (lf 756694357796782104))) (node (node (node (lf 42334217805837) (lf 1116985077504344104) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412501) (lf 909835981346619425) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713788950) (lf 909808494092828692) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293461) (lf 1044942872669470788) (lf 3293461) (lf 3293461))) (node (node (lf 954848893111279762) (lf 900827140340645946) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094124077) (lf 1107960283043086344) (lf 4094124077) (lf 4094124077)) (node (lf 1925283) (lf 1107967979625021462) (lf 1925283) (lf 1925283)) (lf 3473729)) (node (node (lf 86322065875085) (lf 5829873772398985314328) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 9076689873965052117004) (lf 117111747322053) (lf 117111747322053)) (node (lf 1080995317913600174) (lf 108859436351524) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3342703)) (node (node (lf 26941055131685) (lf 7822338313941447966760) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 7453367389375915655182) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204713140443) (lf 1126008766681628714) (lf 140204713140443) (lf 140204713140443)) (lf 954852741401444376)))) (node (node (node (node (lf 4630814725) (lf 963859940924637212) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 693632410155433998) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 1071934784425279502) (lf 113813078204559) (lf 113813078204559)) (node (lf 14093889002893577470014) (lf 1044942872669356082) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 81605370723237347941498886) (lf 837765199141748782) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407757334) (lf 639585921662042120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 1107967979624366102) (lf 51133398212635) (lf 51133398212635)) (node (lf 3408159) (lf 9076870049835984470086) (lf 3408159) (lf 3408159))) (node (node (lf 100615985488019) (lf 927853684363739212) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341815) (lf 639588116256112652) (lf 4228341815) (lf 4228341815)) (node (lf 136904835670185) (lf 1071941381091901466) (lf 136904835670185) (lf 136904835670185)) (lf 3195211)) (node (node (lf 12819095707) (lf 6346391615862070296604) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 675618012786769934) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007735) (lf 5503270950) (lf 1007735) (lf 1007735)) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 900827138461597726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703087) (lf 81371645354004) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 891794094777729044) (lf 50033618231379) (lf 50033618231379)) (node (lf 3227907) (lf 1071967769371164722) (lf 3227907) (lf 3227907))) (node (node (lf 97316510998665) (lf 900827139937992756) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639513) (lf 675614718681071624) (lf 8120639513) (lf 8120639513)) (node (lf 8389369947) (lf 909809593067388950) (lf 8389369947) (lf 8389369947)) (node (lf 3326247) (lf 129750157590610) (lf 3326247) (lf 3326247))) (node (node (lf 101165338640520) (lf 1117009266760155220) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325175) (lf 76969169682444) (lf 17114325175) (lf 17114325175)) (node (lf 68726792233005) (lf 9224480007033692536858) (lf 68726792233005) (lf 68726792233005)) (lf 3424597)) (node (node (lf 30239724199943) (lf 9298113862040845713436) (lf 30239724199943) (lf 30239724199943)) (node (lf 127556839325832) (lf 1071934784022020110) (lf 127556839325832) (lf 127556839325832)) (node (lf 69827109511255) (lf 1126010965704917030) (lf 69827109511255) (lf 69827109511255)) (lf 819744752043212816))) (node (node (node (lf 2885902347) (lf 837761900606865448) (lf 2885902347) (lf 2885902347)) (node (lf 16174686353) (lf 127550328455201) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400518164) (lf 891794094777843732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3244301) (lf 1108015258624950322) (lf 3244301) (lf 3244301))) (node (node (lf 10182981059645284720644) (lf 918834390481076278) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 67623924949035) (lf 74770146476040) (lf 67623924949035) (lf 67623924949035)) (node (lf 1695903) (lf 9076707893861119770646) (lf 1695903) (lf 1695903)) (lf 3309875)) (node (node (lf 102815008776339) (lf 5756068777307456864272) (lf 102815008776339) (lf 102815008776339)) (node (lf 1614019) (lf 891789696731332620) (lf 1614019) (lf 1614019)) (node (lf 69826572574767) (lf 129749620244516) (lf 69826572574767) (lf 69826572574767)) (lf 3178857)) (node (node (lf 128105521160329) (lf 7379481342685233922078) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388921925) (lf 1071934784022069262) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905775456441) (lf 7785037866) (lf 136905775456441) (lf 136905775456441)) (lf 783715955561054232))) (node (node (node (lf 95118293082253) (lf 783720904101576748) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 7785300001) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650839) (lf 1071938082557280276) (lf 16577650839) (lf 16577650839)) (node (lf 3277079) (lf 1107993268392181828) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 981886984287633466) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 9224263824355973709832) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 84667898560538) (lf 15906676933) (lf 15906676933)) (lf 3178821)) (node (node (lf 846763051944411276) (lf 7526974227183351070744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276696404162) (lf 1071933684510769164) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129856946281) (lf 1071967769371164708) (lf 62129856946281) (lf 62129856946281)) (lf 3482023)) (node (node (lf 59926403964941) (lf 6862999537914772619308) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713499443340) (lf 891790797048430606) (lf 112713499443340) (lf 112713499443340)) (node (lf 1144052860663447770) (lf 1071967769371164714) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 1080953530968047640))))))
set_option maxRecDepth 524288 in
private def p28344 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e843a4468f8ee61a3a33ac7730ce91d763c287688cbf1e1432f47578f221d8232bc7910cad1d563c7875e89db1d7427647538eae13b23a8c75509d91be63a984ec8def1d44276434f8df20d3a31cc6f7069d001e31c80068c931924003463b8c76001a0c7c1a7031d06460d381908327069c0c940b7835a02da0cac1a703293f1e1808fcc9f6f06b47e34fa98c6e3ea27c1c35f1f050df61af837c87af0d8c1eb437b86be0dea1c0c35f07013b5631b8ed4872f0d841cb439586c20e521edc36307b50f561b183d487b30d8c1ec478986be3eda37ac1d9069e1bd4362c78b0d891bee1a784ed0f121bea378c34f05ca1bac37850058de20d3a801c34f0dfa1bea800c19701553ffe05d808a9ffb033c0cb816a9ff700040da4235846a3fec73585a91d913fee2d285a71c9d08d62d085a30b3e3942118c23106aa08d278ec0591e393fe677486aa8d7f00cc35f4f09805a3c227fbcf0507a1190e32180069f5b3eb41c64ff5803e0dca7b1cf63038d19a63a786689f6b007c7da47478e621dfc3a34ff3803e0dd23b8c1fd03e11c3e1c885670e1e1e143b84ff19dbe1c027f7c1c70c8b001c32286bc9fdb005c0da4feb88e200c47f34fe9819e065c0934fe787221c36003870d0f2218ea7f2c197015d1dbe3c8876e9fc7101c1e84fe188d60e427efc3a106e13c4678881f09e3b062c01486678142001c78e86669fbb06a406b82bd02653f6e12b80c49fb3097c06346178636185a2c2c6370b093f5e11f85829f6f13f47db4fd5823a0b1409e4fd38a5615ea7e8c51b0a3a013a1f9c367086e0fca7e7c1490bde098c69243ab891a0d9c1d54fcd8c6613142dc860c9f9709d413f8c5e9e87001c7a1814a8d7f1afc0e24fb19f620dca7e4c7810ce31d6c3384fc7849610f405a40e581ca0032337c4cd0cde1a9c3064fc586c20ecc1be479b899a0c1c30681710d4f1e6c34cc75b0d31194e32986a69ea73d4c2c346c78efe1b1a7e1c34f02621bd4342c78b0d093f0637a834e9f333e641a7466d835604cc05c86850f1619b2372c7a10dc93efe0d481470d2b1a540b946898eb61a227dec0cd001919be18381748c9f193c3374fbb8ef21a763d0869c9f733cfc1b84fb7876e0df27dac3751e7f3cfc0db4fb386e23ec679f81b48efb193c3be47178efe1c5a365c6530d953ebe067800c9f5b0dcc7d5c6ff0e153ea6125843d0b0d1e563cb87949f4f0dbc00f87091e5e06e27d2cf4503893cfe35887078e9e1c1a359c01f0d663cfc1ba468b8ca61a2a7d1c05d07993e86176816a9e6f00fc35a86558f1e195235fc6bf1e6e0e3a776c27f1dd93e7e28e85e69f3b09540f04f9b869e176c7ccc64d0de905660ac800c8e7b1cf4276445f89da1cf422f4f9589da3e5430f4f9789da188c7cacd8b0ea11e7e3cf87a10f253e4e1868f9186660d727c7c33b05493e361ad835304590eee1bb83ba9f17033407a46f38de60d3a7c4c57f0acd3e162d48c3686ff0d7c1bf49fd9f0a0d3a3c4c6530eb91d66318863513f9193632687888d2b13b434a87970ea51cf63a987970e791946328875909d91cae6bc84711b11082618282088db30ddc2344209899214fc10483f30db21d6c3954f878562171c1a786231f0b1bc46c5c7a10f3d19ee3c8867a9b07362c2518d8287330d841cc46e18f2e1b82346c7850d193e0e27e837e9f03147c2f34f7f86ee1182371c78b0dc53df629684ff09f13dee29684fb09f10c4618882869ef314b427c4f7788220e327bacd9d1b4316746d04f7386660baa7b8c36100193dbe2088e6c9edb0cdc0d246658cca1e4438f4f6b8e421cda7b4cf5f0e1d3d9e1af800c9ecb3b7c38f4f59860e3d627b1c0a11ec31ae47afc7850ccd3d7631285d68dd71e843754f5b8a6213e21c9c3610725188e31886229eb318cc266834f02ea1bcc7abc7970d293d5631b85851ea70d3c3be877f0ded3d4631986370a851d0e3d087428e5b1de43d0872c8ecf1e3c3b34f119e223c627a7cf1b0d9d3d3635d867f8ee619fa388c74f0e213d2e78f83d08d6f017c79e86b68c7f18fc0034f4980c60f4478881f29e8f016c10f81f29e8b1aa435a4f439e3a1a327a0c18902a11b5638981f30c97192c36a4f3f8c961c2279ec6d30c8f001c322c6470c893cee32586be9e731afc1c88f378c961c4a79ac7910cc93cce388874f0d793cc638687910e691c863c287208da3007c0dc46418da206d432086ac9e5f192c3594f2d86c60fdc1c04f2b83721aa436647338dfe1cca779c0071de606e2339c78f0ce51ce63b987389e5300cc0e24f27844207ba792c0cb00193c8e0158229038d00560b7801501c11aa63c786a881d303a4006465d8f1e197236ec7730db93c861e78f1f800e1c8478ec7850c7d3c6e76f81c29e33018c1e74f17803e06d278ac72507a13c4e77f83709e231b4c392c74f0e493c3e1f183ce9e1b01841e84f0b881e3c261e88f0787223c16774871e9e070f3c780c3751dff1c7437fc78f0dfd3bf600e83749df702ec0564ef9805e0a640e24ef7836e3bd60038ef38d521e3c31c4ef182de01f2777c3e306e93bb600d81b89dd7071c77081f28d6f017c0f9463d8c7a1adc0e34ee98f221c32773c7850da13b961108edd1dc7071c770c6cf1dbf1e4435b4edd80be08840f94edb881e0f4276cc033038d3b5e23584469dab10ec12485090b09) (q (ReplayFast.packedGroup 6 0x40660fd81b49487016c80c49a5835206b40d38969008a269251cc033006228e40658a42a0cb06ac0d384710219297e0d481a720c9283616580f10281281e52f8a0d03a2281a52fc1cf03aa297a8a4c2230acd451e18d80ef030d451602880c6a28702140c3514180b2192289fc05f0c9144f601986488ccb104c11486649e573cac0f8513b8002062c08551398632093410751378a5a181281ad03503e5417e031905ea1ff004c87f51358e4e0f42899c213111144c629a904ea25f14cc1ed512d8cea1aba842d0851e6313441ec4005800a3cc2895c2051fd93cc61c88f31088d44a63128572a24f3d140da512587463ece0e78fb28d2705c40c8869d0d25448e1988192a2430c1c304511f8dfe1aa41b980d9036d08561da83948427084c1ac8214a23b00b42088fe6a2370d7c1b083b8a2330afc2ec51178cf21c22888d111222b445420984151c51445671f84111c61444e2da8cc8a2232fbc5f2840f17cd443e12880a7018944362bd910b84a61652884c4cf0731441e2bf8544a20b0b14152509ba1361822881ce2d0746387a880c0430281196e32d8708a1ff0e8c1b850fd8256010287dc41307a143e616385e68ccb0f4433280a0a1ef137c270857aa1eb0954185835ca1e7116c1b950f180b61922877c3a10a220e34876c7110ec543ae2c98554a1d30ecc873c39709ae0e52872c6250ba1438e1f190989f63007c7d850978522425a870c0bb1ffe022486fc317030543762b980a70ae917362e6904a9f030b447c050db899a01dc29f81730d4e182a842c3f52109184e18c85510c251b86169814085031b843ca828105c218220bec17d01e943662408398a1af13cc29150d587f60df2869c5891f9a0d0c2b94fcd8b1215da178c5890aad0bbe0148f350cf602847e6811285170bbc1a882f085130a2c1ab8288a1a3126420383daa19f0f74866c40707ad1ba635286e89e7f007c79f83729f2b0cc47ca50cb86621882864cd8b0c41431e05d804ca18b0b8c0f950c388d60a3435f50c188ea0a6435f50bf83fa0f8c7d950ad803642b285ec01f06e142ee28185009e23018c78850b982ee023285bc05b013d42d61368177019a03ea81ad035014142ce1fb83d68a33012c28c804c8ca3194419787a90c3d1a560d4830300ee1a52858c1d1038542be1ee9030a15b09fc0db4fb3803e3eca818c063206142ae29584f8a06340c41e650a983160282853c1d120b54296114802b0385428e02c8646a1431aa478b509f90ea21ec2af8854a13b22d42ae88aea1371e5437c4f159e2a1b4a84cc0630799425e32281c4a12b196c38950938efa1e9a848c52d0bfd423e35885b10371423629783f907ad422e02a81eea1133eac1c650878a5615ca842c52f07ad420e1868184a10301241678140a0ff1c341c6507d8736149283dc33b20f30b141535077815e02ac83ac251019140be81781eea0e7103c1e65071881e3f9a837c7950de541b679e81f0a0d70cdc1754b9f85322e7a834c2eb0c09419e0149052a0cb190c347814ca0c73cf40f75061889e313a82fc0070dfe3bba82ec57d0a211e5e0168796a0b700bc0e2503388e640ca808c025202141664fe8620a0af1c841e75021803a408477e5055873611ac1cb5031a0621c9a829c63f20721c8480350519dea06d2827c6050bfe0c3c30c504d862a1862825c2c70bc51e5e2088796855b2394154c2ad06a60aa23cbc79707194126044824d062e0842823c4fd07620df2822d02106e9401e1cd9006a0870a4c55a50418a4a148481fc2d10bc540f66da821f17f140ee0ff8b3ea07340841b850378afe144281ac6690da53e0e1db8f82a0670a6401781128cc7198c3844f1387320e5c203839b1e260f320e3c299005e071a818c64b03dd3f5e0e78fd6a05f0f342b085449f1f00447c7502d8d4a0d3a815c21f0056071a814c033071d409e3988752a04b0d7c27e84f8a04704d402850218dfe001a80fc2a7058a048a80ecee703dd406e0fe81b8a033087c0f75017874e0e3a783c02d08223c1c1e650158cfe190a809c0210c8d40460078648a01f0b9c174835ca01b0c6c0c347878f0e1e54304500b83fa3f72804c031071d401e3cd83949dfb0f8c2288efc9fc707240da4fdd83aa3f5e00881b49f9b11ac7dfc40707313e3e01186469f0f0e541cd83709eb3085c0f747a18efa160a3cdc40707991e5e1e6839b07ba0df23c8c63b1dd20e3a3c7c0cd02ee05a23c5c3e907991e162bd84991fc51dfe2c187738efa1d4a3b4c045018d1d861958f868cdf06a4337475f89823efa3adc2c31f1d1d3e0d4879a8e3306a47ac449189223f7237ec6371fad0eae21b83aa87e7130c1f945dd8c6a17722edc6350bb505ce0d4817282e306a40b84175835205d230fc6310c3d188631886208c3b18c430e40b3835a02ca2ecc6350bb102e60d680b8816b06b405a45818c6e16022c3c6370b0d04ce0d58132825f06ac097412d835604b2098c1ab0261182631986088c1b18cc306460b8c66182a2c1c6370b051a6e37e869a8ddf1d6c38c46a58eb61a92324c6ef0c9119e637786788cc71bbc331465b8dde196a348c74f0d211a063a786808cef1d3c33b46618e9e198232cc74f0cb11cc63bf87308e531dfc39446db8efe1b6a36bc77f0dad1d163c587448e7f1e2c39f47158f161c523a5c7970e951bb63cb86ec8e93) (ReplayFast.packedGroup 6 0xf74016801f089613b42288ff30e12192402c868b019e3e162cd85a91a411a2e2cd85a9199113b6225801f07ba00b427680590c921c247f9844f0b524822276c4ed0196033c7c244ed801600248f48fbd0b523242225c01f07ba00b4277800b001211c40028451089e112c226868b1f7a43441d1839d0b5229b453784ed1a4143468e190bc8d1716a463544ed80b2062c321867f09da0434089868b242d001600290d10e654866058804ca42f0ad40994e779cee33ea90acd1f019e331a909c1d11e51481e66180cb18c946b665080cb188d462e0658c68a1db319c0658cc49f6747ec21183f907ba10842cd90ed21e616a47d950ed874643b27d9cdaf1cba3ecc0fe8ddea1e7166c876c5a915e940de1d08acc9cef033c64c4d5d9aba074c6a04423a40e462c27783d70846101c21090f3242647fc90a8e77004e3af473e8ec103aa0e9c27f838d206e3afa73bc4ef07ae108c20390ed09fe39dc8d68e1ca1db16740138e4b1c9243b4723521589fa39f427e8160a1e713bc1eb840709e613c48ff801f2426009c1d1838d0e161c4c32a86a9241643cc7de92150b3a34e489f8e0aa42b346489f8dd6a1e7009c27783d7080e0e8c1c6870b0dfe43cc2ce8dc0a1e7311c8798daea4272bb4908c59d1611483e2ce8d5aa41b16847135207a31613bc1eb8423080e108490391fb0b52166c7318af51c4a009c27e84ff1cae3974876c3a703aa0e3481bd0ed206d481e27783d7080e0f64903801f0b5216942cd8e6915ea12dc01383a31a420e34389913f1bbd482e0e78fd7239a00fa8f5c02723d5482663580cb1991481e2d48ac71ac6009c1d18013089e3eb2902c5a917c9480e2a285091e2d46b613a81d5074e009c00891ac884313bc8c5842123f14806748859d1c55477e2d48e32884313bc8ef8420a3f30f6426883d682c3167470e411589de04548c580bb23f20584210c42107b5416e7a2905aa3ff356c8fec59d1b0d47c600d827f08a647c28fdc59b0b52358a0b0c3d302c202aa8fcc3d902b602228c5d0e123ed04568c5811501a1477e1e991dea317462c8fbcbe923eb167460a51f3978216745d9518b81a20454870c59b0b522fc208ac0bb21c2462c28c8115084202aa8f8c0df225a42b28f7c59b1d1543ce00783a321e547b62cd8d80a3cb02ec8f251eb87460e328f4c59b186131e62cd8c78a3cf0184251919b22692c0e2cd8b02a3cb431c8b9804ea3c711c48c85049817641247ff51e1803609fc22d80df222e3fca844c3a1211245c28efc0bb09aa02aa8eec02323b73bd480551d984a20d7232dc01f03aa008c09583a922ea196c02051d1805e47428ebc5450a1206d28eac2171df544362778625221a44a2399cff30e66111a87ec03100360e9c0ea90fca3a711c40188390a3a3088483151cf88e200c400251cd83ea02c4045518b87ee0fe4280517f84fe45fa002c01f1fce0e44002870b09321bfc8c551cb86ca007422d8501074242342038faca0af128c77e806107c6415c38151c98946111c8cd873aa38f11441d091c5803a0dcc8e1cfab238311c48044bfd97fa166c5fc4bc99792166c5e751bf8306021a8dec3e320a546ee0638086a3730ed402851b7850e0c4c07b51b583fa017c77951b38cb21ac28d8c0310c8d46be1848286a35b06dc7fc838ca32300c48c851ab87fa0232500c30d0305279619f857a933328044f281031331266e8d589ed0202266a8d5c109020a264a8d4cbef04ea307a8d3c251018d46968d28b9704e62fc27d3c1fd1f4d0836106820b06b9469613a827f1721468e31285d2a343128c1e7519f883a442688483daa33b0884858519b80c219228ccc4d30ae5465e1d09028a32b04a40205193876a0e5a790c4a300c23c828c8c0610f213fc67f88372a31f0e141e8518d83a20e8479f518b87b20f747f951898746073c79f5187880e085c2bd518589e613c4006518384a608b28c0c3dd07b145fe0708eed02da07d4046516787ba0e6c81c479780ba1e5a8a6c1ab22990a0617d82808ec318c43b047738c6e1dca7d4c1ab1f513d4e0d68f528eff06b43bf478783561e1a88ec05d223940d602d9034a12f00bc84b4f95834e3e5234ac4cb0d2918e618f8638853f0acc14f5161835a458288fc01f223d3c1e02e8f068cdf0c1c3374fc984963f228aec23f22cd406600b9018a0cb00c4832508587ea421286dc30521b51d3e319874ea24310f48ae41e7899a44820f2c1e706b60792894c5312251446624b91189f9b14ac7e650d38a56434a8bec033038545ee1688f9ea2870c5c8a1517985a6179a86ac4ff21a945de169813ca2eb004c1d48372a2e70b3c09e5171874242f28b7c35506b60a927e4c43d016a3f248ae516d892614142ed516b849a08b28b4c23f0b0918e617a82b10c71459e2b08584a2cb093c8b1c33b04590a7e197848b020a171c0dd8131053e1b963728682a2c30bdc12190029f8712041cb4fa9892e0afc7e14f53849610f47a94773887a1dcc7d4515f8a5616242ba515d8496160a2a4c54909f11dfe125843d0efd456e29783f907b145660fa80869f373cf48454787857e125c7cd45dd8f0e1772825c5cb2095455e29a84f8a2ab1b9414e51538ea245463a28476a29f193c31c514d82020ad48168194a297039c09e4d6fa27a00cc389838c987b30f462284511add30f622784531879))) (q (q (ReplayFast.packedGroup 6 0x4914018801f248207f48fc80631fd9338e1d091c098fb31f40658ce2a4b316747f052578b3a3802926cd3919ce01848cd919120721c2423683e107be1cf41b9524b800a491e2ce8ea6a48b1674035470d80621c348e052418b521082916c0cb18ad1cf622e8a8114fe1cf2911c72720e547e62ce91cea22f0fc400ac015222e0dd28e7c005236316a475341158b52361a029c5a91c15001608a8053000a356a08ac59d000a014c6c34079a48234e2029c079022a0014029922316c607ec02a8017236213bc68c9229239e05bc358866100fa0f748fc52299982032c63152238b3a46c2331c66300f946c60028e4d00a601e4002811519ce2e0406580cf002e01540fd8c8104e63cac16e8d389fc33f846734a6f99ce032c640405380f2001408a80312362014c5b1801700aa29bc32386b1203207446d440698036488a029c069236200c4002811500a501a68d8803100f2001408a806916d6005c02a8a6f0c8e1ac480c921f83a236ba03dce5d09f6395a034c01f236200c403c800509de01a402a8649248a007c32386b109f601ea8ebc01700aa07ec77951b18b3a00c403c8005022a2e0400b805503f63fb68d88fed1de543fe75f84ff1cf93fb6369826703e1346666080cf1a313f860678d389927032c6734c39987203340658c92987330b40678c3880f3001403c8dd694df387427e8e4694db101c7f049b9a066074432fc6b50d5248ca225ce7d09fa3af2029c05316c501e62ce80051c1501ae75e84fb1d7d01a600281151701014e00f800509de01ac3588079245219e4324805307da116c034406b803e19dc383864700a601ac1f6c44b18c501ae00f827f00d501e603c83ed07f313ec72343ed9a32014c03dc01f000e1bfc31f865f1c920fc4102903921fe01ec7f6839b245a2bb203cc0cd18c6391c92384fb1c9101ae22d80e100d60dd2002d1fb24aa26e400285a9022a166c5b58e2509fa13fc91592091cae05bc90f8a6f14da39740fd8055002e18fc0038ef30cbe3b9c354827b04f201f403c81ef03e2406480583f907da091c05b8321229d449e3128604937326e427e800521a316a4866c59b1c4926e600285a90b3626e427f8e24965f074480c49b9a3f6166c92a803108e216a408a84ef1cba486c5b5801700aa191c3248fe70d621dac389840723820f5c1ee820523ad119e0e89127216100162d4800508ce034c90e4467800a03342d490d0800b16a408a9255000a492c86684fb0b364824597836508ce084c8fd8cc9245607ec067816f030226e2866c5a9000a492c00c92550b36486c91583a1219a487e0198daea39f07ec7764b2f88a2113c9044005a4aa16a42388031000a015400c91cf165e487a8e7c03108e20074228921ea1a300c48e7801924ae13ec2cd8e5d1ac634841f8820500a6434431f864707360e8c32f86b1249a2bd292bc0190062486c1d091c10e26166c32480531a4149562d492538b36377a928c59b245748ac6644b2f889e31aa002c115165e13bc018859b000a2d1a927ccaf019e3432926c07b245a06d2925c5a9239f0454867c59b16d52e162cd8b84800b473c8678004a38b11448e2406984fe3bb403480e0a48f0814776522b819e34828e5c0c500951dc62288770965f11442278b2ea16716745b94fa784e62cba3b8c44f18b5045627790b30229112e00580091f7a3462211c6470d62356c7248e4703fa06e40da838d0b5e14242a144218b3a382a08ac421022a112c70e4421822a112c91f43f99cba358c0fe8a431b5d04563b8844b2456472c3b8844b0016002408a8fbd0196375c68c8cc1006244fc384844b084610841ee90ff15d904568e58771089604542118dd71c9a356c6318aed07ba0fe413f845b07463e9c72451cb8ee2112c8e5922b803e356a8e5c7710896002c00491cb1f7a491c6eb8d191ab61b4c9158e4709f639240fe8a431b51472e22587711c9a00b42778dd721e2492c28191cb24523102925c05b0c8e1ac47238d5b18c613ec776924983fa3922866c05f09de44fc86647718ee2108c1fc83dd0842112c2ce8d871c162c2475f801f004e0e8c87f90390e12017c7978d39203649060668c80a2b3456404d47718896002c00492411f7a032c2ce8770a48f00b4851864700b634423b8c02d1b0e382c69c8ce7003e016c16e90a3031618fc369868d02a212648ad87711d7d4906225859d005a13bc6c38e0b19024904139805b21e23bcc0fe8ebf09f649169148ebca487006c62e5159816205b48ac5241803e0074622523f8b3a39f20b0c1611cf948f62ce8d18a477411432186b107ba19d48bf52399d8e39342cc8e509d8f16742d38ec6a46f16746405235896e0f6a919c01b04e606da918c1fd00be0b7479551dd80224772917c027207148b60e480b1009d48ae1d0802d09de016491090cda0721c4c1ee90cd071948a61d087130e120e348679170889713bc22590b3a1660fdc79852278da6290a387c223082a1c3a912c1fd1485475620391d48897166c2d4844b1c49428e01690a2a44709fc77950a783fa3bb280dc01b04e6406a819c291214d3d367a69032a44300b48a0521f89de41148678fe6a43b166c904521b8b52485e2cd8e56a3d33ba48e951c39876032c64c444b89de112c8fc4fb38b5230de2cd8c6a8d1730a40678c3689db0b740f8400588e20012225cfb323f6) (ReplayFast.packedGroup 6 0x1bfc85e87670d52480a52fca5f1a29414605d80888e6712c43994fb3805e4142787c0290446418a361c5a91e1e0f8c7d980cd23f6007c83380610946166c0298f211bbe1c74393802f004607f435486ff0ece192c78881b503723fcc2a381ef04760ae4226828185021b0c0ec50678b363482787c5a91e1e3ecc066904f0b5241242d4859b1a4213bc8cf8d631bbe398c0fe805f23a236ba827c01f23f53db62d48f0f800a3b762cd8e3294bf033462f47a180ba419a3b2c2dd1db91cce20d83da8e0b00a48a0468b85223c8a33cc2e11bed14360fe84ec883f107c884446d80c2128c78743a58b363972029c061234100161d2800500a6356a1d2d1fb000b0e94236800500a6392427d8e4d1c8e1434914827f08b646346d4400588da0e9400245ab8e061c2438287210e7216aa002d08f00a6001400f8f6d08a2412433c83a106e61c0c38487050e421ce492885ab88a2018425185ab0c9119e633c84fb243519e67b6845100a6001471e8cc5019e347403084a30b3601ec1d083730e061c2438287210c921ce42d5c44707160f42211c4230d1511b61d2904f08da014c724850d89fe3872236c01f209e47f401883a500a611b428683a10e66116c13f865b06e63eb438484110cf23cbc32480e11dda018c02b816d03ea2d3c04391f701762bb2286c05307f30fe4724446d803e00c407f805307da29ac030919b0e261c243b290e51c9213ec72383a122e246441c6837307c20f7c236840f078616ac52f850d0a261d4c12487a0a1cb014c1f6814300f60e84926504fa09e0e94847c0530b36389427f8e5ca09f413c8fe801f0742471c8f1870d0b36018c0298c6b019a3432827c3a500a63fde2cd807a93a70f246ad43a5874a014c6ad83a523f50f262cd8d62874b0e941e48053000a48a400d8e391c9a09fc0298dd724ce00cc6d443c9874a0f2427e80532436274c7fb801b209e01842cd8ddf03fa423c6d750af80c210449109134a093166c7204ff7874a3db6029921c93eb32fc0658c6093a7014c9284565997e033c68b4423819a032c64843a58846014c1e48ff7074a004400b910d0e6614dc5f48b6315da02ec6eb81fd0b32165c7288e4f0aca392c20789d30152137c77d49d3842e42bc824456589fa18942b284cf0b1f175c87c85d0884747a40c5910d0822024402983c909fa3fdc1d28e47002201843998143006203fc29b800507062bb42cc85971ca2393c2118dd703fa3db4725842d0afe27d44e982590b1d3db620884fd0aca12641e88f090e3e11ac7748f3521ca0e3404e91792431108e2778f6c874b3fdc0298a6b23d244341e484fd1fee1ccc915803100c2165c2cc86470da6466c3b687130a6e014c2778a691ca2393c1d28e4b0c4a375c0fe8423230e07ba915c0531c8d443692e8ff7a3d20f2427e859b0a6e014c0028e4100c2128c7fb85a10b4a101c2078e671cd2443473151e98062014c0028f8923d20fb400d92731c9947a62cd800500a60f2427e8f890062395c69080cd18d6006c8f481fd00c6191c358921f03693e269388e408793014c1e48f8924de014c1e48f891c49423e019905183a241427c4cf89211e166c00f80532452116c77787091e5e3bb40fe8dd6a11f00147c4805324e13e267c48053211e47a472683e3003e014c2518f211e3200cc38e86ff1dfa46b28f4c0531bbd423e029922a8a83330c0678d1a8793014c1e4926f23d10f2602991fd0792007c1f1859b006249cc030919b0c8e4114393876d0b32165c84785ad079a41cc0fe8541080e37746f192631bc149ce1f6827f24ce375a938c59b1c7149be2cd8e1ca3d347a40298e249fef3fdc8e94f0988223c228f4d1fd07930f24399c0531c990f261f1801f0062014c2388f211a42033463584511dfa40843998701079247a2936cd17019a318292ec053000a38e28fec053000a38e4827c59b1f1300140298e408ca316a48fe43a5881e00c48cd8fe70e4e11b41e8849f0749159631284ef209d014e2ce85a900a6361a1d2c57f0e261ddc1c68f890aca0e94328473d87ba3ffa029c73d00a616a492e5269819e333a029c59d00a548b69168cb4a48b333c0658c7080a7014c9348273003616a49228d3924d748c4705526994de014e2d480530e7a49762ce90fe80a7167402951cf98960334683405380624974139801b239e014c933c1fd00c63bca932c5a91ce14976029925d03fa16a464080cd1a7213b43678edf20663702931c57d22513db626a8f6d24c3138430252198736486292ec73d089716a42254a6f8b5229ba63dcce1019631ea922c0cf19cd47e60699260a1fb167403c473d8b5247f4920801f0e7a00142d490fd248a491c92e859d00d60e8453f8a8123f200cc6e051f980c6001c89f90390dfe1c4c2d183e107be0dcc22a91f8a4bb16a487e9258a48b007c0fe901b0d621ab435487070e4a3b9c2768d3500c60f8c871925d000d34d669a80cf19b147e68a9838e89db017c27650fd8e7a007c92091f900c600c41398ef30c921c4c00386ff0caa475c2d49245074243f47ef838d07ba167420881f517022c247ff8c14a4c3050c068473d8b521cf491b80cb24bf1674673525d870e0dc2925cc770196336239ec5a9003e490401892450742492c03180070c9240e42ce86ff0e260f841ef8373071e11b439e525b98ee033469a52458b52)) (q (ReplayFast.packedGroup 6 0x47b2011c013004531fe63f80cb19c9466e9238e38a2eb0ed48f251178b4e308a884ce550b463b32872c42904290dc61f1806106e1404669285991a41401e19f82a49fef00bc20e402380461072688cd111fdf033c65a4fa980c601745ec4f879b3e36f487183e31f0d14ce299919e9e7f01ec005800909f10dc680383709a1332541488d089aab0b741708d549e5729bc7894ec5805e3b1278ec07b0016002427c85351d8d3c4e72785971c993b9662b80cd1a213b1616e82911dc935de2cb8e6299a700bc1488fee94df168c2ce8ec48ce7334c0658c7287f3334c0678d2e81bb168471a407b800a037403d836f9dba38aa08cc2771aed0436251806107c63c0a06ec00500f616a47b6407b81ba01ec53780dd00f61ccc06e810d00b219ca086c36f021a046406e8ff686df046422880dd06de0fe485d8f130b362fc40158dae87f3037482443c98b422fca086c11901ba2a0408681190792007c06e802b0b36191c6ef86bd0ad1043608c80dd021a0fe4540c59b1b5d0fe608c845123f20f2400f80dd03a23c742cd8bf11c82128c78185a107ba0f9457a8e6716d63f0c1cd8fff03ea3ec208cd1f90792007c06e8f2b1c9a0fe4723845b04fe445c5b18a811b5200ac01291f702322bb2795d1f901ba39346d483c904fe116c06e81d11e7e165c1cd8fc31c9d3c76228917520221c22789c3c9003e13bc32491088cb70744015865a9a6f00ac8724a8188b6007c78e4a6fa43a48a2399d2511a310f2606e83c901ba356a348c06107c63c4a06ec5a901ba01ec92c411599ca033c69b40dd8b3a29bc2ce807b0b520074920811504e648c4035873305ba01842d18f2b03ea07e40fd81f723f22a045c08ec509023f0c789839b07ba02340b68dc104e6074491986ab0d621abc3ab86770d22191c36e851301ba052c012826b06523ea28c8c5a31c1946362d18ec486df11441b747338b3a16a4399518784e649aa8c0c05f05ba00ac8bfcf3d1e8d29be03d8a6e8a3316a46e041198176464c08c8518a2c316748d845458a8a150c1f78608a2b30acc8b051419d62167471e4e8b9d1616747144fb38b3a37d27c3c4071f0d0bbe1778e0a80f701ec7d942ef8b3a375a03dc2ef00f6483a7d9c07b05de361a7b6c59d1d21005600f827f08b6005278ec64724753bfe0fe81ee8e7b07d439e401587ca0052339c05f221a42ec5e9441fa1c63bfc77742ef883e450403d80051c560bbc02c80611ed90bbe8ac802f00f600148a08e2b05de007c32386490d621c243398be9217638e482983dd07c60f947248b6309f6391c0e88fb3036e07d42d88fff22ea2bb2339c6bd0d624564017807b000a4504715841f003e375c10f8f1d2162101c723821509f62bb472481fd1fad107e8a082ef00f6456401783ed0ce6001471584ef1bae016c031841ea2b301ec8a08da88ce7116c13f801f0c8e001c77990450d6219cc1ee80e122fe01dc5b151418b3a0bba89ac45b18ad1a5e38a8696a21b018402f8dd4a14f0d5c09e504f87c61b927dfc0611f1d1d061ee90bc8d371a6c3a042ef80f60bbc726470580b2196e32290a485df196c00f807b0e0a0a4417781d1212e017c70542ef805e007c03d800500d63a441778ea7083b01848de42ef800a01ec748802f003e42ec60a80590316190c31d82ef0cfe08a4089846b073210747604f0f88f6109c1cc465b8cb601ec3828fbf1e1e00bc1f1801f000a3a4482980631c153efe066806b190226e47264f6d9c7242ec5f44f0f80f63934002807b1d221cce2778ea70e663b1a382c07b1b811b963838725200e42f232dc07b1a71186e0028e90892342ec60a441f9c72107c5f4407ba3f6166c03d429b9a1a0334629407b803e01ec00285a91c6636bc017829b1a4201842488f210c8e18ec30d83dd07ca0d9c358865715ea482c5b5429b8b520a6c27d921b00f60dd4228865b15ea186c33dc0631bbd186e14d85a91b5e00bc0028e3309f6486c30d90e1003e01ec7d9905303ea0f741f28fff16d5186e8fd859b005201ec02e801f0c8e1af414d84fb0b52486c6d790b1043e377a248c4a30c92472439384908ad3087c858449188d63efc7864375819a31aa14dc3750b520e9203dd04f1eda01ec361810da176438207ec61b0ad101ee36191fb00523db4277807b0e0a166c2d285a9005213bc6ef8d211cd2016c25b9181208901ee228844f089200a41ba85a90b421104221807b18d60334690818b00b218fc323863b0d1a1ac433d8151029a044c086816d063e04a415a80fd04da06dc0e881d509221b9414d46c38b524122331c59b23bd14062d4807a86eb0dd41f186c31dfa1c0c39087091e5e114400e85a90a6e0d9400285010cc63c3c82f90e30046101c2cd821515e93c3e6a58ddf215a47840e48129025646e456f46639ba638cc8538d5686eb16a4787904882df00741f8816f0cc60dd2382c70500b2442639d8709208a0dcc1ee839b07b20e5c24c8ed6a0ab19148584f0f8b3616a482a90bb17e213bc82a919f0d86114400e85a9221a3c3c20391089e1f00a46ef90f100b61ddc8228f0f0a7a4522886c0291ac237746d681fd00b6439282ac5a920a943963239226a0ab0014719436f87c6128c029871d0e461bfc39c836f20aa111a85dc4ef083d1b0e29b836521761b0a847c02f0316290c10f91590299419e0718086a0c7) (ReplayFast.packedGroup 6 0x1624290410d9c2a01ec2d485ab20be151437a867f003a11440868e771ab2017c33d8da68cff16a416c867f20be16a416c86f500be151470a807b0de51bd62a2905f0b5616a416c8ba91baa007477e4545a0be16ac2d482d91bc6151482b8e288cf700cc79e91e08b5716a416c8e1500f619ec786870d0dea00742d546f58bd2002c0048dbf09f116ae2d584510946017c1b986f5227e0e1c1c48db31ed6111a386c00b00123de487646f58e761c9c8c784468de7002c00489f5235a128c89e8f5b0e4e3b6c8c5467f803e00748e1467b8b52385403d800b00123de46ed4545997a032c62f436d80663ba476f838d1b3a45f216cc5a906da007416c872286db0b642d4905f1e1a11c40188e151e7e14c41b6926d05364684031907086db3c3470a8f3f0a5a14c4018847120be166c2d48e410cf63f9c810840f1cb50b6e29a923485b3385479f853505b2000478684710b52166c720873506d60db48e08f0500a50b667868e151e7e14d42cd82db05b2360216dc03108e23c848e4836723c50b662cd8f0d0062385479f852d0a6a17a439b805f227e190c003863f0e1a1db433f86a91dce0e841d1839d20ca3ac40fe91b503e207bc7a88f1705b20b6c11d82b90dea1bcc11087951eaa151239bce150a6a380239ac4a3088e1cd439b8ee90e420e3c1b480529c27166c7094f119c86397c8468b6c9e1b166c2d48de31c65042e0d381ab021538562d285a91c293bf62d58efc9d8f06840554e8d894a3a3275fc6bd21493aae01591e69cd33c6c31d4e158b3639a26f1c07b17421694004800b09f2166c6f1852d1cd1378e00c8ba11cb936fe6df852d0a5e39126dfce610a6a38f26d9c4a31e19368668e80cd18cd346e63280cd1a35367e2c485249b3b072483e4d3580a2013412d81e29a2315f42b34cdb8c8a3c8a666c645205531be1498f22988f00ac8784c3b83d206e25d0c07b17421c745fac5a91d8d2e862d480190b3a3afa599c2e11c291e8625082df1e911d0e3a184788e3b002c0048f788c7b00ac16f805b22fd16660df81f2883b128c6df43718b5216848d8402384fe393200cc023001201ec00584f90a6a08d4011807b0012002c27c853506e218f41b880190b3216947264019883a01ec01183710032007c0fe8009001613e429a8d371e1e2fd2348c5a51bad18f66f18dd6883b0dc420e85a51b51107603d802306e2002400584f90a6a36ca1b8c5a91e3a008a0b7c0bb1581008e011869102de38e2140cf990bb105be01186910c7a006400f841d00c20dc4797864b02de375c0fe81bd836a06f40f7416f8d2236a4011c63d0d22008c226801903fa18f402f801f050205bc8e88691004601ec0058009187641b20b7c0190502007c0fe8d370c7a017c34880230b42169403d89f51c86034c228816f0e3a478473b8e448e3b006400f86d30d9a1c1c32386a906e600940da839b03a23f0c66d8ba1166645d455c444d8b363802140c63d0d22369c011c019003e01ec005800906e20434325845100463fdc6378f5b175247848c5402380320184827876b003e0434226845108da1c741b8864b1e5e128c2cd91ad0046494c03083e3003e07f478881b903de418c0da854704760ae414046918b5218f400c801f0d2237e4918850d00be09cc369924b0e0e1c94323802f1f0d1a462d485a30c7a006400f869106e2192c28687a11fee32d42408e0c8f4318f400c801f06e2192c2868da08c7b311c31e87a11c720f8c00c801f1a3200bc82980631bad1e8631e9049188e18f43d0802f0b36006400f83e30cf6414a3d0c5a5003201ec0058009199a108c2b28f5b1dfa4854927870303fa018c110901c8c7b311c6888291005e16a42d3801900f6002c00487a124b63aac7ad8df91d4a406c110863d0d551e860178019003e0f8c3d0905300ae018c14880ff0b522f645a98ee501a626e4702917515c6073c82d92329a2316a469a85a9187200648f48d10988f367c6d38da9188e3bf4381875d0e423b9c2d283e30032423c6ce81fd00c640ba6cfc0190b5236f48e78d9f23d3406c031904f0d61478611081fd00be07ba862c05f21890dc6384872706e1342614a8d08a3bf002c0048f5aa37b0a4414a8dc2a373018c927506d80be369c722802f05c641b25d4ccaf0196314a5c8cb91019a2ea23d0c3e30032007c3d0519f80b200a40c5919f0c8534de02d8d36a317462c66351b19a46033c66551a198d2033468f519f8cfe044a8abc2df1e21311e62380cd1a05423e03d800b0012423c2d484f90a6236ca847c5a91b59006600c91ff0b523502833c6231a4b0654329c6530f55333666680cf1a4931be2d485a5199a032c6374b8f971e032c5ce4de38b4a378a82fc07b001600242d4859b0b4a13e429a8e689cef002c0048c3b9eb638fa391c59b06eb0dd4690401980f647fc82f801923fe01ec3288d61001600242d284f90a62359a00cce7723fe00642d491c2803339dc8ff80190b5233ec0668c3a803347fc2d48d5923fe11b4393864b0e461a3c38f8edf1e6a00bc20e801900c2008c2518143005e03fc0688d4b158e2cfc11081ef211e070c0fa8bb3039202ec833804a9cef468473b505f801600242d485a522ad39de8cf91ff0b5239dc0178451003a356482f8d4aa33f467c8d0d1ff0b52169403d800b0012455e8ab8d66a33f47fc228801d021a)))) (q (q (q (ReplayFast.packedGroup 6 0x56e04d80e3034e06ac3ea87d302b2026c07181a703561f543e9815b02d603340c340e9835a069c0d580e312c2144c12b8251131e26440f489950136069c0d580e30faa1f4c0ac40e3858a03a409a8829013603a4375817702f20b140c080e31f2605ac268882d815e0312414c35505491bae07480e31069060619d91d881d303a480680e903020b140d3813d030e045c18b89708727095c1074181858a35ec0c08045008603a47ea809b0a26069c416830d0dd627a44f689e703d2276c88789eb072620a2416c0e9030d1bae0d386eb0f6a2732375c30d034e1bac4e187b5835e28dc4188a4e8dd708240a184e706920d140f487b50c161e4c37582e5105a06bc51b883184ee2962416c1a7138a27044e4910f0726271c414c385142607ec52947b5834e0b7c2f78a4f035e209c414815b13950606162809b027a069c0d687b50f663eba0adc15b001903a604d82c5035a069c074809b058a3f540c0882d02f6144c0d380bf1f260d7419d883f107607a4418483f834e144c162813d022e3ebc1b481e9105d20b60d681a712de20ac41689d7008a02047d7800d139e27440ad914b13b227541bd8a3e8303026c16281ad034e01fc074c7b30f6a3ebc09e409b835a069c04d80e9107e25cc0c080bb21be25ba0c0c0e9107e06044b9c1a701c625c441a8847862e095c03f820e907f03a404d81ab035a069c4b0898f00fe02f4141c317041d03a604d81ab035a069c1418313107e1f4c3ea8961017603a40bf483f86264072141c09b035606b40d382830176258441a82c5022e038c09e428385060b140c08185026a0d441524835835a069c3d98a668f1b211c422800c8dc720f441f800c8507069c0d585130f1a26540f4899113261f543e981811e4a1d6c7c8898c841307f40ff8a1083db1e643718282813740546de809b008607b407680ef01c604d40228513034e0a344b8820906be211c414883f106a06bc5258a211482294402f836b14e508260d390151b7a026c0f680e312e2010c0768135058a144c0068833104e45bc0d78f931496293c16e836883db36f404d804500864054289818100ca02fc04081ed04120d440c14971905620b40064369907220ec0064209858a3e4c275834d034e0a341ae831b06260da40f581e9107220ec4f889ef138627cc10489e686d30b140d3882b105a003408b82a483db026c0c080811b7a011480a82c5034e060c18981ed105620b40068117229628f44ea41ed813606046de80bf03060d441628f930a26069c1b4822d03da27721b4cdbd0136010c0c08081017e019402284eb069a069c1468351063608b441889e113be270441789db13c6082600681af0412045c5108a4106d229ca04dd041030241040d681a7202a25bc6de8513051a04d4076809b22ca25c40f4908312e9026e0d381ad12e625bc0d581a912da06bc5258a211482017c0148a73227619f47af868d013607a40a55041835a069c3da87b31b7a41040d681a7202a25bc28991bf14020d441ac897503d208b44b850159b7a0c5c80a81ad034e1ed43d981832083038c0064dbd835606b40d389611b7a405618b807f030936f60d681a703562584289898f0f1a26540f48dbd13213e460d78a4b05ba293a79dc30d05d53a0603f8fda9b8b144c0d581a71b8a07a44c84e75810206126e2c1ad034e06ac4b08dbd84a2458a53fc0bb14fd36de02582c30df936d60af800c94ff0cf453181a494eb02042004a738052042a0a6c4a3029928fe1b3843f14e528f61bd8a3b947629cc51e845b14fd28ee51f8a3b08a629d251fc44f08a228fa6c1c1af189535ee189828494cf1ed40064a63823e003237ec31706ba095437e498982aa1e361868f728dfb095c025410ba02a042a36bc01f0c7516f62cd8a668a27298c2ce8a66840f06ac0d48985131217ac4c5406d8066074400f83a1211243bc6bd838d1f5a10e438587130d521d5479d81b70a2607140e182fd056e123c2db8d6f00da081c3c685bd0bb1081e12286d70efa081c11086fc9af7422429e90ee9a570cb40c94d2785823e42666c02b1999342e11081c28cb31964383804106e604a422480f89337061407a499993362662683c011039e06dc682cf4522f933fe078813c99fb33f467f84a3094a39d267fce81094e39c267ecd2b1a5212846934c4b9896340467f84a119f9312e6c184a7094a35ea20ec41d1b8a341c2538dbc883b107425284a11a09107620e8d0a9893312c6da8db708a63122625d04120c2312a820c45b08a23702817c2f50572401280ec0ed03053fde12f80c4803b007432a81cf223e01027cac33b1f0f094c1ae4f798256003c06f454589f615127b5c927226614ec4924f53867a0a9a7a8c4dd07b53cfe14582ed066e059a78ec00902ee059a78dc4d90c093c3645e88c5070a232a784c4f320813c160b284d502d13bf61fb837c9db722bc43f853b11653ac622791349cef087c1148ddc9c0306240504de3865245326dfc05d1e111c3e016870e8ee706b43b9477f8c6e1dfa6d3c6371ea5199602e86649b3b18c47ca4d81a4d234a2337c6330cdd3566219915c8a5f14bc8424d118176013a3a0c21f177d1cde0bb81648e6b0b2c143472389660f6a386c30b05d51bd61cd87408de701d401f467f9dea3f5a33dc4d70bad16ae13a8e0085b334441b6410d8b520b6408692508a8b) (ReplayFast.packedGroup 6 0x38c6968e8d1d0d038e0718e95094e34ba071c4a3094234ca05fc3c3097a1be4052c74b095d026e05282c501c6029404d81a9034e202c40480bf0216003208bc3850759042e08b833b220902fe0d4809b034e02940d689690086267440489a51016052c05f85bb001a045c15440e5870a106205fc0e50f321e940d381a9013600d428980a5017e26940d689690176010c4ce811d13622684404880b058a13ac27484e7069a0d2c1a48345051a003408b914b1356047c1d783ad06ca04341b3836b134e042c8bb89b3080a14dc2a689b50b661832085c0d31472285452380550215047e08b82c50e361b2c0ec82210c46401c4db40e5834e06a404d8035014a26940d68969008626740d481a71012202c162800d022e452c4d5814b01ca16ec15440e58e7e1c54362864d0352069c404880b09d613a4273834d0696076c1d785db021a26cc8bb80d301ca11744d1827514d104760d481a71342202440584eb069a0d2c1a28509023a076411085850ef21dec6c5864d001a08841628117023e26dc0a98620823f0cfc15585bb0b9645b44d9411d8a121b143bd8d591daa26a42af84dd136d02fe052809b0a2613ac1a681a9035a069c01a80bf023e25a44d280431fee26744d88509023a26a4062910f04ae26844cf81590d8a1dec76a8587044607fc5074159869a0d2c0ec81db043e07ec507411d8a1206b40d381a912d213ac2748159136e0cfc08e8d591daa26842ad82510465047619f82c50f021bbc1d68385135a04742e782aa82b31424275834d068a157408885850ef2362c0a9c59f0c450446275834d068a15742c290930c4102fe08884df014a026c0d481ad034e25a44d28043133a02fc0a5c5030a1643e44d940bf8352026c0d380a5035a25a402180bf008a20244d2814b0222144c01a815322c6268410f8221146228cc0ac856d02b64094514415b8352069c404880b001a043451741598a4a14a4277904b0ae9054e0d481a7133a202440582c509d613a4273834d0696076436086c90d8a362c3a486ef0ef60ebc1d683830712054c21683c109a200344d781172296043425589ab0952017c171836b1e85054e0d481a7133a0d142ad8ed5136215bc4db85c50c45052e08880a5013606a40d386eb09ae26b2088c0a5013606a40d681a702b2056c3758045134a0e540ac81530352069c04d80a5035a056c37589a9135a04747ea80bf0a260e1c0d381a9101620247de89ad03560a348b189a102be287c50e805f022219f4346814b05ba28920afc411082a087c5308a5d099e44ba0a9c1a9013602940d381ad02b61bac05f81530a25056e4b484db12d505662358399014a026c28981a9035a069c08f8969134a26a405f838502a728b40a991631341047e37580a481c70cf40ad40a58136144c0d581a9035a069c4bb895f014a136c4c180e309c2135426f89851302047c0ac8979010625fc1ea83c3148a057c1cc8a7682bf11c453c41598356026c0d481a712ee029419e80e3034a144c27084df023e06b44af80bf02b208b44bd4159835606a43e781a712ee1f440f48db512f9054e10f8a5a823f06a40d58981131606b44af8ff7018a3f6c4c3825112f215742bc8a1b03f6295a071c09b035206ac0d389770f9e1f4453140a5835206ac04d81ad12be069c4bb80a312f6144c052897903d225f419e80bd01c60d7418784d501761f3c3e88209001a057c14584e12121038e0d481ab013606b44af81a712ee028c4bd8513014a25e40f4897d0f9e1f441ab8db51ee502960d481ab035a026c4af80bb014a0d5c3ea40a5835206ac04d81a712ee0cf40d6895f017a0d7418583190176084c0d481ab034e25dc0d6895f014a2604051897b09aa138489b898b040e3f4c2b18a828137026c19e80e302b2047c0a9818506ae0a920acc09b067a056418982c106ba05fc0c082570a2626243da87e082ff144c04d8989067a0c4c160835d0f6a06ac0d686fd0096093c3ee41598f6a038c04d833d0fea0564141817f032e0a92141c1590f6a06ac0d6830d05061ebc3d6800c85070c5c3da809b0fe2144a0acc3170f6a144c0d5815906b20c348b1828282b3026c3fa83170f6a038c19e851303561ff41ae80e902b20944127804a8feb0c5c3da80e30136144c1ad82c323961ff43fa417f933605fa3fec15521051fd602587f181461f860d5828381d205660ac828300191f764b2896303d2259a18bc7b501c6026c19e83170dfa1f561ad820e8f6b026c375c33d0dd508261048a5503f62862071c09b067a038c375c2c502b7046c15240e3813606ac0d680e301761ebc02587ad001a047c26f875b1df5038e04d833d0a2606ac071807f017e02044c486eb06ba05ec18d81a5023e461426a84df01d20f543da8a7f0fb6458c0ad47b5835613d43f887fd0fba20143fa85590a7e0f0c53e46eb8a26026c07180bf131201fc19e81ab0dd6054c07487b5001a08b40ac47b59f1a0a0a375c0bf067a144c0d581a5023e458c074815914fe0a0e3ed815b83d21f7a0acc7dd03d21f82074c7e90fd60032071c09b067a144c0d581ad1b6e012c4b1916512ca07a44c48966813706ac07181a7035a2584074807f131e02ec04d87d50fa605646e2899481d3069c0d580e30faa1f4c04d851301d20a0c4c7815b02f20c341898995132607a44c886eb0f6a2632375cfaf0eb5)) (q (ReplayFast.packedGroup 6 0x38d474f8221094104de0d181370732150c0b784d509c206840ce82a90c0e0a4447288e111d21d9c69884a31d251d9e148802f1322018c27b8471081e34ec76182dd0af6085c7754607834605bc0d0898282df04dc1cc81a31322018c057898902de04dc0d180af13120aa410b80ab04a2150c048899100c600240178291106e3bac19182d705ba0b7c0c986a50f52187c47984d3068605ac11786291a7d150e09b8399034626440318d651c6a181c2a182d70ece02ac0198985130e2db405d8af68ecf13dc26a84e1033a18144cf460789ee085c11080af21ee39922a1c137073238d40198d6503462644031800903e61b3c76f917d1db207240e7828d15ee150c66581a1024d150e4c8806303e61b3c7748d651c9e47044c2839b1a222db209bc1a31322018c27b84cf09b6136405580af04a2085c09b802f0942359436482d7066a169c0f9822f0bfe1b3c36685730c0e3b7c3b3857d216239642c48e5f03fa150a364c00909ee18140b5899e894303fc154802f1322018c00484f7052223a441b88f31dd60b5c2fa81490c0a05ac69f41378346136c05782170156094426c84cf1322018c27b84a10c0a17fc16b8335061e07cc1ae86cf1dbe260c23e8137051a3b6471a85a91d2505be0b78cd6826f136c004847d024204dc4c985a91aca38d43648af6932736247498b0b0d93073c8be44a189b6133c4c880090b4e05ac250899f1a7e0b7476484a311fd169e004828b066a1b22250c4db099e2644004816b12d6267c16f88ff094234ea0d1c991001213dc4c981a3099e136c26c899d046215cc1299163045a0cd4302816b132a169c4d0896b1a6211f464a49a19d4211f467c45a789ee1814004816b133e0a4441b85a7031634fa4cfc9911cd625ac691499d834613644c9899109ee15ec4cf8c0517e6308423e82211339267e27b81a309b215ec4c98991043e22942098e9f1cca11f44cec9830552266e148889c8347264c4c884f70732301410f81a3114a104c74f857b0c52134c75088ad09423a4a0d1c99113260e64602821f005638d46bc8063001213dc1188f8d03460aa466b8291130a23945bb899b09a613542b9883704a6040c0c5822d0fca34c419a87370279266e47288e9088a3a4a4c9c99b132608c400484f708d6133c26d84d90ae6094c11683350c0a05ac4ca84111b7e210c49b88f90bea052469f49959322309c4b58bac9327266c118855b1f1a085c01984f7133a104449689a1125e264c25084a308e2068c67c899f1929068e11884f7132a13840d191830ae5264e4c88e4f132626540c48199206a0b7469d49939c9e0aa44c98ce89343104410b80331322018c24c84d309aa3d241e889371312210c191871f0e4e18c431182a91e6a3b7c32587ab11c2027c8be91591485267e3148605201e094c2b9499b9322266c10f899d97e616a460b499b89ee2294208840f184215ec31484d3184e22b42508c168cbf197c0e24995801213dc0918989024e15ec162833f054d264e14888e0932337842ce8e16931f23941c288da931b093c116498b801213dc091812713120b1405782a713ca30824c4c009024641ec093416f995a00cc65c8c9f015e02ac10b8985130e05bc59b4987839e00441c3498583f6005c7cd4983999626062d48ce892ff00d401c8037117a215c4bec51f03c925ee06d80d90f9d25e64ac89410b6e234a4bac87510ee141443148318012312c4188168823f047c4ba4977987a35a46c3845b188125d66b38d551a01259e109830b12cd1a9e353817092e709fc595496f8a6e08141f4913292d7129c17188fe92d3007c77749678112095c10849658b36375a4b1c27f1bbd25867588de508a631523b8c7711bd5257e185820e921b0b3c046808904aa20fe02181e0907720ec139827f1cad20ee642827518c920d618c854f04b20842418c0091e7d20a627984f70ab202345b3480b885e0f0c20b4805928216bc46345ad8b5a231a3fec24d045d1fd62d48ade8fe3087c76d47e180120c2479f47dd9c420f9471e43ab870a0eaa3eac7d116de0b7459e47d185c60b7c59d47b58b4e2e222eec1d10bb9012602481e080e701c403988888f5f13cc27b82130aa60964107479f85da03a23ccc1cf10bd02fe21780be8f172dcc2cd8b708ef30b3414347498e7e07ec6fe83e51bd11cfe6b683e51af91bf66188c4f052231aa37ccad716260a4c57746ef8a06026c5038a4d03a62812375c4d107311ba60cb81228d93059c18682ec8d83032c09a81228d670c6c0c1467f8cfe2b1c5688277154519fe33f8af504fe2a9233fc27504e62aaa33ecb11159a09d457746418a62449a306c64103e1176e1da804e8b8b3ce48be459f9216243427c45798c620cac7e0456f833a41da2b6c123058a0502294c7bf03761eea275c3dd1e4113a62388fe689cf3cf40f944ab87ca3c62254c21f10fd10160fd81ee87ab015c3c54389839e3cdc0e24387806619148be436b882636ca1a6c21f1dc63d1a1a5c6e905390aae1558f468693007c0db434588923b5a18bc011039e3bda155cee120550a0e1b08f5a84673c540f74209843e119a103c02d1eed0696776845b0d6505fe012867e82bf059c175415b843e45f20acc0631e3e42620a9c221081e40c20a5cbc7179a103c5e2411f85c60b7c67d411d859603b409e410b8bda187c3cf860881c7) (ReplayFast.packedGroup 6 0x8bc0d3855b0b12186410888030fb60c040d782410af240143628d8b0d3a075c311829903291fee27b819d09aa028c17583db0ff620b4302841c93b3177c1ad8035018e25fc01c82d1058e0b4c0d5803d13b2146c4ce89e3020a040448a84db1079278e4ef891d065618c41ca89e3015e228426d81a1037620c448a49e381220024157835706b60d4c11780a30b121b8c30c8211032a246c443869d0602090480249df86b60d4c27080af13bb15c411749d9801223b443c8399024a251c08289cd1062073c1498c9892ff00d401c82cd058e0b4c1ad87e312fe00f43de88bd018e21b428189d90a36233a4ecc8c50fc622dc00484f706b60d4c2be8249086621e409288cb020a276444d85770376158465449d9812208bc051855b106616141948fbb032921e627b835b06a6136426d8573045e02ba436c5e11e1e0efa3a8c7bd118a226c05681bb012e2a3a341c7df006e1eea33dcdc703aa351a329cad315b609d456245eb959e278c579403985a2194c43585eb0bc200e416987d703560b3442b82c710b6002427b82af06b619ec28d88750c6e10cc436812510e2265424589cd0262171c341868510f61a743a884d309c20f6c439882713c2127c194819090db21d443587d710b6002427b84d909b621ec2b98121104e15740808cc719520a4c4e6467b8fae216c02888630cfe276424a80d309b2136c099887b104e2774341832b0202451434e80910329194e16682d110ae0b1c169867a8bd70b34168885705a60b1c33d82cd05a2215c163885b00120d5c1a985eb0c4e134c270861505da21cc413887910be05ac7e745eb85a60b444ef805110d6177c16688570fae0b1c42d800909ee21ec2eb847b08fe136c26783b9104e0f6c439810113c20f0c433865306ee21e42ff80f910da17ac06c8c3493c3337464d8275197d277e4f085df00720b341688857001213cc16382d306b619fc4ec80f901ea032423d8081077e277a4f1c275162927861688039059a215c16382d30096276426d89dc93bf0df423049dd8f6e012c43587d710b600240908827015604044edc095151527663eb8009024a26544ebcaaf156a09d455f49d190ea1edc43584f710f615cc2ae822f10aa02b404b91a9177d00e616682d110ae0b4c3eb82c710b6002433d89d100720e640928871132a273441889d58526127665e846f198100e64e885e105a20b4c16382cd10ae19ec43587d710b6002427b835b06a6136c26c84cf0242209c43d887302020ca401c88630a3621d42b9855d19e6331c20bc293195100e6318882710d600d40d584f30736125401c84310a4a1edc7ec8091015e065411786a30d3a1a942ad87310dee1ea4865849d082d274616982c705a20b3442b867b006a1f5c42d835706b60d4c2dd85df13a211ec2e484db077e21ec41388630656040401c87b7018e02440578195045e1a942ad87a90c452746435800909ee0e642eb8871077e189c26984e110c60bb41ed8873070a05ac071467b89ba19ec3eb885b0012137426f84d710f604844c98871139f171c4e6cccb193e09d467b49cb8072218a4e4c29505222b724e3c9c915791be64e386f913932abc0e88ab0938f27144e38c9703aa329a4e3c1cf03a60a4c6c749c59aba073c0ea8daa938700ec3f649b787ba13cc27b81f5035e01d429f808b0ab22d0a4dac1d1158d26ce56590371591269e4d38ac6936300dc01e87c0935f2b0c55c8ab312d62ab24d6c4d90bfd26ae4d48ae715d20e8457749a9a2060e9c1d48e18934f2b4c0e88aee934b051464849a390aa06bc43f49a1870a038a4cfc291052630ca4cec85b007a236a4cac85b020a21c24c9c99311ca040442449938206041441b481d902e207c1c2881a8fdf036406a881c8f9f00243f287e30fde1fdc3fc87d301d21f3c261897b0652042417c81450d25130647888d31006253c428890710461304194810105f2051406a86929323029c7c6498190b620546c188e89063328c656846f194920b63eb81bb0fbd2056441807f1029208643f807f102120364078813101a20840d788308ecf0be418182ff13fd1b2626d81210905194e1ab82d1058e0b4c1ad83530bc2186430a86270bae153423d84d709b615cc1dc83bf045e0fec416804a8c0f0644329861e8bb318dc1249004857716dc15d85d882df03b41424137801204dc26884dd09be135c0b786070d92049c4c046c9826e1d9c21584d109ba137c26b816f0c0e264436482210b523b0a3b3c13709a2137426f84d702de181c4c8800909ee1d9c09381230d920b1410f82a7066605ac30289948ecf04dc26884dd09be135c0b789810c0d1b560fe90308d93002427b82a90246262416282a70666227c0b5860505ba0b7c69f460780121b246658543824e12860918425866641e20b7c13709ae137c26e84d1080e264407f802f055205bc2a1860709422fcc71a86c9084a0b5c11890351156042444e4607843e088460284251841150e0b780ff055204dc26b84d109be13744c8854305221284472821f08e2305a2a1c16f026e134426f84dd080e26440318bf30d92393c10f82d70daa474a0b7c13709a2137c26e84071322018c215816f0a861b247278e6505ae474c11086d48a8705bc09b842b01fe0aa426b84d109be13744c882910942239411084711d8505be09b842b084e137c26e84d11322))) (q (q (ReplayFast.packedGroup 6 0xb4c1ab835b009617842dd85290afa16542c9855b0c5e3f4c7c680a3012202ec10785df055e03a409681ab02020762096c8070fb61f4c318832b0c460bf412081a713f903a6048866d055e04b43ed80e9035e3262096c1ab025a0766429882b0c620cac0ec412d8652065435086a50d0a1ea4096862301a6036423289428bbf1f8c46a88330656188c0808d248a5319b41ab835b06a61074294822f018a177c3f188c5119e226c2b081bb19520404082883309b6232a2efc41d045e177c2f5868703763dd41118bc304ea2f3a343c4f309ee22bc4d188a50aba084404188b50aa6189c30a45eb8bd609946a045eb801213dc0dd879f115e157445a862709a6138417683db115a05ac62545df83b6351c6b082911939076e0d081d11d9609d472a41a1834237220bac13303ae00e416882cd058e0b4c1ad83530fca22dc47081ab02ea194c02585e103b623b420e822f113a15846e48d47034309d46d6417585a60b1c3f281ab11c20b3445b813303ae00e416882af06ae0d6c1a981a1009617840ed88ed083a08bc44e817503a214a42b087411aa114a61ad8353083a08bc43c80af09c2175a20ec4f70c5e15ca0edc5bb055e0d5c1ad85950b26156c3178fd311e63e340518631017620dc10783311106076631182fd048227f20d0c2c7059a22dc09981d7007219f44d381d10b3a2b42099c1d70072002416882cd058e0b4c157835b0a06177c294866d0342076428d8051019213043f288b711b619fc24a80d301ea04cc0b68687102a1b1c0d7824103b507660d082d3058e19b429485df03ae00e416882cd03b21074260c5eb20862b0220ec35b0a520b4c16382cd05a200e40eb85df0342076406380c90a060abc1ab87e5116e2384476817501461d7a0eccf090cda140c00484f7055e0d5c1ad8353076e0ed40ec855b0aee15cc7c684d909a61384314809101760f6c30a82ed041e11841ff816b01f2060c40687cf09821d9c4c986330b0a107445b88e911be27841e188e08b0b09241208894883b200c6f1884c83b308bc3b0879f02ea06ec4578249086607640ed86c50ef6161c29b861904223b6a0ecc1bb113600244d181af0422083c03f8821211a02ec07a80d5133e44420bac8b711da22741248d590f021e0c34c86cb03b606bc441820f0106019440a88df05fe035426581748343140c0eb803905a20b3416382d3055e0d6c1a981a1116e238432980510a3623b4124843303b21b143bd85851ab2156c117889c834314a42ef81d70072002416882cd058e0b4c1ab835b06a6068402883b7076a146c364841c8ea32294498855f126d10763a8800909ee1e34117857309a618a41ed82ed08c205ac07c841d189224ea3c6c75109ee15dc3c684d3053f002414f478d815e002427b83db08c203e4624892b11521e3404c814a8ea3002427b84db09c215cc117829f88c203e462487f7128622a414f89388cdb002409084db0249068600480c715a6272455881a1024114a62ef81d700720b4416682c705a6012c2948ad30ca622dc3a889c91f1a3b1c558452985a60b4402585df03ae13dc163835706a614a405587fb09b613840d0819d09aa146c1cc82eb07b618144d785eb11c2236c47289a111d117ae4e4829915ed14a601c82c71f1a14a416380391f1a1e7c16982d10ec2012c28181d7059a0abc1ab835b086a17ac28d866d116e227404b8a9f151a09d4549466d848e1d440dd867f1142034c24a81330cda1a1c03286c7041e268c0ed45eb8f3e13dc2bb85eb115e06ec476479f91c206ec45245eb8f3e22dc44e85610bd51e7e0048751037617ac2ae88b509b21384092899313b620ba3b0c82d0fc9075e01c82d1058e0b4c01a81d70ec21f943f987ad00761fb438c851b0ffe1fec7c6882d0f3d1fee27b835b06a602b4055822f09c215ca3cfc4f71f1a15dc3418561012e2f323b0c1d712fe00d401c800909ee0b1c169803713621efc3e287190bbe146c3e5876109b2136c43c85730f9a04843d98f8d0aba040434181bb19511d8601b87bf00120e6409287c9020a27342e387cd09c202ac4188f8d03761a0a38cc5e10dc70efc18fc47b0731075e1ad8035018e25fc01c800909ee0b4416382d3055e0d5c1a981d70afa1b8c3f287f308661c6405787d3045e069c2ad8573063e18a43cf431f8492098c18f82f5138a140c7aa471989c21fea371c35b006a031c0eb857d10f200e412480c912fe13dc16882c7055e0d5c1a981ab0ebe13840ce84d501460bac1ed86050c2a1b8c38c886d125e251445689510ac21d82436c41d039e312a38cc06511e622744788981065e035438c475f8afa21e401c82490c6e0244032800909ee0b4416382af06ae0d6c1a980af045e156c2b9862909a618bc30a82ed07b617840b585030dc6200c47088e5106e23a44c0843309161d7a401c1ab0c6e00246f1884306d210cc18f8f548dc70bd4180890683af0d6c01a80c7012225fc01c800905a20b1c169835706a6075c2f089c510da16ec074803d133a245c13185950b26277c47a8fd30ab6247417580a30656188c0a185790dc503a6048800906ae0d6c1a987e50ffe098c2c989df01d2156c40387fb05d60cac31187d3028615e63d486a52245075e1ad8035018e02444bf803905a20b1c16982af06ae0d4c28189d90fca1ffc4ef88070c620cac3fd80af0fa6) (ReplayFast.packedGroup 6 0x6b44b6487d86660a9a437c093183121a62468d9c90c30624235899302121f9240dc82510221b1440d485d9a4a18721e4c5a90791216673b88a6905b11cc14c88e48fd7370c0d18ea88fcf335c66f8411174d1f662c9835505d51e861d1902883ff2c640ff8bbc8eab278c13b827516511afe1658cfe8bc300cc2f0467f843e290c0158f4e8cab093c19d822e8ca705dc04345e19a163b843e7403f8022074c1d3802708e2470435f870b052e0a3c32a86a90eaa00fc7ee81b70a22090c7db82fd229d0ec61d890e68a9f004480945159b0e09dc6ad42d385a630c4668845119cd0b4e1698c2d08b6333a1d4c7a50e8a11e2169c453089e30aa163c4110f41038e07182c7098a131c4de42c781c626ec2668a0281c7130c26484cb137d035e071830f0c2a038c2fd88eb0a2a0d7c230917b06c20ee41b189f70ef2153c00585e122f2179c2dd878301f20d6c16385930ab6035c45f88c91186235c45c8a3b091a10dc26182d281af0d7c48980d712ee28ec246886913be21f442e843705a70cac4fc40e38a2a0d8c1af89f708c20b4c8bd83610772002c3bc91790bce1e0c07c82c70cfe038c4648859105a2bea169d17b0ca614543bc854f0fb2179c16982c70751153e12c854f0b291f663ec87e7035e23241b388c28fcf223c1b3888a8fb321bc1b3886887530d7c1b0878307521f6442c40e38fce194c3bc8515001613d446688f701c61fac0b584e109b643dc46e47eb8a2a1f9c3bc865309a6133c43088dc81c70d8c07184b90fd523de27a88eb0c0a1344267857b11bb175c46e48eb8c4e18a446ec5e506b6164a071c35f06c20d8c07148cd8fce194c28a877904a6164c2b888618bc2002c1af836106c6175c26d84cf0c8205ac3f580e399fa0e8407147eb919a240413188ea8fcf1454329836106be1f9c8bc87828fcf0d7c1b089aa8ca714541b0835f07721de447b88bf21f22374131917922f61e0c43289c50cfa26d432947d986be0d841d489b310c21f6206bc35f06c2223c06b886e8cff01441af83610cfe244c4d488610fce098c3f5491386be244c4bb886490c30d7c1b089a9007a2184131885c93f318c47cb4779862a1de24fbc54d07f927ce46a88c5106627c6362889a93df268c0d7882b11322234362c32d0d89035e0d783a881ab035406b88c68a2b14544f6c0370bcd267e4cf8c2887e710c431883f2875327b44d983a9074635c24f6cac91ad6074c6a147298c62416222fc2d30bc909ee21b848d0986117c13d86fa87e7130c24687530e520fca4f5c1cf03a22b924b0c22104522e7233dc7710cf62b623b8c1cf03a22c3a2a4c9610ee2382a28ac51506b2152430c49e998c631ac2278c5c92ef25dc41d81d11891279e6208c8104ea318a4f2c1af12ed278e5a38fa716d527863188325219240ba4efc9df097a130c4fd49df93f212ec4fb49db8662187a4e7cfdf1f56273a4ecc1d10f19275e26884d5015d273e1d09008938f17544e1c4d90ba526c60bb80f4935f0d4c1ab82ec934f128c85749a183920e1a4ccc135024113be79683f709de0f5a0a6c1a9034e05321c4c0110711264629891290af6094c8b149818006000414882dd1dd525fe8798aec92773f945368fe8925f30342cd8c0691b737ac2cd8de4915b1c44392879690f3017487d486d874648ba416cc49039e25da410c24105fa0d3a40ac2b5020a04ba406c33521e9200e1848d2683db16e47e380db03d91ffe8c984d704291fee1b084f88fdb0fec3c447db86a20d6411647d1814e469a3e7c22121151eb616082a706a20a1a3cfd1b3007d0a8601b82a10ba9010684a80408f1b3e940db4783877201423c0d1b701f11dee18982868ecf0d641ad82868ec30e8c0e78fb88ebf07441a447419ede2fe2396c4dd07311c6612e82c306b91b2e31285310ae91b1e022813e81cb10c407246c58132158c8334433859e078220cc4330ac2356439684188d330ca40ca468787660e52311cb390fa22cf2308c5532272155a22fc48d06ce117a2f5c51b0bc9177e18d8e748a97153430845498a96152228ac5150b2642ac2ca45158a2a152c2ca45c98646064a247c5bf0c3d0aee24782ba8b0710fc8a9452985a604fa213c37d009e3bf486a8a74859b0b4c2f1429f8b8e187a0ecc4390b05075e2e485e282eb18dc192855d0bda4162099c175026637c41028b5082eb35cc5a081ff1a9904ce0fe81fb16e904b6184833506b9028e2c49086807313ec6cf403785a20b3416382d30072028c26f84dd09ae19b42eb85e1025a00dc3f2899d0a3604ca01bc5d7006e264c3e981090ff100de0ba81d7006e1f8c40389cf0ff1075e3e687c9139e1ef20bac03506b62644063842702ea073c0dd8c9f116a171c45541759062325c6508cab04ea232a099c0350bae13dc1ad87e511e623944768993006e1efc4c880c721ba2274213855f1062073c64e412d858e028c26e84d70bae178426882d30cda137c01c84f705a20b34096804b00a20edc4c8851b08c215d409987e511d223cc472889d11da238c4c9855f087e3392099c5d7053e06ec3b0889b116a22ac4c989ce825b04b4260865313322ac2096c7e5116e264c4eb40e99362270c3d640a383ae04cc01c80a3134e05d416682c705a619b438c89c7072a0a443298ad50fc63c3408084db1065028e0ba813303ae00e416882cd058e)) (q (ReplayFast.packedGroup 6 0x1a940ca8091132208c440d89f306360d7411b81a90d8a23e4817886a8353227c8178854822316ec484893711aa209443d832305ea0c6c15c8111106a3e5444c88b5015e27bc04c81e91761044649b81a72252255c2ec869d032a024404c8231116903c6071809b0ba200dc2eb85e90222242449b882506360d7438c8255049e44a41d78899116a02bc04c80f08223175c01b82a501fe16ec21b833113b6050c3d387a90efa1a940ca809122ca206c18d86b306ba1c64360823704b60ebc0f285030c3214dc2c087cb012a24c2071c5d101361de401b85d70b7600242f4836910a620244218833064a0c6c30f835d1b16038c413871904aa093c12d9129105602bc1d7882f0f66025c078c1e917bd038e11b8631064a40bc0d686ef02221ecc12f884c816f00242eb85d1006e0a9409180ff013617ec3bc85bb0bd205b40d480e303da18c4106824706d20c9430f87a71b16193c05b80f101f5091e2dd85e90662276c0a287a911f21a943628195113e02444c8823081e300dc2f380f11f02146c4198827109a0924817420d8bd216ec07f80e30012048c1cc85d10bae10dc1b482f9064a187c3d187a71eae193c05b80d30d8205c426584c710820eec42240b790861b848408035008a209c3d980ab086a091c4c88231016e025c41741ed8b76026c2fd85d70ba200dc15280ff0bd2038c0048123129a214c484832305f205140f684e5090a1a4c4a180d30bce1b841db846883db17ec4848145064617a417c85d70ba200dc15280ff129a064434f86ed05ca1a843a285bb0b5211da071c0e3129a214c4848937123a0c8c0a28385090e064423c87450d41038e10680e311ea07b441e420d909223f40f6c145086d038e004848701c60da44218325070a0ea430f40e3890e10dc4ed81450f4a23e43a2838508f1026e2e880370bae16ec27b85e90c0217fc19982a501fe026c26881ed0992083429f80e31236252c4288935090e0e141d489da8a7f202440f881d102e276c24383a88993057479d40e38ba213dc30085ff0bae0ccc0048037054a048c04d84d102da08342668307035207b431880ff0b7617a407184370662276c3d187a90f2a1a9430581950122179c4c8814305d61c341ac80910a6e13cc8b185911db61494362809303c2010c3e240e39092210c071883c841b134401b84b509620bac38683590bce13cc27b851b22521554117840107fa02bc1bb8f83237507b627b85ff0ba200242eb80370c020ccc15281230136134407f85bb129a214c4ae8937034e18cc25a82eb0e1a0d641798309061a226446a8825099a038c48e804910f60ae40d7820d03da3dfc4a1420d8a6e14ec4ab851b0b29038e243838508621d0c37b409b8bae174401b84f70c020ccc15280ff0bfe16ec2f4820d01360d64175814302ba132407184371132209486d895c8993210449484378662181a04dc09b0ab613cc27b85d1006e18042ff85d7066608342ac822f0b2213441d743ef8a7a14fc4aa40c98192228a1d7c751026742742b1856112ad036e420892911461b1448f40c990aa226c43f87bb136e22ca04dc5e90ba213dc30085d7066600dc2ff820d01360fbc064803709ee18042ff820d0bce0ebc8d781331192146c4888887123622f4268830d102e036c03b853f0b7219ba1d7c0370bce13cc230837d0a36134420e40c989e613dc2e880370c0217fc2eb8333041a156400482a5024603fc2dd843706fa0e042f38f8108ca0ebc3c480ef01e2134425a808d05d60d6411780c9015227cc4e889ef1b222efc6a387f11aa110de2f485d109ee18042eb8333006e0a9407f85ff041a026c1f784f30ab2002409185bb0bce11841d7813306b20bcc184830d045e03ec37084c90a4a0114268843713e620ac4288827136e1eca264c0370a3e44043bf4437834e1b8423080370bce16ec27985e90a4a235c022833109a227cc4e882b90b0a1ca21f7c03709e613dc2cf8889124e0c147c091af10d1038e415885121b6202204dc39b09e60df423085d10012175c01b84f70c020ccc15281230bce026c279839b06fa17fc10685590b7617a41d785250caa10dc7c981e101c6010c26483ef124a10ec3e044c99c46167474243ef86ce0fbc4a1832f115110de01b85e700120d643b381dd05d61b840ae80fa875f16441ac8133896a0baa04dc4f307360df427b85d1006e18042ff85d7066608342ac85bb0bd2026c411858b06ba3e4c40188c905e602348bd813310d210dc1b384c908c221146ce8942813713cc1cd837d0ba200dc27b86010bfe175c199820d00120a9409185e90bce162c1ae880305e623248bd886908c223347c98461086e00dc2f385030012132407d86e1006a026c1d7871711ae18c43a948d790f6250c44c89e511a9233624684871271232626891288b1713cc2c58525049e1b2a106c70d061605743d7820d12cd208e4f685d082670e6c1cb839f090e04cc44844c98992132c4114869908224a443388c11112069c19882b90f8f090439447c192422104434892887df10dc1b389390f8e211449e8943090e06b44ed89f90f4e0fbc3be91208eff242c44389110f82205c48a8917098e121429e877e918713dc798842c8cdf06a43378941123624d449383f312b922fe1a183350c01161e1248586917306ec2b08bcc8c07180c269860088330e1420c488f834e) (ReplayFast.packedGroup 6 0x36c46b2839b0f22007c09b8e271c8614bc25891308353026c08b80b303da00240888127199604242f4894d13b6083471a87a90d4a1e8c3a58d232246393c0fb89390352390c2218dbe83ef044408b809b0012049c6658993016607b408487f90bd225344ed87a90d4a448c0488db11bc2087c4558f8d051e04f4118855b1a460a5c0d386bf01de232c0b2881f05fe403c11b872883db045c04d80090222049c66588e51c9e11c41068e34832338d42388e4e8223026c08b8de11b6202cc00484f70bd20aa407f898902460b1443e82a70c02181418e81910286017c08881450dd638d44c480ff1aca37846d881ed13b61ea43528195043e261c4088af70d821aca0f6c9891bc236c445a8221043e13444c5419180120aa409182c5054e0d4418e887d01fe348c21b819102ca242434f816f0dda235417a82e4835317a41e084b7128a12ec2574131826e337a08bc09b0b5229ba088c909113e088410f885c8167026c2f4884910a606a415488370656171c14f87a50d0a07b408b80b30fa6264c24582b5102a04c46568c9f01a6073c139882710660b2418482848167026c42980b3108a06a40f68117109217a4154883706560a7c3d585c70c621afc4198111055220dc1588a49195a327c1389003197208640fb81cb105e20ac41382cf101904461488d4904ea044208bc849055220dc2e38ccb041a38d42388116841b36c41cc81370836390a0f6c8490bd2214c04d81a9055220dc195829f0f56171c05988450c62002427b860106d207b44c987d30d7e20cc17a82b104c629c46d88de11aca400c11b81f7039620ac41388350866010c426824b0f6507b60048369055220dc6658cb904c60b744198c95051203cc0b241a990a6212404d800909ee17a407f8989024e048c41782c5065e21f430083690bc6213c2df8489091e1e943a284770b5236c46f0822103d2399441580b7906a15d2059c8531092026c00484f7016e02cc302884b087e045c25082a8822f21240048127106e171c7278dc3052233a205bc8531092026c00484f70c02214405b803710fa049c41b85c7022216e48d78832816f21444248009109e16cc2df80b70222109409341119cce37341548cf7052220da05bc00902461f4c154899319ed02ce0048849090a214c04d85e90bf60da419280b3109e16fc24787a50c9a1a1415d8833016e048c3e982a91326446415f8ce908a604ba05bc3150e6902ce42980091092026c05b85c7016620da05bc779106600242fd83691092026c05b8127106e098c6658e4f132611c43e98e3501c7117c8c98528816f002404d80b385520b34091409b8b76175c2e88037013602cc05b884901c62114268848509ee17a4302884b061e0ccc17584bb087e0a940a184ad01fe45443a640e38166026c2e880370bae002427b84d10c0a0c3c19982eb08ca0a940b380ef024502de05984d10b76175c2e88037013602cc05b800906760a940918117022203fc27b85e90c0a0c3c175814302ce10dc071411786760a9407f84f70bd21344302830f05d606047ca8143086e255c21e87cc8223175c2e88037016e0cec15280ff034e026c2dd84f70bd20444302830f05d63e540a18437129a25444ab8485097618dc2c1411189a202ca05bc0b3013613dc05b830f035102de059809b0ba200dc2eb85bb001217a408b80b703da17ec19982eb054a0d740a1816701fe048c11b8111086e254445a887b065a1c6412d819112ae02a43e6869f0d4610b4049843d0e96193c1e080b5095e019425d9147128507b605984f7035102de05985d1006e175c27b80b701fe0a9419981a989a2181205bc0b30222174404d8117016e02a40488779006e175c2dd85e90c3207b40d481a706660bac1ae814304ae10dc0c788d5116a255c44c86a505720cb431b882083db097c1ae83330353134489b41178d96035c2c48618822302cc2e880370bae16ec00484f70bd20e0c268860506660bac152814302ce048c21b894d116a0cb40c886a10e8a11e424280e3928603bc23240b78ba2026c05980b7085a038c46140f18a4a179a071c1a70166174404d87790bae16ec00484f70bd20f4c302833305d6050c0b3843711aa22d44ab82b9065a18dc0c886a5104222642a88085042502de06b851b0c320e5c2a688c28167138c2e8809b0ef2175c2dd800909ee17a42fd80b7063a0d441aa82a3067615ec05780b306d2214c4218833105e187c2b187a70efa038c413823b13c2144c519821f14c1038e01b81e30a0614746ac884c816713dc2bd8037016607840f180350a06147c28e83af01c6276c3d287a70f521c543be86a501e222944878931087645a2078c0f1115622842438431022d03c60788d591205038e4a68937116a24744ab8099083102ce0d384f70af61de4071894d121224dc46a887b116a0bd415c823b013204448179003069e1a7438d86710b9206540a181450206209440386b3030a14a40778065006a250c05987cd008a177c48e83ab125104461338a2681c7069c31889db0f52362c35280e3022202642b180f1177e2f345f788bb10be09c40e5826f2009044644d88550352092412088af106a21fa078c0990ac617245ef82dd17dd038e47c88c510d6229411d902e816f026c2fd85d10ef200dc2eb85bb0bd20a9407f80b701c6069c07881110c620cc44ed87a91b16))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc6dd84711b8504be23984751b7102de1498299093900c6004812f024e02dc01884f70e5a137431384d30c5a18a47a881a9015e086c41b88e1113a02640a581ed049220b423a8bfe849304dc607421b84320424421911105220a548de84711b75086641889d5130507b626e88e1106e18b431481a9113a02bc04c8961174906a6117823104a202aa0a3c86113261f4a097c031001204bc16281230c4e0aa20a2c82f02061f7a097c031067e04ba05bc031001202dc0938123067e0b14097c627054d041e08381d303aa2eba083cbbb039e2f2a071c107025e038c5e1412f843e088c6d64107820e3dd208cc091044608c445540b78062189c05b41079cee2f4a071c22117dd02de05b88fd0552239413480e31292041c0d48cca820f0aa4472884902020b343fc40e38552239408c80b711fa21240188009025e041c2fb894502d6038c0a48d08820f0aa447288fd1296051446582630b6a041a0a2c94b10920aa447281010ff223f400486bf0ef624e40b2881f0b6605146848d20825f046405b88fd109200c400481470bee04bc0f6877b02ca269440f41ed9296444c465412f8552239447e88490012098c465877b02ca207c0a2812e828f0aa447288fd109200244a2816b01c60524097cc8f0526325208cc849016e23f419181a7006213cc1a9835b06ae0abc01b894902321fe40a388cb05820b2447289930baa21c40f6812f05f20bdc17d881f1122252c107807f106a012c29186f883db08ec12488ab13ba251a097c4970c6a0d3c344812f01a60a220a3c1190ff200dc4a4863506b60d4c42480b711fa0c8c01882f5028e0aa416185bb0c4a21c411788ab04761e1c28185070b26251a0a3c1190ff200dc4a480b711fa00c447289930baa098c07185f72226252a08cc037129202dc47e8031058a0b2c47285d51196098c07185f7129616d466481079b5e0a6473340e391fa2124004894502d605246918c910532340a05bc0310bf2252c07180b7028e264c3fc8107006e0b2c08c410781c600c42fc894b016e051c4c987f9235e232c2da89490c4e0b3205bc1ed01c6212401883390bfa251408385f9129612fc2f48219129200dc15288e513260ca43fc821b11960c0415880b684370024184816f02bd08660f680e3109200c419c85fd128a041c2fc894b097e17a410c88e513260ca415b87f9051e02dc1798301060e232c0b7881e816f18cc0d386090f261e7434e9003032608dc048821b016d0a3e31981a705960b3c4658871060218243c9879d0d3a400c0c9823b04820244455916b112108662fc894b0c660ce40d382a922de0a9416185bb0c4a200c11782af058a21c446588ab0ff20c04196823b1f3244620f6c0e300620ce42fe89450bf2252c25f85e91eea07b410c8949048e23948b782a50586200c15782c510e2232c3fc83011aa6125c2ee42479eea0a3414882990baa378210ccf75006e0a9447282911bbd07b67ba80e3006217e44a5814711ca0a4414c86271bc1051e154916f0b96200c08cc9490b6a232a083c143028e0bac186881e81c7038c664859b1981038e2d4925e816f0d743ed88aa8063041c2d18030816724242df89048137026c139827518e9026e08c8c3e80cf279c28a827313cd00c608380b3034e026c00485e90062019c23780b71312049c09182c510fa0a9c1aa82cd0f5a038c6ad8e4d03da1b04631827f041b23542df88d083db36a46ad81e115da07b40e7887a83db16fc48288b110ee2344110821913c1038e083803100ce11bc6eb40b788de11d466040678062041c059809b00ce0aa405b8195022e038c43081a98b4233020cac5bf0b8623ca08bc95b0b8e23ba05bc2a9197a045c43088f30b7e0b3447740678062041c04d800909ee26240938123058a21f430286eb00ce22d42df82cd1161019e6d28dd309ee088410f8e3117ca10ac2bd4031820e026c00484f70062019c4c48127024622ac162887d0c02181447e86eb1ba636940f48221112202dc7184117997a0a646d24031820e026c00484f70062019c0938123058a21f42588604814f017402d8dd480df2e7c5e14031814e00c44a681070166026c2f488ab00de0cc45e98bc30442432c3d486a5032a03fc14c82ac80df026c05981071156002427b8099125a1344302854300cf045c4a6403180620244059894d0662041c04d84f70bd24434891869f0d461a94376864f0f5218842ad806f13120aa447285c11292019c1178335117e23f43bc82e505ea232a033c251049a094c3e48891128e019c7db406f8166253419885e90122448c35287a90c42156c34f874b09ee02bc05488ab0abe251c268825f0b2217fc4a2854d124612f41e384ae806301bc04d800909ee029c05784071fce00cc01884d11942150c30240a7929a041c04d81a880df041c4a680b309ee07b4496842b09a217fc302830f00de22ac0538947106a22446bb820d1a8208846a5420d836606c4465887103ef0b248d740a78abe35da037c091014e0cd43e482eb0ffa08bc0a1889104a6448c03789470d46193c7db41ed8136041c4a68407015e06a64c48117855223942e08949022300dc2f141078166026c00481171b6237840888127199607b40838109041a38d40d4805f03ee091c09b8e42848f13dc1238fe7080e099e25883da848f3594279801f002e389c77e8b6c83ef) (q (ReplayFast.packedGroup 6 0x20d42158095875e1092042c393106a0f4c018808504aa078c1618353006e135c055916b0862270c27b8577012613641d74093983e165c6104085872620d401881d905ca02141a985e70622135c1e98031015608c421583af07de076a042c393063209641e98031001213dc2158093010a133c0b3906881270b943fe8393106a076420c825907a6041c025842b075e02a4032803109ee02241eb84cf0c0a1c340a181771faa024c18f847d08be04740ed80950849024e0838035087e08f4335869d051e229442180931a550a3e054809502960a3c60c443f81521eec21f87c4847b08f421a843d126110fe3df81bb012a052a215c4d90061106626b803085cb0e4c41a83d3006213dc172832f22d6100626c8574865f10ac05542e5872620d401884f70c56135c2b9424ba196187442785c1106d07661c98319106a096403283d3111e1edc43a824b0802093410885370aa20cbc433855b03b23f243be809122d63e348b1833506220b92200c875087a092c1e988270bd2215404980b50cd6362c34e84010bf217dc42f8873029234aa200d09f219621ea197c393106a0f4c413825900ca00c429b832f10aa08c426b80aa865f21d43db80931f92158426b886a820f02ac118832f0832041c2008a8d03a22a3a21dc4f70bfe132430041dba1ae135c0ed4259842609642a88393806213dc26789ac84b313dc1c9883504b2257c301439384260f4c01884f309ee154c30883930152135c26c8577075e10de2128431812a210c3e280931149109660f859d17dd106604a822311490fbe04a8c19051e2f320edc8c505fe076c6c6403b815213cc02785250bce0fbc84f82f50802088c44d88a10f7600ec33e4401820e2a6a1f7c4f30a4a013c1f782f50cf636321f7c4f30a4a02a441387b710aa25d443743d389b600c21e3c9e908a6116c70e439386320e4a15fc2bf190d0f0658d8b1f05262c9a03ac21316462d5c03a84a9169503561e380d510250ea6077813a86d30d0411740bf90d61d6405f4323813638cc7e58d5685f30024175830d061203d216ac8e1113a158c479419185220642111c22904463dd210cc231043224cc3f988a50b6e036417b8c5b04462e5a10cd11100ce026c0d182f708a609d462141a3882a103c8d28bb681ab0f1c06a87e28063086401884f709be135427083d307b617fc19b830f05d605541ae819d03320a942eb81a30bc6045a0d1c4f7034615cc11883af069d068e12f8835010e068c039854d0801068e5a681a316f5086601884f706a60d6c01b8219058a175416a82f909be13840ce819907320b6c1b48323022e08b44c187eb21ee0d3c1d78591106a15341d491bb018e01cc5bb8b2716b211c408c43a9808a021c039859b17190d3e6e581a31d690be616a8219059e0b2c162803706b60d4c01884f309ee149c1a783a90272137c270819d045a0be487b8592875300dc27982cf0a4e0b141ad83530baa13dc26f84e1033a045c11690f70b260ebc33d8d94869f0e5c16a803704320b142ea82cf06b60d4c01884f710b621dc43885c309be06740cc82db10d608b409782490fce43dc148911485ab0d5c16a803084330d5c018821905ab41ac1e940e981d21edc4e587d6857f16746344219857e0fbc01b835b06a600c427b82d505820a242ea834f01e6118426f84e1033a0ddc1cc8369022e08b410c90f7075242e441a83af1da2167473243a986b60d4c1168357041e03148e5807315122e2c5ac8b4d04421a0a1a7c00905aa0a2401880f709c20c8a16ac3ef006e00c41e082d485ef321c73182731b250afe01881990062138401b84f307de149c02883a906b60d4c01884f706d2174419182a905aa045c144819d045a451426f90f7069e0bdc1d780e9057d0d3e41a854d0ca60d3a1f7c03700620b0c16483ef0646045c7c58465024b002409285d50832109440087e30fee1f942db83c70df9109621288ef116e238c2db80d9191510960828cad133e273406a881288330024092894911ca24e446585b712f61bf21f7c4e10061086600481250fae216c438899504310f4e27b84d524c10f1e4bd87ef0fed01de04388811026215c46788d30f7a01c429d8076878313840cc85d1055102de05b812e85f313dc2bb83970baa045c1d782f887530d5c01884e107510eae3aa89e312e62cfa1d4c61906d30d5c1a984f70c0217fc0b182ea869f01cc5c6859b17050cbe33d82bf1a8e074c6c6432d8bae178a03acb4516ae07f45c3407380ea01cc444432b9c7e16a47524325882241fa191c4f702ae055430242ff9266141c498419583f6178208bc195022e252217cce651b2a3a7c64482731e190bde004812509e614842e888770fae25d40ca899519dd06560ca894d0b82239217ac2f512a6142448c42f58a0e142c48b42bf959e1dc456c40bf90ee1edc3eb886710e6125c05f407380ea01cc40741ad98122fec1f28b2080eb01d403882be80eb1ec403a8818817f06b405f42e590ea216c42f88570c6e18e215fc0730f850ad61f782b480ef2d245a181cf150d01ce03980770f710aee12d883e847b02e4125823d115d03c627980f0856b225429c8896855b202c25e902683cf079c26686a6853f2e745cd82211749025604a882f012e1eca04ac099012a1eea14bc0371f3d0a3e0e88bbe8437216c084882683db16a4609412f9062) (ReplayFast.packedGroup 6 0x24e0048121106622dc46387e302020b4a042c2231636088458e40719aa2087c6a3404787a6011c0d483350115011e03f83d3015e02140a180470126030443f882f114a22743dd81a7065210d412181930d461a7432780b500e2204409980f911360bf41589005146a289c13a8a2282672274417800902421f7c0c2810103f62e72060c04707a602bc0ed80c081f30c4c39a409381160f4c0578085008e050c1738093055e00dc0c181330e6a03e407181df8b3a03020edc0af0b3a038a07cc3d3015e0024090818500fe21fc417889d01f222c43ef86350202378c0fc8b9c830b2ebc5d980db13362e620c1c3d3015e011c8f98093006e011c04283d3015e01fc0a5887f105e227407c88b113460bf431a82cf1bc61f7a0a5c0e304ea0302099c3d3015e01fc44d88c5106622dc44088d101b6069c19482390c6a34ac351869d0db6401418281f911a608ac2fc856311a9024e023808502860f4c057807f235e403c12d825f011e024c06080db04ea233c46288b71172215a06dc28f177d030612a8c1e812721fc417889d1136215445781a706520ac417e85d90d3a064a047cbb301c6268c44d4047810a0b6c1e980af00fe00c421881d9008e038c17a882f114a0ca426c839301160c7c187861901f2024c29b80c1235e403c07a825f056204cc04740c187a602bc07180310862136445a882f065222941ad82af006e031404788b100ca104c2e08f10808f0f4c0ec8431010a02bc004804705ae098c0b280f505121d9c1898735050e05dc16491cb0181011e1e981d908620214057807f008e20bc44f832905ce036c07c8093011e0abc15891af01e9024e43f82fd012607dc07a40f980fe21fc11b8241048a403c42a88af1fb2077c2c940db914a227c20a839307a610c405785fb0bf20ebc7ec825f1fee164c78e82150512026c07a409390fe10c4057830305fa204407a82890ece1cd406381772395023e1e9882f034e00c42f4872909b222d2023c3d303b2021403f80310bd2088c193808f008e20ac11c80db104e06ec1598f7514c2351c0fc87290125036e03f83d3105610c401885e904b6403c1578037059e0b2442787d301ea18d40d582fd200a362c125809389b2214a023c22307a607642188085015e01fc04c888d012624c406d900f006e03e4063803712660024023804303be243c09087f30a0a040467640f989e621ac29181bb05fe371a06dc2230862096c3b3886b01ea06ec0d78d4681270f4c00484f31fb2097c2c9900f006e077c293886b008a06ec09087f3020232a2047c08f10710216042808a811f026447c408b806213dc2678f1a810b076c042809307a602bc03f803108d6002427984d907260ebc16a830f0c3215f417587d90a6e0d4c1aa91af0116146c2f18297072a0df42dd847f05ea1184047917701f6061403280db1eea2f2407a82230e1e268c6a240db815e0a444b080db105e229445488b51142069c1f9408f815e0e5417a8009029603e402891450522060c047807301d22a12045c2eb06a60ebc3ec857d05aa02bc2e98257140206140458fd904b204d43364259815e085417a84f304ce052c02186c70a4d052e7ba814b04461c3c41787df0202328a0a5c0af02960962133c293052204c212cc0af114a210c3f98101053d095e057808d1fee10c403983c083b7021401884d907260ebc187854d0c31024e27b8266810b13dc133809307ba02141e9803108d60e4c057839505ea07b42188257061e1864175835306aa46bc07a81db21aa031212bcd751e0e35fa0edc2751d0a3a74759801f223903d644d88c5013220ca049c08507a613dc1eb8395015e076c17a4085810a0c3c1c9408585ae0f4c03f82eb06a60d5419c91af010a095c7bf803107a602bc03f800909e613dc1eb80f5099e061407785ff0116048430c80c70aae164c28d83b50ba6024a12bc3d3015e01fc00480fb01f2061412b87690115095e1e980af010210da042c0af0012060c07a86d9084a10c406380450242035404240f5815e0234062843100e62c8a042cc69189a31646178b95010700ac148834c80ff0f4c018800909ee0964042825700fe020c26b84cf09b20e4c3028167106a0c64175857306a60cd418880af075e031c02280f508ca0afa049c2f5069e024c0ec821185260a5465441d9906e238404c889c81070764172805107de34d4161808504b201fc04184f306fa1004018800909ae13641ca85d30d91076612c808500fe020c279837d05ca0fbc20080bb07a600c400484f7121a135c26784d9072607643028167106a0c642bb8f73075e08442e99108880300c400480370bca34d423f8393027a11843bc80fa87df096404282e50176020c279837d00fe00c400484f707de1494290804309ae13641c981d90ae60ebc3bc80f508d20afe06a82be85eb444407188a485cb0b9401884f705ea1ff419a8343099e181217ac08505ca1f440ec82f507df20d41c942f5810a00c427b84d921b907660ec823085cb021412b80c707a600c426b80ae849b2a441108a8e84230bd44ba41d989ee45ac45f862b106a15ca042c3d300620e4c41a8319010a076419782e5049a45ac10884d721a50b9601884f708010a3e5d88221175d076601884d703b109565f08221179d08ce0318232847b00cc2e241db8b3a16a476041d987a602ac11884310726))) (q (q (ReplayFast.packedGroup 6 0x1e0a175c2dd0555099613281c485cb0a4c16f82aa858708a434582c19ec20bd2133c0311eb5075627984f11f7901ae280806a80870b3c021813e80533f3408784070051043e29584fb05e101ee148823680f3016c10f8e6880431384269816a800b008400289d280530f7484c40218ca20016002807906de01e413384ff058201e413384fd05d60b0c03c810f00420be40fe82c300f2099c069801b00f6346407f8e4d1dda1ac43928aed07660e54203841b1f12018c1ea864716c600a41728be880f7006c069802105f207f403c82670b362bd41d981d5036a1ac403d86ac83ab01e490f407b8e4a0e5420382670eba01ec1ee846506f501ee84c91071c8214cc7314021858601e413384fd0042377c6ec829b249e075409591f11bad008600882c300f2099c27e807b0846346c80586b1004249b403191dc80f707f4161807904ce13f4069807b1cae1504723883b1dda114c35886771ef101ee00882c300f2075480586b100420bec0318e390aca01ec72042fb858601e47c78732804342ec089802100b6191a161c2fb00f225fc16182ff05f201e413384fd060a31941818c6a860b0c1400882f90586017c03c826709fa166c72b900b0d62191c0128dae860b004417c82c300f2393413f91b5004a36a2161c07905850bfe03c826709fe0b0403c826709fa0bac03c82f900be0bec06982ff0606166c576430380be47742cd922885ff48248ee8af485f743a413342f980f225946ef42f580b200a485442eba42e391a173ca811b510b9613383b323c90b6e26d84df07310b0e13384ff05830e94724423b847639442538e388477128c2528e44822743845f4410f86ea166c1f6407b825647c203cc59d00f6112c28c810f0b523f844dc8078821f0b042d4810f19ce186c13381130766032c5848c810022461a089d18d1f86339a087c5a9058240cc14886bd0d6a1aa430d81d1225600bc133810f07360de41d98b81161208ec8e68fdc821f1a041cb846b0226043c0c581291702305416190c71d4e3efc58442c987663f0a160c59d05810b0e00284911d210b0603d85a921fd0ace00d82b2857f074400d8ef524650ab62d18e7e84cf0ab4133807b1cf90ace0179054855f033469442678b3a099a156c5a904cd0a3e2cd8e72850f433470e427d83fa3882133c07b1c4a166c03d8e1c84ab0094149825484c71674737425f8b5248fa12ec2d704b3126432042578902436426f86c084ab00440e7878c84971f543118b4f05c22d6a0bac0551309042e17d817480830bec0854027804e01020a5c14b01b5091621682f484870cc442e423b804a0e22009c01310d908260158208846f016c666401d804a007205ac4490169079e18381e68233156c08c414d80c20532116c0631dfd086602b840483ff00ac33241f7819a26c20efc0cf0dd1076e03181ee83a7018c1e841b988520e52091c0cf024506b60318f4a83270b741354183843e10448be8f65213101061d381d30082405a0afc01f03fa1ac43698f17037207c40f782b9047609d413e83210de104ce00f83e303fa018c7818eef09361c0c3848ee70eba3cbc0f881ef0a8e3c5c0dc832104760bec30482b920dd03e62d48dd081af136c2eb40a584e62efa047c37f07f9022e19a9182810b07fc0fd81fd164101fe26b84d90af501c6111807080cf085c06d8067010a01d444481ad07d20fc45fb407583f608145ee4067983a302c4b78074808f0b74273403180ce10ac03f8047006213dc26b80c108fe15ec14b875b2345019e047842b00ce01fc023855b07a600c427b85e90222022c26b84cf072603042bd861904ba0cd411685890a9a078c05282ea80cf0d4403340b581f225e42d988d0811f022c023842b011d026619a898c811f00c427b84d7011e026405a407f80fe1d9c14480470ab60f4c01884f70bd2135c26784d90726022c04780c10af641343bc812d0e6a0cd4116854d05f202960488143014a21044948579219501fe023855b00fe0f4c01884f70bd2135c26784d90726022c04780c10af6186419a8253014615341ae82eb045a035c15781430122029409988c0814b02940af81930d461a9439887a90c4224dc4058950814b210c42584bd10160f0c052872e82bf069c1a38331065224dc4ad895111e610bc15682c5092e201a099c841111224a443381a705fa0cc43e340f98b7225e2060c4d709b215ca05fc883035e22da05ac3d30062002405f4099866a15ea047c393061e022a033c31b0875011e1c980c106b60d4c1178047058a0b0c1ab803109b202d42e6807f07a613cc27b8619011e03e42ab859309ae02bc1eb808b018e03141758789042a02340bb846911ae019c07a82191152211404c892a80cf0bd4212810721c2019a083c8c50ac6226a07cc22f07a600c400484d7015e031404080bf899e057c045408f81820d5c30c835b06a608bc02382c5058600c426c80b50b9a01fc1e9804b017e153486b84d7015210c41d78107011e2efc60f827510ad02fe1e980c106b60d4c11780a9008e0b0c162804b06ae00c426c80b50b9a01fc2f484d70862023c267808b05d6050c05f80f903be1a0a07cc59d153d0306018804701f20d54060916e81f3011c07c835d0666022a07cc04700620d4415280c188fe0a9a05ac03109ee1d9c16087ad10060a1c2e783150c01011e01884d7008d) (ReplayFast.packedGroup 6 0x135403840a5919616d4106407180de055c27084db138e045c041846501ed01be0ab8125016600c400484f70802059c0b585a707a60c34057877b05da0ce419985d30af6048420d812509ee15ec057842501c60294037829301ea01c411181a081b303643f4418589a617420abc0b3053e06140ab8401899e134c20040c3824a030c83a80ae830b0614059800902d6138400480b3030a05ac21d843509b6174221dc0090166061421bc19902d510d60c2808385520024059816b09ee04941ed84db022e020c098418581660a7c0bb8179024a00c400484f702aa057417685a706aa0ce419980af0af6083c2e98121018a10c40c2842f00de2fcc5e88291174d0a7e05980311f16092418487e10672067c2678400849302cc0048f04810702cc0188405033a04bc12481371c86380c0418eb8825f04941cc80311eea04bc6d88dcf05be23f214accd71b760a4471a406f884a01bc14a829e885f049416a8883164607ec5ef44018166048c2e882a9080110ae059800909a60ce40b540a5824a02bc45b82d503b20292212c8b51162170444e441b880a04941a78131020e0ddc6d88d4904e63142200c9c70cda10140a38400883302cc00480ed02ca059c40184cf024d04260978483080a04c409b81090e56380c0fd8b7a858f049407a82c704e6268c62c821f18990b1e0188d7f00e235d46cb8d85058e3542052c0a51729101609280b309ee1c8a1fec125072a0f6408f8ab686370494059819d01550c3e05980310012185418d830f1e090c760cc8122824b135c18e83fd061a049215ac21300620ad43da8828824b04940598009033213440b343fd824a02cc018800903320c74093823586660bb205ac0b5046a231a1fbc8c71176226c44081e90a910c861aa835905d90c26018830905d908d605a89790b6a24fa106c0311cce3b4c16f8e168083232c45d88c71136083446a88d3016a0c842628040824b0fdc26b83fd046903de05980310012058c0aa87e101ee049211ac031046906460c8812e86ef04dc72183771335100608b8131826232b201ec8710ff200f448a43fd89ba175a1fbc3d706390fd61eb85d6863b02cc00484d109be05aa137c2cf057600c427984f70aae185c8bc850303ba0d7418e82b507ea0fdc3a487dd0e7e225444087b904e209bc6d343f791be230489989250f860ac417e8da6856b13dc2798557056a3daa1fac03117122d9c5908b551692020c59a43f1933a1f921ecc4c115a613044e48ab087af0f4c19982a487a700c44d74049859e0122083c10711a903961c280e50e8e11e2059c0b300622fd21e0c009203e0aa21c5c0af067606a21bbce0304423ad20a3c993028e1fe2171c2971fa20ee4027410980122244441810912e10b8627b82310fb63e347ca857285172e7465884111965094e0188cf505be32da0a2c145115508ee2eb8234823f263c47040b389ee047c05982170476038c1f884d30af508ee059821713ae047a06cc8fb01b222ea059c11f099e047c26880310516094c1e08909023e02cc37588fd047613dc1eb88f905c60b841c583770772146c48185730aba388c68f8ddd1ac2007c35b437787ee0fd4109888506ee352c81d8d5e86ef0ddc6ed8205169d0dde0fe81fb16cd0b8608f86eb05c20f4a171c25300620a2c47c88fd023e1bac1e988f5070a0b862d28e2a8167047c26980310516094c47e811f04760f4c2e880b31a46378486286cf0da63b7c38384d11b62359447e84f707ae0e6447c83dd1c6a0e2c1c2917d216223d485e81cf1cb2389c57b83771f05094e08f83d307820f641f884d50802094c2e889890552045c1714253847613dc1eb839907a600c4202825307fa152c1cc803105160b841f943fd8a360ee41fa859485c300c417084190bda0ff44a54419929a0e1448e4405823e13dc26a857303520cec2eb811088030f041e985f311690fc6268811e85c7348c1718de087b3133c08f43c189a6047a125c8a511560e14450411f87a600c414583c111fe0fc4018828b078223fc08f823b09ee0f641e98d0d0496224c309894f0bda3d444a843c180620a2c1e9823b09ee0f6c1e084dd0be224221e0c23b080213dc1ec83d3023e17d42f7824b1ea200c44ae86131131092e01881fb03fa092c8ad83c088030f4c68684a51bad0fc6171869084770f4c018828b097208ec1f89010847700c425c828b1a2e100411d88fe88030f4c68b82e31ba90ff6018828b120e246c1c282e087e723e449b85ed1269047e018811f1a950fc64b5869087df13dc2bd824487a700c470a8e50879f3bd459743c187820f3c5998d12879f0b7c16e8d3c8783376c73082e31a390e4e0868019174239221c4cc570036353a183c30709cd07ce03181f286fb1204093437b89be02a21bcc00506f90dd62b6812685c30b846e986791a1d0b861ba82e105c638da1bacd1505be34ca1adc67501c106260c4903485c30b8416e8df686af07f433f43539dc2342a1a6c00506fd0d1e36986611de10c963938709079e110c77740d789c2035a18cc4711b7d05fe008817e81070b7c04143158b362bf2188c27f0a290c1e02d805f17550c166e88be3043e368a042c1cf069101d60428b1d00ea2ec2181c27323ad0bfe031801123b50bee1f1854685f311941bf42f180ba191a016c02d00ba0c92175c29305d50b468bc85e705a2)) (q (ReplayFast.packedGroup 6 0xda40d4409981660674018812509ee01fc04b83d70baa02642bd833505da0c2c186804b07a604b408b8573073200f4059814309e602ac15d8527027e04f48858d1101a614dc0848949103e232c2da874e8133049401884e109a6169c057409780fe04940598031032e3f944c481850b4d01fe02583d301220c3c09280b3028600c406d819d052e02bc19a81a90ae204b4176855b05e60c2c19683d710fa03fc2dd80710c66023c049806f117a20f448e886300fe221a049c1250166050c49b8843118a21ac03f888c811f02cc0a18849129a232c448887100ff069c0c78331057209048164071824a24d448d894b00df121c072403d80de02b401e829701b601bc01b803d015a012c0f081e30a3e0134092829700e202cc00484f7013215dc03f84cf018a136c26c81671e3a0ebc040878908ca0bdc071407f807a01bc01b80ad0096078c28f807f024a01bc01e829709ee02b404c857700e202cc19c833706660ebc091814719e101fe056804b00de00dc01e81e1009a0314092829709ee026418780b30062002427982ed061243d4186817d0aaa023403f816307b61194047407f824a13dc2bb80b300620024091816707ae134c0a385d7075e33cc67a8cb71952331c1728ba4809700c4190403d809601440928395015a01bc01b84f309ee024c43e85e50cda149401e808b1fb203a41ec88e10f7e227404b824d152a2a7403f811e807b02b40378037012621f43368405009601440928395016600c40ce80af0b4e133c0a383fd026200f405b83f0812702b40378037024a02cc01880d7012602bc06d83350b4e06a42b884cf02460fd2049c06f006e035c0258051015a01c4092809301163f640748431153d024e037803701e2012e056807100de00dc09280310096024c28d80db017a035c20e823101aa0c3417683550672031c1d78431183d03560378037015a46bc03880b31f16048423280d481b70494059803109ee067405580af066a169c0d484d321b902f6088806e812700dc09286e30bc9012e03780370096179c03780ad024a02cc01884f7042a146c1db8093033a02bc05e83350b4e4664117409380de146c20280ad00e200dc09280b3006213dc06d82ed06aa0ce419b8333066a03142b983af01e63c74142846505ee024a079c405048a19b409284cf03da175c0a381d9082e0d3a06dc30f09e613dc1ac830d061603142aa91aa815b01bc01b830f024a02cc00484f701b60f6c0b580ad01e6067c0ce84e109b6035c15283990bca040c028851b0201040e03780db015a00dc00480b302d6035c2f2819d033e05a428f81dd009a0d740bd80c481e7002405980db086d02b600480b301b605ac092806f006e040c4be829703c23e74127825b015a066409284f70aee0f6c1ca8245001202cc0b5803122de13841d784db01ae0d3c10888f311d22364472811f01e617d42398e948207002405980db02d613dc09283db00de00dc18780310332067c0ce84e109b6035c1528399020217ac7ec80e907b223cc47488d9023e17d457f4101824a13dc2b9823107de0ebc1a7821111c21f9447888f311b2216c476889d03560af411f810a81b7135406d806f099e02cc0918037054a134c19640f3824a238444e88d9110607a414540db899e049401880db015e0cec1a1823a81b7134c1aa80b3099e048c092839909ee036c19d82310ae601bc14b80370bae051c2f5914500a203a41fe40db86aa0d4400480b302ca01c40378037061e049427984f70af6036c2188e81018a05dc04082850ab203d42c883af05ed036e0388bf1016612cc09284f70af60d540f6812509ee15ec037830f00620ebc14b85930a3601448a280e915422a5454b840f07e503660928bbf01b62edc5da840f114901c60188e1500de00dc03885e301ae119405980f31f1605e40fb8125063e1014018800901b2040c0b585a705da02bc1aa83390201040e0378071006e178c23280f301b2035c05981f7024a0c7c20284cf09a6048c2eb916f054a0cec057810187de031413a84311771035e06b80b281e703cc8d7824881b301bc03880370bc602cc2328f8b02f2036408080d78332067c15280d6820322ec3f1830f11a602cc018800902d620cc26784d31196048c46a81030bda33aa06cc125016600c427b815502ba0bb42d38339015e03d42bd8107182501c6037803700121e0403880d881c70a24059803102aa0c3411a809281b30a2418788d3051216b2038c06f006e00243c08071006238544f34071861e034c1448465100a034c232830f051201c406c845908a6115c188806f006e178c18788d30c661f8c037866d01c6133c26985d681c716ec09288c5006e02cc018800901c6136c0eb816b106623542d3810113e1038e09288c509ee0f6c2dd81ab1196175c08291530c5e33642058ce480e301bc05985cd063a01c206cc8b711e216e4471407181a60a240378037024a02cc00484f70b9a0f5c15482a50732172c1a8833d06760594057857b030e119406c807107de038c277814505a622a2038c12509ee15ec069828904ee20cc46581070fc6040c129406f80de01c40ab81a0853f00c46b18d9b05be354a0d0c2a909b613842e8415780de06640594121806231ac5558c5b189e31140088c8d0c7a2e5a038c06f0166066403840f78062316c6278c8d172e0b94645407180de) (ReplayFast.packedGroup 6 0x10ac2698fa080830c3c01d8405008600f409280b30bae138c166815d0082045c09783771399010e010803b006e00f409280b3001213dc162804305c215ec02282a907ae0a948b785d106a20cf48bb81650e6e03bc20280c50862163c7c1804e808b049427b8043006e0b842bd803d058a008401d8399061e02cc0048135023610141f7804506a20d5419982a3050a05940c38049075e041c2c985910fda118c166809b016a068c07b88f904e60a7a024c009007a046c0598045066605941628021026a0d441428125006e010c170803b073210141f784f70af601c4218884705760b1a022c125006e010c170803b0732008401e840507de02cc08d813509ee15ec1628009054e17440248165009601bc6bd858f1f0601141fb8067013610c412582bb04460b1a038c037024a00ec1cc84f700860b842bd840507de00c488b406f8096002401e811b016601240b2803b00860b1415385d1024a00dc1708399004210141f7813509ee15ec01884f322863a041c0843105c601c2025c03d004204d42324049807a0b141538021026a00c40258f9310060bb418584650076010c2e88125006e0b841cc8021007a10141f7811b026a13dc2bd82c50b1e3e0c02280490576019c07a82c70136088c1254067804200f42028135024a13dc021803705c215ec01d839901b246947868107180101260108405061e13cc27b8fd1010e15541ff807305690116092803700860b8401d8399004200f420283ef023613dc2bd80310a3601141d78431222d010e01e82c50166002419f82a50236134c0b5816700963e4a010c03b007a008402185290ba2175419f910480870084092803b073200dc01e80b30062002427984f70542010c0248141080a035c12481270e6e05ac0bc82a301861264269835d0ba20b842c784310af60fbc027837f07023e0428d83dd075e09846118bdf181607d48ab404f806e0c3c27984f707fe1ebc2ac807500ce21fa024c04b008600ec01082a1007a002406b8141024e10647c980fa808700ec01082a1024a0e6401b803d061e02cc018800909e613dc506814101de101406b824902ce049c02584d30666458c21980c70af60fbc2e882ed08620c2c06c8043077e0eec28d80c90ab2052c03b4043807a10cc01b8043024a00ec1cc80371e1a16a45ff4021807600f40598009004201240cc812706ea0b1443e80ef049101261d4813f07a60922010c03d004204fc187803d004214a4154803b07a60b2c1678097016a045c58b8d99041a1e646e640218076002401b803d061e049405984f7033226240938375058a21f41e08737049200841a883550186083c088816f0af610cc21880b500822f04021c14b134500ee01e8125016600c400484f309ee136c26784d902d6059c1e9804b0b4e0c342bd816f008601240278433027e00ec23f85e30a4e164a027c04309e601fc1bf8049001202cc01e84db099e05ac1e98167061a05bc0258f93080a00dc02781e300de11fc4e391731fa23c744af83ff04dd01fe01b812500860e5427b803d09b2133c26d8031001202cc0b585a70af610140248431048a059c186804b01de061c23490d50b2201c61d7911680df00dc0928043072a13dc26c84cf09b600c400480b302d6169c2bd8405009210c406c804b07a6059c7c9806f1332120a024c03d080a00dc26784db00620024059816b0b4e049427b84d90af6010c1ca824507a6059c186816f00960c3c27980c7018a211c15d84271e3a020409e855908fe164423483af058e01bc5df4043807a133c26d8031001202cc0b585a7009600dc09280430ed210c2021c03d080a00dc26784db00620024059816b0b4e049427b84d90af6012423e824500860f4c0b3830d02de012c7c9830f01b201c40a08f1d01de257c21782cd016a2f3c1498c2480e300dc01e804908fa049427b84d9099e136c0188009016605ac2d3857b080a0364021813508ca01be00480b3007a136c267816b07a6059c186816f024a13dc26c80310b4e15ec01b830f059a469405a8107183d0126021803d001202cc26d84cf02d6012c02483d3024a13dc26c80310b4e15ec01b813f0d8e10c424185db0b260252021c009016600f426d84cf02d60f4c0b3812509ee136401885a70af6012c7c9803708fe271c363843122f2146c04a4037824a02cc0188009006e136c26780af0b4e05aa01bc03d024a02cc0048399006e067418d80af008a09442b780431fd2262415083750302106439b817701f60c2c1dd808c808702cc004813f02760f4c39b4037807a0c3c059800900fe010c01b8249033a0c6c0b582bb09a60b3409280af108e02442dd85d707160cec0c0855b054a0bcc18980ff00e218cc047809300de20f448e88f50bda090a021c07f007a02cc02185d50ba20b1419f82a509a63ff2021c12501660264021819b015d010e04c833b0686010a04cc07f007a025c02182c51ea60f02021c1170085025e05980090041010e18780b31fd2025c03f803d008623f44a480990d7e24e42d9820c813302944a4404381663fa403f8125073200f42028249033a0c6c0988847023a010c10d8191017e1caa04bc125073224d44a5891b11e202f44ac407f824a0e64187807f016e02ac04b809907ae24d44a5891b11e225642ea80bd870a170c14a40b7824a02cc056c19d015d02ae0258125066a)))) (q (q (q (ReplayFast.packedGroup 6 0x13f43c488ad07ba1b4c1e6871f0106087c0c181e18362076a041c0831c11077603581d703b302cc08d41d780d602cc0d341cd8822087c0e641d384520bd47b491d2839b08cc0e981b10e3e3b7c0ad41a78b5205120c6c03d1d15045e2d484a30022005c001800106d608a420981ff0e3e062c0c68f351dbe1dbc04f90a51e46159c21e81cd039602e42d091550cd501ae08b91f700d603c408b81a68357196c72341a7a33600cc20881a705dd066e0cd8ec0835308a40638567013e0f841f1877280733ba401c839b040d00e601c903f0a89069e0a1821f035a05940a48306834714c405b4075839201d208bc11721c1049e71181271c3d04766ff811d1d5d05e671d85691ba9045e078806b134e1b0a07ed0a30eea00cc02c863b082a08a408b8fe706da0a34235857d01fa175a025d0a30da606ac910871321461af4019844d02f201e481581c9051a012c19585891eba135c894404b8066068c71f804b1c85020e1148082809711bc025838e80d701ac09bc03d2401047e2ce8c0c80d743840d3806b023e016401586490e4e190c34786470ec61b4c35e86b101e206a40a6813703ae48946d98407081a3c841f3868713d606d410082030a7a384c85880a30a1e14440e2822514ca124c15b86fa83af016401581d6826f03c40d480590056192439386470da607642369225026e37420ecc0590056191c35e81d783ae087c85880471ca5075e70780a31bb506a602c802b0c8e1b4c35e81a9244a37ec0e88ef70b5637520d4c02b1bfa15a4756406b80b200ac324872701e2140c0d4836103220dac0eb806b08da4342035c59b1d9e01ac13341d789d6411a0d5c44d244a45020d4c059005619243938647035206ac1b584fd06be016401586470da6099c74c92251be506ae3698e89244a37b20d4c0590056192439391ef0b5238642368e2e834f069c92a80590056191c35e821f008e42c490b41a780ce198a0d1c5a30b3a3ada0d0c52d0155067e9328e1a83371674725419981e2466c0c8c0f10d85063e9028bfe830f0c5c3af83ac830b0a448cf4181821239220bec2671c1105be7178ae91c6207f40b7417b83d645f20bccd37082a07f401b416f804a073c7eb8f451a1500de110802b00b634dc0b28c4700f218ec32d803703f20ca43bb81cd1e6a45246d390b682d707ec8e88e2282cb016c015821f0ccd058e2a4904482bf1b4c3e7415d98ae0afc7024157839e34147eb415583ea3f8c688414b803e490a0a3c0e50c75051600f90cc828311c400d80331fce4754159413f8b52314a09ec033002e18ec32b81cf074605fc37980128273167460d41378146379a098c5a116d904be2ce8ebc825b099c75d412783a20392092c1fd02fd01de02f807682472b945ed810b1c21048613a80d6823f166c74d8df503fa37d469b8c02823b074403c40dd8b52037208dc01f1c39041e7238b6317d2041c6eb41198b46305a08bc059006d04461a991e08217073c2a78ebe81e314d41b180f1015504260fe8d36820f005c0fd8208820b103c7f384451e95040e77081f282030f741cd837881f7007c019840f1ade031c7798643073e0e741b3869506b503de1d191eb003a1c2a07ac033081e018c00d81ad088a3f9a079c3e503f6054a078c005230903be1fd8ffe81db0f8c19240e983ea085c0ed408b9f0a022a072cedf1dd2189429880331e5245f414682171eba29b42bd40e3804a0bfa06dc57f132d036603181fd0185031603180c481af009418b40d583f605fa065c0cb0165032620780a50e3e074a021c3b7008501c600f84510c924114222871300e1031e89e922280db074401983a1081e0e3403690a10e150316322919c818707441108f270d9e1b3476f86a91ff642c205fc4410f21002600487fa817b002414140b78012409205ac0091f5d02ce0048f66801b002400640ab801213e2037c9690e0e01ba052c221081e020a039c3e300e5028e0e88096804300cc0e8801f004216c44ec409b874245c48448701080e1d5c82e9128813300cc00f8221081e023a04bc6471dee1af41324095802e3bd480c40938932074a047c06d08cd022e91e8d38810f018c27d86250b12028c8af8407042e0db4367871f03e609741e840858c76020e3b782d88103195c8ca407f80120d7c7be40778c8a342a03ac1f500721bd40874073a27a0c92038c3c3072101161ee804480df018c0af406780120d847bd404f839e42fa025c39b007101260048f7a808b07d4087404187660102021d02305f1010623d8396807b00247b8402787463fd2007c00f0256009a01dc7a11ff2021201bc02b19b500c631280a280433ca41d08ff0801302cc004803b008600840cc8126804300f4010803709c2429c0184037806e00ec0218045007900de01e8021006e3e3409e4021804200dc01e812509ee04e402082310fb6012427083411f0e15ca024c03700821f6c118803d080a010c01d830f024a13dc01885d70ae6022c12480ed01de0b3408b80b5025e04dc75b4041808600ec01e804101660024024816709a601162eb812509ee15ec0224049804200f409c84f709c2035c87b8045859a1014021812500760e6401b8117069e04c416a83770322091c08c8bd08083008401e8139016603b40bc80ef0082055427080d709aa0b340414041824a13dc018857b008100c605980310012) (ReplayFast.packedGroup 6 0xb49294039889e01ba016c1090749002602580f10156002401c8be91bae104402e858909f6087c1b686cf0e3e00b201cc039010e494a01cc3c900ba104401c86cf0e3e494c10f802d83de011484c400989f614b404e80f10032022c02580ab0b1213ec2968059016e1b2c89480091c32085c2038dd31c66113c05e83dd021e07d4016823305d2096205ecf01213102ae05e8067085a444427d852d01562fbc1188bd30442229a05ec0bd070610b420884fb0a5a02ac1188858817b01ac050c4fb0a5a02760048e2a80d713ec29680091db9016627d852d00120372025c0f11f1100b68b5862922bd006600c806b01e20164050802d0096020e2d491f48097012c008801b003e00b40198061000a002c20885a90106074405e82910316059481986bd0e2219a43408207013a44ec1cd80b102520134081c267160d02f6002800b248a02f4064c26718fd02f600290a5115a1af2041c005001631ec0b2812c809700b401980610096028c09c404b80c200cc32386bd005a00140059181134e012a016c03300c20014005802d0036020c5f484a3243a11c478581a88107006c002800b010648a472381d1024602e61338e4a8107006c25181170632067a016c02d17d20184019863f0d1a191c35e86b1227a1c9c002800b021a069c0a6808303a2484c8588ef7036a0ac41938239023e478c238859b07364724790844904f60d34515408384ce3062016c0c9005a0e6c041841100c244f439380050016043425183cb07ba0de40ff40a1817247dc05c80a10022007c000806b003216a40028beb03a22f9408180bd17dd040e5f281030222042a081ca9121d22f5205cc0a1003603c4035801900b2001405c85a9020605942ce91df1d81040e63d8103245902e6050801b01e201ac00c8059000a02e4723922903a2048c72580bd1c55048e20982290582429205cc0a101e201ac00c8059000a002c08b80b903a2099c38e8ddd06ae396a08ec005017a399208cc0050016099c71840b9814203c4035801900b2045c00d801f240e03fc2d080b8814303c4035801900b20184050811d02462ffc6088ba101462fe40128a9900820462091c5a9023b2fa40868beb023a048c0128be517c643a4549412383a2128c03080050c8e192431f86b10d7a1c9c34681b5216207d40918b2f1e3207a41ee814f0b3605b40468b2482472f5c05e8bde823f0c9c030863f0d1a128c5e981e902a216841a58698823b2fac0868bd301b2042e5f1807f17d903f60e884a300c2191c31f8ef71e961ac435e87630d1a16842cd81b5216207140a682fd044e08742b082b10a1e144431a849305010286078806b003201640308005001600ac17886bd014246042d4804b80960afc819922c809717a4025812c819300ac72381d100f2375a050c06b003203c40508058817301ac002800b04ce006474b8e831d9a010416d867b03ca048a050c0830056001404f81d100f2477c6ee409f800a477c72a408380c200ac324872706d606aa02cc08300b224bc002800b013e05240c7409f803603f420a82c30b52492a041c059003e006c008916117ce38ec71c89f503a2062c0418e431e9a3be2041ce291c36010457540598106047c002805923be00ac08e40598056016432386d30cb61d946fd408397ce016401586470d7a05e2025c061005618fc7af86490e4e0bc43ba86bd0452104c085870518de07b4050809f0ace15ac0e589db08721e9c327877d01720f542c3401980d603c400c804b010606148fb801b0b52128c0308005001603240d4c26717dd032601980051e1611c40648b8e830b020c02591f700660e0c2d48184834f103c6d9418589460184002800b04ce44447a54083925e012e019800500160164025801f0036061420881a7010606a40c5816505223d8c10f817c835349140d481a318fd06a600288ad0da61d949164083834e004400f80050016387457682670105069e00d84a3022e0c642d4819f800a002c133918a830b466c0258149803616a407ec0050016099c0c2404b80b200cc002800b0c921c4c393804b134e099c07e8797082205246f240fd882205242818e09005a447424384110066016431f8f5f0c8e1dd40d4404b800a002c0258e390b463aa407e818f84ce3a920c2ce3f1c7227d420a81d2803301ac00c819f031e0ec45fe401980d603c400c819f00c2001400581a70022042c0f183b1040206141cc84071d56080e1338e7a8403001400581ff84ce388a0f1c01103fe0dba0d3c06b01e200640cf81e304020ec412f81a71c3908060f1801b06de098c2d48673016e05942988e8e83c700ac03086490e4e078c1d88201230206148c98ae0830b11ac0c285a9199e1204156420195ce387410a84071b65078e01581e303ff46047d941ed88263e8a0f1cae91c3238ac2758788833f0434005920100920e4a00cc019033e0ec4745401980160434743801900923a8a0f0c1cf004a025a0eec59d172d040e015821f05ba040c85841d79e6647aa091c059024633b4118821f031627020c1c27f1c81059620982c2829300ac02c821f02ca139c0a48f4a80d701ac0eb91f680d7075c035801103ba4844078806b0036075c0ee801f0166000c0008e711bca40f463882eb05ba260473f82ab03e6333c14686cf04ae266479a87411c01056e35e86d303c2056a041c4110006)) (q (ReplayFast.packedGroup 6 0x44f48228727088612aa00cc019026d01ee01e8f6c80f300f471540198222002403d85a901f20174004811700a6050c2288019005e01e401e80bb197a065c80080a9080e02f41ee8217083e3ffc71781f5041608cc1978499045e0ba47fe407996be2cc41da8fc30261006622880630012191c324904500f21ac438483dd1fea0e6c00c83aa822f00f462f40f98b5201f601e8dd280f703e403d85a900ae019470c90e5076a01f47e1920c80f707ec02b83e50b52045c22890451fe601ec384411787ca07ec02b8c5f21ca1b940af8c6881f303e402b83e5027e11447f987030e4216a46e9879b04290446078919b01e20a3c0788053021e00240c68111006631e408b82730305045e2d4845116c202ec06f839b238a3eb465f84072001037e8638d110252072406f912d0691044e779873d20890446019811118ee0c0c71c4111806631e4181818323ad043e92b8dd480e301d45bf403788a201c401b410b8066058a070c03d1bdd01e603186490c863bcc82286470e1219d40fc83e107be1ac47fa80df01c212540b98697030d014e03c80530166007c0b041098eca0294367410780c207ec1a3821881d313f41af817c80f302cc03c403b839e00cc139865f0ec2462401d829107d6130c22a915281bb00cc20781d71a1502fe02f8b0103c238e2027c3a3009d02de1d181cf0066341c0e1826d0cb21af2055c1cf03f640640ab86ab042e3ba47e6840723d501e603c805301e2022c8cd8061015637940238e1c815703c4045805300f202748cd40a78806084c445409d80c200cc2f486470ed6027417780471c9207f48da80a70b5e0bea023c0330c8e1b7c3698047012e13b40dd81af0325029e03086490e4e191c3b586d307c614340fe91b521c640e478c8a6b14d20bec1808409073e127c84d409d8066018431d84fb05de3cac0528087033501d632487091de601d477b407d9ba22d740b58cba80f301e401e80531ed901e601e807880f73cbc32581bc80f3014c715405b81e238e2029c5a901660514078808b24a6017c01c913d0e4e016c1af84fd2092014c0d383dd0f12099c579807f024a396a02dd04900be00cc32386d3227a1c9c2518f4b00a6069c2d08059080e0f747118e2700b614c43128e210af607f47ac405d807a386202cc4a300b1016e7e680e9021d016601980371e420d9c05f4045834e377201cc03d1db900de019913d1e961cec3848447070a3fd2015c0f1209100660aa8ffe801300ac00c808b0012033401b801b03ba2e4201bc02b01e200640458009019a033c01b8be91726301c5d18273005e0a445ec8fa90c8e1ac436f826b1876334a01bd0e1005700640458009006e00ac01c801b019a43f46314039808a16a400d801f000603340678d1b007207441ab807f1b41011600d85a9053500ae01b802b01e200640458009019e011402c805b043e191c35e90b119c201ec72340599bf2017404e8dd6808b00dc2d4802b008a016c10f86470d7a42c490d403781e200640458009019a001401b801f00360164638925b076231cc06e838880b3004400d801f019a033c2d48c5d18c22a9461483b10f12016452f403781e200640458009006e01f403c80a700ba37e2053c07d0056001400586470d7a3fbc345817c80fb00ac0028e3905e21b4c6eb92250e3a392201bc0f10032022c00485a9014e043401580050016191c369807d244a02ac1d882670e3a444401b40ab8342388203ec10d00fa0ec46e8409d805603340ae4045808a376203ec0cf1ba637546578471223900e665d8c5d1c3e0c141594009801200e404e91f4807302cc03e801b003e002407880190116027405b8039015502de04e80b700f9037610f88ad02b500e606e8c71007239c206ec017003e42ca05bc01f1bc902ae04e807d003e00f4736408380fe2c1203ec00900fa020a025c0330606018c2d4913d0c8e001c39387090d621974025407d80fa02aa018cea31d5200c475240aba482002204ec5a90011021606983e502c501f60048079843e016c01584e704d208da039c0070cba19243b683e9040a151c779807d04ea079a025c1fb07ca12ac368807d1fe642f425d827504e205c4246869b08b90026078801901160024059804a807305dc10f80010822073424c80390f1d01661ee84711e0d012e00d8017003e00045f18e1b16ba31740bb803d1c3210446e88305039a12640b4803982ce0b5c0c4402d8a6218943c286408013044c01680090032022c01c8e4703a200ac0258f131bae087c10490b103ea1af435a86b90e4a1aa477381f305ae190424c8f19020e39341ee90ad2172318a025ce4703a200ac73b90b10d7a1ad435c87250d523b9c6eb81f305ae3934856804b020e1e3c631404b893221e47254039807201160e8802b00f2494a01cc009243500b600480f117ce38ec0e8802b00f23752004c0450a62002402580190bd200b45128a2717a62fb45f880b717d200e45f1402d801201cc004802c808b002402580f1008a0e0c888805917de2f4c5f6822103fa1b540ab83dd07c62a4c3c48be280b30164039c1811bad016602c8037821200dc72d40599cee01740198ddd1bb601cc6e884fd01090116004804b008a2fbc5f28bd317da08840fe822d0d9a1aa47eb87ff15250116025800901e239dc01e8e2f2222374c36a816f07ba0f8c3c48e18805b) (ReplayFast.packedGroup 6 0x18c0148067006216740388e7c80cf36040388aba80a3001c00c8420808b027491f40198b52001a00ac013000e16a400a83b11ed900562d48f6d0b3a2e8473e4007808a06640098009000e00bc00a8067003239346eb83ed00c6006c13f806900e6475c0fe8aed16c61fb47244019805e03fc03081431bae034400c8f83076e039c02890c7039202545b14067802a00240098199008a001c017811b00ce022c06680851c9a375c1f68e1d16c60f1c031827f022601cc5764067813a3872021cb2d154e0edc8f24015808a00541d88e2a802b011470e8013008a38ac0508392800f001468c9229009e050c069801b002a00cc00386a900ce3874726827f215a035c0e48aed00860342033c04f2452006c00a809d1a310056914801b1a3238ac1d88e1d1c9a09fc00a845b01ae2d8c57683b501bd0176207907302020e32022c19900260014005805d0066011492980630102022c0668c37003613a420780668103018c238803300d7001400584a31e16019e2cd8066808b01740cc801324a200cc002800b0946011490e801b0b3606b4207806784ce398a022c033000a002c133804480bb004c02983b11db9014e08690cc808b013c9278ba9003619243938044809f01848dc404b80be011a01bc221081e08f2018ccd30442040a014c011039e425c0198121130e191c31d82170d7a3ba4794828d1276339a00ecaa70036191c358901b0105006657684fd06be02e4110815703fa01fc724401381660064009801f247e16a400cc0130296005c00f800900a603ec3c540138012014c00c801d005200c400985a91bca03ec01b8b708027073c012805301e2004c2d4803b039e009401e8def0746012c5a9806707ba1d8485e826d0e0202040fb40138b5237e401e8e87074600dc5bc8067016e0f7400981eb224900c62d49210805300640188e1d01e20c5470d805d1ba2018c0bf802904f901260ca90191c46168435580e51c4d00a6031817f227a261c0fa8727042e08840148e228063007400c8053001203c4018807915da375c71c8049009e3922024c1cf01ba392c05580a68063014c018802500560124013806480cf073c0128177217202240fa80b10f3e3f5a013c0630746001c3c884410dfe009a032c00901f62d3c025c0570279012603e806300d605fc0fe803d1c5d00de02a80d48063019401887f500c600cc89e85a1020a03b457b8af3010e2bc2018c05302862b7c5748067089e2bd200ec01901e2007405280311ce231c46f28af904e6012a018c0f1006e4844018804904e603dc3b083c501ad01260e7803318ae00ee0318096806331dc6fc8a7b14f209cc07b82551a0e101c01d8221006100de00480f12422073c01b80c104e648cc06b86b100c61c1c6f783610092381c2a48968818303c4004803718ae018c0f04037839e009463b8df91d0e09cc919836104aa1aac7548edf1a1600dc75240a5803a00640788aed1c72375c0318c6300e7073c012802380463bda00ec5a9003900de21481b904ce145c894401d8032007401b8ae7004a073c62e8dd100c6191c35890ad1c49012e03180d6806f03c4147401d8032012c00e85a9006e042c037c1cf18a6114407b80270b42103c3808de101ca377201bc0330fea018c01b8aa4803b16a4078810f006631842288065039e0e8c00e8fb10d6a05ec003406581e22c0a025c019009601942d480630012014c0a1807306c230dc2288067004a073c8108647000e1af400e8d0b073606e40248e5a80cf17a45058a0900ce2bc4037813280e7018c574832301ad01962d4804b0032374c1b08adf18a6073c22880491bb60f8c4b18fb480970064078810f0b5200240788e2915d631841b08025039e11440248e3d03fa3f5c7d886ab07363b7c0dc8d0b1c7d00660048053003200f40cc804b11b6018c06080f31cda00cc0398b710176045c32983dd03ea054c73d80651fda333a039c053003200f402580f31cda03040cc88db03aa034c0a1803300c617a42d1863b00e639fc0528e79010e39ea079c5a90183012c1434065832e0cba025c1990012014c00c80f900ca03040798143009600cc03180970b3a07245c0811722ce3442079c0c100f60192060c5a900cb03e40cc800900a600640888065014f03ec5b140658012014c01e8e2b001a03c403281fb01e60f940538e4b010e393c0608cc109060aa423a829911cd030600684f5032e03043604111833203e40888018822f05dc828411180c6014c0048039006602f489e80ed0b42166c0828e5d022203ee0bb80fa82232db40438b688183162406040fb896a06740b34075889242d200cc111003200cc03a88db00c603ec70e8c71001a13c42d186470c76029473f86b11cf6406c0438e7881f7434403ac053022200640428009028603e4085807500e3018c019913d0c8e025c2ce87090d620724640827320363bcc0fa80711a221bd47ff40718066285c5be80fb00e101d6085800d09e2318c03180330c76029472580231de601d4924410b80c616a4019913d0b420414076803718ce31b40438c6881f349541774085806603e408580851bca0c0c63840858066050c0258057010a315a085ce1d1bae318c1f281fb034a393207cc5a900ae00cc07c8dd103f644f432381750e4e1b4c10b822103e2388c16b802d241903e602b83e5021602f61f280570066))) (q (q (ReplayFast.packedGroup 6 0x1b743568ee704e6018415f803301c2018401240058016167400c800d03a2002c007802318720b7402f80050c1a07f438e8c7c804700340e8800b24661ab477380270016003c0788cd9019e022c3b28022804f002c0e892330d5e1b743568ee70d6209cc006800f00c6191c06b8033004a022c1fc80cf17422aec8748cce804b0b742cc8192801b0034005859d0033003c705400d801616740e89097001e03c40318ea68017002c0078dd6801700640078007001203c40058003002e004408d8e391c8e2d8c57680291c9603640618e4903ea03ba005c00f000e391c00c80050016003400780f1005e38e406280b880470014005818e8033003c0ec800f003202cc70e4019801e00340038e4701e238e46eb806303a2006401780990742392c86081471c9d00860598c70803b02cc738401581663792006c00f000e03c400a8033001a391c68c8e3924520744030801b0045003600a8007001e391c0598e1d074203c40e88383003a07941de88650019007671c8e471bae02cc70e80991c960e0c72680210b2e0a34727862505a2174a00ac00f000e002400a80191bae00740148e4a803b48a400d80d31a3201840a18e47000a156c06280d90186009472481f503f62bb42968b63017646fc1ac860f21d500660078078802b016c007c5a9003a0064238802f03220054002800b000e00240158031006e006c007803904ce37745798063004e05048674039803a001c00a8191003200ac0188471006e003c00d81d10012103c07a8feb047a2b7c02b8217169e3bec05d837a806f0744238800500160a6c01b8267234100c668d8dd901ea027a015c019003a064400a802f00c211c40354019803a00bc0c88015021a00140058019005604642d081ff023a099c020807f1bba2bcc17f8e5a805700540c8801d00320024015808b019a00c400d81d1005e03fc08680070ab603142d08dd31bc2374401f804100fe04ac0f2813b0b1a036c6ed4031821a0014005829b18ba099c03f91a101b23682015c5a1094601840178005001600ac0188119023a099c0208ddd008600445794031821a0802015c02f021a168407e80110056166c76e8e67008201fc024803e8057001438e8dd101b2388200cc01d005e064400a810d000e006400d8dd91c3e38b4031863b1dbe027c0178d0b0442073c0e38aef0082396200cc10d1a3637647168e1f013e128c030802f000a00ac68580770d7a1ae400880190e4a3b9c78c8f2707ba07d41c08fc5011a03ac554402b8b3608842518005039e00ac0d881db0da61c9478c83dd1f8a2c42015c061005e3c848e883dd03fa3f1403f8b0c803b16a40c88015000a002c0038009009e007401580310116108c92780cf01ea099c6634031806607440278091094600c400d864701fa3bdc1c385a10d621af413c8043036a484c11c8327053a08ac36d86e680632ea4018819e805700cc08692071c3e006c89e87130e4e017404f401d832200540038009003a014c2cd85a1005638cc01c808b249e0dc4067804100fe2ad40718cc48073006c02784a30072010c0128005008e00a403f8af300930364578404780360ecc7e2804103720f74732822101b2041c72f90d516d9010e0e886470c863d2c35886bd0d1e101c0da90b1042e07a47a080ae8073013c0028039004a00fe56f80411bc100e625186431e423d2c39c83dd080e0e041a2839880572ea40cf807f01b243b2014c00523bd0076027810d240e006c70f85a1003a00940148cd519de010455e40299c5a2bbc1648e58803b043470f8541094600143218f211e961ce41ee840707021124223846b003a0e6466a401d9c5a436472c40158b52005200cc017170900560598145005600a400a859b1c4a006401780630b3618ec7748ce3007a38ca00ac0290056006400480910b7a29946e8807d08e2007400a91c7139e00fc5a7808b18a60f7408b8ade8053001c90d401981660062013c055079d006601c8007001200ac013801d0032374465d8b5d0052006c008800d18ba2b9c09a911b218d00c6019919d1eca069a014c0630066001c0048031011603ec62e80f5005100c601980fd005318ec2d081271c4d006601381d1005600e4019800900da0054045801900c6168436b8ee91dbe465c909846b051a3fa466380e51995006601c802b002a022c013801d001232bc5a7801915be01940374015803e005200ec1d1003a01246e8401d803a494a013c02b007200cc0038dd91986387c031801f00b2022c00e8b650052009c57740298012065c0038e1f003e003405d80a9042e268488d8d10803b007c05e4019832e007c01980bb200202a42038217011d0056030805880271c44392805c800f001c0cc80130012005400e801700360044014801900a200c404580cf019a010a018c59d0062068c7604045800a002c0644031800a0422014c01d0036007c00380130032379401482af18e100a600f801b248a00140058ec50405007600a8033000e0664009800900620064022808b019e03340238063005244f400e87130e4e1e2402e83dd02b2101c0338cd3042e02b2033c0050016099c08a4047808a00cc7728cb50522197c0e481cf15c61e241db83dd1a222d4c02b80c701d101160198061227a1c4c393805d008e03a2018c015000e066400980050016002400c80450116033c066808500a2) (ReplayFast.packedGroup 4 0x33491b40038b3a02cc73e400181160014008801b002e007c005800f000e00240008021002a007401e80b315f2333c5b8813501760ee402640018842004400d801f000600042ce85a3003a4914022801900261b4c3b240199926006200ec29120661ae435d8ee70dba13b40d98192803331cc5538c710082320a002c005001b002c0078007025d0016011800f01e237e4078800f00460094743801918ee003466c800503a200240138b01026a007473883a10052065c0ef90c3133100a6011800f01e2002c0128e870096022a00ec3650039009e078800f00460094743800d19b2006463b81d1000e00d41d381e5017e022c06583bd10ca02d2012c0050079008e0118033000a002c007807a80470064002800b001e008c62b8025004e022c0598de5232201b470483a103a2039404d86ab0e020f940db837300ea2d4a013c06101450096070802383a200ea00cc0f1001e002c923800b000a003400780090032022c011802500660382012c009001e002c00680050032022c2d181d12466008c65a81970d563b7c774865f21620a3410b8e0d06fa24ec6f7402383a248cc35786dd0d621c942d1827300c60afc0118217037e088413582d7004a3f947fe840701250096674802d19c9008e3568ee70d563b7c0e0826903e500660e892330d5e)) (q (ReplayFast.packedGroup 1 0x2002c00305cd00064e980010009000e2d48002800b385491c40038b3a2fd46e08d8700030034078800f0016491c002801b003e002c00780010006) (ReplayFast.packedGroup 0 0x50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28344 : (runProg 6 (evenMask 217) (s28344,get4 s28344 0) p28344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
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
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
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
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h82 h83 h85 h89 h105 h110 h111 h115 h122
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s28344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4110,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z5592,Z1108,Z1108⟩,⟨(R (R Z1974 u104 104) u110 110),Z7141,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z3153 u121 121),(R (R Z7664 u85 85) u122 122),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z288,Z4318,Z288,Z288⟩,⟨Z1330,(R (R Z6643 u105 105) u122 122),Z1330,Z1330⟩,⟨Z2235,(R (R Z7275 u105 105) u122 122),Z2235,Z2235⟩,⟨Z3428,(R Z7753 u105 105),Z3428,Z3428⟩⟩,⟨⟨Z518,Z4536,Z518,Z518⟩,⟨(R u32 Z1532 32),(R Z6856 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2574 u82 82) u122 122),(R Z7410 u82 82),(R (R Z2574 u82 82) u122 122),(R (R Z2574 u82 82) u122 122)⟩,Z3633⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4913,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1763 u66 66),(R (R Z7019 u105 105) u122 122),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2862,(R (R Z7543 u82 82) u122 122),Z2862,Z2862⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4170,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,(R Z6113 u82 82),Z1161,Z1161⟩,⟨(R u111 Z2018 111),Z7168,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z3235 u47 47),(R Z7692 u89 89),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z326,Z4382,Z326,Z326⟩,⟨Z1396,Z6747,Z1396,Z1396⟩,⟨Z2312,(R (R Z7321 u83 83) u89 89),Z2312,Z2312⟩,⟨Z3463,Z7796,Z3463,Z3463⟩⟩,⟨⟨(R Z559 u67 67),Z4594,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1574 32),Z6896,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2675 u115 115),(R (R Z7441 u89 89) u122 122),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3665⟩,⟨⟨(R u111 Z768 111),Z5059,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1821,Z7060,Z1821,Z1821⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R (R Z7575 u83 83) u85 85) u122 122),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z3881⟩⟩,⟨⟨⟨Z165,Z4218,Z165,Z165⟩,⟨(R u32 Z1212 32),(R Z6237 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u57 Z2086 57),(R (R Z7208 u82 82) u105 105),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,(R (R Z7709 u89 89) u122 122),Z3322,Z3322⟩⟩,⟨⟨(R Z400 u80 80),Z4434,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1440 96),Z6777,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2352 48),(R (R Z7346 u89 89) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3508,(R (R Z7827 u105 105) u122 122),Z3508,Z3508⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4666,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 Z1606 96),(R Z6950 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3715⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5194,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1871,(R (R Z7092 u82 82) u122 122),Z1871,Z1871⟩,⟨Z3006,(R (R (R Z7615 u83 83) u105 105) u122 122),Z3006,Z3006⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4272,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1250,(R Z6433 u83 83),Z1250,Z1250⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R Z7240 u89 89),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3378,(R Z7726 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R Z484 u9 9),Z4482,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1485,(R Z6819 u85 85),Z1485,Z1485⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7377 u105 105),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3564⟩,⟨⟨Z657,Z4734,Z657,Z657⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6984 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2797,(R (R Z7518 u82 82) u89 89),Z2797,Z2797⟩,Z3794⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5226,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1929,(R (R Z7115 u85 85) u122 122),Z1929,Z1929⟩,⟨(R (R (R Z3099 u108 108) u122 122) u128 128),(R (R Z7641 u85 85) u89 89),(R (R (R Z3099 u108 108) u122 122) u128 128),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R Z5985 u89 89),Z1121,Z1121⟩,⟨Z1978,Z7147,Z1978,Z1978⟩,⟨Z3181,(R (R Z7669 u85 85) u105 105),Z3181,Z3181⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4334,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z6729,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2248 48),Z7288,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3437,Z7771,Z3437,Z3437⟩⟩,⟨⟨Z531,Z4550,Z531,Z531⟩,⟨(R u96 Z1546 96),(R (R Z6866 u105 105) u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2647,(R Z7421 u83 83),Z2647,Z2647⟩,Z3641⟩,⟨⟨Z724,Z4919,Z724,Z724⟩,⟨Z1774,Z7030,Z1774,Z1774⟩,⟨Z2867,(R (R Z7550 u82 82) u105 105),Z2867,Z2867⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4192,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z6129,Z1167,Z1167⟩,⟨Z2022,(R Z7177 u89 89),Z2022,Z2022⟩,⟨(R u111 Z3251 111),(R Z7697 u89 89),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4394,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1410 u83 83) u89 89),Z6758,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z2316 u47 47),(R Z7328 u83 83),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3488,(R Z7801 u105 105),Z3488,Z3488⟩⟩,⟨⟨Z565,Z4618,Z565,Z565⟩,⟨(R u32 Z1578 32),(R Z6903 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2679 u115 115),(R Z7446 u105 105),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5065,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,(R Z7071 u89 89),Z1834,Z1834⟩,⟨(R u57 (R u49 Z2913 49) 57),(R (R (R Z7581 u83 83) u89 89) u105 105),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,Z3885⟩⟩,⟨⟨⟨Z187,Z4230,Z187,Z187⟩,⟨(R u32 Z1219 32),Z6285,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R Z7217 u83 83),Z2136,Z2136⟩,⟨Z3327,(R (R Z7713 u89 89) u105 105),Z3327,Z3327⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4444,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1450 96),(R Z6796 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2362 48),(R (R Z7350 u89 89) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3514,(R Z7832 u105 105),Z3514,Z3514⟩⟩,⟨⟨Z634,Z4682,Z634,Z634⟩,⟨(R u32 Z1634 32),(R Z6966 u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2762,(R (R Z7499 u82 82) u83 83),Z2762,Z2762⟩,Z3733⟩,⟨⟨Z989,Z5202,Z989,Z989⟩,⟨Z1886,(R (R Z7100 u83 83) u105 105),Z1886,Z1886⟩,⟨Z3031,(R (R Z7627 u83 83) u122 122),Z3031,Z3031⟩,Z4026⟩⟩,⟨⟨⟨Z255,Z4280,Z255,Z255⟩,⟨(R u57 Z1267 57),(R (R Z6505 u89 89) u105 105),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7244 u89 89),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3388,(R (R Z7731 u89 89) u122 122),Z3388,Z3388⟩⟩,⟨⟨Z491,Z4494,Z491,Z491⟩,⟨Z1508,(R Z6830 u89 89),Z1508,Z1508⟩,⟨(R u48 Z2467 48),(R Z7381 u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3578⟩,⟨⟨(R Z669 u69 69),Z4751,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1725,(R Z6988 u89 89),Z1725,Z1725⟩,⟨(R Z2812 u51 51),(R (R Z7524 u82 82) u105 105),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3813⟩,⟨⟨Z1044,Z5237,Z1044,Z1044⟩,⟨Z1934,(R (R Z7121 u89 89) u105 105),Z1934,Z1934⟩,⟨Z3105,(R Z7647 u85 85),Z3105,Z3105⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z6045 u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1990,(R Z7152 u105 105),Z1990,Z1990⟩,⟨(R (R (R Z3205 u110 110) u122 122) u128 128),(R Z7674 u85 85),(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨Z300,Z4346,Z300,Z300⟩,⟨Z1374,(R Z6736 u85 85),Z1374,Z1374⟩,⟨(R u48 Z2255 48),(R Z7296 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3447,(R (R Z7779 u105 105) u122 122),Z3447,Z3447⟩⟩,⟨⟨Z537,Z4562,Z537,Z537⟩,⟨(R u96 Z1556 96),(R Z6871 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7427 u85 85) u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3649⟩,⟨⟨(R Z747 u47 47),Z4923,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7042 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7557 u82 82),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4200,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z6145,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),(R Z7185 u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7701 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z353,Z4410,Z353,Z353⟩,⟨(R u32 Z1414 32),(R Z6766 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u111 Z2335 111),(R Z7334 u85 85),(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3495,(R Z7809 u122 122),Z3495,Z3495⟩⟩,⟨⟨Z590,Z4634,Z590,Z590⟩,⟨(R u32 Z1582 32),(R Z6921 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2718 113),Z7459,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3684⟩,⟨⟨Z895,Z5069,Z895,Z895⟩,⟨Z1847,(R (R Z7083 u82 82) u85 85),Z1847,Z1847⟩,⟨(R u57 Z2956 57),(R (R Z7586 u83 83) u89 89),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3978⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4246,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),(R Z6361 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2145,(R Z7225 u83 83),Z2145,Z2145⟩,⟨Z3337,(R (R Z7717 u89 89) u105 105),Z3337,Z3337⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4458,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u96 Z1457 96),(R (R Z6803 u82 82) u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7359 u122 122),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3521,(R Z7849 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R Z644 u9 9),Z4706,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1643 96),(R Z6973 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2780,(R (R Z7508 u82 82) u85 85),Z2780,Z2780⟩,Z3758⟩,⟨⟨Z993,Z5213,Z993,Z993⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7105 u83 83),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7633 u85 85) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4052⟩⟩,⟨⟨⟨Z261,Z4290,Z261,Z261⟩,⟨Z1312,(R Z6525 u89 89),Z1312,Z1312⟩,⟨Z2204,(R Z7250 u105 105),Z2204,Z2204⟩,⟨Z3397,(R Z7741 u105 105),Z3397,Z3397⟩⟩,⟨⟨Z501,Z4506,Z501,Z501⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6834 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2509 113),(R Z7392 u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩,⟨⟨Z694,Z4770,Z694,Z694⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6994 u105 105),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2822,(R Z7533 u82 82),Z2822,Z2822⟩,Z3821⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5259,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1943,(R (R Z7125 u89 89) u122 122),Z1943,Z1943⟩,⟨(R u57 Z3117 57),(R Z7655 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4154,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1149,Z6081,Z1149,Z1149⟩,⟨(R Z2002 u47 47),Z7159,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z7688 u89 89),(R (R (R Z3210 u110 110) u122 122) u128 128),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨Z320,Z4366,Z320,Z320⟩,⟨Z1380,(R Z6741 u105 105),Z1380,Z1380⟩,⟨Z2295,(R (R Z7309 u82 82) u89 89),Z2295,Z2295⟩,⟨Z3456,Z7787,Z3456,Z3456⟩⟩,⟨⟨Z542,Z4578,Z542,Z542⟩,⟨(R u96 Z1560 96),(R Z6887 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2670,(R (R Z7437 u89 89) u105 105),Z2670,Z2670⟩,Z3658⟩,⟨⟨(R u111 Z763 111),Z4979,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7054 u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R (R Z7564 u82 82) u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z3876⟩⟩,⟨⟨⟨Z159,Z4210,Z159,Z159⟩,⟨(R u32 Z1203 32),(R Z6181 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),(R Z7195 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3317,(R (R Z7705 u89 89) u105 105),Z3317,Z3317⟩⟩,⟨⟨Z379,Z4424,Z379,Z379⟩,⟨(R u32 Z1424 32),Z6771,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z7341 u85 85),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3501,Z7817,Z3501,Z3501⟩⟩,⟨⟨Z605,Z4650,Z605,Z605⟩,⟨(R u96 Z1602 96),(R Z6934 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2748,(R (R Z7471 u105 105) u122 122),Z2748,Z2748⟩,Z3703⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5095,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7088 u82 82) u105 105),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2965,(R (R Z7598 u83 83) u105 105),Z2965,Z2965⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4264,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1242 96),(R (R Z6389 u82 82) u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2155,(R Z7234 u85 85),Z2155,Z2155⟩,⟨Z3357,(R Z7721 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z475,Z4470,Z475,Z475⟩,⟨Z1474,(R Z6814 u83 83),Z1474,Z1474⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7370 u105 105),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3533⟩,⟨⟨Z650,Z4722,Z650,Z650⟩,⟨(R u96 Z1649 96),(R Z6980 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2785,(R (R Z7514 u82 82) u89 89),Z2785,Z2785⟩,Z3762⟩,⟨⟨Z1014,Z5217,Z1014,Z1014⟩,⟨(R Z1922 u69 69),(R (R Z7111 u85 85) u105 105),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3075,(R (R Z7637 u85 85) u89 89),Z3075,Z3075⟩,Z4060⟩⟩,⟨⟨⟨Z268,Z4306,Z268,Z268⟩,⟨Z1321,(R Z6601 u105 105),Z1321,Z1321⟩,⟨(R Z2214 u47 47),(R Z7269 u122 122),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3420,(R Z7749 u105 105),Z3420,Z3420⟩⟩,⟨⟨(R Z509 u66 66),Z4522,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1522 32),(R Z6841 u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z7397,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,Z3618⟩,⟨⟨Z703,Z4906,Z703,Z703⟩,⟨Z1750,(R Z7009 u105 105),Z1750,Z1750⟩,⟨(R Z2838 u115 115),(R Z7537 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3826⟩,⟨⟨Z1100,Z5385,Z1100,Z1100⟩,⟨Z1960,(R Z7130 u105 105),Z1960,Z1960⟩,⟨Z3135,(R (R Z7660 u85 85) u105 105),Z3135,Z3135⟩,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1113,Z5800,Z1113,Z1113⟩,⟨(R Z1975 u110 110),(R Z7142 u122 122),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3156 u121 121),(R Z7665 u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z289,Z4322,Z289,Z289⟩,⟨Z1333,Z6697,Z1333,Z1333⟩,⟨(R (R Z2239 u105 105) u108 108),(R Z7276 u105 105),(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,⟨Z3432,Z7755,Z3432,Z3432⟩⟩,⟨⟨Z519,Z4538,Z519,Z519⟩,⟨(R u32 Z1533 32),(R Z6860 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2628,(R (R Z7412 u83 83) u89 89),Z2628,Z2628⟩,Z3635⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4915,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1765,(R Z7020 u105 105),Z1765,Z1765⟩,⟨Z2864,(R Z7545 u82 82),Z2864,Z2864⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4182,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1164,(R Z6115 u82 82),Z1164,Z1164⟩,⟨Z2019,Z7169,Z2019,Z2019⟩,⟨(R Z3236 u47 47),(R Z7693 u89 89),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z334,Z4386,Z334,Z334⟩,⟨Z1405,(R Z6750 u82 82),Z1405,Z1405⟩,⟨Z2313,(R Z7323 u83 83),Z2313,Z2313⟩,⟨Z3464,(R Z7798 u105 105),Z3464,Z3464⟩⟩,⟨⟨(R Z560 u67 67),Z4598,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1575 32),Z6897,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2676 u115 115),(R Z7442 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3666⟩,⟨⟨(R u111 Z769 111),Z5060,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨Z1822,(R Z7061 u105 105),Z1822,Z1822⟩,⟨(R u57 (R u49 Z2908 49) 57),(R (R Z7578 u83 83) u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩,Z3882⟩⟩,⟨⟨⟨Z184,Z4222,Z184,Z184⟩,⟨(R u32 Z1215 32),(R Z6241 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u57 Z2089 57),(R Z7211 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,(R Z7710 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4436,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1444 96),Z6778,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2359 48),(R Z7347 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3509,(R Z7828 u105 105),Z3509,Z3509⟩⟩,⟨⟨Z618,Z4670,Z618,Z618⟩,⟨(R u96 Z1607 96),(R Z6954 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7491 u82 82) u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3716⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5197,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1873,(R (R Z7096 u83 83) u89 89),Z1873,Z1873⟩,⟨Z3009,(R (R Z7616 u83 83) u105 105),Z3009,Z3009⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4274,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1255,(R (R Z6449 u85 85) u89 89),Z1255,Z1255⟩,⟨(R (R (R Z2184 u105 105) u108 108) u110 110),(R (R Z7241 u89 89) u105 105),(R (R (R Z2184 u105 105) u108 108) u110 110),(R (R (R Z2184 u105 105) u108 108) u110 110)⟩,⟨Z3380,(R (R Z7727 u89 89) u122 122),Z3380,Z3380⟩⟩,⟨⟨Z486,Z4486,Z486,Z486⟩,⟨Z1486,(R (R Z6822 u85 85) u105 105),Z1486,Z1486⟩,⟨(R u111 Z2453 111),(R Z7378 u105 105),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3566⟩,⟨⟨Z660,Z4736,Z660,Z660⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6985 u89 89) u105 105),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2807,(R (R (R Z7519 u82 82) u89 89) u122 122),Z2807,Z2807⟩,Z3799⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5233,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1930,(R Z7118 u89 89),Z1930,Z1930⟩,⟨(R (R (R Z3101 u108 108) u122 122) u128 128),(R (R Z7642 u85 85) u89 89),(R (R (R Z3101 u108 108) u122 122) u128 128),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,(R Z5987 u89 89),Z1137,Z1137⟩,⟨Z1980,Z7148,Z1980,Z1980⟩,⟨Z3182,(R (R (R Z7670 u85 85) u105 105) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4336,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z6732,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2249 48),(R Z7290 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3439,(R Z7773 u122 122),Z3439,Z3439⟩⟩,⟨⟨(R Z533 u9 9),Z4554,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1547 96),(R Z6867 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2648,(R Z7422 u83 83),Z2648,Z2648⟩,Z3642⟩,⟨⟨Z735,Z4920,Z735,Z735⟩,⟨Z1783,Z7032,Z1783,Z1783⟩,⟨Z2873,(R (R Z7551 u82 82) u105 105),Z2873,Z2873⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4194,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1172,Z6131,Z1172,Z1172⟩,⟨(R u111 Z2023 111),Z7178,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3252,(R (R Z7698 u89 89) u105 105),Z3252,Z3252⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4398,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1411 u83 83),(R Z6761 u122 122),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R Z2317 u47 47),(R (R Z7329 u83 83) u122 122),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3489,(R Z7802 u105 105),Z3489,Z3489⟩⟩,⟨⟨Z567,Z4622,Z567,Z567⟩,⟨(R u32 Z1579 32),(R Z6906 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2708 113),Z7452,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5066,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1840,(R Z7075 u105 105),Z1840,Z1840⟩,⟨(R u57 Z2949 57),(R (R Z7582 u83 83) u89 89),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4234,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),(R Z6293 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2138,(R (R Z7220 u83 83) u105 105),Z2138,Z2138⟩,⟨Z3328,(R (R Z7714 u89 89) u105 105),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z434 65),Z4446,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1451 96),(R Z6797 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2363 48),(R Z7351 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3515,(R Z7837 u122 122),Z3515,Z3515⟩⟩,⟨⟨(R Z639 u9 9),Z4686,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1637 32),(R Z6967 u83 83),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2771,(R (R (R Z7501 u82 82) u85 85) u89 89),Z2771,Z2771⟩,Z3735⟩,⟨⟨Z990,Z5203,Z990,Z990⟩,⟨(R Z1893 u33 33),(R Z7101 u83 83),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z3032,(R Z7628 u83 83),Z3032,Z3032⟩,Z4034⟩⟩,⟨⟨⟨Z256,Z4282,Z256,Z256⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6507 u89 89) u105 105),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2189,(R (R Z7245 u89 89) u122 122),Z2189,Z2189⟩,⟨Z3392,(R Z7732 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z492,Z4496,Z492,Z492⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6831 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2469 48),(R Z7382 u105 105),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3589⟩,⟨⟨(R Z670 u69 69),Z4762,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1727,(R (R Z6989 u89 89) u122 122),Z1727,Z1727⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7525 u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3816⟩,⟨⟨Z1045,Z5239,Z1045,Z1045⟩,⟨Z1936,(R Z7122 u89 89),Z1936,Z1936⟩,⟨Z3108,(R (R Z7649 u85 85) u122 122),Z3108,Z3108⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4138,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z6065,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1993,(R Z7154 u105 105),Z1993,Z1993⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R Z7675 u85 85) u122 122),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z308,Z4350,Z308,Z308⟩,⟨Z1375,(R Z6737 u89 89),Z1375,Z1375⟩,⟨(R u48 Z2259 48),(R Z7300 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3451,(R Z7780 u105 105),Z3451,Z3451⟩⟩,⟨⟨(R Z538 u9 9),Z4564,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1557 96),Z6872,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7429 u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3651⟩,⟨⟨(R Z748 u47 47),Z4924,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R Z1812 u115 115),(R Z7046 u105 105),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7561 u82 82) u122 122),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4202,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1198 u85 85),Z6153,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),Z7186,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7702 u89 89) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z374,Z4414,Z374,Z374⟩,⟨(R u32 Z1418 32),(R Z6767 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u111 Z2336 111),(R Z7335 u85 85),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3496,(R Z7812 u122 122),Z3496,Z3496⟩⟩,⟨⟨Z591,Z4638,Z591,Z591⟩,⟨(R u96 Z1599 96),Z6924,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2719 113),Z7460,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3697⟩,⟨⟨Z900,Z5070,Z900,Z900⟩,⟨Z1848,(R (R Z7084 u82 82) u89 89),Z1848,Z1848⟩,⟨Z2958,(R (R Z7587 u83 83) u89 89),Z2958,Z2958⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4250,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1236 96),(R Z6365 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2146,(R (R Z7227 u85 85) u89 89),Z2146,Z2146⟩,⟨Z3339,(R Z7718 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨(R u96 Z1458 96),(R (R Z6807 u83 83) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7363 u105 105),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3524,(R Z7852 u122 122),Z3524,Z3524⟩⟩,⟨⟨Z645,Z4710,Z645,Z645⟩,⟨(R u96 Z1644 96),(R (R Z6975 u85 85) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2781,(R (R (R Z7509 u82 82) u85 85) u122 122),Z2781,Z2781⟩,Z3759⟩,⟨⟨Z999,Z5214,Z999,Z999⟩,⟨Z1899,(R (R Z7107 u85 85) u89 89),Z1899,Z1899⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7634 u85 85) u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4054⟩⟩,⟨⟨⟨Z262,Z4294,Z262,Z262⟩,⟨Z1315,(R Z6541 u105 105),Z1315,Z1315⟩,⟨Z2205,(R Z7258 u105 105),Z2205,Z2205⟩,⟨Z3412,(R Z7745 u122 122),Z3412,Z3412⟩⟩,⟨⟨Z504,Z4510,Z504,Z504⟩,⟨Z1519,(R Z6835 u89 89),Z1519,Z1519⟩,⟨(R u113 Z2510 113),Z7393,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩,⟨⟨Z695,Z4771,Z695,Z695⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6998 u122 122),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R Z2834 u115 115),(R Z7534 u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3823⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5266,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1950,(R Z7126 u89 89),Z1950,Z1950⟩,⟨(R u57 Z3118 57),(R Z7656 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4158,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1151,Z6085,Z1151,Z1151⟩,⟨(R u111 Z2014 111),(R Z7160 u122 122),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3211,(R Z7689 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z321,Z4370,Z321,Z321⟩,⟨Z1382,Z6742,Z1382,Z1382⟩,⟨Z2300,(R Z7312 u82 82),Z2300,Z2300⟩,⟨Z3458,(R Z7788 u122 122),Z3458,Z3458⟩⟩,⟨⟨Z544,Z4582,Z544,Z544⟩,⟨(R u96 Z1561 96),(R Z6888 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2671,(R Z7438 u89 89),Z2671,Z2671⟩,Z3660⟩,⟨⟨Z764,Z4985,Z764,Z764⟩,⟨Z1818,(R Z7055 u83 83),Z1818,Z1818⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z7565 u82 82) u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z3878⟩⟩,⟨⟨⟨Z160,Z4212,Z160,Z160⟩,⟨(R u32 Z1206 32),Z6193,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R (R Z7204 u82 82) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3319,(R Z7706 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z380,Z4426,Z380,Z380⟩,⟨(R u32 Z1426 32),(R Z6772 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2349 48),(R Z7343 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3503,(R Z7819 u105 105),Z3503,Z3503⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4654,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u96 Z1603 96),(R Z6935 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2749,(R Z7472 u105 105),Z2749,Z2749⟩,Z3706⟩,⟨⟨Z941,Z5158,Z941,Z941⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7089 u82 82),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2999,(R Z7603 u83 83),Z2999,Z2999⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4266,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1244 96),(R Z6413 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2156,(R (R Z7235 u85 85) u122 122),Z2156,Z2156⟩,⟨Z3359,(R Z7723 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z478,Z4474,Z478,Z478⟩,⟨Z1480,(R (R Z6815 u83 83) u122 122),Z1480,Z1480⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7371,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3540⟩,⟨⟨Z651,Z4726,Z651,Z651⟩,⟨(R u96 Z1652 96),(R Z6981 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2787,(R (R (R Z7515 u82 82) u89 89) u105 105),Z2787,Z2787⟩,Z3763⟩,⟨⟨Z1015,Z5222,Z1015,Z1015⟩,⟨(R Z1923 u69 69),(R Z7112 u85 85),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3077,(R (R Z7638 u85 85) u89 89),Z3077,Z3077⟩,Z4062⟩⟩,⟨⟨⟨Z270,Z4310,Z270,Z270⟩,⟨Z1324,(R Z6603 u105 105),Z1324,Z1324⟩,⟨(R u111 Z2232 111),(R Z7272 u105 105),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3424,(R Z7750 u105 105),Z3424,Z3424⟩⟩,⟨⟨(R Z510 u66 66),Z4526,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1523 32),Z6842,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2549 113),(R (R Z7400 u82 82) u89 89),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩,⟨⟨Z705,Z4907,Z705,Z705⟩,⟨(R Z1760 u66 66),Z7014,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2839 u115 115),(R (R Z7539 u82 82) u105 105),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3828⟩,⟨⟨Z1101,Z5398,Z1101,Z1101⟩,⟨Z1969,Z7132,Z1969,Z1969⟩,⟨Z3141,(R Z7661 u85 85),Z3141,Z3141⟩,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4116,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,(R Z5973 u82 82),Z1114,Z1114⟩,⟨(R (R Z1976 u104 104) u110 110),Z7143,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z3157 u121 121),(R (R Z7667 u85 85) u105 105),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z293,Z4326,Z293,Z293⟩,⟨(R (R Z1354 u82 82) u89 89),Z6715,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2243 48),(R Z7280 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3434,(R Z7763 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z522,Z4542,Z522,Z522⟩,⟨(R u32 Z1534 32),(R Z6864 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2645,(R Z7415 u83 83),Z2645,Z2645⟩,Z3637⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4916,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1770,(R Z7024 u122 122),Z1770,Z1770⟩,⟨Z2865,(R (R Z7548 u82 82) u105 105),Z2865,Z2865⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4186,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R Z6125 u89 89),Z1165,Z1165⟩,⟨(R u111 Z2020 111),(R Z7170 u122 122),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z3248,(R (R Z7694 u89 89) u122 122),Z3248,Z3248⟩⟩,⟨⟨Z335,Z4390,Z335,Z335⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6753 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2314,(R (R Z7325 u83 83) u105 105),Z2314,Z2314⟩,⟨Z3465,(R Z7799 u105 105),Z3465,Z3465⟩⟩,⟨⟨(R Z562 u67 67),Z4606,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1576 32),(R Z6898 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2677 u115 115),(R Z7443 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3668⟩,⟨⟨(R Z771 u80 80),Z5063,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1824,Z7064,Z1824,Z1824⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z7579 u83 83) u89 89),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z3883⟩⟩,⟨⟨⟨Z185,Z4226,Z185,Z185⟩,⟨(R u32 Z1216 32),Z6261,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u57 Z2095 57),(R (R Z7212 u82 82) u122 122),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,(R Z7711 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4438,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1445 96),(R (R Z6793 u82 82) u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2360 48),(R Z7348 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3510,(R (R Z7830 u105 105) u122 122),Z3510,Z3510⟩⟩,⟨⟨Z621,Z4674,Z621,Z621⟩,⟨(R u32 Z1630 32),(R Z6955 u82 82),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7492 u82 82) u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3719⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5198,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1875,(R Z7098 u83 83),Z1875,Z1875⟩,⟨(R u57 Z3011 57),(R (R Z7617 u83 83) u105 105),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4018⟩⟩,⟨⟨⟨Z247,Z4276,Z247,Z247⟩,⟨(R u57 Z1258 57),(R (R Z6451 u85 85) u89 89),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R Z7242 u89 89),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3384,(R Z7728 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z488,Z4490,Z488,Z488⟩,⟨Z1489,(R Z6823 u85 85),Z1489,Z1489⟩,⟨(R u48 Z2461 48),(R Z7379 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3572⟩,⟨⟨(R Z665 u69 69),Z4737,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1712,(R Z6986 u89 89),Z1712,Z1712⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7520 u82 82) u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3800⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5235,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1931,(R Z7119 u89 89),Z1931,Z1931⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7645 u85 85) u105 105),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4126,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1141,Z6005,Z1141,Z1141⟩,⟨Z1981,(R Z7149 u122 122),Z1981,Z1981⟩,⟨Z3184,(R (R Z7671 u85 85) u105 105),Z3184,Z3184⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4338,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1360,(R Z6734 u82 82),Z1360,Z1360⟩,⟨(R u48 Z2253 48),(R Z7291 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3445,Z7775,Z3445,Z3445⟩⟩,⟨⟨(R Z534 u9 9),Z4556,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1548 96),Z6869,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7423 u85 85) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3644⟩,⟨⟨Z738,Z4921,Z738,Z738⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7034 u122 122),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7553 u82 82),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4196,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z6133,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2026 u104 104),(R Z7181 u105 105),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u111 Z3253 111),(R Z7699 u89 89),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4402,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1412 u83 83) u89 89),Z6764,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2318 u47 47),(R Z7330 u83 83),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3491,Z7803,Z3491,Z3491⟩⟩,⟨⟨Z586,Z4626,Z586,Z586⟩,⟨(R u32 Z1580 32),(R Z6910 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2712 113),Z7453,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5067,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,Z7080,Z1843,Z1843⟩,⟨(R u57 Z2952 57),(R (R Z7584 u83 83) u89 89),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3974⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4238,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2141,(R Z7223 u83 83),Z2141,Z2141⟩,⟨Z3333,(R (R (R Z7715 u89 89) u105 105) u122 122),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z437 65),Z4452,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1452 96),(R Z6800 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),(R Z7352 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3517,Z7838,Z3517,Z3517⟩⟩,⟨⟨(R Z640 u9 9),Z4690,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1639 32),(R Z6969 u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2774,(R (R Z7503 u82 82) u85 85),Z2774,Z2774⟩,Z3737⟩,⟨⟨Z991,Z5206,Z991,Z991⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7103 u83 83),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3035,(R (R Z7630 u83 83) u122 122),Z3035,Z3035⟩,Z4046⟩⟩,⟨⟨⟨Z257,Z4286,Z257,Z257⟩,⟨Z1307,(R (R Z6521 u89 89) u122 122),Z1307,Z1307⟩,⟨Z2198,(R Z7246 u89 89),Z2198,Z2198⟩,⟨Z3394,(R Z7734 u105 105),Z3394,Z3394⟩⟩,⟨⟨Z497,Z4498,Z497,Z497⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6832 u89 89) u105 105),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 (R Z2471 u47 47) 48),Z7384,(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3591⟩,⟨⟨Z671,Z4768,Z671,Z671⟩,⟨Z1730,(R Z6990 u89 89),Z1730,Z1730⟩,⟨Z2816,(R Z7526 u82 82),Z2816,Z2816⟩,Z3817⟩,⟨⟨Z1050,Z5241,Z1050,Z1050⟩,⟨Z1940,(R Z7123 u89 89),Z1940,Z1940⟩,⟨Z3109,(R Z7652 u85 85),Z3109,Z3109⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4142,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z6073 u105 105),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1996,(R (R Z7155 u105 105) u122 122),Z1996,Z1996⟩,⟨(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z7681 u85 85),(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨Z309,Z4354,Z309,Z309⟩,⟨Z1376,Z6739,Z1376,Z1376⟩,⟨(R u48 Z2260 48),Z7305,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3452,(R Z7781 u105 105),Z3452,Z3452⟩⟩,⟨⟨Z539,Z4566,Z539,Z539⟩,⟨(R u96 Z1558 96),(R Z6878 u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2665,(R Z7435 u89 89),Z2665,Z2665⟩,Z3654⟩,⟨⟨(R Z749 u47 47),Z4926,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7049,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7562 u82 82),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4204,Z141,Z141⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z6159 u122 122),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),Z7187,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7703 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z377,Z4418,Z377,Z377⟩,⟨(R u32 Z1419 32),(R Z6768 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u111 Z2337 111),(R (R Z7336 u85 85) u105 105),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3498,Z7813,Z3498,Z3498⟩⟩,⟨⟨Z593,Z4642,Z593,Z593⟩,⟨(R u96 Z1600 96),Z6927,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2724 113),(R Z7461 u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3699⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5071,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1854,(R Z7086 u82 82),Z1854,Z1854⟩,⟨Z2959,(R (R Z7590 u83 83) u105 105),Z2959,Z2959⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4258,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1238 96),(R Z6381 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2151,(R Z7228 u85 85),Z2151,Z2151⟩,⟨Z3351,(R Z7719 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z471,Z4466,Z471,Z471⟩,⟨Z1463,(R Z6809 u83 83),Z1463,Z1463⟩,⟨(R u112 (R u111 Z2431 111) 112),Z7364,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3525⟩,⟨⟨Z647,Z4714,Z647,Z647⟩,⟨(R u96 Z1645 96),(R Z6977 u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2782,(R (R Z7511 u82 82) u85 85),Z2782,Z2782⟩,Z3760⟩,⟨⟨Z1005,Z5215,Z1005,Z1005⟩,⟨(R Z1919 u69 69),(R Z7108 u85 85),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7635 u85 85) u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4056⟩⟩,⟨⟨⟨Z263,Z4298,Z263,Z263⟩,⟨Z1316,(R Z6557 u122 122),Z1316,Z1316⟩,⟨Z2209,(R Z7262 u122 122),Z2209,Z2209⟩,⟨Z3417,Z7747,Z3417,Z3417⟩⟩,⟨⟨(R Z506 u66 66),Z4514,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1520 32),(R (R Z6836 u89 89) u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2516 113),Z7394,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3616⟩,⟨⟨Z697,Z4773,Z697,Z697⟩,⟨(R (R Z1737 u33 33) u50 50),Z7004,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2835 u115 115),(R Z7535 u82 82),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3824⟩,⟨⟨Z1095,Z5288,Z1095,Z1095⟩,⟨Z1956,(R Z7127 u89 89),Z1956,Z1956⟩,⟨Z3121,(R (R Z7657 u85 85) u122 122),Z3121,Z3121⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4162,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,Z6105,Z1155,Z1155⟩,⟨Z2015,Z7163,Z2015,Z2015⟩,⟨Z3233,(R (R Z7690 u89 89) u105 105),Z3233,Z3233⟩⟩,⟨⟨Z322,Z4374,Z322,Z322⟩,⟨Z1383,Z6744,Z1383,Z1383⟩,⟨Z2303,(R Z7316 u82 82),Z2303,Z2303⟩,⟨Z3460,(R Z7791 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z548,Z4586,Z548,Z548⟩,⟨Z1572,(R Z6889 u85 85),Z1572,Z1572⟩,⟨Z2672,(R Z7439 u89 89),Z2672,Z2672⟩,Z3661⟩,⟨⟨(R u111 Z765 111),Z5057,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1819,(R Z7056 u85 85),Z1819,Z1819⟩,⟨(R u57 (R u49 Z2902 49) 57),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩,Z3879⟩⟩,⟨⟨⟨Z161,Z4214,Z161,Z161⟩,⟨(R u32 Z1209 32),(R Z6205 u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),(R Z7205 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3320,(R Z7707 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z385,Z4430,Z385,Z385⟩,⟨(R u32 Z1430 32),Z6773,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2350 48),(R Z7344 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3505,(R (R Z7820 u105 105) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4658,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u96 Z1604 96),Z6945,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2750,Z7482,Z2750,Z2750⟩,Z3708⟩,⟨⟨Z942,Z5163,Z942,Z942⟩,⟨(R Z1867 u104 104),(R Z7090 u82 82),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z3003 57),(R (R Z7605 u83 83) u105 105),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4268,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1245 96),(R Z6417 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2159,(R Z7238 u89 89),Z2159,Z2159⟩,⟨Z3372,(R (R Z7724 u89 89) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R Z480 u9 9),Z4476,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1483,(R Z6816 u83 83),Z1483,Z1483⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7374 u122 122),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3559⟩,⟨⟨Z654,Z4730,Z654,Z654⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6982 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2795,(R (R Z7516 u82 82) u89 89),Z2795,Z2795⟩,Z3764⟩,⟨⟨Z1034,Z5224,Z1034,Z1034⟩,⟨Z1924,(R Z7113 u85 85),Z1924,Z1924⟩,⟨Z3078,(R (R Z7639 u85 85) u89 89),Z3078,Z3078⟩,Z4064⟩⟩,⟨⟨⟨Z272,Z4312,Z272,Z272⟩,⟨Z1325,Z6609,Z1325,Z1325⟩,⟨(R u111 Z2233 111),(R Z7273 u105 105),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3425,(R (R Z7751 u105 105) u122 122),Z3425,Z3425⟩⟩,⟨⟨(R Z511 u66 66),Z4530,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1530 32),(R Z6845 u122 122),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2551 113),(R Z7403 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩,⟨⟨Z714,Z4910,Z714,Z714⟩,⟨(R Z1761 u66 66),(R Z7017 u105 105),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2840,(R Z7541 u82 82),Z2840,Z2840⟩,Z3829⟩,⟨⟨Z1102,Z5416,Z1102,Z1102⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7134 u122 122),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3147,(R Z7662 u85 85),Z3147,Z3147⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4118,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1119,(R Z5977 u83 83),Z1119,Z1119⟩,⟨Z1977,(R Z7145 u105 105),Z1977,Z1977⟩,⟨Z3158,(R (R Z7668 u85 85) u105 105),Z3158,Z3158⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4330,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z6726,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2247 48),(R Z7287 u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3436,(R Z7769 u105 105),Z3436,Z3436⟩⟩,⟨⟨Z529,Z4546,Z529,Z529⟩,⟨(R u32 Z1535 32),(R Z6865 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2646,(R (R Z7416 u83 83) u105 105),Z2646,Z2646⟩,Z3639⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4917,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1772,Z7027,Z1772,Z1772⟩,⟨Z2866,(R (R (R Z7549 u82 82) u105 105) u122 122),Z2866,Z2866⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4190,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1166,(R Z6127 u89 89),Z1166,Z1166⟩,⟨(R u111 Z2021 111),Z7172,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u111 Z3249 111),(R Z7695 u89 89),(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨Z336,Z4392,Z336,Z336⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6757 u105 105),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2315,(R Z7326 u83 83),Z2315,Z2315⟩,⟨Z3467,(R (R Z7800 u105 105) u122 122),Z3467,Z3467⟩⟩,⟨⟨(R Z564 u67 67),Z4614,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1577 32),Z6899,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2678 u115 115),Z7445,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3670⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5064,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1828,Z7066,Z1828,Z1828⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7580 u83 83) u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z3884⟩⟩,⟨⟨⟨Z186,Z4228,Z186,Z186⟩,⟨(R u32 Z1218 32),(R Z6265 u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7216 u83 83) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3326,(R (R Z7712 u89 89) u105 105),Z3326,Z3326⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4442,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1446 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2361 48),(R Z7349 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3512,(R (R Z7831 u105 105) u122 122),Z3512,Z3512⟩⟩,⟨⟨Z622,Z4678,Z622,Z622⟩,⟨(R u32 Z1631 32),(R (R Z6956 u82 82) u122 122),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7497 u82 82) u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3721⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5200,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1880,(R Z7099 u83 83),Z1880,Z1880⟩,⟨Z3018,(R Z7619 u83 83),Z3018,Z3018⟩,Z4022⟩⟩,⟨⟨⟨Z250,Z4278,Z250,Z250⟩,⟨(R u57 Z1261 57),(R (R Z6481 u85 85) u122 122),(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z7243 u89 89),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3385,(R (R Z7730 u89 89) u122 122),Z3385,Z3385⟩⟩,⟨⟨Z489,Z4492,Z489,Z489⟩,⟨Z1502,(R Z6829 u89 89),Z1502,Z1502⟩,⟨(R u48 Z2464 48),(R (R Z7380 u105 105) u122 122),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3577⟩,⟨⟨(R Z666 u69 69),Z4740,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1723,(R Z6987 u89 89),Z1723,Z1723⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7521 u82 82) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3810⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5236,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1932,(R Z7120 u89 89),Z1932,Z1932⟩,⟨(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z7646 u85 85),(R (R (R Z3104 u108 108) u122 122) u128 128),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z6029,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1989,Z7150,Z1989,Z1989⟩,⟨Z3193,(R Z7673 u85 85),Z3193,Z3193⟩⟩,⟨⟨(R Z299 u66 66),Z4344,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1368,(R Z6735 u83 83),Z1368,Z1368⟩,⟨(R u48 Z2254 48),(R Z7294 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3446,(R Z7778 u105 105),Z3446,Z3446⟩⟩,⟨⟨(R Z536 u9 9),Z4558,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1549 96),Z6870,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7425 u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3645⟩,⟨⟨(R Z746 u47 47),Z4922,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7041 u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R Z2888 u128 128),(R Z7555 u82 82),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4198,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1196 u83 83) u85 85),(R Z6141 u105 105),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z7184,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u111 Z3254 111),(R Z7700 u89 89),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4406,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1413,(R Z6765 u82 82),Z1413,Z1413⟩,⟨(R Z2319 u47 47),(R (R Z7332 u85 85) u89 89),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3493,Z7804,Z3493,Z3493⟩⟩,⟨⟨Z588,Z4630,Z588,Z588⟩,⟨(R u32 Z1581 32),(R Z6914 u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2713 113),(R Z7454 u105 105),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3682⟩,⟨⟨Z894,Z5068,Z894,Z894⟩,⟨Z1844,(R (R Z7082 u82 82) u83 83),Z1844,Z1844⟩,⟨(R u57 Z2953 57),(R (R (R Z7585 u83 83) u89 89) u122 122),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3976⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4242,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2144,(R (R Z7224 u83 83) u122 122),Z2144,Z2144⟩,⟨Z3335,(R (R Z7716 u89 89) u105 105),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z443 65),Z4454,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1456 96),(R Z6802 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7355 u105 105),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3519,(R Z7843 u122 122),Z3519,Z3519⟩⟩,⟨⟨(R Z643 u9 9),Z4702,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1642 32),(R (R Z6971 u85 85) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2775,(R (R (R Z7505 u82 82) u85 85) u105 105),Z2775,Z2775⟩,Z3756⟩,⟨⟨Z992,Z5212,Z992,Z992⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7104 u83 83) u122 122),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3044,(R Z7632 u83 83),Z3044,Z3044⟩,Z4050⟩⟩,⟨⟨⟨Z259,Z4288,Z259,Z259⟩,⟨Z1309,(R (R Z6523 u89 89) u122 122),Z1309,Z1309⟩,⟨Z2203,(R Z7247 u89 89),Z2203,Z2203⟩,⟨Z3395,(R Z7738 u122 122),Z3395,Z3395⟩⟩,⟨⟨Z498,Z4502,Z498,Z498⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6833 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2507 113),Z7386,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨Z676,Z4769,Z676,Z676⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6991 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2821,(R (R Z7528 u82 82) u122 122),Z2821,Z2821⟩,Z3820⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5258,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1941,(R Z7124 u89 89),Z1941,Z1941⟩,⟨Z3115,(R (R Z7653 u85 85) u105 105),Z3115,Z3115⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4150,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R Z6075 u105 105),Z1148,Z1148⟩,⟨(R Z2001 u47 47),(R Z7156 u105 105),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7685 u85 85) u122 122),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z310,Z4362,Z310,Z310⟩,⟨Z1377,Z6740,Z1377,Z1377⟩,⟨(R u48 Z2261 48),(R (R Z7307 u82 82) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3454,Z7783,Z3454,Z3454⟩⟩,⟨⟨Z541,Z4574,Z541,Z541⟩,⟨(R u96 Z1559 96),(R Z6881 u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2666,(R Z7436 u89 89),Z2666,Z2666⟩,Z3656⟩,⟨⟨Z761,Z4948,Z761,Z761⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7050 u122 122),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7563 u82 82),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z3875⟩⟩,⟨⟨⟨Z158,Z4206,Z158,Z158⟩,⟨Z1201,(R Z6177 u82 82),Z1201,Z1201⟩,⟨(R u48 Z2041 48),(R Z7191 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7704 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z378,Z4422,Z378,Z378⟩,⟨(R u32 Z1420 32),Z6770,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2341,(R Z7339 u85 85),Z2341,Z2341⟩,⟨Z3500,(R Z7815 u122 122),Z3500,Z3500⟩⟩,⟨⟨Z599,Z4646,Z599,Z599⟩,⟨(R u96 Z1601 96),Z6930,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2734,(R Z7470 u105 105),Z2734,Z2734⟩,Z3701⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5072,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1860,(R Z7087 u82 82),Z1860,Z1860⟩,⟨Z2962,(R (R Z7594 u83 83) u122 122),Z2962,Z2962⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4262,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1241 96),(R Z6385 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2152,(R (R Z7231 u85 85) u105 105),Z2152,Z2152⟩,⟨Z3352,(R (R Z7720 u89 89) u122 122),Z3352,Z3352⟩⟩,⟨⟨Z472,Z4468,Z472,Z472⟩,⟨Z1466,(R Z6812 u83 83),Z1466,Z1466⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7368,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3531⟩,⟨⟨Z648,Z4718,Z648,Z648⟩,⟨(R u96 Z1648 96),(R Z6978 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2783,(R (R Z7513 u82 82) u89 89),Z2783,Z2783⟩,Z3761⟩,⟨⟨Z1011,Z5216,Z1011,Z1011⟩,⟨(R Z1920 u69 69),(R Z7109 u85 85),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R (R Z7636 u85 85) u89 89) u105 105),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4058⟩⟩,⟨⟨⟨Z267,Z4302,Z267,Z267⟩,⟨Z1317,Z6569,Z1317,Z1317⟩,⟨(R Z2212 u47 47),(R Z7265 u105 105),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3418,(R Z7748 u105 105),Z3418,Z3418⟩⟩,⟨⟨(R Z507 u66 66),Z4516,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1521 32),(R Z6837 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2517 113),(R Z7395 u122 122),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3617⟩,⟨⟨Z702,Z4904,Z702,Z702⟩,⟨Z1749,Z7007,Z1749,Z1749⟩,⟨(R Z2836 u115 115),(R (R Z7536 u82 82) u122 122),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3825⟩,⟨⟨Z1096,Z5383,Z1096,Z1096⟩,⟨Z1957,Z7129,Z1957,Z1957⟩,⟨Z3134,(R Z7659 u85 85),Z3134,Z3134⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4166,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,Z6109,Z1160,Z1160⟩,⟨Z2016,(R Z7167 u122 122),Z2016,Z2016⟩,⟨(R Z3234 u47 47),(R Z7691 u89 89),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z323,Z4378,Z323,Z323⟩,⟨Z1385,(R Z6745 u122 122),Z1385,Z1385⟩,⟨Z2304,(R Z7318 u82 82),Z2304,Z2304⟩,⟨Z3462,Z7792,Z3462,Z3462⟩⟩,⟨⟨Z550,Z4590,Z550,Z550⟩,⟨(R u32 Z1573 32),(R Z6890 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2674,(R Z7440 u89 89),Z2674,Z2674⟩,Z3663⟩,⟨⟨(R u111 Z766 111),Z5058,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1820,(R Z7057 u89 89),Z1820,Z1820⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R (R Z7571 u83 83) u85 85) u105 105),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z3880⟩⟩,⟨⟨⟨Z164,Z4216,Z164,Z164⟩,⟨(R u32 Z1210 32),(R Z6221 u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,(R Z7206 u82 82),Z2084,Z2084⟩,⟨Z3321,(R Z7708 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z391,Z4432,Z391,Z391⟩,⟨(R u32 Z1432 32),(R Z6776 u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2351 48),(R Z7345 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3506,(R (R Z7824 u105 105) u122 122),Z3506,Z3506⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4662,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1605 96),(R (R Z6948 u82 82) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2754,Z7488,Z2754,Z2754⟩,Z3710⟩,⟨⟨Z953,Z5176,Z953,Z953⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7091 u82 82),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z3005,(R Z7611 u83 83),Z3005,Z3005⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4270,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 Z1247 96),(R Z6425 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2162,(R Z7239 u89 89),Z2162,Z2162⟩,⟨Z3375,(R Z7725 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R Z483 u9 9),Z4478,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1484,(R (R Z6818 u85 85) u89 89),Z1484,Z1484⟩,⟨(R u112 (R u111 Z2436 111) 112),Z7375,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3560⟩,⟨⟨Z656,Z4733,Z656,Z656⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6983 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2796,(R (R Z7517 u82 82) u89 89),Z2796,Z2796⟩,Z3793⟩,⟨⟨Z1035,Z5225,Z1035,Z1035⟩,⟨Z1925,(R Z7114 u85 85),Z1925,Z1925⟩,⟨Z3087,(R (R (R Z7640 u85 85) u89 89) u122 122),Z3087,Z3087⟩,Z4066⟩⟩,⟨⟨⟨Z287,Z4314,Z287,Z287⟩,⟨Z1327,(R (R Z6641 u105 105) u122 122),Z1327,Z1327⟩,⟨(R u111 Z2234 111),(R Z7274 u105 105),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3427,(R Z7752 u105 105),Z3427,Z3427⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u32 Z1531 32),Z6855,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2554 113),(R (R Z7404 u82 82) u105 105),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3632⟩,⟨⟨(R Z718 u80 80),Z4912,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1762 u66 66),(R Z7018 u105 105),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2841,(R Z7542 u82 82),Z2841,Z2841⟩,Z3830⟩,⟨⟨Z1105,Z5432,Z1105,Z1105⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7138 u105 105),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z3152 u121 121),(R Z7663 u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4106⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28344 ok28344)
