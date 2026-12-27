import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s40222 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3293461) (lf 891802890870751252) (lf 2113540)) (node (lf 1351717) (lf 9371729699350954491928) (lf 1351717) (lf 1351717)) (node (lf 11953868503918762827780) (lf 9372026955618059157562) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16980353237) (lf 111061479784522) (lf 16980353237) (lf 16980353237))) (node (node (lf 1155085) (lf 3342661) (lf 891795194289471510) (lf 1155085)) (node (lf 15772115119) (lf 7895918118056491204636) (lf 15772115119) (lf 15772115119)) (node (lf 120410416455883) (lf 141296639574028) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 8781388844198808289288) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 3539321) (lf 747687701452734500) (lf 114908697059465)) (node (lf 16174686353) (lf 8043537107742221467678) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491851) (lf 17247830036) (lf 131406606491851) (lf 131406606491851)) (node (lf 1153054011731837136) (lf 7231862344203410636812) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1270064576834289691) (lf 8043699229632225706000) (lf 1071964470836232242) (lf 1270064576834289691)) (node (lf 8389107765) (lf 7896107275837910876200) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 90166933094433) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227422780) (lf 693632414920163342) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 111055640870932) (lf 9463472261)) (node (lf 1368103) (lf 9297978751853001097240) (lf 1368103) (lf 1368103)) (node (lf 1468220762757857351) (lf 9150666037728258162766) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 1157562559160598638) (lf 14967070927) (lf 14967070927))) (node (node (lf 95118293049477) (lf 3457357) (lf 909809595080851478) (lf 95118293049477)) (node (lf 12684992677) (lf 8043564128240474112028) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710733) (lf 88520082128908) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441600868396) (lf 7453367386077380771848) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 10182836931263069331460) (lf 5756068777307456864272) (lf 882795693897973796) (lf 10182836931263069331460)) (node (lf 1499191) (lf 7822239229252087496734) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 88520752775190) (lf 5436448785) (lf 5436448785)) (node (lf 138555109834932) (lf 909804095509250060) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 33537051025429) (lf 9371648634557661675544) (lf 1126030756914511922) (lf 33537051025429)) (node (lf 4228341815) (lf 9371864818334892130348) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 909818389160312865) (lf 5973286937) (lf 5973286937)) (node (lf 17114816703) (lf 9224119712466432475150) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13356032135) (lf 3260711) (lf 1062960569982205972) (lf 13356032135)) (node (lf 1035923583082487942) (lf 9150485864056349065240) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035945575865442438) (lf 10805583892) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 729121) (lf 9224011622776840503304) (lf 729121) (lf 729121))) (node (node (lf 1216014783430656015) (lf 3514795) (lf 747682203894595610) (lf 1216014783430656015)) (node (lf 61027123585063) (lf 7822257242551085383708) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724033677) (lf 1157516373229092878) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 639588114242846732) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 9371648630159615164432) (lf 9224443983734231646244) (lf 118208171548823)) (node (lf 8120639529) (lf 8043681222930297585694) (lf 8120639529) (lf 8120639529)) (node (lf 14698586259) (lf 1125988427595989014) (lf 14698586259) (lf 14698586259)) (node (lf 2039929) (lf 909804097522712588) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 9371657641756916432920) (lf 909835983359918150) (lf 1302559)) (node (lf 17114325175) (lf 9371864822732938641460) (lf 17114325175) (lf 17114325175)) (node (lf 67626341195803) (lf 141300800766002) (lf 67626341195803) (lf 67626341195803)) (node (lf 3252619) (lf 9224263827654508593166) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110510650499207) (lf 3391797) (lf 8781343815899115896854) (lf 110510650499207)) (node (lf 97318121824421) (lf 8855401009271242670104) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502125705) (lf 88519813251080) (lf 119310502125705) (lf 119310502125705)) (node (lf 9445732885817342951584) (lf 7453160220494521352200) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1187857) (lf 3309935) (lf 882790196339834906) (lf 1187857)) (node (lf 8781505959783715618958) (lf 9371873816738053865500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 141297310679060) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773485231) (lf 76972793430028) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252200188107210760) (lf 7379481334988652527632) (lf 8781541983078813581350) (lf 84628054252200188107210760)) (node (lf 67623924949019) (lf 7600842277067709333544) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777877) (lf 1157554856941944858) (lf 1777877) (lf 1777877)) (node (lf 8255135803) (lf 909805195020632078) (lf 8255135803) (lf 8255135803))) (node (node (lf 105014031999119) (lf 6420241640352802766872) (lf 1126029657402867816) (lf 105014031999119)) (node (lf 2105535) (lf 9372062982216054931510) (lf 2105535) (lf 2105535)) (node (lf 1810525) (lf 1062957271447273505) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 82470351585300) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 9798992004) (lf 3277079) (lf 1071946878649925652) (lf 9798992004)) (node (lf 1315075283132653572) (lf 7896017195049270280216) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 117111747322053) (lf 8855365006862502707272) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353181) (lf 1157555959674814538) (lf 16980353181) (lf 16980353181))) (node (node (lf 42334217707533) (lf 3260743) (lf 1071939182068645910) (lf 42334217707533)) (node (lf 15704998060) (lf 9297870667660967264284) (lf 15704998060) (lf 15704998060)) (node (lf 1053962173398221003) (lf 738678858970333196) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846282987) (lf 7305658325498614562824) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850312) (lf 3391869) (lf 747687705076613156) (lf 7674638256168252850312)) (node (lf 1482805) (lf 6715398556030482104350) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 141303216979988) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011597390000) (lf 8781388846397831544844) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 102814874558611) (lf 9372080975723843518480) (lf 1062958370958917682) (lf 102814874558611)) (node (lf 12685107381) (lf 9298059825442386935848) (lf 12685107381) (lf 12685107381)) (node (lf 1761431) (lf 1157554857613033508) (lf 1761431) (lf 1761431)) (node (lf 16980599005) (lf 7305649321597894688782) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 891820483057057812) (lf 13221601413)) (node (lf 161631296618535) (lf 7600896311467144855576) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393167559) (lf 9372026969911710318676) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 7231754255613330292744) (lf 17114587351) (lf 17114587351))) (node (node (lf 918820095555379332) (lf 3424597) (lf 1071939182069088278) (lf 918820095555379332)) (node (lf 15906218125) (lf 7600869292068403839004) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947084) (lf 1062926486531309580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 7453376393276635529224) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 7379382255796850196496) (lf 891802893152731172) (lf 1237015)) (node (lf 34638307581975) (lf 7379535385880762466334) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448525) (lf 909809593067249686) (lf 14027448525) (lf 14027448525)) (node (lf 16711999703) (lf 1125976880844259340) (lf 16711999703) (lf 16711999703))) (node (node (lf 51129237020685) (lf 6641539518842936737816) (lf 8781541999571487998020) (lf 51129237020685)) (node (lf 4228309039) (lf 7600878309163263246382) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 91270270484518) (lf 16711885015) (lf 16711885015)) (node (lf 1056893) (lf 78072305303566) (lf 1056893) (lf 1056893)))) (node (node (node (lf 22541129293829) (lf 3457321) (lf 130849266532372) (lf 22541129293829)) (node (lf 26940786663461) (lf 8043699234030272217112) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 725156514947497992) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 74770146295816) (lf 1827025) (lf 1827025))) (node (node (lf 113809185431687) (lf 3228009) (lf 747682207518474266) (lf 113809185431687)) (node (lf 11879702695) (lf 9150422815860589019164) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 1157532865903755278) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 7453124193896525578252) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615985488019) (lf 6862900443329807499280) (lf 91266444836902) (lf 100615985488019)) (node (lf 12416639129) (lf 8855364983772758523934) (lf 12416639129) (lf 12416639129)) (node (lf 14363033746) (lf 747686059164614682) (lf 14363033746) (lf 14363033746)) (node (lf 2040025) (lf 1062926485121990668) (lf 2040025) (lf 2040025))) (node (node (lf 34636696870927) (lf 6715371531134182948888) (lf 1071965570348154950) (lf 34636696870927)) (node (lf 516157) (lf 8855274924974350483510) (lf 516157) (lf 516157)) (node (lf 16846135515) (lf 17247830066) (lf 16846135515) (lf 16846135515)) (node (lf 3318163) (lf 9224281842053018107918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 7305649325995941199894) (lf 92919001325701)) (node (lf 101716168335497) (lf 9372062965723380514840) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 1157533965012746248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 9224047651573859532808) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3457393) (lf 7453376403172240179226) (lf 44531361898505)) (node (lf 7583703085) (lf 9150566931048665137180) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330887) (lf 90170758299668) (lf 61029271330887) (lf 61029271330887)) (node (lf 131407143362735) (lf 6124994649384040972300) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 972865490711134344) (lf 7379517363785671557136) (lf 8781559997477323096102) (lf 972865490711134344)) (node (lf 16845873339) (lf 7896026211044618059816) (lf 16845873339) (lf 16845873339)) (node (lf 14564368581) (lf 1157562553523453978) (lf 14564368581) (lf 14564368581)) (node (lf 140204578791643) (lf 1125977980355641358) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 8191210140627843104918) (lf 6641611576436974796824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105533) (lf 8043699252721969889338) (lf 2105533) (lf 2105533)) (node (lf 6241869853) (lf 1071964474259128388) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 738675003700232212) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 2483101701) (lf 3408153) (lf 891803990382395412) (lf 2483101701)) (node (lf 95119098552453) (lf 7379517368183718068248) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561924391109) (lf 9372026963314640552008) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523604059) (lf 141303082745960) (lf 8523604059) (lf 8523604059))) (node (node (lf 9887797121270329483268) (lf 3162443) (lf 882787997316579350) (lf 9887797121270329483268)) (node (lf 59927477723149) (lf 8043537106642709839900) (lf 59927477723149) (lf 59927477723149)) (node (lf 128657491869899) (lf 88520081686540) (lf 128657491869899) (lf 128657491869899)) (node (lf 2056427) (lf 9224119709167897591816) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 3506557) (lf 891802890870865956) (lf 1269907)) (node (lf 33538661834773) (lf 8855220868584682405918) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781587041621250719886) (lf 725164212468531222) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980582581) (lf 7305658327697637818380) (lf 16980582581) (lf 16980582581))) (node (node (lf 120409073868947) (lf 6641530511643681980440) (lf 1062960569982206002) (lf 120409073868947)) (node (lf 12685058221) (lf 9150512894450206359592) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 1157562554194542628) (lf 5973401685) (lf 5973401685)) (node (lf 16980353213) (lf 9224110705267177717774) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 1071964470836232212) (lf 10134560903)) (node (lf 96218610196615) (lf 9297996766251510611992) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007083520135) (lf 9298239996915272777818) (lf 127007083520135) (lf 127007083520135)) (node (lf 17114587295) (lf 639585915219591176) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980976582788) (lf 3539287) (lf 738675004639838234) (lf 7527046286980976582788)) (node (lf 103915460010125) (lf 7527091322972686172188) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1125988426924900364) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 9224263824355973709832) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 7895891089861657165840) (lf 909817291662245924) (lf 47832447049751)) (node (lf 855785096552431766) (lf 7896044219945569435678) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14027432137) (lf 82470351675414) (lf 14027432137) (lf 14027432137)) (node (lf 17114652855) (lf 8707745985290935238668) (lf 17114652855) (lf 17114652855))) (node (node (lf 85837127663781805736280076) (lf 7526983234382605828120) (lf 8781560013969997512772) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 8855364992568851546158) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 1071947981584711718) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 7305793436785970806798) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3457325) (lf 1126030756914511892) (lf 40133852274697)) (node (lf 57727649128487) (lf 7896134288639582126104) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933166964745) (lf 88519813005320) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810641) (lf 74773770174472) (lf 1810641) (lf 1810641))) (node (node (lf 113810124955783) (lf 3195245) (lf 882790193923768346) (lf 113810124955783)) (node (lf 11745419407) (lf 9371846795140289593372) (lf 11745419407) (lf 11745419407)) (node (lf 8707800064226900869260) (lf 1157536164438687758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648386740299874350) (lf 675616911396077580) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7896026205551489900690) (lf 8043492064049366286352) (lf 7453367402570055188518) (lf 7896026205551489900690)) (node (lf 16711622837) (lf 8855419026968287068190) (lf 16711622837) (lf 16711622837)) (node (lf 48933972254741) (lf 882794047985975322) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827377979483) (lf 9224434963340837355532) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882882575) (lf 7600815246673852039192) (lf 9224444002425929318470) (lf 52228882882575)) (node (lf 499761) (lf 9371846809433940754486) (lf 499761) (lf 499761)) (node (lf 14967070923) (lf 141303216980018) (lf 14967070923) (lf 14967070923)) (node (lf 3449251) (lf 9224434964440348983310) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261177481) (lf 3473729) (lf 9224110709665224228886) (lf 110512261177481)) (node (lf 828759099802173604) (lf 6420178592157042720796) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 972891882211803272) (lf 1062938031873163272) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15503777959) (lf 7305604282303086018568) (lf 15503777959) (lf 15503777959))) (node (node (lf 82208726765350394861289480) (lf 3539315) (lf 9224263834251578359834) (lf 82208726765350394861289480)) (node (lf 11879702701) (lf 9372062967922403770396) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 10804936724) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762365821102) (lf 6125012663782550487052) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269787) (lf 8043618164838932889616) (lf 1125991174495862822) (lf 1269787)) (node (lf 1126004373065261210) (lf 7379535391378320605224) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232641372183) (lf 90168610930724) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144052860663447738) (lf 7453160223793056235534) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 270367) (lf 7527055291976643887128) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 8043744288718243676218) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 909835987185123398) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 891797393312530452) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 4630618117) (lf 3162395) (lf 1071947978161569812) (lf 4630618117)) (node (lf 98967590600869) (lf 7896026202248525037592) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561924366468) (lf 9298140910026889052236) (lf 116561924366468) (lf 116561924366468)) (node (lf 8523604047) (lf 1157555961956515948) (lf 8523604047) (lf 8523604047))) (node (node (lf 112709673787525) (lf 3293515) (lf 891795196571336726) (lf 112709673787525)) (node (lf 90673421238059478307602444) (lf 9297933718055750565916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458688581) (lf 882782501436162060) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 74773770420232) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29138736029701) (lf 3408255) (lf 1071946878650040356) (lf 29138736029701)) (node (lf 11363464596172608667668) (lf 8855247890182446678046) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7583965263) (lf 738672810918182934) (lf 7583965263) (lf 7583965263)) (node (lf 16913465524) (lf 8781397853597086302220) (lf 16913465524) (lf 16913465524))) (node (node (lf 981886983818403986) (lf 7526974227183351070744) (lf 130849266532402) (lf 981886983818403986)) (node (lf 16980091053) (lf 9372062974519473537064) (lf 16980091053) (lf 16980091053)) (node (lf 5973385289) (lf 882796797234806822) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893577273406) (lf 7453232281387094294542) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 1062958370958917652) (lf 11208351879)) (node (lf 100617059360903) (lf 7822320290746845429784) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575865450695) (lf 9372063014101892137072) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 761937) (lf 7305550239107557474312) (lf 761937) (lf 761937))) (node (node (lf 43433863553039) (lf 3408225) (lf 738675008263716890) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 9371765730346996776988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629963) (lf 1157507577135939598) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399415980) (lf 9224281838754483224584) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1252047979033116695) (lf 7379400270195359711248) (lf 1062939679261524004) (lf 1252047979033116695)) (node (lf 8120639543) (lf 9297996769550045495326) (lf 8120639543) (lf 8120639543)) (node (lf 14027399313) (lf 1062938032812687382) (lf 14027399313) (lf 14027399313)) (node (lf 139654621610166) (lf 891789699013197836) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 990879889489084556) (lf 8043492068447412797464) (lf 1126007667170279492) (lf 990879889489084556)) (node (lf 12819325087) (lf 9150666020136072118318) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 107762944606258) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 8781532962685419290638) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143287027277828) (lf 3162419) (lf 7231817313704694988822) (lf 9740205143287027277828)) (node (lf 57728185999397) (lf 9298086838244058185752) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 1157507576733286408) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 6124994647185017716744) (lf 2105561) (lf 2105561))) (node (node (lf 927828394321764486) (lf 3162479) (lf 1062934181702942746) (lf 927828394321764486)) (node (lf 16040452239) (lf 8855355975473992138780) (lf 16040452239) (lf 16040452239)) (node (lf 1695823) (lf 1157555955648282638) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 76969169551372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 6715371526736136437776) (lf 9224254833649393369126) (lf 1253401)) (node (lf 1531963) (lf 9298239963929923944478) (lf 1531963) (lf 1531963)) (node (lf 1531274456747122708) (lf 88521021653018) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 68727731871803) (lf 747675606019375118) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798350) (lf 8855193843688383250456) (lf 8781713139655863271498) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 9371909859828724056118) (lf 1564861) (lf 1564861)) (node (lf 16846119115) (lf 1157533969039278148) (lf 16846119115) (lf 16846119115)) (node (lf 3383707) (lf 82466727706644) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454313395251101828) (lf 3178821) (lf 7453232285785140805654) (lf 7379454313395251101828)) (node (lf 828759099802157192) (lf 7379409283991684235292) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1486237360290627659) (lf 725157614727577612) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66527500509225) (lf 7231862342004387381256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 1071941381092343834) (lf 82209907429036952849055752)) (node (lf 11879686313) (lf 6715371534432717832222) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967695) (lf 108862456250388) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 7453178237092054122508) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50031738740763) (lf 8043681215233716191248) (lf 891820483057057842) (lf 50031738740763)) (node (lf 4094124061) (lf 9371783751342576058408) (lf 4094124061) (lf 4094124061)) (node (lf 1777879) (lf 882795695575695396) (lf 1777879) (lf 1777879)) (node (lf 2072701) (lf 6051225688587089690638) (lf 2072701) (lf 2072701))) (node (node (lf 1319071) (lf 8043564126041450856472) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 9298140900131284402234) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 1071965573770756166) (lf 14832853197) (lf 14832853197)) (node (lf 3490065) (lf 1125984577425457172) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1106053) (lf 3162391) (lf 909817289648668692) (lf 1106053)) (node (lf 29140078370853) (lf 6715425574329711493144) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459208065542299652) (lf 9372062984415078187066) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832803997) (lf 141300801011786) (lf 14832803997) (lf 14832803997))) (node (node (lf 15944059559941) (lf 3162439) (lf 909809593067388950) (lf 15944059559941)) (node (lf 12483674284) (lf 8043492070646436053020) (lf 12483674284) (lf 12483674284)) (node (lf 129206509478091) (lf 725162012774154252) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 9224110701968642834440) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316510998665) (lf 3187075) (lf 7231871364596804927524) (lf 97316510998665)) (node (lf 32439284441139) (lf 6862963501421172195358) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439694991) (lf 129753177489428) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011731837104) (lf 7305649320498383061004) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 87421711769747) (lf 9298077826646756917264) (lf 1126007667169984562) (lf 87421711769747)) (node (lf 4094009373) (lf 8043681228427855724584) (lf 4094009373) (lf 4094009373)) (node (lf 14967038103) (lf 90170758856740) (lf 14967038103) (lf 14967038103)) (node (lf 114852675792889672121417788) (lf 9224065669270903930894) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 6979731476) (lf 11074084997)) (node (lf 30239724216359) (lf 9371765728147973521432) (lf 30239724216359) (lf 30239724216359)) (node (lf 179225630408775) (lf 9298239990318203011150) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587355) (lf 630578715964833800) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552835717) (lf 3490125) (lf 8707773012386257649686) (lf 112711552835717)) (node (lf 11611185293) (lf 6862999529118679597084) (lf 11611185293) (lf 11611185293)) (node (lf 59929625468997) (lf 141296640262156) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639371844329504812) (lf 882780300735184904) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10182981046451145187332) (lf 5829855753602429288464) (lf 8781532974780047196196) (lf 10182981046451145187332)) (node (lf 31339772796951) (lf 8043600158137004769310) (lf 31339772796951) (lf 31339772796951)) (node (lf 7583965257) (lf 882794047717539862) (lf 7583965257) (lf 7583965257)) (node (lf 17114800359) (lf 76972793675788) (lf 17114800359) (lf 17114800359))) (node (node (lf 51129237069845) (lf 6198817661073102192664) (lf 7453376426261984362564) (lf 51129237069845)) (node (lf 4228341807) (lf 9372026947921477763116) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 909818394999078950) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099197104318) (lf 882783596854001678) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 1071967769371164692) (lf 7305658333200028598407)) (node (lf 1035927981128999046) (lf 9298059816646293913624) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 88520753422358) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 675614712372822024) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1216014783430770703) (lf 3539297) (lf 7231871359099246788634) (lf 1216014783430770703)) (node (lf 61026049777679) (lf 7896044218846057807900) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 88520215904270) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574799) (lf 639588116256112652) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615582834823) (lf 6346391609265000529936) (lf 882796790993535014) (lf 100615582834823)) (node (lf 8120639513) (lf 8043699237328807100446) (lf 8120639513) (lf 8120639513)) (node (lf 14698602643) (lf 1157562553255018518) (lf 14698602643) (lf 14698602643)) (node (lf 1693423836756377656) (lf 8707773006888699510796) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 17044242358287) (lf 6346436649659320827928) (lf 8707773038774536716358) (lf 17044242358287)) (node (lf 12819226783) (lf 9372026952319524274228) (lf 12819226783) (lf 12819226783)) (node (lf 67626072629275) (lf 6979731489) (lf 67626072629275) (lf 67626072629275)) (node (lf 3260675) (lf 909805197034340366) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261111943) (lf 3424565) (lf 9224065673668950442006) (lf 110512261111943)) (node (lf 101716168335525) (lf 9150548914451132366872) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455598217) (lf 882794046778015752) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925351) (lf 675614717875765256) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 3342703) (lf 8707745992987516633114) (lf 9346855575561)) (node (lf 3288719405) (lf 8043735265026314502172) (lf 3288719405) (lf 3288719405)) (node (lf 61029271330891) (lf 88521021014036) (lf 61029271330891) (lf 61029271330891)) (node (lf 131407411798191) (lf 1062926485121302540) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 84628054252200188107194376) (lf 7527055287578597376016) (lf 9224263840848648126502) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 8855220874082240544808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832804037) (lf 1071945232335880218) (lf 14832804037) (lf 14832804037)) (node (lf 140204713140459) (lf 78072305057806) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 122606218043535) (lf 7379472332187444281368) (lf 1126030756914511976) (lf 122606218043535)) (node (lf 1548473) (lf 9372080996614564446262) (lf 1548473) (lf 1548473)) (node (lf 6241869909) (lf 1062957275004371012) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 1062931982679457812) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1089541) (lf 3293463) (lf 1125990074983677972) (lf 1089541)) (node (lf 1315079681179164676) (lf 8043591147639215128600) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 112713432342661) (lf 9371873840927309676616) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826911) (lf 1126010968322555978) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3293511) (lf 1125982378402398230) (lf 42334217805837)) (node (lf 15704998062) (lf 9371657643955939688476) (lf 15704998062) (lf 15704998062)) (node (lf 119860593524939) (lf 1157515273583230988) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040943819) (lf 7453232278088559411208) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 8781397866791225835556) (lf 7674638256168252833928)) (node (lf 31339638579237) (lf 6862972508620426952734) (lf 31339638579237) (lf 31339638579237)) (node (lf 131406606491791) (lf 137447141023764) (lf 131406606491791) (lf 131406606491791)) (node (lf 1007667) (lf 9224110704167666089996) (lf 1007667) (lf 1007667))) (node (node (lf 120407060603027) (lf 5829873772398985314328) (lf 1071965570347876402) (lf 120407060603027)) (node (lf 12685107373) (lf 9371846801737359360040) (lf 12685107373) (lf 12685107373)) (node (lf 14967038151) (lf 1071946882073083940) (lf 14967038151) (lf 14967038151)) (node (lf 16980598973) (lf 7453223274187839537166) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 909834881834975252) (lf 13221798021)) (node (lf 161631833489447) (lf 7896044216647034552344) (lf 161631833489447) (lf 161631833489447)) (node (lf 127007486189767) (lf 9372081013107238862932) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038111) (lf 7305541231908302716936) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828891648401540) (lf 3539285) (lf 1125982378402840598) (lf 918828891648401540)) (node (lf 97318390243469) (lf 8043591149838238384156) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 1157554856002420748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639757) (lf 891787499989942280) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650343447) (lf 7526956208386795044880) (lf 8707755005684329529380) (lf 30238650343447)) (node (lf 12416639143) (lf 7527109338470707314718) (lf 12416639143) (lf 12416639143)) (node (lf 14027448521) (lf 909815645481811990) (lf 14027448521) (lf 14027448521)) (node (lf 16711999671) (lf 7305793435686459179020) (lf 16711999671) (lf 16711999671))) (node (node (lf 85835946946058649289785356) (lf 6715326495137909162008) (lf 9224263857341322543172) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 8043618181331607306286) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 141298385092646) (lf 14564384921) (lf 14564384921)) (node (lf 1056889) (lf 1062927584633176078) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40133315338245) (lf 3375405) (lf 137447141605396) (lf 40133315338245)) (node (lf 31338833174565) (lf 9298077831044803428376) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 1157502079175065608) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105567) (lf 882780298318872584) (lf 2105567) (lf 2105567))) (node (node (lf 96217938927759) (lf 3309929) (lf 8707610884998695272474) (lf 96217938927759)) (node (lf 11879702671) (lf 9297996768450533867548) (lf 11879702671) (lf 11879702671)) (node (lf 130306960629901) (lf 891801246435426318) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648386740367253582) (lf 8707502790911056789516) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 118208171532423) (lf 7379409277394614468624) (lf 1062940778772709414) (lf 118208171532423)) (node (lf 16711622839) (lf 8043735266125826129950) (lf 16711622839) (lf 16711622839)) (node (lf 14631469202) (lf 1157516374034399258) (lf 14631469202) (lf 14631469202)) (node (lf 2039993) (lf 1071933684510949388) (lf 2039993) (lf 2039993))) (node (node (lf 52228882915343) (lf 6862945483724127797272) (lf 1126008766681907270) (lf 52228882915343)) (node (lf 516153) (lf 7896107283534492270646) (lf 516153) (lf 516153)) (node (lf 14832853147) (lf 129753177489458) (lf 14832853147) (lf 14832853147)) (node (lf 3326211) (lf 1062927584633618446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187370117) (lf 3375425) (lf 7453223278585886048278) (lf 110511187370117)) (node (lf 97318121808009) (lf 9372080980121890029592) (lf 97318121808009) (lf 97318121808009)) (node (lf 936859236700815496) (lf 909815644542287880) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911015) (lf 6051225685288554807304) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 3482023) (lf 891797395594592282) (lf 26939175837705)) (node (lf 3288670225) (lf 9298140883638609985564) (lf 3288670225) (lf 3288670225)) (node (lf 61028197523471) (lf 141298250317844) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773255855) (lf 675616913275142156) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972878685320454294) (lf 7896026197850478526480) (lf 9224281855247157641254) (lf 972878685320454294)) (node (lf 12819325083) (lf 8855256902879259574312) (lf 12819325083) (lf 12819325083)) (node (lf 14832804037) (lf 747687708901818404) (lf 14832804037) (lf 14832804037)) (node (lf 140204578660539) (lf 675618012786769934) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8191210140627843104910) (lf 6715398552731947221016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 9298077849736501100602) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 1157555959272161348) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 747682203089190932) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 4630585349) (lf 3424537) (lf 909818389160312852) (lf 4630585349)) (node (lf 99517145063557) (lf 7527091320773662916632) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284611965060) (lf 9372062992111659581512) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6376087583) (lf 141303216980072) (lf 6376087583) (lf 6376087583))) (node (node (lf 9887797121271134789636) (lf 3195211) (lf 8781532967083465801750) (lf 9887797121271134789636)) (node (lf 11068316686594672459788) (lf 9371702679952213475356) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1679437) (lf 141296639819788) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 882780298319118344) (lf 1925323) (lf 1925323))) (node (node (lf 15944596496389) (lf 3539325) (lf 909817289648783396) (lf 15944596496389)) (node (lf 29140480991253) (lf 6862999530218191224862) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 1157509776696098838) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16711852213) (lf 7453232280287582666764) (lf 16711852213) (lf 16711852213))) (node (node (lf 837756402579759250) (lf 6715317487938654404632) (lf 1071967769371164722) (lf 837756402579759250)) (node (lf 12685058205) (lf 8855419032465845207080) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 91270270042150) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513899808129212) (lf 747675606824828942) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 1126007667169984532) (lf 11208302727)) (node (lf 127005338443943) (lf 9371783742546483036184) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 9372026973210245202010) (lf 127008023109831) (lf 127008023109831)) (node (lf 778333) (lf 5534662808028219293704) (lf 778333) (lf 778333))) (node (node (lf 1171471) (lf 3359067) (lf 7231862351899992031258) (lf 1171471)) (node (lf 130304812884133) (lf 7600878299267658596380) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849541) (lf 88520215658510) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057627309) (lf 909801898499457032) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252030385236410391) (lf 5829873768000938803216) (lf 8707773020082839044132) (lf 1252030385236410391)) (node (lf 1515577) (lf 8043618172535514284062) (lf 1515577) (lf 1515577)) (node (lf 16174948557) (lf 88520753217558) (lf 16174948557) (lf 16174948557)) (node (lf 17114521783) (lf 8781532961585907662860) (lf 17114521783) (lf 17114521783))) (node (node (lf 85837127663781805736230924) (lf 7600770210677578252312) (lf 9224281871739832057924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 9150512897748741242926) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 1157555957258895398) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 7453367389375915655182) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3506477) (lf 6051225692985136201750) (lf 40134926016521)) (node (lf 57727112241161) (lf 8043708241229526974488) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 74775447896072) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 1062924286098046984) (lf 2105565) (lf 2105565))) (node (node (lf 113811198697607) (lf 3244397) (lf 891797393312727066) (lf 113811198697607)) (node (lf 16040452263) (lf 7600977378459460927516) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132620) (lf 88520216346638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735783) (lf 693631310173995020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026202252887867526) (lf 8855148803294062952464) (lf 882796793409601574) (lf 7896026202252887867526)) (node (lf 12416524441) (lf 9150566932148176764958) (lf 12416524441) (lf 12416524441)) (node (lf 51132995510293) (lf 1157532866709061658) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827377979451) (lf 9224443970540092112908) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431767) (lf 7822176175558769311768) (lf 1062960569982451786) (lf 52231030431767)) (node (lf 1056829) (lf 9371864823832450269238) (lf 1056829) (lf 1056829)) (node (lf 16846151899) (lf 137449758998578) (lf 16846151899) (lf 16846151899)) (node (lf 3482023) (lf 9224443971639603740686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261243017) (lf 3506497) (lf 747680004871340054) (lf 110512261243017)) (node (lf 792726454291169416) (lf 6641539521041959993372) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 1157554855733985288) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 7453178234893030866952) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 909811794104107034) (lf 82209907356971112272592904)) (node (lf 11879702697) (lf 9372080982320913285148) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967755) (lf 17247387668) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762097385646) (lf 693631311784656908) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437673631771) (lf 7600959357463881646096) (lf 8781713119864653971494) (lf 32437673631771)) (node (lf 1548349) (lf 8043618178033072422952) (lf 1548349) (lf 1548349)) (node (lf 1540282755513507910) (lf 141298250432548) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 1144052860663316666) (lf 675618016410648590) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270365) (lf 7600842268271616311320) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 9371909862027747311674) (lf 2105521) (lf 2105521)) (node (lf 6241755165) (lf 1157536168196784198) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 909811792090447892) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 2483200005) (lf 3195163) (lf 1125991174495322132) (lf 2483200005)) (node (lf 94569275629700) (lf 8043600154838469885976) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 1126029660020228204) (lf 6375989279) (lf 6375989279))) (node (node (lf 95118293082253) (lf 3342667) (lf 8707754997987748134934) (lf 95118293082253)) (node (lf 11879686309) (lf 9371720694350722990108) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710789) (lf 1157532865769537548) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1062924286098292744) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 3473791) (lf 1125990074983792676) (lf 46732801155093)) (node (lf 12416622757) (lf 6863008537417445982238) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 1157515274254319638) (lf 5436465169) (lf 5436465169)) (node (lf 138555109834932) (lf 9224119711366920847372) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 981886983952621714) (lf 7600761203478323494936) (lf 137447141605426) (lf 981886983952621714)) (node (lf 16980091037) (lf 9372080988917983051816) (lf 16980091037) (lf 16980091037)) (node (lf 8120901717) (lf 882796795087323174) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186097745982) (lf 747675610448707598) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 1071965570347876372) (lf 13355835527)) (node (lf 127005875364007) (lf 7896107267041817853976) (lf 127005875364007) (lf 127005875364007)) (node (lf 963883583378350214) (lf 9372081028500401651824) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1056861) (lf 7453124191697502322696) (lf 1056861) (lf 1056861))) (node (node (lf 43433863667727) (lf 3440993) (lf 8707601877799440515098) (lf 43433863667727)) (node (lf 1433647) (lf 7379535384781250838556) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 725164211931660302) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080994218401956012) (lf 1071931485487693832) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 87421443301523) (lf 7526974222785304559632) (lf 1071946878650482724) (lf 87421443301523)) (node (lf 3825639449) (lf 9371783745845017919518) (lf 3825639449) (lf 3825639449)) (node (lf 8855378520966094717072) (lf 1157554856673509398) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139654621479094) (lf 8707754992490189996044) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 990895282853224602) (lf 8855148807692109463576) (lf 8781713136357328388164) (lf 990895282853224602)) (node (lf 17114325179) (lf 9372026949020989390894) (lf 17114325179) (lf 17114325179)) (node (lf 51133398212635) (lf 108862456250418) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 9224254820455253835790) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152083120300036) (lf 3195187) (lf 7305604289999667413014) (lf 9740205152083120300036)) (node (lf 57727112224777) (lf 9371873814539030609944) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 725164211529007112) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 675614714251886600) (lf 1777825) (lf 1777825))) (node (node (lf 927837190414786694) (lf 3211631) (lf 1071941381091901466) (lf 927837190414786694)) (node (lf 105015105872015) (lf 9298077833243826683932) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806791) (lf 1125988427059118094) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203907735727) (lf 882782497342128140) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13745439023113) (lf 7379454313390888255504) (lf 7453376409769309945894) (lf 13745439023113)) (node (lf 33539064487963) (lf 9372026940224896368670) (lf 33539064487963) (lf 33539064487963)) (node (lf 1531274456545656852) (lf 84671053234202) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 8523833435) (lf 78068681179150) (lf 8523833435) (lf 8523833435))) (node (node (lf 86441664369572614550765582) (lf 9150341748868272947224) (lf 9224434997425697816650) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 9150666024534118629430) (lf 1564857) (lf 1564857)) (node (lf 14698504347) (lf 909834887673495620) (lf 14698504347) (lf 14698504347)) (node (lf 3178761) (lf 882787994900283412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793297612932) (lf 3195205) (lf 8781397859094644441110) (lf 7379454317793297612932)) (node (lf 12550791341) (lf 7526983236581629083676) (lf 12550791341) (lf 12550791341)) (node (lf 181424653697099) (lf 1157503178955145228) (lf 181424653697099) (lf 181424653697099)) (node (lf 1621361844068098120) (lf 7305649318299359805448) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 79724190736521) (lf 3449251) (lf 1125984577426096154) (lf 79724190736521)) (node (lf 11879686289) (lf 6862945487022662680606) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 111061479538708) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 8707556834106585333772) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1270046982769180699) (lf 9150485859658302554128) (lf 909834881834975282) (lf 1270046982769180699)) (node (lf 8389107771) (lf 7527172394363048755240) (lf 8389107771) (lf 8389107771)) (node (lf 14564384919) (lf 1157532867380150308) (lf 14564384919) (lf 14564384919)) (node (lf 68727732019261) (lf 693632411296284686) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319069) (lf 8855220865286147522584) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 9371927876426256826426) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353243) (lf 1157555959406379078) (lf 16980353243) (lf 16980353243)) (node (lf 3522833) (lf 747687700647411732) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1204357) (lf 3211543) (lf 90166933094420) (lf 1204357)) (node (lf 10773132750418941878276) (lf 7379508360984463310872) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1459212463588810756) (lf 9372080998813587701818) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16980353229) (lf 1157554860163170378) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957921293) (lf 3211591) (lf 82470351814678) (lf 24740957921293)) (node (lf 128655344124076) (lf 8855148809891132719132) (lf 128655344124076) (lf 128655344124076)) (node (lf 129207314784459) (lf 1157507577001721868) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 747672308289945608) (lf 15906726091) (lf 15906726091))) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 7305658340891777351716) (lf 6493974569610265067656)) (node (lf 3691421747) (lf 7527046288075924013086) (lf 3691421747) (lf 3691421747)) (node (lf 131405532717199) (lf 141303082745876) (lf 131405532717199) (lf 131405532717199)) (node (lf 9445818464107209818288) (lf 7453223273088327909388) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102815008792731) (lf 9371864802941729341456) (lf 909835981346619442) (lf 102815008792731)) (node (lf 8389107757) (lf 8855337967672552390696) (lf 8389107757) (lf 8389107757)) (node (lf 1761479) (lf 141298250874916) (lf 1761479) (lf 1761479)) (node (lf 14020102025498287898684) (lf 738668407570071566) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 129749620244500) (lf 13221568645)) (node (lf 1324087980348211239) (lf 7379535382582227583000) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167279687) (lf 9372026966613175435342) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070879) (lf 6124949611188743929864) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552966797) (lf 3457359) (lf 8781559988681230073878) (lf 112711552966797)) (node (lf 15906218149) (lf 7379508363183486566428) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 1062926485121409036) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441399271468) (lf 8781532959386884407304) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10182981059645284720644) (lf 6641512492847125954576) (lf 9224254832549881741348) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 8855256897381701435422) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436416017) (lf 891801246972297238) (lf 5436416017) (lf 5436416017)) (node (lf 17114800343) (lf 1062926485121548300) (lf 17114800343) (lf 17114800343))) (node (node (lf 33537051025421) (lf 6346391613663047041048) (lf 891820485338775620) (lf 33537051025421)) (node (lf 4228341791) (lf 9372080991117006307372) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 909818392851595302) (lf 14564384981) (lf 14564384981)) (node (lf 2105473) (lf 891790796242960398) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3326247) (lf 1126010965704917012) (lf 1122313)) (node (lf 1035927981531652230) (lf 9371846792941266337816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 141303082745889) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827037) (lf 738665108095533064) (lf 1827037) (lf 1827037))) (node (node (lf 87420906365063) (lf 3178857) (lf 7305658335394219212826) (lf 87420906365063)) (node (lf 61027123585039) (lf 8043618171436002656284) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306960629957) (lf 141296774037518) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 7231763265011608305676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879239) (lf 6641539514444890226704) (lf 891803990382493734) (lf 118207768879239)) (node (lf 12416639157) (lf 9371864810638310735902) (lf 12416639157) (lf 12416639157)) (node (lf 14631485652) (lf 738678859909857306) (lf 14631485652) (lf 14631485652)) (node (lf 13872528070709319761976) (lf 8781559983183671934988) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 34636696870935) (lf 6420223625954293252120) (lf 8781560015069509140550) (lf 34636696870935)) (node (lf 17114325167) (lf 9372080995515052818484) (lf 17114325167) (lf 17114325167)) (node (lf 12765696389844770185242) (lf 10805379122) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3285391) (lf 8707773007988211138574) (lf 3285391) (lf 3285391)))) (node (node (node (lf 84122371432581) (lf 3359035) (lf 738672805616582678) (lf 84122371432581)) (node (lf 92919941079177) (lf 9371909843336049639448) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 1157532865501102088) (lf 119310502109321) (lf 119310502109321)) (node (lf 1917158) (lf 8707538817509052563464) (lf 1917158) (lf 1917158))) (node (node (lf 26939175854093) (lf 3408241) (lf 8781532969282489057306) (lf 26939175854093)) (node (lf 3288719377) (lf 8043744272225569259548) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 84671052595220) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773452495) (lf 1071933684510261260) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119309428007049) (lf 7379508356586416799760) (lf 909818391173873702) (lf 119309428007049)) (node (lf 11585104751533025091610) (lf 7379508369780556333096) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1810645) (lf 1157555956453589018) (lf 1810645) (lf 1810645)) (node (lf 139105067163867) (lf 1062927584632930318) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7010483411371519295630) (lf 7600833261072361553944) (lf 9224444023316650246252) (lf 7010483411371519295630)) (node (lf 1548465) (lf 8855337977568157040698) (lf 1548465) (lf 1548465)) (node (lf 6241869901) (lf 1062957272856887364) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 1071939182068416532) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 872488965) (lf 3326231) (lf 91262820859924) (lf 872488965)) (node (lf 1315079681447600132) (lf 9150395792063801491480) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111478853765) (lf 8855419050058031251528) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087639) (lf 1157562556744679498) (lf 6376087639) (lf 6376087639))) (node (node (lf 9887652997286160605188) (lf 3342663) (lf 7305793441184017317910) (lf 9887652997286160605188)) (node (lf 1417261) (lf 6862945485923151052828) (lf 1417261) (lf 1417261)) (node (lf 128656686547147) (lf 747686058225090572) (lf 128656686547147) (lf 128656686547147)) (node (lf 1958123) (lf 8707610875103090622472) (lf 1958123) (lf 1958123))) (node (node (lf 10403111059) (lf 3441021) (lf 9224119724561060380708) (lf 10403111059)) (node (lf 31339638579221) (lf 7379481342685233922078) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297862) (lf 137449758998548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 24831279154) (lf 747674507313201164) (lf 24831279154) (lf 24831279154))) (node (node (lf 120409073885339) (lf 6198808653873847435288) (lf 1126008766681628722) (lf 120409073885339)) (node (lf 12685107357) (lf 9371864816135868874792) (lf 12685107357) (lf 12685107357)) (node (lf 14430036119) (lf 1157555957124677668) (lf 14430036119) (lf 14430036119)) (node (lf 16980484317) (lf 738668411193950222) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 882795696314450053) (lf 3408159) (lf 107759119400980) (lf 882795696314450053)) (node (lf 161631833538599) (lf 8043618169236979400728) (lf 161631833538599) (lf 161631833538599)) (node (lf 113812943986823) (lf 9372026971011221946454) (lf 113812943986823) (lf 113812943986823)) (node (lf 17114587343) (lf 7453115184498247565320) (lf 17114587343) (lf 17114587343))) (node (node (lf 918828892453732493) (lf 3359063) (lf 9224443976037650251798) (lf 918828892453732493)) (node (lf 130304007577765) (lf 6863008536317934354460) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 1071945231396356108) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 8707754990291166740488) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 7600743184681767469072) (lf 8781541981979301953572) (lf 47830836387863)) (node (lf 12819292327) (lf 7600896314765679738910) (lf 12819292327) (lf 12819292327)) (node (lf 16174948559) (lf 909809596758573078) (lf 16174948559) (lf 16174948559)) (node (lf 16711868599) (lf 7453367388276404027404) (lf 16711868599) (lf 16711868599))) (node (node (lf 85837127537679366701088780) (lf 6862900447727854010392) (lf 909834883848290372) (lf 85837127537679366701088780)) (node (lf 8523341879) (lf 7600959373956556062766) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 1062940782329954342) (lf 14564368585) (lf 14564368585)) (node (lf 1056881) (lf 1071934784022134798) (lf 1056881) (lf 1056881)))) (node (node (node (lf 22541666164741) (lf 3391789) (lf 1071986461069115412) (lf 22541666164741)) (node (lf 22542605918217) (lf 9371864807339775852568) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 725157614459142152) (lf 57729796874311) (lf 57729796874311)) (node (lf 1826977) (lf 891787497707831304) (lf 1826977) (lf 1826977))) (node (node (lf 113811198713999) (lf 3342697) (lf 8781397861293667696666) (lf 113811198713999)) (node (lf 16040468655) (lf 9371783744745506291740) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132676) (lf 1157533965415399438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648386740367253550) (lf 8781289767206029213708) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 6715326495144419672198) (lf 7526983229984559317008) (lf 1071947978161668134) (lf 6715326495144419672198)) (node (lf 12416622761) (lf 8043744273325080887326) (lf 12416622761) (lf 12416622761)) (node (lf 14631485586) (lf 88521021210650) (lf 14631485586) (lf 14631485586)) (node (lf 2056315) (lf 1125976880844701708) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431771) (lf 7379454317788934766616) (lf 8781713137456840015942) (lf 52231030431771)) (node (lf 516145) (lf 8855337975369133785142) (lf 516145) (lf 516145)) (node (lf 138003542139083) (lf 141303082745906) (lf 138003542139083) (lf 138003542139083)) (node (lf 3350935) (lf 1071934784022577166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001391241) (lf 3408193) (lf 738672809240461334) (lf 92919001391241)) (node (lf 101716168319113) (lf 6198817663272125448220) (lf 101716168319113) (lf 101716168319113)) (node (lf 972888033719779464) (lf 88519813693448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892551) (lf 6125012661583527231496) (lf 1892551) (lf 1892551))) (node (node (lf 44531361882121) (lf 3506545) (lf 8707755000186771390490) (lf 44531361882121)) (node (lf 7583703081) (lf 9371927859933582409756) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330831) (lf 91270269943828) (lf 61029271330831) (lf 61029271330831)) (node (lf 9372026984762366017742) (lf 9224047653772882788364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7969822190145161576584) (lf 9371765723749927010320) (lf 1062940778773151782) (lf 7969822190145161576584)) (node (lf 16845889723) (lf 9150404808059149271080) (lf 16845889723) (lf 16845889723)) (node (lf 1761367) (lf 1157516374705487908) (lf 1761367) (lf 1761367)) (node (lf 138004481663163) (lf 7231799294908138962958) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8191210140627843072142) (lf 6862972505321892069400) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 8043708259921224646714) (lf 1515681) (lf 1515681)) (node (lf 8389369941) (lf 1126007669787672644) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 84665750994964) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1409392645) (lf 3490073) (lf 91266444738580) (lf 1409392645)) (node (lf 99517413499013) (lf 7600878297068635340824) (lf 99517413499013) (lf 99517413499013)) (node (lf 112163609419908) (lf 9372081006510169096264) (lf 112163609419908) (lf 112163609419908)) (node (lf 8523604055) (lf 137449758998632) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321394720901) (lf 3244363) (lf 9224254824853300346902) (lf 86321394720901)) (node (lf 11068532865974057410572) (lf 6862963500321660567580) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388921925) (lf 882782497342234636) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 891787497708077064) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 3359103) (lf 90166933209124) (lf 29139004497941)) (node (lf 33538661720085) (lf 7379508364282998194206) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 738672804677034006) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980287669) (lf 747674510937079820) (lf 16980287669) (lf 16980287669))) (node (node (lf 981871590655615122) (lf 6862891440528599253016) (lf 1126010965704917042) (lf 981871590655615122)) (node (lf 16980091061) (lf 9298239969427482083368) (lf 16980091061) (lf 16980091061)) (node (lf 8120901719) (lf 141298384650278) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 7231871352502177021966) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 909835981346619412) (lf 13355786375)) (node (lf 100616656707719) (lf 7527172385566955733016) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211393151111) (lf 9372081016405773746266) (lf 118211393151111) (lf 118211393151111)) (node (lf 778329) (lf 639585917232857096) (lf 778329) (lf 778329))) (node (node (lf 25840603766799) (lf 3318163) (lf 7305649328194964455450) (lf 25840603766799)) (node (lf 130303739076749) (lf 7896026204447548293148) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 141296773791758) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 8707773004689676255240) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1252047977422454807) (lf 6641530507245635469328) (lf 8781559996377811468324) (lf 1252047977422454807)) (node (lf 3825655861) (lf 8855274911780210950174) (lf 3825655861) (lf 3825655861)) (node (lf 14027432081) (lf 82472029978646) (lf 14027432081) (lf 14027432081)) (node (lf 15503909047) (lf 9224254819355742208012) (lf 15503909047) (lf 15503909047))) (node (node (lf 121506572230797) (lf 7822131139562495524888) (lf 1062957271447568452) (lf 121506572230797)) (node (lf 12819325111) (lf 9298086850338686091310) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 1125991177113255974) (lf 14564270233) (lf 14564270233)) (node (lf 2105585) (lf 882783599270068238) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3522861) (lf 6125012669280108625942) (lf 40134926082057)) (node (lf 26940786647049) (lf 8855364980474223640600) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745221) (lf 141296371138568) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810593) (lf 1071931485487005704) (lf 1810593) (lf 1810593))) (node (node (lf 113811198828687) (lf 3309933) (lf 909811792090644506) (lf 113811198828687)) (node (lf 12819226767) (lf 7896125283639350624284) (lf 12819226767) (lf 12819226767)) (node (lf 8707854107422429315212) (lf 141296774479886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058063) (lf 738667307118788620) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7896026205551489900678) (lf 6420223621556246741008) (lf 8707745999584586399782) (lf 7896026205551489900678)) (node (lf 16711622825) (lf 9298140884738121613342) (lf 16711622825) (lf 16711622825)) (node (lf 1531274456747122756) (lf 891801247240732698) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 8389615707) (lf 675618010907705358) (lf 8389615707) (lf 8389615707))) (node (node (lf 86440483642843358226989070) (lf 7895963151853741735960) (lf 1071967769371410506) (lf 86440483642843358226989070)) (node (lf 1056825) (lf 9371873831031705026614) (lf 1056825) (lf 1056825)) (node (lf 14967070875) (lf 141304022384690) (lf 14967070875) (lf 14967070875)) (node (lf 3514795) (lf 738672804676943892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 6198790635083801870468) (lf 3522881) (lf 7231871356900223533078) (lf 6198790635083801870468)) (node (lf 828755251310133384) (lf 6715326497336932417564) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 50033081294923) (lf 1071945231127920648) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 693629116385280008) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 8707773014585280905242) (lf 82209907429036952849072140)) (node (lf 11879702673) (lf 6420223629252828135454) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 107762944606228) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372022478413690945710) (lf 7231817308207136849932) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50029859676187) (lf 7822320286348798918672) (lf 9224434977634488516646) (lf 50029859676187)) (node (lf 4094124085) (lf 8855274917277769089064) (lf 4094124085) (lf 4094124085)) (node (lf 1540282755513507862) (lf 882795691481792545) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 1135045110511911098) (lf 8781325797102559870990) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 270361) (lf 7822203197156533583896) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 8855419042361449857082) (lf 2105505) (lf 2105505)) (node (lf 8389369885) (lf 108862456528966) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 84669374873620) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 4630683653) (lf 3244315) (lf 107756703334420) (lf 4630683653)) (node (lf 98967322140804) (lf 8855256894083166552088) (lf 98967322140804) (lf 98967322140804)) (node (lf 47834058006599) (lf 9372062994310682837068) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 1157562559026380908) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479126669) (lf 3375437) (lf 8781541974282720559126) (lf 112710479126669)) (node (lf 11879686285) (lf 6862972507520915324956) (lf 11879686285) (lf 11879686285)) (node (lf 42336231399437) (lf 891801246301208588) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1071931485487251464) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190509573) (lf 3506559) (lf 7305793448880598712356) (lf 46731190509573)) (node (lf 12685058213) (lf 7379517371482252951582) (lf 12685058213) (lf 12685058213)) (node (lf 5436448841) (lf 747686058896179222) (lf 5436448841) (lf 5436448841)) (node (lf 16644735156) (lf 882782497342373900) (lf 16644735156) (lf 16644735156))) (node (node (lf 1286173) (lf 7895909108658213191704) (lf 1071986461069115442) (lf 1286173)) (node (lf 9298010295745849426076) (lf 9371765739143089799212) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973385241) (lf 891803996489564198) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002892771967038) (lf 8707610878401625505806) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 1126008766681628692) (lf 11208417415)) (node (lf 819750800968704134) (lf 8043681219631762702360) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1035941177416278150) (lf 9372081032898448162936) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 729169) (lf 639585920856735752) (lf 729169) (lf 729169))) (node (node (lf 1215997190170869775) (lf 3473761) (lf 8781388854094412939290) (lf 1215997190170869775)) (node (lf 61026184060967) (lf 7527109337371195686940) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 738678859104550926) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 1125974681821446152) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615582834835) (lf 7822122127965194256400) (lf 1125990074984235044) (lf 100615582834835)) (node (lf 8120639541) (lf 7600959365160463040542) (lf 8120639541) (lf 8120639541)) (node (lf 14698602709) (lf 1071945232067444758) (lf 14698602709) (lf 14698602709)) (node (lf 136354878636214) (lf 8781541968785162420236) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 8117414157133615939724) (lf 9150296712871999160344) (lf 9224434994127162933316) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 9371765743541136310324) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978075) (lf 141300532297778) (lf 67626206978075) (lf 67626206978075)) (node (lf 3219847) (lf 891790798524825614) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152083657170948) (lf 3277107) (lf 7453178242589612261398) (lf 9740205152083657170948)) (node (lf 57728185999369) (lf 7896161310237346398232) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502125765) (lf 738678858701897736) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 7231799291609604079624) (lf 2105553) (lf 2105553))) (node (node (lf 927837191354318991) (lf 3244399) (lf 7305793443383040573466) (lf 927837191354318991)) (node (lf 131404458746023) (lf 9371864809538799108124) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534087) (lf 1157562552718147598) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507191861423) (lf 891789696731086860) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 31337759301641) (lf 9371720687753653223440) (lf 891803992664358950) (lf 31337759301641)) (node (lf 67624059232283) (lf 9372080983420424912926) (lf 67624059232283) (lf 67624059232283)) (node (lf 12544200349672429617172) (lf 141297579786266) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8523833403) (lf 882783596853755918) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421577519247) (lf 9297915701458217795608) (lf 9224444004624952574026) (lf 87421577519247)) (node (lf 1564849) (lf 9298239977124063477814) (lf 1564849) (lf 1564849)) (node (lf 16846119067) (lf 107762944901188) (lf 16846119067) (lf 16846119067)) (node (lf 3211529) (lf 891795194289242132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767399558) (lf 3227973) (lf 9224119716864478986262) (lf 7379454317793767399558)) (node (lf 15772016813) (lf 7600770212876601507868) (lf 15772016813) (lf 15772016813)) (node (lf 181425459003467) (lf 88520081440780) (lf 181425459003467) (lf 181425459003467)) (node (lf 1621357445551554600) (lf 7453223270889304653832) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 97316511015053) (lf 3473785) (lf 9224434971037418749978) (lf 97316511015053)) (node (lf 11879653521) (lf 7379454321087469649950) (lf 11879653521) (lf 11879653521)) (node (lf 131405532717255) (lf 6979592212) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 8781343810401557757964) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1270064574955225115) (lf 9298059812248247402512) (lf 107759119401010) (lf 1270064574955225115)) (node (lf 4094074925) (lf 7600959370658021179432) (lf 4094074925) (lf 4094074925)) (node (lf 14564384967) (lf 891802896977936420) (lf 14564384967) (lf 14564384967)) (node (lf 14020102025499227553884) (lf 7231817309306648477710) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1319065) (lf 9150368770466037219352) (lf 1319065) (lf 1319065)) (node (lf 46734143692805) (lf 9150666026733141884986) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832853149) (lf 1126008769299300422) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 90163309215764) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 1204359) (lf 3227927) (lf 1062939679260966932) (lf 1204359)) (node (lf 1315079681447624741) (lf 7600869289869380583448) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459212463857246212) (lf 9371864833728054919240) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832738461) (lf 1071967772794011722) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143965709) (lf 3227975) (lf 1062931982679687190) (lf 42333143965709)) (node (lf 15704899756) (lf 9150296715071022415900) (lf 15704899756) (lf 15704899756)) (node (lf 129207314800843) (lf 725164211797442572) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941739) (lf 7231871349203642138632) (lf 1941739) (lf 1941739))) (node (node (lf 7674638256168252850316) (lf 3375485) (lf 7453232293481722200100) (lf 7674638256168252850316)) (node (lf 1378133375436881971) (lf 8043555122140730982430) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439662223) (lf 130852689133588) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731607728) (lf 738667311682322444) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120407194837147) (lf 9372026932528314974224) (lf 108858631045170) (lf 120407194837147)) (node (lf 8389107741) (lf 9150485872852442087464) (lf 8389107741) (lf 8389107741)) (node (lf 14430036119) (lf 1062939682818326564) (lf 14430036119) (lf 14430036119)) (node (lf 16980599021) (lf 7231862345302922264590) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 130849266090004) (lf 11074117765)) (node (lf 1324087980348211239) (lf 7527109335172172431384) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 9372081009808703979598) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967038159) (lf 630578717978099720) (lf 14967038159) (lf 14967038159))) (node (node (lf 774704907479523460) (lf 3391829) (lf 9224281846451064619030) (lf 774704907479523460)) (node (lf 12684992653) (lf 7527082315773431414812) (lf 12684992653) (lf 12684992653)) (node (lf 100344237589254090412032012) (lf 1062938032141598732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 9224254817156718952456) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10182981059645553156100) (lf 6715299469142098378768) (lf 7453376408669798318116) (lf 10182981059645553156100)) (node (lf 30239992635415) (lf 9371765731446508404766) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965201) (lf 1157533965952270358) (lf 7583965201) (lf 7583965201)) (node (lf 17114800311) (lf 1071933684510507020) (lf 17114800311) (lf 17114800311))) (node (node (lf 51129237069837) (lf 6420178589958019465240) (lf 8707755023276515573828) (lf 51129237069837)) (node (lf 8523341883) (lf 7379508373079091216430) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 1157536166049300518) (lf 14564384969) (lf 14564384969)) (node (lf 1056895) (lf 909805195020877838) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13745036271621) (lf 3424553) (lf 129749620686868) (lf 13745036271621)) (node (lf 1384489) (lf 7600977376260437671960) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 137449759055994) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827033) (lf 747672307484491784) (lf 1827033) (lf 1827033))) (node (node (lf 96216999387271) (lf 3211625) (lf 7453232287984164061210) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 8855274910680699322396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 882794047180668942) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 7305550241306580729868) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782161559) (lf 6715326490739862650896) (lf 909818389160411174) (lf 118209782161559)) (node (lf 12416639145) (lf 8043708244528061857822) (lf 12416639145) (lf 12416639145)) (node (lf 119861130461330) (lf 1157515274522755098) (lf 119861130461330) (lf 119861130461330)) (node (lf 13872528070709319761976) (lf 9224281840953506480140) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 52228882915351) (lf 6641584554839210524696) (lf 9224281872839343685702) (lf 52228882915351)) (node (lf 17114325151) (lf 8043618185729653817398) (lf 17114325151) (lf 17114325151)) (node (lf 14832853195) (lf 8657895474) (lf 14832853195) (lf 14832853195)) (node (lf 3293443) (lf 8781559984283183562766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454789) (lf 3506491) (lf 7231862349700968775702) (lf 92918464454789)) (node (lf 97318121824393) (lf 9372026936926361485336) (lf 97318121824393) (lf 97318121824393)) (node (lf 972891882211819716) (lf 891801246032773128) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958119) (lf 8781325793804024987656) (lf 1958119) (lf 1958119))) (node (node (lf 26939175854089) (lf 3441009) (lf 9224254827052323602458) (lf 26939175854089)) (node (lf 3288702993) (lf 8855419025868775440412) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 141297579147284) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452463) (lf 1125976880844013580) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 828750302635278472) (lf 7822230214356251344912) (lf 8707773021182350671910) (lf 828750302635278472)) (node (lf 12685107355) (lf 7379517376979811090472) (lf 12685107355) (lf 12685107355)) (node (lf 1745093) (lf 1125988427864424474) (lf 1745093) (lf 1745093)) (node (lf 139105067032763) (lf 1071934784021889038) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8191075032088930599054) (lf 7895981166252251250712) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548449) (lf 9150485882748046737466) (lf 1548449) (lf 1548449)) (node (lf 8389369947) (lf 1157554859760517188) (lf 8389369947) (lf 8389369947)) (node (lf 3293453) (lf 1125982378402168852) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1409359877) (lf 3375385) (lf 882796790993436692) (lf 1409359877)) (node (lf 99517413531813) (lf 6863008534118911098904) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 9298239987019668127816) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087631) (lf 129753177489512) (lf 6376087631) (lf 6376087631))) (node (node (lf 9887797112474236461060) (lf 3457353) (lf 7453367393773962166294) (lf 9887797112474236461060)) (node (lf 59926403915789) (lf 7379454319987958022172) (lf 59926403915789) (lf 59926403915789)) (node (lf 128657491853515) (lf 1157516373094875148) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846250187) (lf 8781397851398063046664) (lf 16846250187) (lf 16846250187))) (node (node (lf 1237139) (lf 3473789) (lf 882795691481907236) (lf 1237139)) (node (lf 33538661834789) (lf 8043564129339985739806) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 137447611514900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980582613) (lf 7231871351402665394188) (lf 16980582613) (lf 16980582613))) (node (node (lf 120409073901723) (lf 6420169582758764707864) (lf 111057654333490) (lf 120409073901723)) (node (lf 16980091067) (lf 8855364989270316662824) (lf 16980091067) (lf 16980091067)) (node (lf 1777753) (lf 1125990077601628196) (lf 1777753) (lf 1777753)) (node (lf 16980484285) (lf 8781388847497343172622) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 1062957271447273492) (lf 9597689991)) (node (lf 100617059377319) (lf 9150422813661565763608) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497927) (lf 9372081014206750490710) (lf 118210990497927) (lf 118210990497927)) (node (lf 14966972575) (lf 9224002615577585745928) (lf 14966972575) (lf 14966972575))) (node (node (lf 918828892453707908) (lf 3424599) (lf 6125057707475405668378) (lf 918828892453707908)) (node (lf 130304007577741) (lf 7379517370382741323804) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 1157555955514064908) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 8781541966586139164680) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 7822104113566684741648) (lf 9224263839749136498724) (lf 47832447000599)) (node (lf 12282290327) (lf 7822257243650597011486) (lf 12282290327) (lf 12282290327)) (node (lf 14027448465) (lf 1157536164975558678) (lf 14027448465) (lf 14027448465)) (node (lf 17114652887) (lf 882782499758440460) (lf 17114652887) (lf 17114652887))) (node (node (lf 85837127663781805736280084) (lf 7379409281792660979736) (lf 8707773037675025088580) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 8855337970971087274030) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 1157554857747251238) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 1125977980355887118) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666230281) (lf 3440941) (lf 1126029657402867732) (lf 22541666230281)) (node (lf 57727112241189) (lf 7822347312344609701912) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 1157503178686709768) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810649) (lf 909801896485748744) (lf 1810649) (lf 1810649))) (node (node (lf 96217938911367) (lf 3178861) (lf 9224119719063502241818) (lf 96217938911367)) (node (lf 12819226791) (lf 8043681221830785957916) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 909815644944941070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648379043718479918) (lf 9224011624975863758860) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7895918115861830975622) (lf 7895918111459421437968) (lf 7305793449980110340134) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 8855401012569777553438) (lf 12416622745) (lf 12416622745)) (node (lf 1744981) (lf 141297579343898) (lf 1744981) (lf 1744981)) (node (lf 8523849851) (lf 8781713105571002810380) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636696838159) (lf 7527028270378879615000) (lf 9224434995226674561094) (lf 34636696838159)) (node (lf 499769) (lf 9150485880549023481910) (lf 499769) (lf 499769)) (node (lf 121510733373595) (lf 130852689133618) (lf 121510733373595) (lf 121510733373595)) (node (lf 3416479) (lf 1125977980356329486) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187435657) (lf 3440961) (lf 8781388851895389683734) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 6346391615862070296604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 972891882211819656) (lf 141296371826696) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1892519) (lf 7231817306008113594376) (lf 1892519) (lf 1892519))) (node (node (lf 44533509398537) (lf 3539313) (lf 8781541976481743814682) (lf 44533509398537)) (node (lf 7583703057) (lf 9372026939125384740892) (lf 7583703057) (lf 7583703057)) (node (lf 100948774286038799349235726) (lf 141298384551956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9372026984762366017710) (lf 6051225687487578062860) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972878685320454280) (lf 7527109330774125920272) (lf 1071947978162110502) (lf 972878685320454280)) (node (lf 16845856923) (lf 9371765736944066543656) (lf 16845856923) (lf 16845856923)) (node (lf 48934106488855) (lf 90170758414372) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144052860663447770) (lf 7305586271203111387150) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1318945) (lf 7379481339386699038744) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 8043735281518988918842) (lf 2105529) (lf 2105529)) (node (lf 6241820701) (lf 1157562556342026308) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 882790193923571732) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 2483134469) (lf 3522841) (lf 1062940778772611092) (lf 2483134469)) (node (lf 810742502202318980) (lf 7822239225953552613400) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 116561655931012) (lf 8855365009061525962828) (lf 116561655931012) (lf 116561655931012)) (node (lf 6376054815) (lf 141304022384744) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743109) (lf 3260747) (lf 7453376400973216923670) (lf 95117487743109)) (node (lf 11068532865973856010252) (lf 8043555121041219354652) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162635) (lf 882794047046451212) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 909801896485994504) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46731190542357) (lf 3383707) (lf 1062939679261081636) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 8043591150937750011934) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8781650092016033906830) (lf 738678859641421846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16913465556) (lf 8707610877302113878028) (lf 16913465556) (lf 16913465556))) (node (node (lf 981886983952629915) (lf 7379400274593406222360) (lf 129749620686898) (lf 981886983952629915)) (node (lf 12684992669) (lf 9372026945722454507560) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 882796790993436705) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577404478) (lf 7305658328797149446158) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 108858631045140) (lf 10134610055)) (node (lf 127004935774343) (lf 7600959361861928157208) (lf 127004935774343) (lf 127004935774343)) (node (lf 127007486173319) (lf 9298276037806919712880) (lf 127007486173319) (lf 127007486173319)) (node (lf 761945) (lf 7231763262812585050120) (lf 761945) (lf 761945))) (node (node (lf 43432789811215) (lf 3375457) (lf 7453223280784909303834) (lf 43432789811215)) (node (lf 130304812884109) (lf 8043600157037493141532) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 725162012908371982) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399416012) (lf 8781559980984648679432) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1252047979033067543) (lf 6862891436130552741904) (lf 9224281854147646013476) (lf 1252047979033067543)) (node (lf 3825655833) (lf 9150422816960100646942) (lf 3825655833) (lf 3825655833)) (node (lf 16174948553) (lf 141297311350806) (lf 16174948553) (lf 16174948553)) (node (lf 139654621610198) (lf 7453376395475658784780) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 846764701413228684) (lf 7895918115857467949080) (lf 1071964470836527172) (lf 846764701413228684)) (node (lf 12819325103) (lf 9371873826633658515502) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 1157562554328760358) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 8707745986390446866446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061028098951421956) (lf 3506479) (lf 693636809342795798) (lf 9740061028098951421956)) (node (lf 57727649128485) (lf 9150512885654113337368) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 725162012505718792) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 1125974681820758024) (lf 1777873) (lf 1777873))) (node (node (lf 783713206245908614) (lf 3342701) (lf 84669375070234) (lf 783713206245908614)) (node (lf 16040583343) (lf 8043699236229295472668) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898083468) (lf 1062938032275816462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 747674506507747340) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026205551422750854) (lf 6641584550441164013584) (lf 8781532975879558823974) (lf 7896026205551422750854)) (node (lf 16711622809) (lf 9371927861033094037534) (lf 16711622809) (lf 16711622809)) (node (lf 12544200349672429617172) (lf 909815645750247450) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8389615675) (lf 738668406630416398) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664234464075638292494) (lf 8043537104443686584344) (lf 1126010965705162826) (lf 86441664234464075638292494)) (node (lf 96718788214909369626001440) (lf 8855401025763917086774) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 891820489163980868) (lf 138003676356811) (lf 138003676356811)) (node (lf 3547567) (lf 747680004065902612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7305658333195195957270) (lf 7379382255801213173892)) (node (lf 828759099802173576) (lf 6862900449926877265948) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1486237360290627659) (lf 1125988426656464904) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129453998121) (lf 738665109035188232) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 9224281848650087874586) (lf 82209907429036952849072136)) (node (lf 16174686383) (lf 6641584558137745408030) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 141300398063636) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 7305604284502109274124) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 7896107262643771342864) (lf 9224443984833743274022) (lf 50031738724379)) (node (lf 4094124077) (lf 9150422822457658785832) (lf 4094124077) (lf 4094124077)) (node (lf 14564384967) (lf 882795697723179044) (lf 14564384967) (lf 14564384967)) (node (lf 1144052309766652090) (lf 9224047654872394416142) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 270353) (lf 7895990173451506008088) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 9150566947541339553850) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853205) (lf 141300532576326) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 1071941381091704852) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 4630814725) (lf 3277083) (lf 108856349179924) (lf 4630814725)) (node (lf 98967590576260) (lf 9150404799263056248856) (lf 98967590576260) (lf 98967590576260)) (node (lf 1468220762757857351) (lf 9372081008709192351820) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 1126030759531855982) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552868493) (lf 3391821) (lf 9224263832052555104278) (lf 112711552868493)) (node (lf 15906250925) (lf 7379481341585722294300) (lf 15906250925) (lf 15906250925)) (node (lf 59929625469003) (lf 909815644810723340) (lf 59929625469003) (lf 59929625469003)) (node (lf 1639378441600868428) (lf 1125974681821003784) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 46732801187861) (lf 3539327) (lf 7453367401470543560740) (lf 46732801187861)) (node (lf 103366442524836) (lf 7600878300367170224158) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965261) (lf 1157516373765963798) (lf 7583965261) (lf 7583965261)) (node (lf 16913170612) (lf 891789696731332620) (lf 16913170612) (lf 16913170612))) (node (node (lf 15944730714125) (lf 8043483061248158040088) (lf 1126029657402867762) (lf 15944730714125)) (node (lf 1564735) (lf 8043618180232095678508) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 1157533967026012198) (lf 8120901705) (lf 8120901705)) (node (lf 17114816751) (lf 8781397854696597929998) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 13355901063) (lf 3227943) (lf 111057654333460) (lf 13355901063)) (node (lf 1035927981531660455) (lf 8855337958876459368472) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1035945575462789254) (lf 88520082333708) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1056857) (lf 8781289765007005958152) (lf 1056857) (lf 1056857))) (node (node (lf 1216014782356914191) (lf 3490145) (lf 9224110711864247484442) (lf 1216014782356914191)) (node (lf 61026184060943) (lf 7600896313666168111132) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 747686058359308302) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399170220) (lf 9224434961141814099976) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 118207768879251) (lf 8043483056850111528976) (lf 9224434976534976888868) (lf 118207768879251)) (node (lf 3825541145) (lf 7896107270340352737310) (lf 3825541145) (lf 3825541145)) (node (lf 14430150803) (lf 1157555956185153558) (lf 14430150803) (lf 14430150803)) (node (lf 139653413519542) (lf 9224263826554996965388) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 990895282853224588) (lf 9297870665461944008728) (lf 9224444001326417690692) (lf 990895282853224588)) (node (lf 12819292319) (lf 8043618184630142189620) (lf 12819292319) (lf 12819292319)) (node (lf 52232909840411) (lf 111061479538738) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 8707754993589701623822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92918464454791) (lf 3309875) (lf 693636812966674454) (lf 92918464454791)) (node (lf 89464347826477860678565896) (lf 8043744270026546003992) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 110514274869385) (lf 747686057956655112) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 7305586267904576503816) (lf 1712289) (lf 1712289))) (node (node (lf 927837191354310790) (lf 3285391) (lf 7453367395972985421850) (lf 927837191354310790)) (node (lf 131403384938639) (lf 8043708243428550230044) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 88520752545812) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485263) (lf 909804095509004300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84628054252200188107210772) (lf 6715398548333900709904) (lf 8707755006783841157158) (lf 84628054252200188107210772)) (node (lf 67624193450011) (lf 7379472340983537303592) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368581) (lf 1062938033081122842) (lf 14564368581) (lf 14564368581)) (node (lf 69827243499579) (lf 891790796242714638) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 122606218076303) (lf 9371702677753190219800) (lf 1071986461069115496) (lf 122606218076303)) (node (lf 1564833) (lf 9372026953419035902006) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029609626) (lf 141300398358596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 909809593067159572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7379454317793767399556) (lf 3293509) (lf 882787994900512790) (lf 7379454317793767399556)) (node (lf 15772115117) (lf 7822131141761518780444) (lf 15772115117) (lf 15772115117)) (node (lf 181425459019851) (lf 76974471151628) (lf 181425459019851) (lf 181425459019851)) (node (lf 1621361843598065704) (lf 738665112659066888) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 97316511015049) (lf 3506553) (lf 9224443978236673507354) (lf 97316511015049)) (node (lf 16174686377) (lf 7895963155152276619294) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 8657895444) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 738667308058443788) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1270064576834273307) (lf 7600977371862391160848) (lf 1062957271447273522) (lf 1270064576834273307)) (node (lf 4094074909) (lf 7822320299542938452008) (lf 4094074909) (lf 4094074909)) (node (lf 14967038151) (lf 909817295487451172) (lf 14967038151) (lf 14967038151)) (node (lf 14020102025499227553852) (lf 7305604285601620901902) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1319057) (lf 9297942723055982067736) (lf 1319057) (lf 1319057)) (node (lf 1459212463857270853) (lf 9298239979323086733370) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832804045) (lf 1157562556476244038) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 882795691481792532) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p40222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d40b452a784f24a9a95cc6910cc94ace0b880b303f207940b892b302ee4ae2962c37906660d3c1a9834915ee2be4961c3030742499418b52c18ce2199295fc391257b0be41fb52bb83fa059a95cc3df0166079c1e186470c4a18bc94a89f90172294a95bc1f903c94ad63418664a5670f7c05981e707720f0c323862f252a4ac651480b913d94abe57d835313594ab62708422a55720a41eb87d510e54aa66768cef07ed2e264ee816d17114a9e95281e507ee268c32c9294a54b07e40fe89a2a547098c10e52a18d124a2a94fcb0d02da269a94ec5670a954a6e249847ca53319ac11f52978cd619920b6c1fd0b6a05b294ac1fd02d94a4e0fc83b903c91fae3f5890511252026337866d00860022192c1c3008e0124007800d064a202476c5291818649fc443528f8d124a12946d1ef11254a2e3348664a5131a3433252878d1a4a163338664a507030c940c83f24ff23cc3f6527d8d26124293dc42324f322143de889308f549de3cf86670e7d49d648b8864a4e71a2433252718cda1102934c475094d499e3f687c1107e08a2931c6890dd935c647588268f3b1e9c30c879c919f1e9c3ce48ad8f5217d41eb81b310da210648588228f731eb437e863b87ae23a44758870864b070c023804901ce18ec3dc80b9064a20261938808864b06740258047009207dc0708325070e002c008801301c2233c42080a9092611ec93388908f8b060440f87c5112e11fa420c0a701520a8c88784b722250c960058011033a233c6b88325101115ce48588e4864b003c006832510d621b43ec87cf115a208c0d986330c6e17cc2fa8841084615cc9344841a4ce220a3dcc1c30c760674023804901c200440059263064e35c442083870f72233e05382a30552445a3dcc0490452002c070883b0f72233c05484930d4935c66b8926b8546029a420c049008e070c93183270c76067407381f7001e0034192886d0f9e208c0d985e90be617d44208228a4d31a9409a88cf1206200a420c0e100260044005883b107a1ee43de88cf11261a94935847d24d2029a31dc0470092039c0fb800f001a00441c18293109a21443e787d310da209c0d9863b064a202609988090f8a21041154325864a0ca41eb526f922e22b2936c903119d49ae05484b7097a45fa934d191056a444a933c7b9119e1a92932c86110c61f3c3e8886d104a0f5c31d81b2a4c70894099884116ef237c4044b758cba194c0188009004a008426b4b718f6a1ecc5bb8b710ce62dd2930d2430845497e45a888aa4bb48bc23f47bf8f7e000292dc02f01b149661149257841649566f5883aa4a70054907800124a348b440e47cd8f9a2202927c0010f8f1f243e3524d88fe4864211524b8f9a211240cc8190442199c65a5249908a109c923c7cd1119491648287eaa487222c45a8842a48300940044bdb8f6a1ecc33b867917b52256479889490331ec43d7869110321dba91fc01f041948f63e68838a47700a425b8418a4731ee4418820ca46f067c00a8092a40b1ed43d89204a46b0a348fec00123fa08323fec9030ff9483e0cf817ea40b0a9435c4d8d858608b26b2c3310e7133ce2248422999300a40044cb58f661ebc1f783e10e6e1ce42c4833090331a443d885d90f6a206465a92051b9932d66a785b90d2a32d46c68cae996b37043d987b11926128423e88910f721ff438b87190a9e0c246798c7b833e00540934c178df2305a40cc6910bb21ec43d788190ee121661939234903316e440c8d650d2a0d646578d8d0f661ec438b87190a9e14f42a08567061248dc42c8215050e0aec42d87b30f5e21e6190873a90b70c1c11691ef10b521661ac865d0c960fd41f983e1043609ec0048859006e00ec01781e90a1a042c06e48598f661ebc39d8321060e216442d87b90f7a21e441e822d0586334463d8cc9196a1284907523786120d643d987af048e1cec1909235860e216c919c7bd107a08aa6c6c7b30f6219743298d8d099a485e2b387169acb1ed43d88d651c0a481635c8e19854a32ba6f5c903106135963da87b11aca124c35b8caf1b1a32ac24e8de7005648226c6c65307ea0fa401382a3037602ba657c7b30f620fbc1f48cae9acb1ed43d987b108fa224444a87b90f8221e43df8d650d6e1c5c2a785671a0a483c6f34d658442197432983f507e60fa41f081bb1aca134c2668d050052363414380a705c203ec9028c729b1b0a8c6c4801b000135963da87b30f620fbc1f486b9054a32be18f871890330d642dc87b50f6235947049217092634246f58e190d720a3415282a91b1a32bc00d819f02fe024c40c87e392061f8a90bc5b90f6a1ec435b8e191a1237ae3d987b10e2e153c2b392171bd5217646f885ca46311f4917c001112a48b647987bea45703ec01780daa45347bc1145227803e0822912c89908fd488e9098402913322d444c52218076002290fc4df243b11fc90dc427243347cc44952178936007490ac47d080e484e4489211920621e2907c01d080d48363d987af0b0a1cda905c0292413159c20c520788121332902c00f0001480e01b8008a403082c8ffc00123fb20c448187b6a3f7006c14784a1033e024a8fcc02f001147de24d8406a3eb1ecc3d88718a3e7241444251f18b0e15328f7c905107947b626f8426a3d71ed43d782d30ddd47a63378738a3cf197432c842908cd) (ReplayFast.packedGroup 6 0x282c18b8a23143e264c51083a72585282e4ca8a2f141e28cc518833d075a22b24c8ca0b13222824506931b8bd206ac2ca92eea6331f5c4615315825202cc0fc81ed0c6218ac312860b03ee4c544e3898d13be275c4ea837f03561e9c2f4882110361f644e988b30b8a4c5e3a8870f13b94c5605981f903da18c4317862b0c4a192c3248647256e07dc070930d0332001c9388afb148a4c44989c7a7261d4c461178330a4e349c4237530f9422281418b8a24a61b07e496882f907160fda968c0a725a136460fc8129016601146c883db03da191c0b4530b8b2a0f4a983c7d111f14bde0d692ef8c86208c48588b89b2307e40b3481b8bc64bba402d2ab03551ef61eb829310da0796485884c816304a402580470092039c07481f70166003c009801102e2070c05881e507b60f8c1f692b71b22262c4d1834d068e0d544d489ab137a1eac18b817b10361ef44028135037617862f085fd0c0626e44da92ef8c1a4c1a965c40901550c5e1d083169b230fb4094804525950f4e3d58319064a21820f2c0b1038605c402580470092039c074800f002600340088045001636440f2898b134626bc0fd92ef07b20f741f083d30376180c3038609136a26c44df9309041e26941c292f6a61310647ff52f78bd64bfc4dd85370e121a5497b48bf8d1619922adc1fb0c0e02940de43d3a5de0f640e18047008a004c00781f701d2039c0b880b11b2207944c581fb135206ec2f085fd0c06181c30489b9136a26c44df83d30f5222fc3ac87810ab62432983c5910aaf190c2ab88b9260b242c45348bf873e26b40bd83b50776206c4d589c10f7a0cd43d3880507ae04d443985910c2a1f163ea88bf0c85129e1db930513590f4e2f592ef073e0794022800d002607dc07480470096070c0588d9102520f4c1ba89ad02f60eec1db881b13824a7c3de80b9100a04d42c886150c8622dc45c87d90f9e245444f8799094e170c3e25305873e0ef41e289ab13824c0e3d38316a5df070c02380450022003400980e901ce01240b880b11b2207944c581fb1346002c97783930376180c30386091af626c44df89a5070a4be297fc5eb0d364bda932c42d0085213e3d887b30f6a26fc4de89bb0bda0e142cd86990aba0a6445488fb109d35ee1c982f924ca083c05284191af54bbe0228011001a004c0fb80e901ce01240238171038602c46c881e51346262c00589a925de4bfc1f292fd872e4bf2980c409043e3ffa97fc1fb03760fdc303860905f226c44df89a507024be297ec21f04f14bee2c785b30b5a26f44da833d0bda2bd297cc5f10d3a4bde14c84ab10a6228e46088a2a5eb0f5c46792f390d64bc648b8914a5df003c00887a50f5e1ec43d989c1137e26f41c0833d063221843e7886d07ae0e9c1d6817b0266206c976c90510094bae3d287af0f621ecc4e089bf137a0ec4974c381067a31fa0f2c045008e05c40588d91025202cc0fc81e503ce0f0c1ec86450c5e06ec6b84afb93de02e451b431786ea0cd418183d715f60c5a973c90b10c14b9650080b914b54b864f580b914294b7e00492c584ee010423752b393d202e45034d71931e02e44cd4c7f86320f5c57dc861121621b257ac7ab0aba229c192c7cf11ee1d0a058c1c302e204a4023804901ce07dc059800f001a004457a874d01620ccc1ed83e3256e0c944d1834d068e26a44d58af706e24aba192c3e307b60d4c962837115f502c657a8325038604a402580470092039c0fb800f00260034008804500164acc6c889a3135e02c46408edb1daa31fc63e8ed704c24b7c1fb92e51352083c4d2838325c226d42f78d70a5c30e0c20489b10be606cc41387d310a20a6434e92e0a5cb0e7c1bf92e7136a17bc97252e786fe0e7c20489b10be64b960d988230f9e21b41eb8335065a26aa96fc2a1043e0e2476c836113592076479881c8163011402381292566070c57a8d9125be02c2970c715137d4b7e02280470092268c1ee8279033a0384005926aa5870cf445640b1808a011c959819d016135ee6bd8d7707ed02c6023804913461d34070800f00260044005926b1ffe02c415380a6816333a467583f705f20bfc05889a51376131c26490070f264b7a57ac325038605c4094804b008e0124059800f001a00440228af525860f6c95b92e0a5c719bc12152e1a5c2268c76a82631dad4b861f6812925954b7e34c89bea5bb1a0c35e52c3808a011c09492b300160044006800f03ee012457a80e7064a4b0c7738ed7059e4b6e348836d05154b6634192d78cde19920b3c12902cd4b0e0e192c2a5ab209c3e9885105254b4e63e83f6a58736444d192c3134a0e0c9688c811daa31f476b826107ee0e544df85f51ae30a4c0d98d7110a14b4610f8ed4a5870be46408ed518fa0a841fb526585f20e441078c8b991632241fb4d9182524aea57ac19d038605c409480470092039c0fb80e10166003c0068011008a002c0538d9106660f6c95b8af513460d341a389a913560dfc57b92af04f649944d34af786fe4b0a57ac333069e0d4c1a492c515f62be457b827b06fe2bd4932c3a924ca0c626c8c0e1033a029c05992b31b220f741ef816713460a8c13c455b8fa222a42ad52a7881211c26c8c171053a0a9c15192a69b1f363c6c883f6a59f07f494a865907ed4b360d98319104a218e47d8862a5970d4c964cafd258f)) (q (ReplayFast.packedGroup 6 0x12407080b3001e004c006801100164c341f883f305f2029c76d8ed504c24bcc76b819706b2216476c530da5ca029c6408edb18fa0fdc1c4819725e714ac31092bd1442198424085ad08314b96107839125654b8630f86608dc71b8c33252df992e326c1fb52d5881217fc26752d38c4214ac240851305ba09da4cdc99b140e28a45058a14a5a3262c4d589ad141626a2384c7b50e1106ae6b8811103554b0e007801100160e2c958d26b2565364605c80b7253d06ae00588b31ae2061c058804701ce003c009800d008a4ac40d583b70325173e1da8ed913d60c9c6c88ed683570f841ef80e1016606540c983bb035614ac95f86210a1e173c96185ad0cc106ae0d587a725c94ac60058d71030e003c006801125614af62fb85f908314ac6070819325a20e2c17c92b32562320496952b399d633a41fb52b181c249aa94cc531257e1884240850ea4c70f141db83bd26253b4e34686ee9b2319bc12249f3936602d44f94d7181620384007800d0022002c4c84b3d90da0f5a586c3c5076e0ef495e931295f71be43674a69826228520d5c3dd073e07dc6b892b306fe06ac41187cf10da0f5c19a92e1065a09da510c52b25aa19824f5c9ab016a27aa4c8cfe924d63b4a459c129008a4aea44ec3bd0e7510c624084d286c70d8c05c80b716190d8e59e80b517590c8e2d585b10a91061e05881290096011c02480e701d207dc059800f002600340088045001607e46c8818706660f6c95b81ed0c161894315862f0c620c8c0c2818306c6277c4eb89cb0f4e0e9c3af8431068a271c1ba88658f32171697983d68863277c3d389c9062e271c1a8873a86c719241f783eb07b607dc059834d068e0d549898a0d06c60024118804305c210c434682890dda1c24152827286c707dc95992e1062e4ac2191c129016607e41ed81ed0c6218ac312860b03ee0c8c4c689df13ae27543d385e9103606b44e9882110461f643e788b31172190c2ca85c5262e276a191c129016607e41ed81ed0c6218ac1a383550e75061e6c881f90252012c0238049016601140058991077e0f0c1918187139a271405c89d10c5e14ac0f38183257e002428a92990085061e1918991078e0f0c1df83b907c20f741cf8d9103f204a4025804701ce03a40fb80b3001e004c0068011008a002c1b1862f03ce060c0c38865148a28944f78a11262628f43d3875f0c22104c44e86610b1e288452083390f3224543ec88f50e8528862d785a91472206c51d489d8c221e9c2968529147e28d436285e50f3624543ec889d09561a6c4f189dd841e09e2209c6030c0e06d42098eda90cb14ac95f850f0a2a1a2c004848f24ca08dc3778709096a11aa1b1c991078e0f0c1df8d910096011c0228afb06c6191c324862b14650d8e0238d9113220f0c008800f03ee039c1dc92b1077e4b841e392e50f4e0c5c9598045064607e409480b30016079c0c1818701660d8c404c8090e710d8e389854a864726441e383c3077e0ee41f0839f1b2207e4058804b008e012407381f7001e003451089cd131a277c4e589c9138a1e9c1bc80b90356274441088230c5e14ac3ec87cf10ca21b41eb83390646276c1b185b30ebe1d4c33089d70bf62772510c991078e0f0c1df83b907ba0e7c6c880b10096011c07381f7001e0034022800b14424af493183c707860efc1dc83dd14d14af64cb8a45144a28443d383790356208441187d90f9e219443683d706720c8c52083630ea61c445215263a57a169c96f4a6981c24b949588d710f4e0de45348279041e029c76c4a2193220f1c1e183bf07720f746c8804b008e039c0fb800f001a0044022800b14424c4c98685a724c54c4e9898a44a61b4af496fc5b30e754b5622e850ea587120405484191db54afe2168008a57b01140059263a4c6001c57b52ab8a1e145434586ee95ef14ac57b846ea4c714ac96f4af78856091413b4a2183ee4b849588d712566282e19a8af6932336440fc81290096011c02480e701d207dc07080b3001e004c008804500164adc0f686450c8e192432586250c5618bc318899103060614510839307ee282c4e689df13ae27544e889cb0f4e1d7c40d80b913a6271417882f7037e276405586c3081240c423490330cd2498a505c39307ee04a41798a0b15f528860fb8a21138e277c4e889cb00121e9c05c8317138a272411c833094434aac0fb8a0b15f64c449874991825202cc0fc81ed0c6218ac312860b1b2202c4023804901d207dc0078013001a2644510898d13be275c4ea87a70bd2206c0d689d310461f3c45c86430b2a1c4c4ed52ab8f4e282c5224a2180160044006800f01ce011c09480b11b22264405981f903da192c31792bf03ee288495f83f701c249c6053831d1da929a60fb92e51ae24b840d583ad06464aaa519c46f146319b439f4a2185e635c45108a2f87064b540d54a2193c202e44f24a0b88de19b4938873f00820cc24c8c129016607e40f686310c5618943058d910162012c023804901ce03a40fb800f00260034008804500164c545068991138e26344ed89d713aa0dfc98d4991808e364409480b303f207b4318800b008a00440068013001e03a40738049009602c498a8a0d0c561894325860b03ee03849868a0b132128363d387ab14d1282e09480b303f207b4318862b066219bc39b4991a5a24af41b989910732) (q (ReplayFast.packedGroup 6 0x8cc39f45e183ee02cc6c885e10c9e169c2d985ad136e26f44da87ab103626e4427c5490c170e4c0fd818b0375178629584a7136e178430589bd0f5608d44da881b137210b41f0884f1af6269211ac39303f6180c0dd8111257e002411a80428c1714ac3d98713085a1c444da89b9137e1ea440d45e1894e0cd450784a7136e0cd42f0442d83f6280219ac52b03f61ecc519871308e218b420c86070cc104d6005804500220034009800f01d2039c023804b030e05b40b380b1025207dc0598135039e074405b842d0c16163c32c85a70b6616b44f489e103560bcc0fd89ed1432298c19a87ab062e0f4c5158373141527b617981fb0262287c50b87ab067a27b440d83f715ea286c2f592d314252786528879d14d1182e17989fb0c1614ac4f084a70f3a07ec5018a1914c61eac18b8a2b071a0edc50783f6940704c450f89ed1406283e3d7873a940707ec1fb83c5076e288c50785c5143628062fe927093db0cf43d5837318fd182e17981fb0f3a285419a8a010c16295c3d5831714520e341fb87b113da2962500c3c5076e296c9818a2893f7281c25389e9941204c43ce8a0293c314ac17987b30c16263c23783c5077a28c2216c0b503f604a40fb80b31b2227a4295842d0b1e191c32786590b4e16cc2d689f713fa27d43d5833d10362bd44fc85eb13e2120451084cf014a4a6410f89a7831642ca216c52b016a07440e781f7085a27f43d5833d094e27dc09889eb13c2269c3d889ff13db0e0463f49a783f6269c33049e18bfa180c4fc881b13e9269e2ca833d0f56188431689f9140217144f689a705f20bfc4f089fb06fa0f5c435886d10de1f643e787d1122a213447c88cf0532201e37c87448b8b0cf43d58a2e894f14ac214846e885b14ac05a81d1039e07ec0fb80b30f66263c23889f702624bcc4f589f90e4e28043d3881b13ea1c3c5bf89fe826b002c02280110026003c07480e7008e012c0c3816d02ce07dc4d4842d05760bcc253879d135604d430589bc826b05b40fd8187008e039c0fb800f00221eac19e83170b8a26b4061838d0fda0fdc3e087b1100e26fc09a838126151e76179822f04ed171619e87ab03f60c5c4d6838d07ee1ebc3d887b5138226fc4dd83ad07021b0c2e2879c8c1707ec3d992fd07ed10b64d481fb025207dc0598d91253e10b42c7864f0b4e16cc2d692fb136e26f44da89bf0f560cf440d839b15ea26e40dd85eb03164a644d8442d93524bac29581fb131e26dc2168b87137a1eac3054b878a5611c439392f3138226e43d386110762206c4da870f137e2dfe1c085e70ea22c363cc878115ef245448b89068bc326f43d585e10a5607ec402442d8a5611bc216842b15ee091417c821f04e926462ad89b08c17182c2f086608c170cf43d5860b0c4218b44dc89c1076226444d389ad145f0dd43af8864934f07ec1c683b507ed26461d8833d0f560be417f89a513760df436292f4931f14ac0fd86270852198423486031167181c20c48058cc20d3e316873a82cf07ec0b341ab877a4c420b6c1870162012c023804901ce07dc007800d02da0ccc0d58805139a2bf4547834f06ae073c5b288b3170d2016199834d06a60d5450289af132e264452041ab82da0ccc0c380b1008e012407381f7001e003402281ab131e268c4c680b5039e02dc4e289d1133620141bc8383139609ec4e1499b8a560fbc1f587a70f5a277c4ec86eb0e0d263e1f683a982524b1a0d5c16d07de0fb419981870162011c07381f70166003c009800d0022002c1a6834706a60d540d583a913363b6c76a821f04f6263a4cdc353068e0d341f783ed03ee038405980a724d609ec7ff898f832e4b4405b92f313350ea60fb89eb131e02d41d4898b135222cc4de498f934e263c4f489fd1323073c459c37f0f56201242cc0b9016e269a0d5c0e1132105b60c380b10252012c023804901d207dc007800d008a06ac0b689cd15fa2a3c94a81d10b1e16c42db8b7f170e17bc3d592f682db06ac0c380b10252011c02480e703ee0384059800f002600340088045001605b44d1898d016a073c0e880b7138a274442c88b319023b6c76a8c7d043a086c979839105e2065c505c3b707ed22ce0058011001a004c0078045025205b44d1898d13a2216429580a91166271c50583df07c20edc1de8197139218842fc81310cc2169c4ea4a0b8016029c1c882f1001e004495848b3931a003c006801111660edc1de89cb14162722459c00b014e0bc4961931490b3338c7f48ce71fde339410e821b25e60bc41c889d707ee17a41e283b7035a277c4e588210ebe1f6448a87988b9f102423441ab830e02c4094804b008e039c0fb80e1001e003400888b3035626bc4cb80b5039e27bc2e78c811daa31f458682f3145e0fdc15089e28b9f003c008800b014e173c98992628b9f265c007800d00224b9413d9311140a28945058a10835735c44598187008e0384059800f0026003400581ab10b20f7c1f093131db64c5c9798197076e173c0038194a62f061c6b88859116604a40258047008a36441db93158222064a989c3d9014e4c36107831ea4e318843304859835622cc0c381290096011c070800f001a0044022800b10b24b940538c8118fa364493882f307ed49c60d58011001a003c00580e125ca49c26c8cd9113e54b9617c92e490b306ac1848d71030e) (ReplayFast.packedGroup 6 0x2062199c845248e109218bc587088108e60888008842f1c2c6e841ab8f6a1ec434386b6830f1ebc316866082db0be4107826e82cf059c1bd83771531059e54a8385159504d629885ce81d3192c3d792aa81630f8432581ea8097012c023804901ce03a40fb80b3001e004c0088045001602c40c3816d03f604d419983ef02ce06ac4d189cd016a073c0e880b7138a27444cd852b0472274c19a858f0c8e193c2d385b313aa276c098881b1392275c1a28af50bd6273c2408a21099e029410b89a7253108e629583ef03f604a430185ad0cc210b4316862713ae277c4ea813113920d2c1a289db138e17144e58239069e180c1f1823583f606ea0d5c16707c60ccc09481f701c202cc1a6834706aa06ac1d480b7046a284451b8a05148204c43d58a3b261e104c1a783731472166c1e9837d0702278c521855b0c120c5a1b9c62707de07ec30185a5062e14a4330434f8312002218bc3e303f60d3c0de423586aa0d1c1a6833306e610d418b8235100e2824531859b07a60df44f3837504f628aa18bc355068e0d341998a07142a295c52787ab0b360c5c1e98a2906fa09ec4f244358ada04c44038a15143e166c57a852b0f5617ac4df8a130c42120428986eb0e750dce1aa834707de07ec30185ad06e614ac253880486e70d541a3834d07c6281c50a8a570f560c5c1b98a2887530d541a3834d066607dc4d789a9135626f43d58317255e0ea44da859b07a60df413d89a487530d341f180e106e7180c0fd81bf04f64c04055434f84f602aa0d5c34702ce21644f589f3035602d409889ef13ee08d62d384a68357059c42c89f3068e27ac1aa834d07de0f8c19981f7135e26a44de87ab062e4abc0d589b50b360f4c1be89a5046a169c4db881b15ea26e42f5818d132108d6295898f085a26dc40d89b8835721644f9852b068e0d541f781fb0c0616b4330898f069d059e0fd812906a60d240d5816716ce04c45c085ab02d106ae1a981fb02524b220b3c1fb075104d60b681870252012c023804901ce03a40fb80e10166003c009800d00220114005813502ce268c4e680b5039e074405b89c513a206ac11a87a50f621ecc5c489db06e6155c4e943738f6a27646408ceb19ee102410d89cf056a1a5c6824235846a0dcc4e983350c9e169c4ea881b109e275a11cc23924c90dce1c9852b03f6180c2d68661037e189c4ea813113920ef41fb82f10156102410d8ffe835704a44e381ab0f4a1ec43d98b8925d2276a0d5c9c7139a14ac11a81ab13a60cd42c786470b4e16cc4ea89db10360cf44eb8af50bd6273c240850f0a2610ac371433593a614ac216833513ae206c4ea41ab939a16b40d543358a5607ec31384290cc222cc23442358a561e9c3d689df13b21bac17b87068357273429581fb0252180c330862713aa04c44e483bd03560fdc178860303f64c0405581be835727341b983970736270c5c492f92602273a09ac16d03f6061c05881290096011c07380e903ee0384059800f0026003400880450016059c09a89af016a073c0e880b713de28dc17981ab07260cd41fb8235078a0edc1de858f0c9e29145128a11026228ec2d28a39143228f43058009082710d41188042866b1ed451f87b114860f846408cf725ca278c05586990992341211ac39305e607ec1fb83c5076e0ef45228a25142204c451d8627046a29042098a390b36286451e83350859104e1c981fb0c0619840df85290156083c20a8ffe846b28940fd8713147208d42098661066b14b42948a3f146a0cd44f1820f26110cd61bb92fe846b105c7f741ab85e607ec502926303560fdc3d287b10f66290c9748a4083570e341cd8a430f5206ac987413580160114008800d0026003c07480e7008e012c0c3816d02ce07ec094813507260cd411a864f0cb2169c2d985ad0bc20bcc1fb83c51139178605a81f713ee27f44fa87ab1036213c4fc4235816e07440e781f701c202cc11a85e10f4a1ec43d986191012129c52b8a59149e155e2cd855690131e743d98a0e900f285c0988a5c8c330f846408cf725ca4b2a2f0c2f3072607ec09483f7078a0edc1de85e1141a18642538a5b1452285452b83391012293c2cd8a1914a617f430f86610a6214dc5238a550bd6190c45b88b911761f643e787d1122a227c47c88cf100e12aa30cc39303f60bcc1fb83c5076e0ef42f08a0d13c214ac2168619137e298c5328a2b14ba297c2cd8a18937f04c450b881b143518661c981fb0c0606ec088819a8bc31c4c4f48711094e296452d8a29149e1ea4501423583a202d409481f70166364425389f7026227ac11a89f50b2217843d287b113fe155e2f685568bc314ac21689f910361ea43d589ff0e2227f219ac39303f607dc05985e105e61e7419a86590b4e16cc4df43358f3a18644d984a7066a283c179839303f626fe1fb83c50e7518663ce89ab05e627ec3d287af0f621ecc3da89c1137e26f44dd8619075a0ce436188cf122a1f6443583d7070a27744d249fb8f3a0bcc1c981fb07ee0e7c1e283b7138226b430c8a01141626f440489b50b3627ec50c89b90bfa4b8250cc7a70bc61d7c4f6c64313da1e62404c53f1011282e3d387130e2226d44df8a0386f61d4c2f68b0c94030e4c0fd82f307ee0f143ce89e893f718643d385310a6e26c44dd85eb0d86190c46789eda5e222da4f4c2f304ee)))) (q (q (ReplayFast.packedGroup 6 0x1f4447c8742842b08040d587b30f5e30743d88c1f0f6a306c32e86590ca60fd41f983ef07d208543398675180e2e34474898503ee25b41078bc1070206fc56e899b08de09dc0b78671149a264408a8d090df234124cdc33d008a01cc52685a3022a058c18c92e71021264634691ea931f197432c83f307de018c962496d8f5e1ecc60e87b5183608543398c070cea2e34474898503561ec460f865307ea0fa45d08699195602140df8adc91d319741fa83f300e2042a459c16f1499223e3d987b1116508561f481ab0f5e1ed460d87b1183e384434c8ba119461ecc60e87a50ca60fd46e48719042a083c5c681bf1a020d0456e819f0bea0e1c6ae81110012178452685a30e8e23dc3e7870b12121e023eac5950e8d1f36201881b0411173e411890b1021138e3e988e888b30fcc1f48009042a008415c442f98d231942248c6e83a71d1c22c88fd11d6223a065c3f307de09c413b80b1804647e2052c7af0f6a2f7c3d88be30f9a1ecc5f080cb17a219cc708869717a61a645ce859f07de0fa40e98081013e02944b68ab901621c641a0930d16dd074e3d787b517be1ecc5f080cb17a219cc68087b117c61f34708869717a61a645ce86590ca60fd41f983ef07d20ae465181bf1572067c6ae81d3144605bc0b5810d16e9074e10087af0f6a2f7c3d98be101962f44339859f0f4a0d0c08a8747177a23f410787d316de2124176805504bd032e3d987b10e2e19740e980450cb211bc4c7840d07f21f343d787b517be1ec45f187d517a61a5c622851f0be2074c02287b317c21e941f983ef085e384433a8b6f04f209dc33882450b9e020425584e3113e1f3c45c864301961bce15180aa81971ebc32e83f507e6042406680cb0de5173e3d787d517a6074c022865d07ea0fcc08585cf12d9263e0e980450cb21974234842f0f5e1ed45ef87b117c61f545e986970f9a0fd41f78d0502de288c0ad8d3b021e161c0a9442f8f5e1ed45ef87b117c61f545e9869703a601143e6864b07ea0fcc1f783e907c200ec01f842f03da4b3c69d8bd9164e04b451147d583a6011432e8659254e270a390c10d0011138e0e980450f5e1ecc5f0865907ea0fbc2d189c481631ec43d78be3070e17d43da8bdf0a4e0bbc0fb87b317c21e941fa874711ee23e43e787d110461fd445d81b101ea190c0b881cb016602c459341d38f9a1ebc3d98be10f6a2f7c3d88be30cba19641f983ef131e19d45b781d318e611c413c86990d2e2e745e9820f08121c820e9c7af0f6a2f7c3d98be1131e19d45b787b117c61e944d3807300e2288c4b681f50b46149c0e98bd30be21a5c2e7808101f21fcc3fb87f90f9e1f4c3ea889f117a23b425584a90c861bec1fc84e317aa479c39d45cf8f5e1ed45ef87b117c61a5c3e68cab010e173a0e9c7af0f6a2f7c3d98be1131e19d45b7807112da01cc51189ab134e1f3432e865303a6135c204899113362e7404285cf8b9e2ae24cdc7af0f6a2f7c3d98be10cea2dbc3e687b107e60fa415c820f0e4126463d887af17c61ecc3e687b517be0fcc1f48cab0d321c845ce820f0571074e3d787b517be149c3d98be10b4607d43d88be3010203e43f987f50fee1f3c3e887d3104621344098871117a05840e98ab9014a2e7434c83850529074e09487b10f5e2f8c3d2864b07ea0f842fa83870c8606c41eb81d302e207a4593498f8f9a1ebc3d98be10f6a2f7c3d88be30cba196432983f507de270434c8697173a2f4c4e589c31336135c040809f014a25b455c81f705de17d41c3898f0fe61f3c41181b1036626442ca85a317b2288c29f89a516ea05aa4e5c7af0f662f8432c83f507de0d0c4d589c582de288a4e1c7b30f621c5a4c7c081013e25b40fb898e93831f3470849bf884a26f620289b5a422220a4d5c34106862dbc0398a22934f0bb41778b6f00e225b24d2c65907ea0fbc0b7499b8f9a1ebc3da8bdf0f622f8c2048bd30d2e38424c8c1710f9a1ebc3d98be10f6a2f7c3d88be30f4a197432983f507d206ec55c87471012067c47c86990d2e1f445ce8bd30fea135c04f896d05de263e29380f8908f0bbc29386fe90130e1c2fa87470f0a23dc3edc90b12111f363e68201195d1f363d787b517be1f345b782ed0f662f841a088090d2a1e9432c83f507de1f6c3a3863d0b461bfc51188e702de1f44022884704bd245632e83f507e624523edc7af0f6a2f7c17687b317c20d043d887db0d6e1ae440486950f4a19741fa83f311f223f43e887d311ce212437f825f0a4e01144b68915813e042a467c01f109e101a459c3090e31227667b887f87fe007c427c881108b48f410647cd8f6a1ec43ed86b709261ae414688090f66091c38b87190a9e159c184820f0f9920e692a822a8f9b36146ef8d0100361f34102481b906e205e45a887e8f9b20e43e6840690131f6c3d787b317c21ed45ef87b10cba196433a867316de2f4435c86b70e2e20142048466900f1f5c40b48058f661ec41f983ef0cca1c64338820f04e11f6e3d986630f5e1ce2379cbd50c362c9a378c84111ed1b8e20487168c331bcc33186f08bc319641fa83ef02d600c40b745cf8ca60fd41f481be8b8b0fa41f0881906e1163e1278b968aaf19a422044a783ba065221ac65d0cb200a401084708827056c1e9c00100ba0dcc3db43a990760dce48187da866b1ec43d7876f0bba) (q (ReplayFast.packedGroup 6 0x299c1a185a303ea1e941178bbb075e0b8c4cd418391f6204a04ec3ef07d2009c18f91f480bf018c02f87af0f6a197432c866f013a00246648021241a11a42178c10813b1ebc3da83e10c960fd40798063065e07a40b887b31872050c53383430b4607d404087b118761e9404e8aef0bea0e1c0d886f10e8503ce03187af0f6647a2074c86f07ad027632983f507d2060c0dd406380c6027402f80c9821e0022031c09d00be1ebc3da814314ce018c00480c58f6a1ecc3d887af07de0f841988717014a04bc29f8c2c813b050c1f983ef004e008413784350d39018e1f983e1013a018c06282e1018f19a494440c580be1ebc3d987b51872050c53383430b4607d404083f307de02cc0628045004203ec0b0898700ea204c3e882710fea0a8c07882e71745031662c8d1f0f6a1ebc1f983ef1a6e09dc0624063813a347c3d787b30f6a30e40a18a67068607d404087b118761e945dd80c91a7e0b0c16082bd1972031c031820105462e8c1c287bc81931ed43d786691da503161298b96813b1ebc3d987b51872050c53383430b4607d4064804502c2204c3e888bb10221f3c42688230c960f841fa80c503da2d6c65c8d271a3e0fcc1f78d37013a09c42c78d1a813b1ebc3d987b51872050c53385a303ea02043d88c3b0f4a08041518ba3070a0a4c14b82e704a21a5c4c38b97013601c404e8c1115de11342fa81b10396190a064c14313b5031668f8d27018a0aec0648063004e0a8c16c821b1a7e091c114883f0f82237436640c98166017c3d787b30f6a30e40a18a670686168c0fa8081008a008407d8161130e01d403b8813048e110c3e882290fea210c07987c90a36222c21140c58f5e1ed45dd80c5018f02cc3d787b30f6a30e40a18a670686168c0fa8081008a03ec0b0898710260b943e887f501e103163d787b307de0f8403182a3050e198c6b2406398b2347c3da87af07e60fbc1378d1b049a2e5a02fc7af0f6a050c533806300be00ec01b80c70192309430c80c51a4e34fc26f8d2f0d260a1c04f848c818b1ebc3da80630286299c02f80c516b600e401b83ef07c2277a02fc7af0f661ed461c865d0c960fd41f983ef07c20424018803300c2017c0f6898516b6277c69b40638f5e1ed44c389d901d2018c6088525006601141f983ef04e208043d787b50286299c0fa80810f6230ec1518ba3070a0b9c14980f9109a242c3f940e993b21ebc3da89870cba0fcc1f789e50fa6304429287f704ee10bc118823701d21bb23fbc0070072032a3e9c98f13b11bb64ec87af0f6a261c3d98c390286299c2d181f501021ec461d87a5184a1bb45dd861901720b9466c8ccd01ea13a426f87f719a21f4c25b88bd013617c432146ed8f6a1ebc1f983e104620b8434686ec93cb0fcc1f7804104ed27663d787b5130e001c001814314ce07d40408b97009e0bac4f2869d13ce1f443fa80f901e2146c0598c25257e27624f3c04f0f5e1ecc3da8c390686168c0fa865d0cb2204c0b0812908de001c00187b50f5e192c1fa83e1257e00ec6128c4f03da02dc5ad49e58f5e1ed44c38b9705d6050c533804f00061ecc61c83430b4607d404087a5005e00d403f89e5042b085407c49e58f5e1ed432e86590c96148428d809b184a143c25b846693c707d40b180f913c3204c47d87f493bf04ac19880a493b7197432c83f307de09dc237869c93b31ebc3da865d07e60fd408489870cb2192c28d85250a423094608809b0a1e12dc23441438f5e1ecc4e989d90286051439d49d993a6276409ec7af0f6604fc09e873a93b300244ebc65907ea0fbc010816e93a719641fa83ef02d5274634a8784939f4bbc0d849cb91fe2696460881490970e1c0d9442f909610bc6ec84531bbd26163da87af130a19cc4d249858f6a1ebc4c28c108de719d437949c58f6a1ec435c49c38c86204c47d88ba922f1f4c3fb482b922e20aa4e0c1630b9e06ca459c8b30f661ebc336873891671ecc3d783ef07c20cc4336858d0e6d212e217845710951a5e3da87b10f5e1a5c4598c3a9357007c102881b903610124d3c10b130d269633c8b96930b19d45c5496d8f621ebc3d98c3d0f6a30ec32e865908e23054339805118dd07463d887af0c960f841fa81ed16ba1ecc61e87a50cba19642338cd51bbe37dc69b8c1503a2111c3218747260e22ea459c69b17491a5e3da87af0d2d212e2258df68d3b1ed43d987af1872299c5cb8c110cf2015463746978d2e1a745d1409b813632ba3fdc4030fb3206c105469985a209022b9c7af03561ed460d87b1183e0fa41f9809b05722e8434c8d8907de34142b98dcc8faf1f5c3fd46f3809e31ba2b9c31f06262f0210ac96d0fe9026e10a80270136086c15182148137085404082010f5e1ecc60e87b1183e1ed460d87a50136301c29186730ae62e8410791f48ae70ba434c838505321bfc2b9884c81371ebc04d80710de626120ebc0370211026e10a8027010208043d987af183a1ec460f865907ea0fbc379898501362b7405785f5070e083c5e0833d03ae045445941d783e64b3204dc65d07e60fd408480b3042a020410081ab0f5e1ec460f87b518361e9432c865307de0fa404d8ba105d21a641c28c4518e60a6442588510fb21f4c415890f02de34140dd8785149a056c0b886331a76075c0ee8b448de7038410a80270de5266e1eb886f12db) (ReplayFast.packedGroup 6 0x6ba036c7af0f6a04ec03685db186501b63da87af01a20184094864b0c1e30941f083f50c262d6c0f6813b01aa16e40888693050e386403640d18b720512036c64b00c204a41f083f5027606740ca81ed00be1974329848f0922135c068806d0011051609d81710d26123c0a380610252017c3da87af0cb20fd41f7816b19020514533414780c204a402f87b50f5e197432c865307ea0fbc1f4816b14ce045408b8bc318520c7c90281d482870fbc1f0866f066104ee03081290f6a1ec43d7864b07ea0f840f48b5b027630cc0ba81431ad21a3c3b741438f621ebc3da8c3b07d20f840a141458f5e1ecc3da8c390686168c3d88c3b070e17d40f9805f0f4a19741fa83f3035e208c3e788111172058c321804501da269a0a1c74d0eb20dc4600413b80c204a43d787b50cb20fd41f7813b028305ac533413b8f5e1ed43d98c390b4604ec3d88c3b070e17d40f9813d1852045c0d788250fa222a42ac413d8f5e1ed41f0864b00c204a41fa81e916b604b429e8c2c81930e1c2fa80c882771ebc3da83e10c96018409483f503d22d6c0b98c0107d203962ec837081931e0404ec325121101b63da87af004a102c2078c11185203940a140618f621ebc3da8c3b070e17d43d2806d0f9e24244e880c900da1f3c02f87b50f5e197432984d7028a32140308b75028204ec6148409182101863d887af0f6a30ec03687cf1046017c642806107de0fa409e8a67063e02745e14145828a1ebc3da805f07d20fcc03082b91746194c32e80c909a60fd4042828f130e346c083810b0d262dd41438289021a0b442e28d6c828b1ebc3da806d0f9e24243d88c3b070e17d43d287848193018402f87b50f5e0fcc1f4809b03560ae45d18697011632aa030c06d0f9e24243d887af0f6a30ec1c385f50f4a27440a3814500da1f3c45387b10f5e1ed461d85f500be1ecc61c865d0cb2194c1fa83ef00c2135c1fc84091852166c2ae811714ce05ac14b8b7480c3051c0a2802301360324030810f022233840cf8d1281930514011805f190a00c406440618f6a1ebc043898700c200220a3c145004601b43e78909114e1ec43d787b518760e1c2fa805f0f6630e43d2865d0ca630442cf814718521e1434a841709ae026c1fd86970aba1c6c1078292828f051401187af0f6a051c14982371786045453385e100120a5e1fa83ef0cb204f40b54293828a008c02f87b50f5e1ecc61c89851a6e328c018819f0e42357211bc06d0f9e24243d887af0f6a30ec1c385f500be1e9432e8653041e1e1434a86970ae607562b384d6828f1ebc3da87b1187601b43e787b318720e1c4308201028e2f0c0ea820f130a34020eac7b10f5e1ed461d838700da1f3c48485f50f4a1e1434a814503e6208c0d781710046017c32e86530d2e15cc269821b04ca33bc34985c50511051e19e8318828b1ed43d7806d0f9e0504614865d07e60fd402f810b130e242441187b118760e1c2fa87a50cb20fbc3c28695028a05bc53381151786051c23884090136021c34b8c4b041e013c5cb41478f5e1ed41fa83ef0cb205bc5338115178619741f9805f0216261c608869d0276083c0428ba2828b1ebc3da865d07e60fd402f810b130e1ec461d85f503e6194c42580870ae6135c2048c1102871ebc3da865d07e60fd402f810b130e19641f7816f18aa014453341418f5e1ed432e83f307ea017c08589871212229c41187b118760e1c2fa81f30f6630e43d286530b361e1434a80e51096157404383f909ae15ca072c7b50f5e19641fa83ef022e039209dc7af0f6a19741f983f500be042c4c3865907de312c02880e582de299a036c7b10f5e1ed461d838703e6017c3d98c390cba19641fa83f3102203945e1806d14ce168c1a1816102be011408b810b1852261c0278051172e304409d8201041e2e8c042847105ce0fe4204809b0a424be209dc3f307de09e2036c65907ea0fbc0b588f700be1ebc3d987b518721e9432e83f507e6050461685950276261c085823700da2e5c1a0874482771ebc3d987b5187205046168143068204ec5cb41438f5e1ed40a08c2d11ee1ebc3d987b518721654128413b87ea0fbc32c816f0bc21ebc3d987b51872165445c87b1187617d40f987a500e601a460885250c86185c5ad813b001105063d787b510da1ec461d838703e61ecc61c87a5028204fc0a3814516b6029419c83ab07ae1ebc3da882d03e6017c3d98c390cba19641fa83f307de05bc0a18987020e08dc0598d011946067c0ea41438f6a1ebc1758b9701cf01a400440e590da20b440887b10f5e1ed461d838703e6017c3d98c390f4a19741fa83f3067a050c53382930c6a16542cf8c2d1822274c0a0814716b602941d583d703b602cc083898701ce1ed43d7865907de0f3417580e5172e076c0398b5b02824a52073c7af0f6a1ecc61c82930b3e30442ca8c2d0c6a20440a18a67067a21b441687b118760e1c0f9805f0f4a32140a0814716b602941d583d703b60bac0738b9700e6312a149c7af0f6a1ecc61c833d11ee09463d28742846f01b4037898482870cf40f985a3022a057a02fc7b10f66017c38c409d83ea17d408a884a80bf017c04e83ef07d20c7c151821a81e707d44e0405f8f5e1ed41f783e9063e083c5d1805f01e5018e3d987b1242d017e3d887af0f6a30ec1c2805f16b6018c3d98c390286))) (q (ReplayFast.packedGroup 6 0x197432c83f300e630544c7846f173600ec3798109131101863d887af0f6630f402f83f50cba0fcc03085e114d604f4039806f182a042c4c789890de62e6a09ec7b10f5e1ecc61e80610bc229ac0038af300be0fd432583e1006a00c401781ed16ba039c60a86731a0234dc66a8117025a070c6158c2f1aba14f40ca40e78cba1964062c06308cd01be3d787b100c21784535800307ea197432c83f300de01cc60a846f027a00ec08480a880e71ebc3d885e114d601bc1fc87b3187a0d0c02f87a507ea19741f98673018a3404028815b1312075c69b406f8f621ebc1fa865d0cb20fcc238896d182a2624217803b021101863d787b1111e2f143d98c3d00be0fd432e865907e60fbc031806102de11c45358c150ce63404637805502b62e6c69b8279021e084c004406180c61ebc3d88af303e61ecc61e805f0f4a197432c804500de0d0c2d180730ce619d460a8b9b08ce01c4030898901020bbc293821480e71ec43d787b3187a01bc2d18343008a2bcc0f987a507ea192c1f08d010e8e045c47f8c2b118220540b0812900e6008400481110a8207a46ae8c3502ea2d72039c0730f621ebc3d98c3d00de168c1a1804515e607cc3d2874711fe230440a81610252018c6ef8d01111e2f1432e865907de0fa403082e31946119c6fb81110352305422281d10196099418f40738f621ebc3d98c3d00de0d0c2d187a50e8e23f44758849008a223c5e2805f07de0fa45cd82ed04be080418f406f808a018c3d887af15e607cc3d98c3d00be1e941fa865d0cb20fbc535816b01ce119c037807300c226245cd808105de149c33a834101f21fe42c388c1185e23fc3ea40e787ea0fbc32c87af0f6229ac0b5888f178a1ecc61e805f0f4a305429186730b3e043c0738b9b05da0d043a388f911f6239c37f869508b21a5c5ba8c1e81cf1ebc3d880e714d504f63d987b10dc5031629186730b3e074a04ec1430e75026e2fa884b027a1e12030c14500c21ebc32e865307ea0fcc1f481bf052604340a3809b018a0274083810b03ba00243d7809d00ca0af62c3814e828f0af40a340c58f6a1ec4062809a857b1ecc3d883ef07d20024207802b063e1c6a149c3e90ca60fd40df814500c21ed43d8864b07ea0f840888063028e026c35f86971956379c24e8e050bb6065414981ec828f197432984cf09ae1a144e2413d922201b6460882880c30fa41f0806106e2018402f881900da04f40a387b50f62198c33886690d720ba209ec061103203443388dab00be018440c83250d061ecc15e865307d20fd40de87af07e60fbc1f08671100a323c954819f02790c9606886710cd20ba66d98dab03571be46d7406d8e9a01b433680d080db017c04d851f0ca60fa41fa81bd0f6a1ecc3d887af0f4a1afc34b81ab19562bc45798a9b00da17c43be82e9128224243e788e50dfe19d43398a9311d22b4215ec2bd1032352c33892b8857b01841f483e106e1051e32e865301a2051c269813b8d261992068c27f0cc901ae0358aed159a05e4545406b81a22cec0ba8bfa80c304ec035865307d20fd40de87af0cba0184343869309a6026c0a286971ac206ac70e8e050b862bb20a2c0610d0e1ecc3d887190cc60fa41f9827d0572083c12088b282771ec43d786910ee101ae329864b0bbe1a4c144828b057a1204249828d07d20fd40de805f0f661ec43d787a50cba19641f983ef0e321c5c03186650612153c29e854109ae19c421d80090d2a0a94138844308e201ac09d832515e22bcc5708a9313420dec28c82ed0cea07d46ae8e1706be0512192c33905c60c946a38d4b1aa6093c4d5433987e60fbc1f483e1193621fc645432587e60fbc1f483e1033e227495942e3994635740cf8d0082771ecc3d887af0f4a30146018acd17e604ec5bc85950682202215ec3f307c2123427f84fd052f199433882e085271ecc3d8865d0ca613fc24584910cc61a1421e871704a3102426b4237821e47c20d5cd611956067c68241478f6a1ec434386b8828b19d41a081418c761bfa09ecaf10cea2a4a09dc05f0f661ebc601867516f103460bb817316ad0276036894101162572036c08701122a6a030c66d0cc9017e3d787b507ea017c32983e900c206fc577406180be1ebc3da865d07ea0fcc1f783e907c20184094809d02164b3c4c38a6700da026c0438c4b02b63202062c6bf0d2e32aa036c65d00be01b4329814709a5027603687b10f5e1ed461d83870bea017c3d98c390f4a1974329814114ce168c1a180c50ae6027426940c583e61ec43d787b5187617d41c38045027630a409e81450362050453387b31872168c1a180d1022a2f0c030812900be19741fa83f307d2021c04589871746041c01781470572008c1078009018a0b4412081430479051e3d787b50f6230ec2fa83870282299c3d98c390b460d0c3d2809d8d2a02743c2414590461f3c47b87af0f6a050453387b31872168c1a1825081a307cc068414180c204a44e9413d80c204a43da87af0cb2192c1fa83ef07c205c40f48b5b02ea30cc09e8140827701b403081290f621ebc3da8c3b070e17d43d98c390f4a1964329864b07ea0fbc1f0859b027605c40f48b5b02ea30cc2ef874d0f0224343e888a90ab2045c0a0413b8f5e1ecc3da8c390f6230ec0308129070e17d432c83f507de05042cd81f30686045c068c1630b9e) (q (ReplayFast.packedGroup 6 0x1a1c349850d196a085c1f0809d084e2214482889307d2017c70e8e0d08f6126c0318dee80bf1c2c6e687a50df2017a1f0c06107ea197432583f307de0f8416880390e9e090406d81e9022200240338279004e042a10bc1ab0dfa1a4410b47a588fe37023a7c2d10072037a1f4c3e91c2d1bf603086648de7009423746f18d0e0aa4144409d813a137c66846eda43211fa362c7c300011b0e16880390489081e12782068cf326f42114659803e10122e2c453028d10be33b822a866b038c06041ab80c226440308cb481974a0c11640c5916a1fba030c66f0cc6018405983e107e6199c1708287018a1ecc3d883ef04e2083c38c40c58cde018405983e107e6031433382e0818b19b403080b30cba192c06280cb0cce14540d5842f1b55032e06286630516018405987b10f5e197432585c50cce145431d809d176e10bc5da8061013a198c19a87b30f5e37dc7098e171c061d4423f8893120a221441e84271b1a15b443c40c580c2197432c86790cce031406546798cce01841618663066a085a329c253045518ee2ed8490886b007c203442f8f6a1ecc5b08bb30cea2ec2065c0b307c20fcc170864b0cba14543da87b31b6636ac0d584350dda10bc36280ca885f1ed43d986f08357367c2758db2813b06ac04e8dfa8357139c2758df2813b138470440618cde19b4030405f8f6a1ec402f87511845018633187b10f5e01843b8876f06de16e440c8cc11a96199c04e863b0bb236ac6d98d9f06b2198c3da87b10cba192c2868da709be11fc4498897120a237c46d881f0302070421782bb04f61b3c35c81aa813b1ecc3d7809c8b3f109c367855b8a32221a217c42f086b1ed43d78434885f198c14380df01ba000c0178915082a10ba2a1d2610459146647988dc844747bc43d41438b8611fa065c679184101863e7806100cb1bcc6ff40618cce1ecc3d780610222032c31d80650e7616240a185430e9e156c2b681110c76032c33187b50f661ec43858dc90dda088c28c859f04f61ae46e686f90ca61d4438b8caf00c614f410d8023085e30322cfc6ed0cc61ed43d982870d861ef228cc6ed0cc60a2436187c884471ed432e864b0a321f0411186c50bb614345c7455b9b6637441938d3e8a87050c37e83e98e1637220a1cdb71c2e1f4437e40658222199c32e864b0e6a050c3d281dd0a1a0192030c6630f661ebc1f483e106e20a2c15d80610e760c840a18037021e002400585430e1637242cf87d28a8736dc29fc22d014b00043e3884280c30fa41f083710cce1ecc3d887350b12085c05280611b6e36ac6ca853f1a9501861f0864b07ea07a42b6866307d20dc414487b50f621f443ea8dc90ab61b0c0308bff0fa61d442a18bf480c31ed43d880610ea630c42a180cb0c76194a361c28d0cc61b0c37c84271b9a220c90282a9120635cc6498831049e1ade00b82088ab737246a7866305121ed43d887af07e60fbc1f4805f0df2373435b92050ab609c403586ed0a8618ea3eac7b30f620c9c69b8d130a7f0d843e9853f0e2d1f4e3d980cb0c762dc43e486770cea2f9a3e8cdd5064e350a052c3e907c20dc4052874f1b6d0296052856d0cc60a2c15d87b50f6208b442188b51116109c21284d909be1b0c2218bc917ba1d4c70b8e0d0dfa49f42a180ca8f9f33743858cc48f931bb43da87b30ca61d4c5b88bfd0cf22f92329c7b50f661ec432947c18f6a1ec411186c5172a1d445c946ed8f661ebc02f89850dda19dc60947bd97722d8c33c8bae8f4b176c2a6409d8a86043c04e474f8e1636523a3c4270e37000444289050f7501961fa865d07e600dc0a7800901b2275c032810a8dfb1ed43d986fd17b62f3433a8bce8dfb1ed43d98b6b16da19cc5b346f38e1636f2378cb8f172219cc5be46ed8f661ebc4c28b988dc700dc0ee80de8d93241446d469da49208b234bc56d084d194e61b8b950cf2303a31dc65d0cb2119c23785e1805e4902030c75f0eb201822cfc75d0eae01822cdc029082916563a78bf88b1f05d45cf4217842e38822b9c4490805148e00a80908a331b24363805e8917258c4bf80bb129911b633782e088d702dc05c8b0e88b310ac20a4435975a302c3628c08870b19b428a407f8386030c000922d0fd901f603f800300f90d061cb81be820f0bec083433d8d9e11ec44c88e0867311ac32b846c864b14c42fc866085d31eb437e41bf83f606fa171c3870f050a4e322864909a5097e2d386270a56198210ac03701ad075e1f3865507ea1d9c3c941d383ee021c2f981b283a307cc1c18085036506ee000925102f506a62d5816a828f0ccc115414585a20a2a09ec66d241903ce25b80a881cf045c2f780f2812b23043fc406f85de149c07a40618f621ebc3d98c3d00be0fd432c865307de0fa403081bb037e01bc073816f14d604f460a86731a0231bc028815b131234dc04a8720827b1ec43d787b3187a0fd41f7865901ce05bc53585a3068601bc1f4865300c206fc04081bb00be1e9432e847108de10d41fc8009031630d433687430e2e1cdc47b84090852242c60f8c27113e147c2f2926881cf01bc1f4865307ea01840df81bb00e7008411c406f87ea1ec43d787b3187a017c32583ef07c21784535806f006600c401781ed16ba01cc60a86731a6e04ac1988be280e701bc01a80e680df1ebc3d885e114d61ecc61e805f07ea) (ReplayFast.packedGroup 6 0xa1c1208245053e0d1c1fb4b87892613642464b81964e2d525bfc17515952df600f87d98fb21012439c67d10e61a8a5bcc02909992dd65bb8132933b2a04095899c932729d4096899296e32b5c5a1817317d12c1e08885dd03292c0e5378b0702ee2c0a5b7c0fb00ed2db6348836f05112dae015821a96c7137c93d4b6195f22da409689c896bb20bc5adc01123fd2d1640b840494531a445144b2797f205cc57541ab804206aa592c01f08052c3698387b295eb1f1447f874295e7007c221840495e301041214aef8f861a8a576c02f04712b8606280c295bb00cc0044ad18bb6123a566cb31163604bc4d64ab98ea22cea54dc4b709192a66270927a95271be426f8c089517153c535c01d14d321fc2024a678ada1092532c041087d298e15180270435297e1d9879894bb21343d843b18f8a0ec448e879894b74bc43cc4a578046295a4e7c1f30706022c4e7413d804a105202fc13d00bd2966127822894af099410d47cd803e1f3252ac2a9099d294e92588cc92db091c4b64a4f8d021992526c28d0411291e0e180c2909f213c2014a41848e489a51fc24f045528d6161822894671a1c3324a318d0e0aa41434149829207a2517c035001128ae3ed87b094530dbc1454a23943a04b45924a2187f2007c4794a1f814a08aa50cc423142f1f8444646bf89261afa509c32f0489283e1328a0a941b1a1425e848c941700cc1204a098892100c4dac9b50845281e342848c940724443c24a018bee177a4ffc02b082927f62ee89fb8222152a4fcc71b084527de17a810a905b0aec41649f58046087a4f9c4df08f527ae323846e93d318b428649e79a6e34cc1fb49e58fd2226a4efc7810fb62cf24edc49b080e11f44ecc54f13af16e42a549d38642090a4e8c19f012627163e087be9383153c2a449ab8a9e15124d3c5dd134304442a64873851a21ca4c8c6c50f9205f24c7c1e901bd26261c882f107ed261e334843c930b128424d8f1c92ff128424d8f0e92db0c2410e49639f46112c71a495d851a086a4a0c44b1ce92456296843c9217115c4244909912a11f2482c34d04ed240e18d821c820f14d408348fd804e002247dc7410e2d23e62a7854a90331efc45a88951031217642e86c491e723cc009800f1ffd23ce73c801d1c8923c615d807e91d747fc104480d89c22032474c54b0a8a00142b6841711cf110c212480d901a108a472c01d1ff9237e2dc929a91bb05e406148db90fe101a40cc4431031234e2dc856d0a9922ee45d854a918f09c403a48c58b92174c33048c38036403a460c567117b152445dc005083122e607e80a6916f484420148b590fe100a459c00f0d8922be37c867c915b06540fd81b50cc122a63f48880914f488c23d48a586860fd2450c45b087920be126882e913f14a420a489d89be107a44bc011249d223e3f783d6911716e423f48678fde219a442d21308f521fe908800090f3005492748778b7211f243ac453084921ce123821a90e3115c738486f89c2486c23d486d82b6003c435c13716ee1b12434c7790d49218600787a290b30c6c95148558a6a0422428c609073606fa426c7db0f01131e26384189097003c92748498936004c201409181c60242423c3090e3920f6296883c9033206421e483d85fe1c22418c25b105f0044104482d86420912414c56d09b21102411c0e3001a1efc3e08090903f00ac20c481989b211ea40ac02b043d204e0869202901b11ec405c44309261052404c34123e61092402c45f006a01da400c4a108f51ffe27084268ff31bec27187b481931ea4064409b83e6026a3fbc1f31159039e2ce80e68feb21644f942e38f520b8a3a2c7ab0e8906c60f981b0835f07cc0d741ad83e606b20d9c1f303651e663d387988f371e9c3cd47978f4e1e5a078c1f701e11d0e3d587428eff1ea43bf40f983ee03e207ac1f701e91bfe3d686fe82c707d40b1415f83ea057a0b0c1f502c11e063d487808f0b1ea43c2477d8f521df23c1c7a90f051bee3d686fa8fe721dc42a47ef918220ba3d1c8690f451fb6434880c8fd321a43f447e190d21f823f3c8b510151f9645a88008fbf22d43f347dd916a1f7a3eac8eb11491f4e47588a08fa323ac42847cf91f622ba3e5c8fb11511f2646f881e8f8f237c3ff47c391e6234a3e0c8f30fc91ef648288c68f7724143ee47b792062312386c8f10e19190e46186428f6b22f432147b39176190a3d8c8b90c851ebe45b864287af21cc1eb47a590e20f5a000c7b700011e8e3e5800086831eec00041d983e2076207bc1f701ed076e0f881da814302841a0410783fe041a079c02901e506a60fe81a88f2700ac20b406f83ee01ba383c7ad108d0c5e01f8316826b16b409a416d869a05b2382c53125a91c0e013926a821707fc085410583fe0412084c1ff021106e60fd81b8836f07ec0db41bd83f606f20f6c1f903d907a60fc81e88e031ed438346fd8f6a1c1232ec7b50e05192e3da870082df07f40b7416983fa05a20b5c1fd02d5079e0fc81e683d707e40f5460b8f5e1e8a28bc7b10f2514462fe860a87eb0f5c321931910e90fce30384cc87df21ac1eb43e987ae21dc43a43e18cd2142410bc03b088106ae07d80aa813b04340ee819a80cb03ec06c40638a2e19242884061a3e620ca02fc061257201940d580610f661ebc32e864b0e6e15b42c486fd0d22))))) (q (q (q (ReplayFast.packedGroup 6 0x136405b80d918f1347e005886a985700140fc81fb06b205cc0c98c86947b089c0018321147a091c9714a3d800600140fe81f9064205346418d1b044e0f4c64b800b147a09941098c4918fa056c02e8a050f76047c6154a3d800600140fe81f90642053464183d3192e002c1f683e707e20f7c6458c7d0fb226bc51e8131147614f451c811f24011f6608b81150fb1346e0fc81fd15fa04ac4e64227844e31f25b3c00303fe07e468d422783fe07f4113807d189232345b389cd04a6328251ec1fd03f226bc00281fb032a28f40ba8c8696cf089c0ff81fd00fa3124002800303f2056c6418589029d25a60ff81fd16ce28440278968844f3234002800303f207f463e8227064205346418d13864e3242113c247000607fc0fc81fd1a2624a44d782271a370aec05a80d718f1089e1e98c9700160fb41f383f107be346c62480231916089c421883b102e37ac202811f0415346e02e83a90449344e12383d3192e0014001800b07da07e41f383f107be07f408b81150fb2322c0118c4902b6320c0a7856d0b0e051c64e4aa5808a0f4c64b800b07da07fc0fd83f103fa24e44cb804f151e341415d8aaf064208bc1378c8d0426089463e8aa51086046c5a24aaf83fa07ec4cb81f914f20014001814d155e04ac6414d0583f607e453c81ff1272000c06b8d0487a7001400183ed03fe07e40fd83f103fa00ac012802918fa31241e9893914f2265c0ad804f19062a3c0a6826f045e0854682cd13153d0f4e012802918920f4c1238d0487a700940148c4918fa00ac002800307da07fc0fc83e707e207f41e9815b022a320c0a6831f12ca2c545b2826f045e08545d38d13816a31e21e9c0250052312400583d29a131eec1a04d05805200ac6828d0918fa0f7c1f883ed07ce322c0fe831f19220c4c5024d0998fa0fb40ff83e7022a013c18f89649a0b31f41f683e703fa273408a831f16c9340622b844918cd33de1a4824299e70d341a28242929f009c15a821e9263253c095893099df13843a34ceb80f601d42d3853907ed339e2758cf293c30d0c2d1816113c203da672c0b5075e076a3cec3470f3933861a1874299bb00c40ab459b896e166a2bfc5ad0b4a10fa159c6710082177c310857f08810ac632286510a250ab615982ad03510aae15582b103513366342866499ab205c4654cd189fe123248acc21122a1c02666c67100822eec22085a708e10bde17b8bc318422eea662c48f0a5e188428a4ae195c22382660c471087d328e65186318c62139c27591848c63464c270918a878f0f1c31881ea997317ec28b4cb58006084c120483d8cd620f2657c28905160a8414d8cab859e06a2651cfad1f4a137c7d34c858546321264dc52d17860a1c14d82a50e11324e15286ba991f0d2c0d44c85850e0a245c78c2e99030a8c15284d698ff191426b4c738d2631be1e283bb051531a62d985af0f252f4e34983bd17a530ce01586931852087c10d8289071230ca632c693189f313c2464c598c3e0fdc2d385a50f25315612f86270f2616941fb4c4f8056106424789ff0b5a18842fb852b07ed2fee30f8bfa98971be43514c45893a100a61ec2a50d7930be01382a314c6308c617821e98770aec1434c39800630c614482870436087c6148389186130be1c48c2e986f1a341434c35893a22142034c338d262f641438c31876e30be17981a8985b181c0df4c2b90f61012614c21f069a086a613c02304da086a3f4c7e911ad309622b840298470a8c0138a63069a087a5ddc0411775308629b8700982b008c1328c14983f00e433582df048930768c3844b22f9306e2ff83f6982b086c1c8821c89ab010422044d189aa19442684c1385421c0c0138393043d3046316860a981f0e340534c0d8fc22202605c44b080530260ad805c980f2ef433f4c058c4e1532601c44908092f8616880390d1a19ac5f08144980317642a64bff85160e2c1434bfd8d1a19ac37a4bfb8b4e0c925f9c4e708fd2f9e26786ba97cb0da41444be385521bc4056818d871a063411a4be184820a1c1da8bdf868e2f525eec28b17aa0a1a5edc62b03d91fae23f87eb01852f66349828897ab0be41c581a8847b090411e866317a70ed41454bd1807229425e7cd1718ae2f260ff81fd00662f225e6cd49033e33b25e4c02304ca01d25e2c1ff03f2294616880d6862f19b418b49a383f207f48f991ef084e08ac0978131134526de0ff81f903fa294449880b7136d2f0e29686dd05ee1c025e0c4490cfa108c5ded25f11952eee338843c9773198c35e8bb78d7214cc3804bb58a6e192a5d9c62b03cd1fb609c84270fda2232390c0310e412ec62d28baf8c4e0fda5d6c6670f3e1cda41ec6ef0dea20f41204ba5864e287a5d1c0fb004206ac05489df872e08d2320c6370c7e19043a983a713bd2e8608785890a9107960f28294973b12d45034b9b87321ad428b45b78b6e0d5c0b74b9984a619fc529822a972f16dc0b546d78dae1c022e7c5cf02bd2e561ca81558cca1a2428b415182a2001c0aa4b938bb2123a5c8c2d314612e3e14383b705112e362fe86030a9526262fc85ff0a9520a692292ed018620a409c405f80be2622456c05f1159231602f88c4864b017c192425f80be097a330c05f25e510b602f842c87ef017c33041a980be0fda09fc13f03512e2e380864b05ee0a7c1434b8980be) (ReplayFast.packedGroup 6 0x26b21aec74d0caa0f9c28b81ff03f207bc32f83f103fa1c246b8835d166625c45fc8a2d17ee2fd43d483870686168c1778d690fae201c1f481c9038a35b6037819f02bd0d760ff81f903de0d741af8d5d02e62d4c5aa89511ada2d426b8c1ff03de07ec0fe8ac515d62ba449f899f15ce0d741af8d6d8f520d0c2d1899b85de266a6b4c9010e853596574817316a535860b985f516a935760fc81fb03fa26e40b9899e9aa7197c1f887088b2b07e40fd806b0caa0f9c3a685171a9e352c2ca488f82560cdc44781da9a9f07e40fd875f0ea62e026a5c1f903f61d445bfcb7f1671351e0ff81fb07ce0fc415c80290151350e6ab8c870942357a44ec4df082e1064221849324f22272236c01d023e101a1e2c3c50dce11b269fc2f10571277e2fe89de998334146604d3b8b6205ba69bc017003e12aa697c69309190bee17d810a9a3f15a42b583f6930f1a3416c828a8aaf155c5fd89868097139c23f8b651126012c92280c08fd7139c16187ea9a0b10fc295844098570e4418f4c0b838604ca5efc48f0a5212425ebc6830f0e1dd25d8c5f909a52de605680a70bf22de25d3c7bd10651b5636a852d0e012d9e0098c0a96cb139c92e44a7800a129a5a7c5f90f2614c462c4b4585aa0b2c0d444c78052131a58ac71706a21c7a557c68718712a961da821f17be087254fc529131215345d8854a94c300848fc4a518d260db4639877690cf00ec06c41d9874a0d9443381d8947b00140544a05851e1ada4f7c1ff03f6009c05449bd80fa01dc0118270932f07e40fe8bd7169e04ac530497d83fe07e492d497b8cb607fc32f81fd00ea01f401284668a0b07fc0fc82d90a0a03724bcc1ff03f200ec27f80d8835b00d432d81ff0cbe07f423381ad00f925de1148d4892eb110c03b49658b0a110249cc585087124a692a820890bb09343e6484f9aaa112c62d4827960e336c3858cc2904b112c0a647cb98ae093468b42bd83f207f408782bc8b9f0fb40ff83f103fa0084463453d864e36721e9ce0b0e1636fa12accb10e16324211dc70b1c15084e6d18c6b105e35fa0e7c1ff03f207ec06b80dd0006120405441b1803e213a0d6c3ed07e209e4019827082bb07e40fd8009032a34440188c5a829b07fc0fc81fb03fa002c001800507a6084c0138021029a24e4494894b02ba045c08a897512ca1c4c38a897b12fa0d0c2d183870bea06b429e819512f205d40d88d5118b6351441287d9260e096c3a241ad83fe07e44a581fd125207ec49c83ed07ce0fc41ef814f12ee04b468b8c571a461f6412d89e682bb07fc0a681fd125207ec49c82130042009c1e980050006002c1f683e707e20f7c6288c4119ea4acc0d681cf0a7a05744ba85ef0b3a173c0ff81fd125207ec49c81ef0476217419f825506fe057c31ec18301d1173e1e483cb0b9e06ca0e7c1ff03f2252c0fd8939032a25e40ba8ce282bb000c1f6821307ce0f7c1f8802725660084628800b029a0f4c67a863d049a4aa412a81ff03f2252c0fe892902ba00140d68c4103f624e40f7853d12ea17bc42e837f036601b41eb81cf14a232ca0d6c1ff03f2252c0fe8929029e25dc0968cde829b084c010814d18a206b402783e707da009c1f883df25660f4c67a800b047518f61f383ed07e20f7c959823b83fe07ec00088b51bd6124c11d8208835b084c0a683d319ea07f40fd899703f226bc0d68173144a000c31e800b03fe09ec0568493116918f60fe81f9135e07fc06b89ef016a32ca0d6c1fd03f6265c0a683d3001618f42f781ac8c7b29a467a41ad829a07f40fd8997035a209c48b88250f9620844158ce303f226bc002800b0ab218d431e89bd03b20f3407a49bd83f207ec0ca85db19f616e40fe89af016e4972113c3870f01053610983d3029a002c0138021044e07f40fd8997137a047c53449bd87da0f9c0fe831f140921760008deb03fe07ec45a820d092608ee14680ac844f318c6bb800106e6017412d8ddc829b084c01083d3000a000c0fc81fd044e318c0ad804f1a46053c0a6832110ba15b4631815b1a4636640a385871bad089e0058003000a084c0138021044e07fc0fd87a3000222d44408deb09261014056811b051a0832113c3ed03fe07e40fd83f103fa31740ad804f1a2e05341138a79151e09bc11780d704762a7a113c1fd03f231740ad8d17029a013c1f681ff07e204541138b65162a09bc11780d7174e08ee05a8cbc844f0fb41f3831e84270f4c00583ed03fe07e40fd83e707e20f7c64b823b044e252c53c89bd15fa31f408a87d9162a084c645485d83fa07e469b422784760f4c64b800b07da07fc0fd83e707e20f7c63e8227185624e455289bd1892008c6828000844f31f411d83d3192e002c0ff81fb044e24e451e81171922347c5a2885e844f31f411d83d3192e002c1f683e707e20f7c5b389bd10ba32341138aaf154a0c846248225004620ec682cd271915217611d89bd18fa0f4c64b800b07da07fc1f383f107be07f442e8c49179201f464587d91a0a08bc557485d98fa08ec0058aa5147a21746974d37865e0532697cd1f1921349e9088deb080a046c1054d1f822a0c1a4dec1ff03fa091c027807d189108ee1e98c97000a000c00581ff03f207ec0fe8929132e26bc1138a3d16ce28444f7823b065e320c68f856d087e32742a4854f137a108c00181ff03f2)) (q (ReplayFast.packedGroup 6 0x3bc0fc81fd075e07341638ac90e4e1c94556815102561e7c6a042c78d8207fc0fd8175126e2a7405a852705de1eb4309899503de168c2ba87c50f5e190c42b88ed10561f5c16382e919ca03dc33a812b0456011c052457583f6196c0ff81f907ce197c32a85e70bc62b2c56085170ec6199433486e501ba334c339856708ce2aea0e6c06d02ea07ec1d78a9d03fe24dc30989950c9a0f7c30581cd1592168c11285e715961d8c3328ce10e5e1cc447a8ac3155a20ac0988ce4875f06cc036861302ea265432681fb07e20f7c0e4860b039a2b242d182250bce2b2c3b1866519c21cbc1e2873111ea2b0c0598aad105604c40ed422580da26542d1834303fe07ec0ba89370a4e1eb43098d70839b0f7c0fd8175132a0fb40fc83e707e207f43938725155a05440958d391a7a1be44f341c98dc207163738664836707fc0fd806d02ea24dc4ca80ef03f20f341d981c9038a0ebc1d5806b153a2ab42ba8727158e2b2429389e1009e011c9278a8d10862afc1178225135a1e7c6da406d80da197c1f881b30e122fd20d9c1fd00da28b40d98bf70b460d0c4cd81fb158a07fc4b881f916660fb40f783f105de149c0e6806f06fe0e0c0d081a5177e2e7c4f187cf808a013c4ee8b72839b07f451681ff12e207e459981c9038a0ebc1d589e117562f1c022804f0f3a2dca037c1cd0a4e0bbc1fa83d70346069c04a89a500de070c0af41cd85de07340e581c707ae02544d28d6c8367266c03681fd145a07ec0ff897103f22ccc07787cf03660cdc19d8bc7177e354c3938bf500d6149c30e81fd145a07ec56281f9166607bc389871117de2c9c2f7859d14b9266e03681f9166603bc0fd865f07e21eb43d387a9188e2fd40358b2706331d8c37e86d30cc906ce03688630f9e06cc0ff897101de354c18c852717e9218e0fc8b3303f60ecc1d5806b0e4e2f1a3e7c1fb00da2b140fc8b3306fe0e1c5df8711164d0c660fe8a2d03f62b140fc8b3303de0f5c59e89a50fb60c645f785ef0b3a045c1fa81c702bd18fe4d280950b42247a18cc70f164e17d43c041b383fe25c41778d5317e901b607781ff03f207bc6ae831902e60de44a8806d0c7e18dc2ce85a316962d4c175833f0c7a06cc1f4463d83f20cec3898b16867f07e4489870f13350bae0fc81fb07420e9c591872700d5032619f82eb009e0f5c31e809510c501b60fc831902e607fc4a88d5d01de07bc0fd87cf00da0f2c19b834306762c8c5a98b171aa62d44293872700d61cb45a686150f3224743e287111ac101b618c817303f203bc0fd806d07420e9c591806b157e2d540fc872701922d4a4d6c64d07be26b255fc3e70caa145c3b187310cc926b61ae860a8aeb197c1f886db0df901b618c817303fe07e44a8806d03670bbc2ba406d863205cc0fc81b3162e35740ff895103de1f3c1bc80e903060f5c04a891f00da0fa44558913135a1c545a585ef03a506ce0f7831902e61f3c1bc80e90306357408a81b302c5074e08b816303a6157402388b4935b0c641bc817301de07e46b0899b8f022d5248fc0510a4a22c60b18863833e03e23e7c1f90f5a15d66a98b50836707e418c81730cbe0fc40d987ad0e122d420d9c31903f205cc6ae81ff12a201445a08045022a0de432d81ef03f6197c1f483d7115601b40e98b7103664a9c5a5435b8d1e19920d9c65f0caa17bc0d9808109ae0fe42ae43199aba0fb40ff81f903de07ec1f88a83127e0e942ba8aeb06b61c443878aab15c60dd419d811b0b3a310431e8a911aa62b9c17780e90306218c0b18319008a080413c463d809e0bac31e816286b719541f381fb0aea2bac28b81f915060e946ae865f07e22ba43848ae70f9e1d8c458837706ea0d6c54b8aab0cca247c54886751b89247e1f683f1041e09c4119828a916307ec0ff893f05de168c1a187ab03de0fa44808ce08f9f07ec2ba8aeb0caa0f9c28b877b8d221dda2bac1f903f62a0c1d28d5d06f615d457483430b461dea3cbc5a319c11dee3d481fb03fe24fc0f7865f07e21c244cd8ae68aeb0dec3d4877903f207ec54183a503fe24fc6ae80ef03de197c1f885750ee601ac70d87091c2a2b9c37c82ef0f2e246448f87db07d21e0419d85ed155617063898ae28b2b1a243ba45758ef207e40fd8a831aba03bc0fe87270e4a2adc0a8812b1a820d76348877481df07e40fd81fd0b2a0d74393872502a203bc2ba83611aba17040b98ae5156e04c469045c183f207f40a88b23169a04bc690457583f207f432a83e70e9a145c0ff81ef03f6197c1f88b3312e22fe45628a2d17e22f1c3d485f5070e165c30b833707561c245fa82ef0a4e0fd2077c74d0c9a0f7c305865507ce145c0fc81ef03fa16f42e08abf132a2dfc3d480ef02ea26b45668b310b2e0fbe3d987cf0ae903be3d481f903fa05440ff81ef03f629dc49b8aad158604ac19b83ab0b2e15d469c88b124de1dec40383ef0f5e03bc0b04abf83f207ec6b9435d8b2a19541f3874d0a2e07e40fd835d157e35ce0bc81770eb22a2255fc74d0c9a0f7c30581ff03f62b246b989ad02ea24dc293851b158e1b6455f4d73932a168c1a1865507ce1d3428b8b7f0f5217042de8d7183de2bd26b4c1ff03f225241778b34959307e40fd8b3702ea2b225bfc1f903f62dfa4d6c1ff03f22524293851b166a1b64596499583f207ec0fe899502ea) (q (ReplayFast.packedGroup 6 0x359c11380d302aa2fac3b08c1884a3080411381f903f6065c0368d5f01a605540ff83e70caa07f43bc85170d4a235446b8817247a09446a8801f0806489c1068443048e01f462d8ce300a611b449d42518d22351c144422783f207ec0cb806d1abe034c0aa81ff0cbe195426984cd0052029c14682251ace1a443bb92b906ba0a2c3ca86e70ef20aec6b186a51ab2234437c86c90d9908960fd81f9032e01b40e6c70b1a99072600d8ce281a707e40fd819700da49f4349848f03921a4c145864d0cbe034c6a482d125821452069cd630cbe0fc4249869305160aec26c8bd91abe07fc32a83df03fa0884170897901a635540e68c8100560894221807718b6114c6ac42258846221c28c8afb1ab10736110828d03fe07ec1f383f11a8a0ae407985cf1aa2316c427885c83931a4c145927d0dd219920aacd571abe07fc0fd84931a86126c05687031a8e3542077c1c9039a1e7c0fc80ef03f6065c03681551abd07363bd81c980da07e40fd81970c9a0f7c6b381cd0392182c0e9c1d30eb21d4c5ab41d395722cca0e4c1f903f6065c0368d67039a074c1128b3316161d440e48b3a844b07e43ac8753161e07245ab41d383f207ec0cb806d1ace07340ff81d30eb21d4c4a88b5703660e045a341d383f207ec0cb806d1ace07340ff8b3312921d440d98b3b07022cb20e6c1f903f6065c0368d670caa0f9c28b8b550ec22ce20d9c2bb03fe07e426c81b281df0fc432f81f90caa0f9c077851700da07ec0cb8d670e122cd45a8875916b103be3bd81d303f203bc3448d5306322d22077c77b03a603bc03681f903f6065c0e68d5f1ac607e40ff865f07e21bf44a9879503f61b2c46c926d0d3e1a842498087051a02b464341d381de01b40fc81fb032e07343bd865f07e21c2426c81ff03f2254c5ac876303a62c440d9c0dd0365074e0fc81ff12a62d443ca8d5f0576074c0e28d6283a713640ff81fb0d9a2364936869f0d42124c0438475051a12240568ef8839b1de41ae40ef83f207ec32f83f101de1c2454240ef83f207ec0cb806d1abe03bc0aacd630df23562077c1fb03fe07e4499806d032e0f9c32a80ef1512145c17481550dce1b9453880dd14fa06ce05c8cba82ab19541f3815481df07e40fd8a8314ee065c03687790eb216546b3406d83f207ec1f3865501de01b40d9817902ee07340e986c1044a01ac17483a70a2e1e6c54489190bce0dec426422580da06cc0bc8177044a074c0e681fb03fe07e44998d53150a149c3d680ef03de0f9c32a879f0a2e2a242f3837b14b9074e0fc81fb00da06cc0bc81771aa62a140fe898b03a6089c397873102a22a0453a812f1a7a34e437c8d32844f074c33181fb00da06cc0bc81f902ee354c54280ef0eee0b1a112c1fb03f207f44c585970b462a043928a8683a707340fd806d036605e40ff81f902ee24cc6a98a850a4e0bbc3d681fd131603bc0f781d31512179c1bd878112221f142ce85970b4629fc5408a870e261c94539806b067619020e9c65507ce145c3bd865507ce145c3b18664839b01b40d9817903f607e40bb864d07be1834308860f150201ac53e822503f601b40d9817702f207e43078a7d0c2201ac32a86e5039a0dec1ba8a89172a29ca0e6c1b300da05e40bb81f903f61844035860f14fa1bac53883a30d8207f44c5860d15021c9454383430c6a07fc4998d53150a149c17787ad01de196c0f7865f0f720f5c3398095134a29e4214846f0f3e01146fe80f902c6107c00a871a836707fc0fc865f07e206cc4a481d303f206cc036899503f629dc0e68ac90b4609442f481ef044e01ac30885758f8a23fc670422780da26540e68ac90b460d0c12881f903f606cc53b85e903de089c57a43af900e1f5c458422780da07e40d9860d0c1e2cc4596822707031b7c18cc6e50cc9089e32683df044b182c397835b0c9a197c2c2850c839b09440fc81b300da07ec1128227039a18343088b310e4a01aa128c1f9036603bc0fd865f07e21eb43d387a9188e2cd403583191671089e0fc81b303f629dc03689950b3a165c2d08b2f16622ca4392806b1aa635a411387130e5a1c3c5898b1b16fe0e0408a833b075a1fda113c1f903fe25240fd8a770cbe1954040808704a22caa112c1f903fe252432f83f103a7149c0e941cd80da07e40fd81b314ee17a40f7865f07e21f143d886431222210498287d7100e07340e9c7091669073603681f903f606cc53b85e903fe25244ca80ef05de07e40ff894903f629dc1138b390e1e1c445978b1306760dfc48f81d2836701b44ca81ff03f207bc0fd81750c2624dc0e6806b0f4e354c563852703660894564870f0e222b0455185e30b3a046c3d893050ab1089632a83e70366145c0e687770d1e07fc0fd806d02ea24dc6a98ac70a4e07e403587a70c26265432f83430b4615d43398abb075e07ec03681751aa60894563457583de38043a285bb16190ebe2f285e3157a481c56041b3836607ec03681751aa62b1c0e680ef0ee60b1e70d8e1f0df238520d9c1ff03f601b40ba89371aa62b1c29381f9039a01ac3d381b30c26265407781ef07ce1954360879b123a0ba428b8b7f0bce1f142d182c715910ba63448776858f24643ed891d03de07ec2f387810f8a0e042ce8aa30e262b020e6c1fb00da05d432f83f1039a1c2456341cd836607ec0368175132a) (ReplayFast.packedGroup 6 0x5840cf81130a3601fc07841d3832e01bc0b981f903fe25446ae80c9034a026c1d18b0f0742074c59141d1832e01bc6ae81730192069404d82eb05d2168c0fc81fb074e01ac1d18b0f07422c8c0ff895106f201b434a864d03de197c0e8848b0a4e079458186b51686021c2f9822711da025445187c501ea12a427280b308e62d1c3758512844f07fc0fc89510a4e19341ef822705331b043058731257107962938085052a214c04a80f903a70114027879d1601074632f83f10db61c020d2c1ff03f2065c037817312a201b40fd87ad0f52122c5aa86af0d622d0c0568087187d03260ff81f9032e01bc0b9895100da19340fd83df05ce0b941778b03161e122c35486b10192068e36d87750c1503260ff81f9032e01bc0b9895105de122c03681fb05ce2c0c3598b43010e1ac41b2877303a61bc4658409b83f2065c037817306f235740f781fb013618dc2cb859d0b462d345a582e90e4a18f403583e9067e1c3c6a7409b83f2065c03781731aba01b434a81fb01360cdc1a1833b16460ba458b872700d61c441b28d611a9e0b8c48392f10f3218543968b4c813707fc0fc819700de05cc4a883791aba196c0f781fb0cbe1e941f48b3d07ae1f443e984e3122621044d2863f1682026c06481a503a20fd42f981a30bde2dc40b18b4b008a4a9a0e8c19700de05cc0fc8b4103fe25441bc806d0d2a197c1f8863303ca1bec245870103a20d943c181d30db21b6c2358b4683a307fc0fc819700de05cc4a883791aba01b434a81fb0d621abc5818b43010a0a640e884ab1a6e1f620f2c0b303f2065c037817300da19340fd865f07be1b042768b470a2a10a42158b4d0c2a01ac0d3d2b50c1506960f7806f06f22cf404d83e912261e94271891703fe07e40cb817312a201b434a864d03f60f7c0d380f50c6602140438b0316e21ad4359836509161e0c113874d03a61b04305409b83fe07e40cb806f02e625441bc806d0d2a07ec290852716e2122c3598b03010a0792037c19700da07fc0fc81ef03f6197c1f881fd166628b44b881a501360e0c17487ab0b462f5c2e7806b076601bc5fa87010d020f545f685f58daa19921eac1ef032e07e459981ff12e207f4516838305d21eac2d1809b034a07ec0368bd70b9e01ac1d9806f17ea187434a851b016e069c1738b9f0d620d942fa87c51405069e3d283f5122e069c07a4383832e218c04d81a503fe25c40fe8a2d03f22ccc036869503de07ec5eb85cf00d61e9c1c18bf505de01bc1f486370b3a244c5f787850e1e2fe21c1c48900d9026e0d281ff12e207f451681f91666065c036869503de07ec1ea833706860cec16382e9177e1c9c035861d0e221c4c1b28bef0bea167408b87850136244404280870f8a2e7c5b885270d662fd20d2c19700da0f3c1e88383034a0dfc0d08387173e2efc5fc86b117ea19040ff89710a4e07f451689e30b3a168c5f7871305d119065cf8bbf03fe25c40fe8a2d07da0fc43e746358f0a1484515414185de149c0a045cf8c9a0f7c2cac2250c15107e3578d4a81db07e40fd819700da2f5c2ca855902ea107c03586110f4e07fc4a485e9132a07bc3878711165e2c4c2ce8117067603b22acc1970b2a26540368bd70d2a07fc0fc81ef03f624dc53b841f0c2601ac3d385cf0e1e1c445608aa30bc6167419d811b01db34342e18cfb0ab21a140d788ab260a31f440387b101da058a2e7c1f903f629dc1d9861316fe352c2f385cf0ef916560368bd7032e1a540fc81fb02ee05e420f806b0ebe18441d3859515120dec307c77f0b9f296c483459583f207f40fd898b0e1e1c4453f8a730a47046c686448b83f207ec573817316a1122632f83f1044a1c0220fc64d07be182c3918a4e85d3065c1748bf686cb065c0fc81fb17010d763fe800085d307e40fd8d64858f065c0fc81fb178e2c6c0ba8aac85230aec06e419780da2f5c0cb42518b0a1532113c2ef0df50896340928483b30bbc29387f8839b168c45241b38d0a06be25e848e832f07e40fd8197039a359a0aecd510cb6197c42780ef88d20532069d22f08f501b60ae822703f207ec0cb806d01a605540ff83e70caa0a340568c8701de021456b8abd035e1d343ac851715b506be0fc81fb032e01b41468d670d220a22077c1f903f6065c0368d5f044e07fc14680ad190e0a44069815501de193432f896f1302184c0d98d6703b206bc059850f2542144a0d9c1ff07ce19543a687590a2e260a0d7c0ef03f207ec0cb806d01a6055411381ff1302184c4b78d5f051a02b4643829107e2359c0ec86910eee02cc20f848a82bb089c0fc81fb032e01b46af80d31aae055407781ff04a235143818c8702ba08946b3835d0ef21a9446888d523de1f7c44c847d08f606cc49d896f0a4617a41d281ae836713640fc80b7036632ec3a7897682bb01b40fc81fb032e034c6ab81ff0e06321c113815501de0fc40fe82e906ca05745138a491332184c16383791ace07643488777016602d44f8841f878a19920aec15d009e008c62d4365802a0c664e2852285d301b40fc81fb032e338a0d7c379035e0d9493a8820858f0f9c32a81fd0e9a1d6428b8a4a82bb091c0ff81fd009e316c03a8007005e00d40ae8cbb1aaa04b4437425183f207ec0cb806d01a60554128835d1ace089c16387570eaa2fa2163c25106ba01b40fc81fb032e)))) (q (q (ReplayFast.packedGroup 6 0x5dc0fc81fd03f605e44c583430b4607fc49987ab00da1a540f7875f0c220e9c0788a890bce0dec3c1891112261f141f485210a4e0b9c53d8a850d662c0a078c09b074e01bc308875f012a065c0bb81f903fa07ec0bc898b068607fc49987ab00da07bc07885e514f61abc35a8a8516060bbc1bb886481e301b40cb806f013605dc0bc80c9074e18443af809503f207f40fd898b0b461eac0f789ec819307ec0ff81f9126614842938a7b0d5e2a1204dc0950f5601bc0cb806d0d2a07fc0fc81ef03f626542d1834317ae026c0ba85e91292173c035861101e2014429280e901921f141e882e712221e1458186b116fd03c603781f903f6065c0368bd7013605d42e7806b0c2207fc4a485e9012a26542d187ab03de03c4290857481e301bc0cb809b02ea07e459481fb00da2f5c2e7806b0c2217a404a89950686168c3d5865b0cbe0fc459580f101ea0fe406486a708ce4a2c38040c983f207fc4a481ef166a35a429380c881eb07e40fd819700da2f5c037809b02ea173c03581ff129217a404a89950686168c1f683e707e20f7c07a8b2f081237b42e18d4b1bb61aac35a81af1606021496f40f5822e058c2ae9305102103c60fc8b2b165207fc4a485a30cb6197c0228047116a1e5c23888f708124c1459781170ab9026e0368bd7032e01bc4ca81ff03f624dc04d8051008e2aec07a85e50bc616f455e88b501e22b0207ac06f032e07e40fd8a7703fe24dc4ca806d17ae173c03583b30c2602541a185a30f5607bc07a879711fe24043e283e90a42149c55e8ac70d661abc0b340f583f607fc49b819700de265404d804f151a01b417782e705ca2b1c54a8a9d0d5203da04dc1f903f6065c0368bd70b9e01ac0378a770c2607fc49b8095132a0d0c2d187ab0d2a07bc0898119158e026c1e882e7152a1acc3588abd0c6a2dfa04dc1fb03de26540ff893703f229dc3098119158e0ecc04d852101ea107c55e411985de149c04d411383f6065c0368bd700de26542f385e50bc616ec2de8b7f157a2b047058715096a2a8c6f68d0d0232236a07bc3ed07e2011413b82330cc9026e04d86430fae03da07ac1ff03f624dc34a81ef0c72148455e86b30d5e059c5bf83e912261e0a076c6750e0d03a6028852501930ebc321409580de065c04a817503f205dc59b85e900da1a540fd865f07e22f5c2e780ed00d62dfc3088d4b070e1e1448392f101920f346b4879b0d821c02064c095032e01bc0bb817503f22cdc0768b7f070e17a403686950f0a241c97881fb17ae173c0358d4b0c2203241e58798819302540cb806f02ee05d40fc8b3701da2dfc1c385e900da1a543c2891303f62f5c2e7806b0f4e07bc1f480c9075a0b1a064c72b1465025603781970ab2025205ac01911b502560fc81fb159205e4543406f832e01b40ff81fb00de2b1449f809505de1224245409b8386072c4e18160812b07e40fd806f150607f44cf81ff127e2b140cb83ed07e2032404a81c301360f3c1bb8375152e2aac38882e90b4602d40b08045009e277454840b580da07ec0378095016607e454181ff127e02d455080b715be03d4562819700d603a40e583a514b6203a07ac64d07e20f7c37583c5034d026e04d80e983f601bc0fc8197158a03a4036409583f601bc562819703f201b404a80e98e9a173c3ae806a812b03240fd806f158a07f44cf81ff127e01b404a8045009e011c548924f106e026c1bb8375152e082455586ad02da083c0a28cbc813707f40fd806f133e032404d82e906861eac56281f915060e940f780e9260e07f40fd806f133e026c3cb82e8813707f40fd806f133e01b45eb87110e1e2aac2918ae2812b07ec0ff806f127e026c07b87f125e2025456281f915060e940fe899f032e03d417489e1025604b40e38ab715ca1e64399806a81eb03240fd806f158a07e454183a503de044c0c183d706ea03d20c1c1fb032e01b40fc87a7188e01ac34187230cc9044e0fe81fb00de267c19d80f58e222aaa078c4091bd903260fd806f03f22a0c0cb80f500d603240788633158a0d941bd83a500da1a5430740f583f607e40378a8303fe24fc07a8adf022602d455086eb1359044e03781fb01ea2b7c1b280c90bda2b8c0fc81970be22dc43198ac506f61ea404d8a83074a07f44cf81ff127e07bc4478ab70e4e0ba41a187a507ae245c3f780f703b60114028812d159e2b94214813481eb07ec0378365019217b457181f9032e17c45b88633158a0dec3d4809b15060e940fe899f03fe24fc0f780b7111e2adc39382e906861e9448b87d501ee03d4022805101022b3c382813508e6106c27740f186ca07e40fd806f158a065c036864d07be1d343a9859500d503260fd806f158a0d941bd87a9013607e454183a503fa267c0ff893f032e07bc064875300d603c456f80b70c36223c0e68ab70e4e0ba2078c74d0c9a0f7c0fc81fb032e0d940378ac50ea601ac1c0860a819307ec0378ac506f61ea404d81f915060e940fe899f032e01b434a81ef0f06244448983e9066e0d0c19d8ab705d22aac393806b0c3a1f142ce85c0813707ec0378ac503f207fc49f819700da0fc429085270a362dc42458adf0d4e17d2037c19700da1a540ff81f900de35740b989510192069404d83cb06be0e8c17582e90b4607441b28d6105c6243448789130306245c0e98163075e) (q (ReplayFast.packedGroup 6 0x444087905e8f2b043c7ef478582223fca3c1cc0f09551dfe0878fd48efb043c7f1477b8f4613843b9c89b08f51d8e44d89f28ebf007c00c8f048a4f149c12d87bb10661b223aec0190d5d1d663928f008e2b006438a47579152024a3aac28f10891d460878ed08e8b18bc0f4469789b21a5a399c675049e20ec6f586c88e630a3c8fe472b82223bca393c4a5051e024a392c017002a3ffa391c24f12522962339c6730e7d1c5600e8ed48317062c0dc4711894a236a1cbc1b7071a0e5c144470f8e1e006400a902e8e1f3cc400e8ee28e0f1c1c00c801520651c1e79a801d1dcd1c1625288b48d57110c35546fd894a15ca37dd245017d1bae859801b1fdd1b9e94884228b7b16f424846e1970e15ca36dd10f0036407236cc4eb058601fa36ac01f11c91b3600f801d1ff515762ae822c8d93006c189820a8d67093441c820a8c6f112c31b46b18576150a357c44911691aa60e985d90d511ab618991fc8d57038403c46a98926124446d84d90d4f153c3a3856d0a891a96224888d110205862118b8702c11a862b085448d3b13ac3a3469b8e8219fa34cc3bb06e11a06104836514b119d61938a3e8ce71e54368464381f601d2320c32b048918fe00e88b48c7b05640924639849e22ba31bc9b516cd18d62248e7e81db0b4407646338e16449230dc241048a0d1c13c46138e163a42308d11504a64402307c423177a22ba300c70b1f8117d603b80750886091c3e643d587aa1a8a2f9c28904860d6419083068be33ea43858fce8bdf1c2c7dd45ed8e163e42291c28d0a45173e07d8007000a173a2f3c44b084517962298a190a4d178e22989f88b9f089c0c1c18300f1170626a80748b7b001c2ca45b595de21f22cbc449136a0582078c6cf01e229622cac0fb0a36189406c457b803e21fc21a4575803e096c0ad84570346303402e455d86ca1a8a2acc0110036392a28dc0070a35155e37c86a3249e2352293c01b08a6096c604452385b20a1a290c87f0345146e07d922b01b213f61e181e889e70aa40d544ef889237ac90887b7244e058434d867c89db124c24684d913f11396169824489ab4aec0b585b500f112ae05380ab0c0e08d2254c6211401122e24d88188913029c42a80ae88d7115c12d8b7c883f07ec0ff80a6874311241d044098fba20da1ebc39107122f621eac7c310690f4626c806c879f11244fc43cd889622d21e5d26d0d450f261da81a885cf12c417343c5871a08d21d9c49117be2eba1d6c1a906560eb21d7c79f0edd0eb6134824280e700cc03943a7869205aa1d1c2f502110ade1698bfe855f0adc15781a88743112c71e438789fa12442ab848c870717dc2ff848e8703112421243798fc223321bbc4f3096212321bac57b0a910d961468c3a86bf17640e98357953e124219fd27702c6323c5d6433b8446101219bc56d24ed0bae127844916f90ba619087950e7d058e153816285cf12ec1fb42e597f61242171c493058f110c45a42bd853a0b3414342998d0e2e220fac1f5111d0a562f989ce84eb007c6934273876e30ba0a2c529028902460068090847b00843904233859e08f2113c02116dd07be01c869883cb09d41f5827283b70a9455741d997c2307a0e9c68f172507461698bfc839b1a4c24740ed807a03b20e3c03f057907163388a64835f0d5c5cb41a78c0a2e6a0d2c6930515028630180a08347004c22b8404832f090c122826304c232aa0c1c35302d505de1cc816d8c02145a0b3c31d0431058e3488be482c3112459241458a5610520a0c5670a920466002841681ef13ac161869c81eb0f741f5833081e3146441f40ed8cde284a064c027056a086a04dcfbd1f9a137c7e140958cc612b420a806f8a561232036c66d09a901ae0fc81fb032e03c4035806f013605e40bb806d019202543068a810e5e4ad42e740c98e9a173a04ac1f903f6065c078806b012a01bc04d817703fa05e44c585a303fe24cc3d5806d0d2a19340f783df01da0f241d083a314ea29c407a80c915121e0c48887c50a42149c53d8a850d4e068a064c06d012a1eac0cb806f013605dc0bc81f903fa07ec4c585a301da0f24078806b074229d41d18a7101ea03243f983cd03fe24cc34a864d03de0f7c07b8a7b02322c0c3588a850532076208cc089052903de35586b5051103d60fc81fb0bce17945448a7b0d56071432683df0c161cc495a40ed83f207ec0cb80f100d60254037809b02ee07f40bc898b0686168c0ff89330f5601b434a865b0c9a07bc32f83df01da23bc07a8b0306ee0b9c06486390bce17942f18a8914f629fc3578a8502821bec33986c114f2182c20492b50cda119a064c9130d2a07e40f781fb0c861e0c0648a8881eb07ec0ff81f9126607bc07a86430a42149c53d86b3150903d60fc81fb01e903b604a819700de026c0bb81f903fa07ec0bc898b068607fc49987ab00da07bc07b8b0301da03d62f385e515121ad453d40ed832e07ec0fc806f013605e40f780950f5605dc0ff893303fa262c1a180f71606168c036869507da0fc407a8a8901921ed427186ad0d622a1417780ed07ea29b41ba8a73041e044e332866f04e103de1bb82e707d103d604a819700de026c0bb81f903fa07ec0bc898b0686168c0ff89330f5601b434a81ef06f61e0c1f4891105de0b9c3e28a85160614843598a7a81e302540cb806f0136) (ReplayFast.packedGroup 6 0x2a3603380da951340040118e4c950f1f1c09144ff8cde00e41688bc50c8213fa542c24f07fd2a0e10c8cb504352a068ff882e89ff07bc16882db17b90b9627f803b05c9085e27f821694ff1e1c96e455b95f6156c2114a7d8d221e1c53cc2a90d7929de348894894e30a943c386b894db11240b0c68124be205c0b0469f8df21a7c33d4a6583860b0c3734a5d8cde4ae252dc68d22d1292e34386932265292610e821f04c60aaa16dc32d05b60912516c0190f4528ae3459284944f493c340c83710861a0250cd24b0d01277634389dc942748a41a04a0f8ca22e8a501c2fd021127c6331828705962ee2475c01d11d522162a7888493bb0aa425e86ba814b02946c6499b8f0e1c7a414c1c3105126560ad81369193127478b484187f200143438779054a195432f841f17cd06060e181808ef31a1c3bc48398cda21023bcc005054a30c22bec81703450ba633682e887ff20e410442e9827619b44ca857d07fe001c33287790d1a464c8c7824f0df2464c2c2844109b2277446488cd0a32492c36582e904551de638589950afa043c1ff87792572475c3999044932b19b42be89f1228e15f4332810f02220ffc00f8201000e26543a6899a93e31c2c332857d021e04441ff801f0402001c46b92b913371a344cd49eda57243da2bec66d0af91dce3d184e70ee515f624d83ff003e15f21eac3d504111de695c90a68d3f1de434f49e390721b22340c24f0d0127768c98585087e110c31c918e9337266c43f89dc93c318a430549dd8b0a110421f82b108860acc4d58404933716142c5899a8c87001c00286429337266c21f49cf82223fda4e2c1c3136b26d436242e5887a0b9422048538386214c3624845908a1cda4e1cda3190a3c4a423c741108d26d65bb8138935b1a3c24849a586e201aa178cbc905e121ce37c8872933f110c534499b8d8607bc168832d03d22f4417e80710c350b964bc84ff05ca3342351c6f90d45265695c91948e23006438849838546087a4c0c691051525be2e1847c82ef1c740bb8718927f06a45a2855d86d60a0a1ffc66d07fd122e385901a87ff04ec1ff442d8e16402a178cc15141e099452b8243043a0bc41de8cf303510ffe1ff893f0aba4a2482443ff8916004c00c86c1127e1574802903f1dc2394424d80070b0a118421f84411a0a110c26c847b112248441ff854f0a8a1884216851301f61c0a245c93f000e25bc245902092df001c245855d12dd25de3858fd292e31c2c853493f8cda04ec2ae866d12e224fc8c74971927e25be38586650d22475a420c73d0e6e210422049538d1a32124a8c60509ad252664282a3083d24a615088fb863a087a3bcc77911f50e1e345838691af1a448b5488586121c7a2aec55d0f8719b409d455d8aba1f0c8108ffd0cda1994442868d204d221637c89488f8715743e189290cda252437c866509361c2c0038585087e1104682844309b2235c2a2854f110a0ffa46bc5850d1a341c82888d7118925262c2849b000e001421f84410886136423d889311221ef4936887292531c2c48f900a8f871c2c48f90448abb19b449f855d222619b400e80070b0a10fc2218dbf0cca001c002868d23261be43e18493094a3c841518a63184602ac057821f05fa01c41c981a904ee0cb40cb455d925215723e1c0050f8524de193853e92531c2c4948936927f126c00e857c926f19b4088801d000e001495c86650d1a16148ee843f0df2110c49b87c3880621ec43e87bd0f8621ca49bc007087e00141fc8493094a3d1c1518a63015e087c055831d00e208d43278cc09253126c00e80070cda206246bc5610e921514427c7650e2d15763858929021e126c385801d109e24dc2ae891f20e1213e00386711276136423d85851122213c21f455d8936001c1938ba50f4620641a088b50cee235c33191ef0ab924ee2c2806c926f247c8864929a26e247e33692b8923b13642498d2e9233043c7ee4913834621844404911849e22a2487d1ff0d9124360878fe48be7091c14685f2920f238457d47ef909a0b0c3f7883e911f070c273888e920315b409c46a38d4649b441d48ff82223dea47bc01311dd23d61c681b691df115c45a48ed8926001405580af01c2067405f847502f923ae22b8c08880f153c20348e584b61b245d388ae91b30fdc46285650a89234612d86c8916f1c2c8b545078a0e13dc1fb458b8b16141c22048b188ae096c45748a9814a28d2452c8851649154644b825b106e1b2222ac4550aa21012451c54f0b0a15121d6c2c9059e0eb23abc01d094a067c3ab8406911f0b0c42a486589ce0cf2431c8110b9d215e14786a290ab2b8457d48538f920602427c443116d15f6003881888c315f4230843e909b0c9c6c648458e7a21061e08c10906b15f421f482b88a6056c129805c9043173c29584669023193c32b84cd1745203e1298228900f043c83243018cba2ed418082ff00f11fe608790848fef043c84147f3894247ec4f2847c8fe3138492e47ef8a322bea3edc11121ad1f6612788ea8faf044408790568fab043c7ec47d389c24872078c6f901e11f46088810f20a51f3e08890b88f8b043c83343b18f461d1c44d85710ade11fc2dd86f9111a238c2118afb0d9611341d847b9821e3f6a3dac10f1fc11ec608790588f5f044487147a989c201fa3d2c9ed0d951e760888ff48f37))) (q (ReplayFast.packedGroup 6 0x332c5b28df8809307fc0fe804912b2011c4e4404983fe07f40268049124d219e59a8ddd08a6318a42ec3ed03fe0fc40fe824704ee25d40a3426f90ba37c41378df890bb13842758e068f9b07e40fd93148f97110c4fc46199752257c05b8b088a1307fc0fc850910cd17d62dc8bf288db07fc0fd8a3c84df137c2738cca823747fc41840bd8926197c32a83f91902295405e810f051a17d41fc865b07da197c1f883df023609bc198846d18ba345c6b786191ad60c9c4bc84691afa112c4b4446d87e20fb413781ff07ce0c7c3e68c571a3a1f2c6908cdf10ba11b4189805112ad1f361f683e707e20f7c18f887d18a24aa4678885d02221f342258b3890fb007c43e86ad18c121f61f683f104de2a040ad8da908db07ec0fe824d105e26344e38837102e11b208dc1ff03f22f441468619003e046c69086ad19bd046e00f81ff03f22f4414681fb03fa21f46308897106e1e8c45a91fd11b633c4913888108da046c029892090fb04443e6c01f0f9a1ab465947cd803e18fc3568ce28c7f007c0ff81f903fa070c45a924f23fa20dc189922718a2015402989228c330fb40fc81fb07ce07f462e8d17197a004c0888ce9063e35140ad87a3038626a4440846d131517d6003800503fe07f403b85f5088618fc67441ad803e07fc0fe88b50002110c6f58a4100f902f652a86930cca186405e83f90cbe195464083ed07e219b40d6827112f518661fc865f0caa320405e83e707e22b7401082b902eb19bc51940bd94aa1a4c1fc865f0caa3204146849303fe07e405e861911de2f440ba81ff03f22f449608b350f9a2c9412d887d0f8222120bac3ed07ce0fc41ef8175191523be00988f111de360a478c28d150223c46d44a8188ae10dc3e648f180260a345404885994202446694619817a0fe432f865519020f9c1f882b90d6a124c62e828d003e47f444288da82eb208c65e40bd94aa05d4240869307f2197c32a8c81051a124c05180090c32010401d803f017a2d1c0048041002623c48ff8693105e18ec6a448f18d2618ec6a240bd87e20fb413785b911e2004c3b58cbd1a2e214c0e18359116a1efc145927f057602f4028805325491dae00981ff03f207f445a80011bd620bc9138cbf1a3a014c02a81c312451866154828d03fe07e430c8bd111e2004c5a1876a8c332cf430c4b478c76316a59ec28d167a004c5a1cb4300262a025a1c3cd1af92cf614688f198ba007c63091fd06263142181c3030459186600485b90d262cf462e8c4d18ce317c00f803d18ae2d0c62d861910a631d41ac84eb11e20a2a5a1c6930c752cf60098b351169186616986188ed7004c1e68d9c8c330f9c32f83f107be069430c876b06e129561fc83858cbe195452a84cc82eb0fe432f865519020a341c280a3092607e40fd819502ea49f40358b3d00112d061f383df06e105d693e84d903fe07e40ba4385a4fa13640fc81fb00d6065413d83f90cbe1954640828d092607fc1f383f105720e140bac97917a22d0c1f883ed04de197c1fc865b08d207e40fd8b35168210dc3e68afd151e2e0c0ba8d449683360c42e8da8886f096c1298d6a870b0e1493e84d9092628cc21b8b411686208c65e8cd30b2e332a5a1cc5d18da165c6334b41991232842cb8c9c967b0f9c1ef8b3d06b60dc259ec64d0cbe10dc3338514870b49f40fc864d03fe197c06b813b044a0e1259dd27d0c9a197c09d876f0dca0e1259cc97919f12cde00e801918f92cd66808c6d089637d24b0c013003a31424a5c9610176252a16fc64d03fe07e432f803901ae036416f850c966716e41ac806a9663035c06e803b0a1917d60ff81fd0be92cbe17c8276965b127490a4b2b99722bbc28b4b2985fa042a593c23f0cc60a2a57bcf991f3e137c7cb4799841e1c7a3c0c3db07b20c7a3a9c3bf02a6079a30ac6150ea61e6457b8780964714cc2674b1b8046086a58bcd8119fa0c4c6e14b13866219bc1204b1185a20cc2587c2a305052c3614d826b04352c2e33882f0960315b42a44af5872606fa577c5650a952bae00f83ce879300541a04345868a0f22574c32f007a090a573c65304a60ea447542d78022093492c42cd85ae0b32572c02b04392b8e2c0854c8b4b0e0c2d24ae18d0e30f256fc5f90902177a56dc693050d2b5e2fc85de9507008456e470985922a0a30cc7090c312a0e1308a828e8b035c3a280da8c130ae4343828a837b18240de4a8385362b5c3318a8295af0a6c164828684eb00741b9824d04ea0172567c0070a92000c562412582b6003c0924acd8ace15221abc66306ae123a2d2c5a507650ebe34483ae84af095c1054ac5958a105a565c49d08f92b265ef818709212b1e5fd84b304be1242562c41917f6152a561c62107ed2b0620b84150b4a306a55fc3bd06612af614787d886cb0934417836504510eb665c871e875719bc1d641f5875607d2524c027149120ae007882a8dfb006437e42f180660bc255dc00f18111ec608887b086bf1a3c1af4ab9969e207a16dc66f05b52ade33786408b1700ec2c544618cda1182272c66b09c91c9600c8724856f1a3415b4227805e089a402c02510090dde345837683b3076401c8bc4955f008407d802f00f103a60fb80e8955b00e40044aab85a619ac12046ef99361bba166c2cd03512a86033861a953f0aec4c04a9d8f0e1dba548c2230345) (q (ReplayFast.packedGroup 6 0x7fc0fd81fd124a045c49a4509808e0dc2214c5db03290df626c87ca822b07fc0fd81fd12ce24f408a892e866f01346a88cc710a6348a177c2a504350a460ff81fd00fa01341f683e707e20f7c62b8d1d13ce320c65b81f504a6038c4ad41f5809a0fb41f383f107be315c4f384571a4501461f681ff07e207f413b8271006a008c03b404787da07fc0fc83f103fa2f44023802f12fa4ae4028842b1379053615284b50d75014632f865b008e07fc01781fd03f22f441f683f112f609c4011807708ce110c54080d705b20aec4be84d903a6176425a806b06b209ec10f830900a236ec6e28dcf0ab6372a028c04d00a236b40248d3880a301341f683e707e20f7c0288d251a7a156c4f34051809236746d8855b1b510126193885a808f07fc0fc80470076035c15d80d909b214244bc833717a201240288db11ad636a4008924f11c22bec6d680558cda28ca028c1ff03f22f4419b8047007625e428480d701b21364024843707da0fc413b82bb00aa05340288d6f002207fc0fd8dc51ade1c8c146841f015a00a424988f71b71014602683ed03fe07e41ef81fd064e0cc44e48af912b204b40288b69085225a20a6c04d07da0f9c1f883df13ce345c52c883b1a4237ac3648cde80ab1a4402683ed07ce0fc41ef805513ce320c68b800d144d015621b8055191200445d28c9080ab003415d8a128093197c1f8870107da09dc15d869103fe07ec32a870300920a44269837d029a110c4ff80551c1e115c6f14055888627fc0ff81fd05de3804650800d094207d4029805512550bbe22b8ddb192e0bbc6f4437d9b6236a46468da31b5a0bbe37c84a106790a460ff81fb0e06197c32a82a50d76086c01584ce829b07fc0fd870305760534650800d249e210c11683271b8907d65d28dc4829b07fc0fd87030cbe0fc438082530452210c41f87dd1132146455d814d15f6381c4008cac829b07fc0fd87030cb6197c32a81f508e2133c5478b7b0522053464b8ca710820022148c00d010e016a0fac02b04360a946814049809a0fb41f383f107be34744f38c8304a600345094047866e07fc0fc8bd1009a0fb40fd83e70cbe0fc41ef804915660a4468e827713ce4a3c22982531a7a1c044ad8a8f170a1be469c80471a2e1c0c1528c83010a2d7a023c33700920fc41ef83ed009a0f9c14889e708a607fc3488ab303f22f4413b8d1d04a6256c32f928f0e022e1417781fd139a011c57e8d3d188602cc340925f06621094211898d0c2e1b1c0fa82d706fa1c8a148c3370092221422981ff03f22f441f683f104ee258459f8b431b0600441a081ff03f247bc4d1822909b20a425a1c86715662cf259fc867156610dc59ec5670f2522165598049066e07fc0fc8bd1009a0fb41ef8b3d0662221259ecab3009a0fb41ef856d06620fb41f8827703fe07ec4c68d1b086e1c0c59e832704a6371259ecc8d001a202259cc1ff03f22f4402683ed07be0cc2559c65b0cbe11ba024c33703fe07e45e8804d07da0f7c1988dbb009a34946ce83270092210c3298df480930fb41f882770092493a19bc04d18ae07e40ff8bd118be19341f6865f07be0cc46308327156616e42ec8c6b1672319c59e80dd09b2143419b921c967b07fc0fc8bd118be0aec16c822d18ea210c26f9224950319340ff81f90cbe036454080d6967307fc0fc803b01b2035c26c82bb045a4a3423f4ab3809a07fc0fc8bd118be31841f683df066207ec5838c5b0d222ce4635804d18ae0c9c32681ff03f6197c6288c6d0e663174381866518924a1c336819f18ea319c28684df15652ce60268c5703fe07e45e88c5f18c20c9c1f683df066207ec5838c5b03fa25e493e8c6709b23144636873318ba1c0c6248015033e264c3a340579a12015a490cd0900b503be040865b0cbe00a407741c7851a0232026c04d038e36ec4908c61167201344908c6119e2003c1a091ef03f207f459e856d02a20c841978d930ca6371259ec04d124231840e38dbb19e2003c4044b3988a63712199c33304592c760ff81fb004202a2584c01b0f4511a66488021005231842348db895030b642864a698b12153252accbd003632ca520ccf9033e327221bca41086e36a24b0cd9d12c2317a520c24d04a6360a51ec01d0f45209600f820a88d3196c32f841b08d22092490c10f03f207f44904a118cd64ae24e3c31318f5263632d83ed0cbe0fc4237827712d118666658d9d0c9a07fc0fc865f07e20f7c6fc82e10a2a0b0c30c498b83f207ec0ca440f881e152a4baccb3062632f24b0c4531b51257e93380c092af00441269200924f318c6cc83651aed248e67a83131aed23c60ff81fd00ea01dc1238443028d21760ff81fd004a217403a404d809a07e40fe810f038e23c44908c6691e3043c02681f903fa23c45d0856718c624862c48031029d23c6087804d0e1607e40fe8589029e153401b80310b72313463b896118021fc4635404d8e160114026810f03f207f42c48ba1029e00dc2a7870b159a24844788dec924315342dc8c0111e2376c67a8cc7001e1fc2478c04512c2112c534404d838e043c0fc81fd0b1237f46008acd029e15346f88dd7006e16e44b0928f009923be2b38ba087a316141e8488583f207f44428a11135e04c451d4885910a2f2c0968b1c910b04bc0958b3e90fb31ac0ad8cfa90cf219c59a8dd6809b) (ReplayFast.packedGroup 6 0xd040008deb0f46226c2dc804b193e11fc0238c7909ce2844656404b808e01ac2dc81ff03f602b442d828d163a260400182bb05a6012c1069227048e09bc4ba8cc284df014403f826f0ce2274c414404b80a232f46bf8c5d0096362a214cc5b11ee3562074c5a101d10ff62e1923086fb170c4294335997a20bc626429783fe07e40fd8b0514de021c4a14255893a034a08bc1c3132102de08b80b705220f4a05bc0b7066a0a5c005885b04a90a5e08b8335016e0a5c24d825503fe07ec05682a91b961c2c70d4335822e02dc00c849d052f04444c587bf0b72242208bc117016f02dc6dc411787be0f9c1b8864d0caa01ac2ef81a5057634bc26c805103fe07e40fe81171a9a0a5c00c807f19862f444bc8d931b7627e450984430896091c03e8c60852f01440ff81fb19221f2c42080a9144211a403f8dbb12f2330a08bc3df07ce0dc4326865500d6177c0d282bb17b20a3438580511a5e13640ff81f91ace0a5c658801900fe045a14bc3ed07ce0fc41ef87cb1082363c51086ad1a19045e66d8bd1126e36d208ac54f242902de3858dec80a302dc249804d07da0cd414b8cb700a20df440f84191a2e00a40128cdf1906315c07181151a4230ac1898116822b013419a8297196e02dc249837d083200a4641802518ae038c66f881f00a20fb4615811486fb159c19a4051809a014469580b703fe07ec24980ad1906128469c86870d76197c1f88a330dae0a1a19ac04d00a234ac05b849303fe07ec691849d0936320c69c82a901590a5e02680511a5602dc24981ff03f60a5c19a8d391a8e12844b24335809a01446958297051a011c6a0892f03fe07e45e88d1d016e124c1f683e707e20f7c15482a51906345c4f3824f0d6e20dc44c847f09b20364163c5670006106214bc04d016e124c0ff81fb0cbe0fc40568c83094234e434386bb050e0b64380405180a2013414b8c83016e124c1f683e707be34842b3829103a6337c40f8d1106e2345c18f819f0626185a028c04d1a46014465b804d12f2349414b8c83016e124c49284d90a0a01341634051809a0a5c64180b70926348c49284d900a2013469282971906348c28282c787da0f9c1f883df079e279a028c0b3016e124c02682971906348c2528d390d0a249496086650856014214bc0b7092601340ff81fb13de2c740568d1718ae0a3444b8837106234ca05bc04d07fa34ac34980b68523044421441f585a630da05bc04d016e4a1469e40b7809a0df465b81f519060ff469586c1016e0aec1618d1d050e0a341488d23052e08044118bce852f19340ff83e70cbe0fc40fe82b9173a14543388041100a186a148c04d03ea320c4118c57035a2f3a05bc297009a0df465b81f5190614141fe8d2b03fe07f419a8d250f7e49fc05b84b5100a315c07180c109b234ba05bc04d03ea320c282837d196e0cd469287bf24fe348c05b8c5701c6030426c865b0cbe3334238805180a20a4205bc04d03ea320c28281ff03fa00d405b82c700ed0cd6282804d07da07fc1f383f107be07f4275924f0f461efc421888d24fe108c060844301c6315c03e824704523474019807713ce00946738d22852f1b04026837d196e34e449588e1052e34942758afb1a650a5e026837d196e07d4641850503fe0fc41ef81fd0f7e49fc19a8d23100a315c411828d052e0a1a19ac04d07fa34ac69c80b703ea320c32f865507f20ba426b80091a5e00d426c833518ad24ae02681f519061414927437d83fe07e45e8804d07fa34ac4bc8d2503ea320c28280b706f91416026801519bd0df60ff81fd0a0a00bc4be837d00ed14160268d1d03fe07e462b850509b2037415d8a1304a634ca282c04d0bc634ca05bc04d07fa34ac0ff81f90016000c05b8cb717a2035c4bc80d90a0a347415d8d2509b234f43d18a1313f2238c36786771a6502de02683fd1a5600140fa8c8307da0f9c4958c570046009468b8d2319be348418f8313016e10a468840b781661a4c0ff81f903f60f9c32f865507be05c40cf8935154e29cc05e84d7016e2f64554837109021e1c59d492b809a07d464180e3008a02cc00583ed03fe0f9c1f883df125624f469286710cd234744f382771a7a0b84161825312a924f602681f51906038c1fe8d2b0d260fb41f383f107be208c1a0828d248a0a1c15d80c109d634f43358d1d13ce094c509492b809a0ff409d8d2a83eb01341fe8d2b03fe07ec0798d230f96345c00f884103ea22d242dc1ff03f6216a420c02110822c72388c1ff03f20364001841e87fb013449e8cb712c234943bd892b009a24f465b89611a4a34e40ff81fb10de2a642b684430282348c00f83fd0e22345c4b2c703190525860268961125e247c6a04961927a11f444991ef009a32dc4b08041006a347462b8d33009a094c51a92871a792586239864d0cbe031c28989598cda259249ec04d008e24f2495c92b12b1256e2ef89a492b3013449ecd410e163482497c04d0b72170c6888111131524ae026892b1a2e011c65b87870d0e19941128d3d09ce11ec44a804d07e22ee41548c83002e1efa495c04d008e32dc34381ff03f6197c1f88a710e06320c66f80150e024a843bd8d24924b013424e84a51a56281c69c4885802e47f2214c1f903f610a242dc0a9108302f420f47cb83fe07ec3814617809a07ec0358aa30bb234841b08d40822f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f246468d1300a102160258085167a0122042c04b010a021c045c5670091021e028804d07da07e40fd83df18fa003c6248bc9191a3244198832714ea0474590408580a2196c0ff81f903f6197c00a800d010a021c2378bc919e203a46764087809207fc0fe880518a1021602683ed07be0cc45e48c508097012c00b801b18f9012e1f683e707e20f7c645801519d101260428291010a012c0438049017a0f9c1ef8bd9123e0dc2043c04b009202f432f86550116135c4208087083d022e028808b010a012c02480bd097a028c64e8019016e03bc10d821900460c246338cf91482044e0ad88b30f8e0482077c0b7010a012c25e80a30092124c12380ef0092327400c8051179236745d28dba816f021434283ed07e2044c05b80a30092012c24981ff03fa01f4077cc6711ee37d205bc0a30092021402584bd193a006417140a38116021402584bd00922cdc04286850096012424987a3110215cc45a80490f7e20740258493166a236c2a7865f0cb6119c05180850096012405e80510a9616e4240897d19a606041ac8288814707fc0fe8005000e01da045c0490096124c6aa808b190e00643578d588117012c02480bd010221040ae841e810b02140258049017a195432f84cf099a1a1c20f86650cda021e59a80ee810b195432f804b099e2104024c04b0cbe1954043804902aa133a024c08703fe07ec02487031aee006c67a40498d26021c00580850b7201ac1ac804b00a2197c32a8c97002e00346bb8db918c6320410f8bc9050e0c246cc82bb0091021e04285b9010e1364045927d0096196c32681ff03f207ec32f8655099e0e144568005014d022e04384d9010a012c32f86551aa2022c2678ddb099a0e142e187111bda331c34184e709c237a49458dd68117021c26c80850b7249f2043c6550cbe012c05184cf010a16e403583e707be0a442848cc70146325c6a880870115028e05b8ddb00020d046f591ef02f6028c1488d5082f725e40bd841f0042219c077417b810a16e403581ff03f207ec349870317a209ec06b802f124d028e05b8ddb000237ac025805103fe07ec0fe8cc700fe070c15d817b051a028c3818d770412091c0d08c6300ea01f401a844313f2375a0d0c8311bb905ee025805103f207f420f802119ea318c0ad89b309060a1a05bc04b0926034a042c0b7192e0684663804b035a0e1438884d91bb605ec2498084835b06846638047035a01ac1488b40835b068466380b7192e05ec02581ff03f207ec24081cf068203644be82bb23de00e46318d9904521c0c1268d76834306841488d51016605ec19b835900d617646dc83611bd906860bd804b092648c46ed417b816e325c0aaccf503fe07ec00d87031aed02de05b801519e903a61938a750106251a05bc6550cbe012c04084cf016e0a441f383df17b20d641b88047066d02de32a865f0096020426782911aa200043f18493051a021c0494085a45e11e2025c04b03a602da025c0b70112012c05b8047198e03a464b805103f207ec6a881c3010a29ec043c19f19e90216028804b016e02140238cc71aa2070c6ed80e9192e12846f182a51aee005c1a092450116021c05f84e709c237a49508dd68117014436287c90115021602580e9192e021402580b700a2011c5b68cc703863542074c04b1b7202dc02883ed03fe07e40fd81fd015a03a40138021008e022467a8c2b1246318c6638d5102b6070c4d4404b8096002c59b80e983fe07ec054404b816e074c0ff81fb009603a40bd8c87015a0aa458e8155085105ee04480b681d3012c05b80e9093a02246ab4085810a0a5a074c0b700961e8c44d808901d21e8c4408d590ae6236c4518d5481d321dc6ab408983f207ec583404b816e01440fc81fb03fa012c3df881d008e03a424e808902f632cc0cf8a7b133204b409592b915aa1cd4558417b893a01445168881113607fc0fc81fb03fa070c0428a7b052e208c0cf82a51a0631443828023088601dc00389da81d3014467d8ccf033e022e0e1817b1666045a044c0010fc6022465e8cb3199e47ec0cf8cd701260a3453f408980a207e40fd81c3010a29ec411819f18a206b4674408583fe07e40fd808914f602144a6408983fe07e40fd808b011224ca073c7290e2d012e05b81ff03f61a44023804b0e0631e41a091ef19221994028866f0cce32344268cac809702dc023804b00a20fb40ff81f907ce0fc41ef81fd042630fc64f8c7919161e8c0e18853000222040dd85bf0b7637ac6488c7d063e32840d083130d92096c12b82591352251407380e90809084e05b821314ba02da109c1ff03f602b41548b1d051a011c02883ed03f20f9c1f883df03fa084c0e180011bd611a41378d7f18ba4acc24d815b136109be028826f18d6318424d863e84df0134417876b0936368a109c04d199e32f466b8c4d09361daa025c0b703fe07ec1ac80011bd6011c025821318f232fc0568703051a2c7419a4213800237ac3d18881113607fc0fd826f085611b405682a9051a2c7423489db042511a66388d87105e36b2215c26f0d220d048f783ed07ce0fc41ef8c8b191a10ac15d8285051a1f64650442b94b23282137c051038601ac2dc81ff03f61c0c64f8c8d0fd632b44c082bb0f524a8464e404b808e1a441ac806b0b7207fc0fd804b0e06327c63c8b65252e32b2025c35900d6) (ReplayFast.packedGroup 6 0x2f520aac04718b105360238c388263011c139412f808e3152096c047186504760238c6481ef011c62740f3808e0a6202fc04700bd03be02388c481d3011c19240bd808e097a05bc0470cc1022e0238186810f011c1fb4085808e06a2028c4492499013e04f82fa809b011c33685f70b0a3414561844080970d240b74049808e043c012845f0b0e10ec21f8459082e08dc4c485290abe2b0a023c0490926013402587a31136011c027836f07a6011c08888771315013e3e68046809b0a440234049808e012c0fc81fb05220444583898b0b721e8c024889b009e014411d80470222262c2dc804d00961fc2028c04d1b7e138423f4049808e04444c585b9009a0124148841b058e2a02027c04703f207ec413404d810a01346dd8085009a15b4023870b134e37f2026c1fd009207fc402856d00a201341f681f907be021c096812f01d2031c1988947009a0fb41ef833100920f9c32f83f104ee1c0405e80b701160c7c027802b05de03bc63a40e98ce204ec03681ff0c9a07e432f80e917a2144a074c671251102263368736810f021c3e180490ada02240038acc817b01241f683f104ee02dc57280e8811301242b6804703fa07fc402864d0cbe1f34044806d250e144a044c0470ada0124028804d07da07e41f883df03fa0cc413b80b701d200ac0048191137204c450d408783fa01240ff88050ada011c1f681f907e200ec06b8bd116721f3413b827b016e2dac0744085808e0a44042405782b6015a042c0850112011a042c085010e37f43858dba810f02f41e9804903fa07fc40280f7112a0144025808719b631dc6e98b6510da387c19083271b6a0104272408783fa01240ff880508fe1364043870b18c1021e028815b10da24ec0798087198503ce0288327197e021e2c289b6810b011c088804900a207fc0fc81fd010a03cc402803b10fa021c06c40f780961efa079c04900a233e40ad85e118cd02160258051010a0b7c6ce886b064e36ea042c0470222021402440e589c211ea05bc0b701c903be63686f918e102de05b805081d310dc6368c5d049e317a072c05103f207f45b040b7816e04c409792a4816f01440fc81fd13aa04ac57f408b80a207e40fe808b1446265a045c05103f207f44cb8131025e26ea043c4d900964972035c4df0285011e943808b010e1f0c05b80e5009207ec0ff80f3009601441f383df0d26011c1b8806b051206942dc828d057603bc0748d49126e3532077c04b00a2324449b8c8c81d301341f683df0662012c02880e9033e2f3449b8cf081d3012c3df881d0f8201440fc81fb03fa05f404984931a5e13643a38131132503966dd80470e1637f205bc0b707e20f7c170864d07ce197c20d8515034a039493e40b7809a0fb41ef833100a236ec29e861881170124043864d07da0f9c32a83f107be4a1c05b85df008e1a44170808b01d200ac145831f0ece1c7a074c08700924a1c05b864d0caa177c34880e90cbe0fc438083df008e0b8420c84d314e2012432a865f0832134c1f683e7063e0a1c35a871e81d30fc41ef864d0caa177c02382e10d220fb40ff81fb07ce1c0c518828b063e022c0eb871e816f012404383ed03fe07ec1f383f107be07f40358371257219b405b80290e0609c404584170a962acc0038074816f0f7c1f3806b06e2012432f80870caa02dc26980d10ace0124943865f07e21a4438092b90cda0fb40ff81fd082e152c559800714e2231a068c005081d02de02480a38ace22ea043c64d07ce19541ef866f027629744ad40858b0a2b32041c0050a821062025c00b0096020c337841f14ba021406887cc810b01240fd81ff009603cc32683e70caa0f7c4ad4083809a0fb41ef833101de021c0518007009207ec0ff804b01e60214059864d0cbe07f4402850f010601440fc80b7038603a40ca80890b7203dc6b58d7d1ade13843e98327025a285207bc01b017b34343858cf0816f03bc02481fb03fe012c07980850166193432f81fd010e2014287808300a207e405e801b19da33e405b8cf081df020c02481fb03fe012c0798d7f003633ea074c0830392351205ec05103f235ac6be8d6f016f13841938b1e8147020c00583ed03fe0fc40fe88c6810b4a1c04240878106021c62e801b18a1021e04183ed07ce0fc41ef8011001e4aca042c04b0092002c0fd81ff01e6193432a8085083e011c043827b00d61f342ef40878c9a07fc0fc865f1661021652a80838f96012e005804900a207fc0fe804b010a021c00a800d18a220145e48cf919da020c2b692871a0e028c65980b7025603da051cced03fa01240ff880519f2014401788f1064e33c2041c015001a31445e48ced03fa01240ff880519f2002c02881f90146020c0969287016e00bc03b844301b2035c26c86b0816f341c67c864d03fe07e432f83f107be07f465982e10a2a13ac3fa892c810700540068c51179201341f683df066207fc0fd8ab5010625aa051c05103fe07e40fd81fd026226740418930810f021c64e81fd009207fc4028c49001e31f2043cc7d194202140258051009a0fb432f83f107be07f40078c4917923234043812d02624a1c3808cad0146329c37c83311439028e024800b05de1a1c6498247029a124c1158c9f108622644f940878096003c6248bc9191a0124043885d005e31e407b92871959021e025800f1892)) (q (ReplayFast.packedGroup 6 0xf3600983cc87ef003437d43eb85420faa1f3c3e707ed0af63418a7083fb0af40fe423b808208ea42ec0191869187630e8a5e8c9b0014326473d80462c2a218c5f90861012601a80488e73008c5864641804e29da178c02305e1115600e8454868f19ac320415d868e057227bc38f09ed1c462fc87108b1719b42c54461806a118215ec68d0579148600985208c531cf431487388a7314e40388a0285ef0bdc44f482788a6094c02e88748f2f00740ad88268eb3174c3b2885c8dff435c19390c88c83001c27282d303ea1a34120864102ba0a2a35ec28f105d0bd617a8b8f05c114d6310811115bd026629a84d3099a026420b45a3803600743ac4537832214dc35d450b90a21af21a1c5a70a72021a06cc0d90a161bfa0afc5a30686057c3cb492f877e1cfa3d0c4e113f11dc67e28fb7093a3b2a31fc01f0c7d1bfe27c808683d718941dc818f03d50bb617686fe811714a4388808b062d0d463c38683133624bc1c8871706a224c404287a106da1dc2498c29f125f29fc34187870d7214cc9478b8a925b1d9c751824f1d0d057e4e5815e925719b449c4155823a12b42598155025e49f2493c03f1a092496196832b0109248e01092208cab001c009844b0f462024440865491bb00ec4ac45af89ce23745f944f18b0a13ec278866d010e10a42d7843f000e1ad2484c0ef0a8923c601390730e1629dc83e48d98896137c4fc48c78a1a037a461c01d1fad04c6378813114611b3636688c32205231604a81db0831013e16c8287009e036a456c02f01f61d12452c449115d228e1938ae68227003c089489f808219c4120487d8f0e1e24269483f89d628d4161883f0a321b3a3adc75b0da113f60e9868f0bb2124c24884d91411066e06c84fd01b5033e326836f145200240cd80cf10f9024614784a1012121f61e18bda8ecf39e4890825322050d561aa827713ea09c220fc767083e3a3a3b3c24d049e3aea27bc7671971116e27b803b08b610ea438c4ad010d20f600186210c4a037a2c6c00500060cbc2db43178d062a720abc3170b1a19b43bc8ba1046e055c41e486d8e7a1ce41dd89e090d702a44ef80aa89870ad42618a7e90cf14c4269485d8ace207c3c987170b6603a242dc4490caa0e02420c4f5091920f601f857f198120a60878acc81a3159c20880d1082d151e2258013084211fc2b685b9080a153c2a341bf8ba203a204ec4a7013a0e340df48279a120162412c0150d89206e01b8cc88b6f054c2db873c900b1a6c39e48038bfe021a066c52f01990dce1b98802878316144d042db80720b6a16ec2dd107a0f0412247fb801600223fac4eb0ab51fae60984aa8fc7137c24d927a8913004c00e84890d22395c3858e4889130fe43e68a2100162522084c4890212194411a47cd8f9a007400c80131c451f363e68e4b001a3b6a3e6c015001e38a23e5d25f1132493c005880c8df7038c37d83408ef30014001876b8cda16143a9c54d0e6b1524390c4411a0a18842fb857f010d0a661c482988e231884294808687d70a6c637808482df0bcc1f583dd0d2205ba171c62705c51c064cf81c48de7110c55d46d7893a229235bca3113ba2f0c50646b58a9615242e38579010d1ac60cd8195071a30b21d1c4a516cd033606683a28d5f139c24e847a80b7016c11446ad8ce22bc2177c687054a0bbc1448287043e30a4179846c8cc314c4237405d942e017232fc65f0892250232fc87121d5196e2dc92148cab15b44e08404822b15242dc81148297052c0cd464d93fa17745b6836f0142066231fc44b049a1fea31ac49b1531186624d8a088363129414781b08c2f093c4124611a4be205c2118b87080502e62c28589212d016e05c805a8b9b07b439081ea86bf1a3c1af4259806609622d2c6210a2516861b883b7050d15ae2b188ba8a7b3fc482d90b521d6434c39990c48a1f1064379841082bb0ed40ae4509871e0212283c35501090e2e1c5850586da0212267c2ff184112a631281ea894f129c40944818a62021a027c535009d10c6294843088db0e241db808488d3005c14784a107ab1be41ea44598abe021a156c567055910de2978b2888570f941ec828905061a3417040d583c2077406a828b17fe0dc2214c5b30a56021a20fd16f04b6442a207c611049a096c8a443f79d26112474a43f19cf618d473c43ed983a0f9e229845722f10f7e1278e9887a7423484c84571cbd0ece26484188757007c40d820c870f1d4c0f543858ad610621afc5cd091d0d5e00f91f6869345fc24e9190847719c40368d050c42021a0abc6210bee157c11d8087016e227a08bc015033e045a025c14f02ae16c402543458d221a3430542c9853a0b24141433f84ce09a404243378a9212a42a643358ace011e0238548864b001c06d42e7a49208a2023c04715890b3602382cc85c7011c56042df808e1692163c04715910abe02383b2855b011c56742ab808e0d5a14cc04706890a5e0238ac68523011c524427b808e1de2139c047127d09be023895284bf011c6424259808e0eaa12bc04711b108ee02385068427011c1af41ff808e0b9a0fec047067d07ee023838683f3011c15741db808e347a0cbc047032d075e02382aa839f011c65741c9808e0ab20d6c04703b506a60238cea8343011c5a24191808e2fea0c3c047157105ee0238aa482df011c5ee415d808e) (q (ReplayFast.packedGroup 6 0x4e48634187a16e01d44f690e90a92153c8798ff30036061c224833390fe19620c3cacd21bd051e225865880c32594423806080eb01d486a81398e16297487b41378a9e26fa03aca1d21be15b486390f30e22435451190b713da43a450d82ad0ace48240c38793008e23a422185a70a62043c4448147066611bc82e8b77048e0aec58d8139026e1c2c0e0815921ee01d42c0928f118e041a511c24f13c63fca50ed0f313da43a42b68381111a28f47f94a1b804600ac73990df08ae094c0a34a19804a0cd2388d0c70e224352413c00f02b6209a388c3270b12417222ec585055a2654460845d0e221102159c351056615124f6c66d13d9285e548865293db435438589ec942b068c111880e94231c2c87b4a0b864e194c879484b9096210a503c5fb0bbd280e1748a2e902b115c40a47f585861fd24ffc5c915dd27de224863490e311944384563a16600942b685790b02105c2b18fe9088624f477749f58e1642c24f7cfe9000a137c46f90b313cf159c904811912a3124c2218b6291bf00741e74803894a1d723e8c54d159a16e402890b28de7110c209c56d02810f26007841286770114858870b217e0f24857825308063fa400785c520a61f440ab8ba118022b3485a854f216e42cc22986790676137c1909277217917167f48253064e228c32990b3108605043ee86f28807094c2b685890b0a414c85a83270b890f26858870b217e200c2b685850af2160485a845310ea220c8f99211080642cc2408fe907923bba401c66f21621c2c85f8fe9001e4ad41ad90bb216e1e8c44d8881121642cc4ca88df1181100e02281a30912100c2a7849306a2074c85d849b216d16c62478bdf12a10cee11584490675060e0c180768b5b16c42d68076871b14a440141b7806e0e340048783036d040e081803304ce01d24f0c4490f41277e2c48cdc8137026c4ef91d509c247224efc4eb09ce47024eac6230e7d274e3858e6893971c2c72049c9a28a26f6385916293773a541938e5e93630c9c4d849b98b5215224dbc581010d26ce38590ac9363492411549a98ac21ad21c3c4df24b9053e1c3814e85bf152c16f854c934b114c930880e934719ac52743238b4a15320b4c32302d10e6e1cc8cb9039906f61cd81bc93430f9417046b58d6a17442a5416d871e05b23e7c567118202f420840af805202ba2c1c4f50f9d078e0878583006e078c02544398c9210e22b5c5c70ad5267e91e8614882b001420a499d8afe123a4cdc541023126660878037009511662ff8458932f1c744cb8716931f009457648158df2263a1cac1a70a2e0e5440a4997872a145a093c7c7024d26562b385449327009456e49918a62119a3b3c1110ecd0e0e04383830d69158e01484c710e2105a240c0290ace48242638481082d131e2b184c686e726541b98aba931f203c4c6ca530c11262e8e99131051e3d02438c463010d219e051886701a10a5e051829701a1042e0cd810b13ee0f744c7450b896621c2050c0a10a1501be0378410827b12fc231813c9313159c1a8497d898a158c2e488ba92f7021c07785830a99196e5d085890a9e196c2a6497993e648648f649439136250a08ac585022a094211dc6710a9208ec2a6492d8cde09442c2823b0a911d9e2ed82aa8cfb24b43b3867d04b6454a4bacf5d001e38da4b5c4a50b6b16d420144398c8e187c238843892d3004c1118c248aff17442bf44b9897212bc043458f9da2005c7ea4173960605cc2c7467d849a1d9a304c2530cf90a461de83b507ba0f64304828284c309841318291063a0212283c4c1005202aa16ac2f90a0d017e16582d500be11b414440ff810a068401780ff0e89259e2758a468477010411d40618c2a018443a496584b6114c6038874900b15b44024961860a08aa4adc03b0471239e2b688e692b3044410947d3959a4a742b685b90fa52556161884d03e74a0452341f183e207cc0be49538926007c8fe812502260a341fd819d0f2e0384056436580020d046f591ef06c9253641b884306c92526010800883732e340dc4947803a007c80349458f7e1e8c44a89439102276a284c3b70a1116662cc85911475250601b80de854f0a9c2154107813e041a49fcfd1239e13848ed45578926155a317c3dd0c5d0cfe19f8a0a817726d43d1888d084e02ec29f493d802a2022073c0e7222924e691d859b153620e61c185ad0f9f140c04340e781ce198c89080050e1644f42b392090bb2105c14b854489e348ec25b81fb8a820732073c7cf01ce199c89d40e7821e41b488a9005003a07ec89486630e1644f42ec866f09222f7c88486d91f1a140c241808704ae15943c480e6890715842bc854483f719b40fd912105d2336489c41fb800e07ec336835b0b0a199441c84410906121c2b584f0926b20cc41ac7bb157518be17e874488bb117441a4121825604820f3cbb303ce18bc220435386a633da499c24f0036243a498cb5b0c29228691e8a188ce70c843394885859e02123c1c0050f05219614788848df7001c07d88ad0772035a092c8b30f8e04920cbc925032d1ace639860a8bef1684144457f8b8e021a21ec2c310c90efe00886b282930efc0a442e38bf20a4c2ef423b8bee15fc11d4145828a0b8c21e4145828a228230ac25b0022082a1bdc37b0c29013e346804e819f1774067441f8402107a16ec66b05b9) (ReplayFast.packedGroup 6 0x7fc1c785610a8a16ac2d4871d06120c7c1a681a9186e0a342bd91a50ab2289a2bdc01f23f90abe24884d9052e120c15785830a8a1e242a7857a8f1345e484689551f610a5e14b89948c8b1764347808b83a612445ef8483011619143c4825709af1cbc3b7408b8116135a390c10f04251c46008824d11511bae16c8c3688ef005c92e44038f0e27c2175c66f0cce4332093c127066e19b443f80750cce2224425833b0eca1c8417585670c3e00144a884188677049c22f42eb9432100a093c3370cce01d419b833b024e0bac23b866f0cda28a486244778cce19bc33690c5219a112426f89af0dae124c24d8ef114fa432a175c12700ea0cdc19d82210cda199c1758a2308ee1bac005801b1fee158e15685672412137c00489bf023111de03a83370676049c331866d0cce0bac2b1822114461c44002810f1142223444d879d0ace482447484930b7211dc26f89cf0e6641823cecfef0e661ec2388c66300ea1c44499879c93df47b43e8c56d15991e767fb8acd114215b44fa471192663fba2b1cfed0036289a175c5630e221d947fb87330626418448582ea8e2324cc7f84563a1b61d948694127866e287403a83370676049c8708ff5003619b487582210cce43e486b83130ace2e8482f86ff077e39d4012920909261d8a093c66d21d6356c19d866721f2435c2b1879d0626049a2b1d0eb09be007c469433ba1721c44859866d216a0cec7358567004a158c2a284170ba617244384711a17219b485a8667217a27bc85a866f215e112433390bd09be108c446924b110e2254441921121621f4439785891436414c42687109453433486184df1fd6006c2f18e6d004a0cd406989f9144b124c22184149037043c40d497b821e25ea511d0dd11de14f250ec66f2191286e18b85b900a128460d385f6852b00c44a44127803e137c4fc925d0ec647f43a386c5088e111430683fb052a049a489cacd12264a72505c44b0bce09d444149f5911a47b247fc44b11151cde34692d686970d1c4c9433786960cdc03392b908ba23fc03a84030c3e00942219209092621fc54c873691ff0d2c19b92b908ba019c03a8f7b2162434c7f6801b0c3e110c3d040679466061c01c82db03de0b4431787450c36019c03880fb02022ab420a88ff023127b62dc899493d713240d549bf8886124c93d49138ada16e490f48ff8526116231ac03919910a462498a7c81e71a1c01c82d10d8628c45ff829101e50cde47f872111fe0d2c03a884b066e117c2248a331226126c31a89af1112076439b8f7a935f137c2cb433790fe0cdc5198912911719e4211854f110e152c44a888a92cb137c46948ff94ba0d2a469c747109f234c92e483f91a611fa0c3c589030d209e174892c8f3f2f4416881ef05fa2a8400446f58036493a291c68d0a450d2e1a592b9219e1a5e38590c0845747bc8f9879f0d1208ac1148321057649dc34b86f48d37436437c90da83b7076c38b4569823215a42e744578df220fa1a5c9af08ae01d41568567174214f41a592b90c3e110c2e28403004a118c904800909262a6422f824f14661a6c4ca82e30a6a165447f87378e163e0a34dc56d0b02109404388830c0a1edc34d87168807171430f840308de001429892088b8b193c32385df0905100e30f929d12ca2b321d2c4830e92213a1a5c56717420ab41fc90b92162414c4138005023248242218493074a2a647bc84031cd6158c23289950a6a03a431186250e7e1cdc06f834b157d100e20185c4935f117422b460f89be183a4b2c5810af211bc328c6510bbd25860178cc8904f0fe42b38acd0ac62c047f488271cd5242e2a78ba088af4ae422b8721a1ce1c2c868445780ea4ae4519884b12260cdc22b810f250e14f4390845e88af115c22f8765250e222222fd0fb0e16435a22bd0eb08ae4a1c8774457849e126c37c8469087a117c22b890b19aa182219bc2e9066d1d8e3d18762922743f438590d8918f112c13a47218eca222221cc24f0cfd0cde2c28251066e15243908a01006a10e2444d0ff0e16436a43fd0f10e16434a425c9f5217d20a6127876c8f0b093c00f876da49e480442189608ed3137c504476589be2baa3acc49b05d2045230fc56701a20504208861f15ad051601281448e6b126c0724711a17642d424d8b671cd63de48fc800b13b51c16146923e88bf3dfc7388a611ded0ea624e875c874b2d8c93990bc85cf00fc2c38237021e1cd205ac49d01690526012866d028b117c01a8145087d04e627582c305cd01d686a8139029201d42b3814108ca118c4848a1086f719bc1784139a1be3fcc86a89ed21d243cc224870b21ee04e454583508273435438590f721be3fcc00e89ed21d243cc224813921ea19043828ef8829304e403a89ed075219bc0a48665005626540a088c1257a1d6429889eb0bbd052603a83a90cde061c82e8e7313da43a486f844b06723fcc0ad90f321aa4b5c38590f70e2215142a487690ba61d943b6873f0e6e05240d789af147628e45228a43144a0e942a9837a8e23153c29041878cde043c5d0832f0a9a1cfc0c38664875339cc86a89ed21d2431c7f9871120ba0c9c879882b0752194a388ce730e2201d441441878c46061a388cff3218e1c4482e90d51096282a388d0df1742153c7f9891321e5061e3b48a00827342dc86a81870f0a043c879905d0e66)))) (q (q (ReplayFast.packedGroup 6 0x4e401f808b009625949278843095212441568009251e009471f449189223db2254d24f1086053c27d87a31102493c41b83510a9e101446d844909263ea453f83130e0904e605b8139016e022c01f84a912ca163c5d08567251e3ee2023c025027a25f402385f58abe25ea2c7c03f016e1e8c440896509f62e842a78225080a11247e644fb928a0fe47e584fb049e163a254cf611f8624cc7d34139802e006c76082951c6100fe05b803f027112467d186751f6900fe2488011049a01140b8803f249e20dc421814f0d92004412683410f763dac7d4858511d62b347d1414f9eaa3d6c33a8f6280973d847b88fc30e663e9a01fc03f046e161c2e98549029e012c69d83db0951163e9278837128a1b247d544fb9eba25147b244919f4a123e00884fa827302dc09c8e391c6238d471e873302ae38ca09cc0b7009a3e947af89331f7902de05b8139003e002c19a8558827304e405b848f0f36124427dc24d0ed912461a091ef092219d44998e4d02ae390a248c91f1d55123e09c879b091e12443448a272542461a248c71108c24662247c0b7091e3a749508e94891f244474c4139816e022c09c84fb0682123c248824d0456189a27dc08b016e13ec09cc1390682493c8f78837092209343649035207e055c33a8fde89233acc4998e4e83fb1c444888eb28273493c24840cb946a04e4421856d113217d42a640b78f3a1ddc05b8a1d09c2006c00b801f001628a406581fd03860c9c3e887ec83fb006c4a3858e819713848168fdb049e070c19389c71362032c2b682bb03f928a60188008943b006c00b801f1452013450e4a299db607fc8144a1d928e3b720fecedb20624b6c0fe49c789ce255205bc79d0eee1e6c1a091ef138e02dc0268a1d0cea24cc7ee4a1da51e472205bc34123de1e8c44d884d17e602dc2dc8250938f1e8c36287c7113600c44a4858917424a3c2a6854f0b722fcc026903b138e3cf23cec77701161e7400f801700363b7c4a3902a8f3b1e74247928f0c4d1e761a091ef0f3a013484b867523811e76947879d12b3471448891c08f3b19b4173477781161ddc3ce801f002e006c80e8ed9128f0ab44a4479d8f36408400d84fb8682123c27d479b89c2234a3bbc7770016006c517901e8eef01343bb44918d2212423bbd18708c31a44513404d806a09442c28461009a1522374c4eb12a9189e8ea8933208513ee8c79193049e08aa247c341248a13ac16186d90e222444052874701863acc24790a089231a048c7448f864215b40e08cdc83ff0084517408b8d1e022c2ec877709f6084c2478111096e07fc24890b51fd242cc29ec01d044507fe0ff877689231ddc10985d90d1e124426c848f096e043c045862701161ddc109868f0bb214f41ad80e7092213640d9801d128e1dfc7ab8ffd0fde4a3c80446a9a002007488e453d8bb21a3c3bb849109b2123c25b8213021e022c29e82230c4f3e1c887906712aa4a3c891453d84261764347849109b2043c27d808b22223e248348955143913b62ec868f000a074c24886a70966151405e84168867189c219851484471a3c27e86a08353006427640bb91961822045c959011607fc0d4868f0d52176410981d30922044424984b709b213ec05d8f7f1efa165c7c040bb8dd21aa410981a90222074c25b80bb0f3a438205dc4fb0a7a1ba4109835b0352176408881d30d1e124426c84930442007c504879b0dfe02ec2b685450cce153c87c84350446213229ec2130352044408782210a791ba635481d3096e084c08885d9036606a486c90d1055e0ba486984fd21ad1aa64ac808b83521aa4374808b14511ba62ec8ef5042649f40e686a70966046405e85448117005c374808a8d532564514801f0d5128a60d484fb145128e60878a6894531a3c77b8017144e43aa511c4530c11287627d928f2259254601a803120d124e601b80da90973c2400a900889db1124276875c8f63112c30846a181ce19922ebcf03002a40020d4c777035207fe0ff85ad8bb2120a2d4c0fb0b590d7e24983cc83ff1a3c1af848d0922175c0ff435f8a06160c0ff835e83531ddc0d489390bb2084c278927d09b216a400f801b0f723d744aa87b08b53084c00380050d1e17645ef927d021e074c278884b12a2106c110868f0b521a8471e928f0a2a191c50dc99113eb060c04fc09f0aed212e2ec8a5124fa1364109810f09e21a3c51386a90e8e42442b681fd109525467da8f6d0e663d7249cc77703521a3c10984f1055e1aa441c488994c2392a425c6d9236d20e6513917c8f634a3c8184789803e15622dec5bd14c11ba638d86e88d531a3c35447778dca022a374c5d903a61a9c47446e58d1e176414b46a7895a17fc25a81d48d43007c322c44b0c2225322d5c6a711b516a600f8a6c81171764347808b0cc908ae333822a8b37153c1a891968af7027c0cd457785ea0a1a172c66d05c913ee336835a87ab12dc4208938869b093c12bc4a504ad02de84c89111edd025604a859b005212dc54d80b7091d02562cd923b1536025441c42af803e1b6a07fc0ff03424b6a12bc017051e0f520d4c35b03521764157868f09222f7c21984fb04ad0abe2bb86a08353176434782970c8a084c247810f092612ec15781a9231640ec84e8733239106a634785d9052e191424784bb0922084c00380050dca140437487770ede) (q (ReplayFast.packedGroup 6 0x2c33a88431076497c44c8deb0f6e49b402781fd0836081c76d824982c603ec25582a91022173c11bc991141e119a103c10f0c1a1b2c0b180fb01fe12ac14682070612159c3a5871c83fb07f448f902883fb07f40a48edc83fb043c0b180fb0f3a131c07f84ab17460f6c1468493115a0b6427d8c4b123e40e2027c0070022006c00f800b0ab2262490485671ca6124c08c847d08f6110c2dc84d90c7223a402784fa83e7110c2a14133807e11840458133018207f481f831303e60c8419390a1006e0d7417641fd821e428481f832703e70c4c0f94133809604cc23080c1007e022c093924f00021ff41248965049608dc0fe803703e60c8418782ed20910c3e16c9235186d0bb62c48ba102a6153c31e41f3a49e07ca125c31301f10926060924f026611840878249046e34c428e81fc8493030409987a311362234230831306160c3c58b8cff0f6a24dc5d280f90492137c16091ed0dd211fc4fc856f0ae240b42dd844507e908de19381f2826704cc025c111009504ce23080c1007e022c0938237062604cc01b810f0ed60c4c099810f006e00043fe8ba10a9e31ec79c894912ae3aaa11bc91f206d04ce099891f213104ce927885f026508ae087876a818300fc11b812901820014115801700360044157902302223b647248163098e03ec07f879d174612ac1ed902509260a3445682bb05b2296435190268457030411b803f011611848c787a3111a226c1158f2305da247c8c387630dd2107a115c7db249e210c81181711b86371c003800502521d340b1822b049609241268e9901f603fc25583db051a1d1415d822d23fa1c34194831507d108ae348812904520aec4c082870df60a3421d40c1807e0304115458f9e3a2984749422b88c208ac388803e88772d7474c422b88c2163c21d803f011645f48c785e11d3209344b28341045646622c7c4610116463c24e89450b36236a2bec8891db5116e7708a611ca110ee01f843b0183007c00b801b0022030221dc461230e116c01f441f893a45f211bc2370ff210ec3ea4237846e00fc2be8eeb14c2107a2bec2370afa421211bc237007e00dc004800b08c108de11b803f011600dc004800b231e259494391988afb005c2304237846e247c368440d9e3e298474a4237807e163c206843b046d116e01d876a8877006c23042379fb2407c01b8587046e1a442a485b90012153c005843b203a2cb42ee8e490afa253221dc2370b92161c22d85f4881b163c01f9085230e00dc2c38237001215242dc854f0016000492e921109b210ec221840d0cb245f22c7c777011600fc3fb9083230a00dc2c380090a92153c005869111421a04440902110f2163c2b381a322f51e7615489ea8eef022c8c747118d221c1444b894c8e0b3c8c5308e988d974a3c772441f9cb6004420f4403a5720aa4201458f8b1e3a5a306d25f11321ba228ec7a311c6223426f876323da49744fc851d0c1a16ec2c983ef0f5a1e9c36545a98b52173a374c4df13e6289421146d1821e4202326d19105d245ea0f9c691106e210c42f81f3060d180e00f801b2055129e00d80111c9d027625386030139189e9478e668c3b4a3c84e45dd9db2248c80f458f9e42248c8c2453f89361d8a20fc69106c90dbe91e89428607127440c420d8f46226c24e8acb13b2236a0f9c3590512260414682bb060608320a7d02b1dbe258472740c1a03a3b644b08e48807f022c01f8127022203020a5c01700363b620a2d28f1d5d033e1268e98818b0aec29f40c1811600fc093804b8bba269c326836f019e052c004403f811600fc002810f028a07cc060801f0036012c062814f1eba210c904856724be22640acc493027321dc47440c58022006c00f8007000a138409c824f0c4e0c9c0e189c70cea210c92f80c50fce4ab405f8c0b088603840ac8077251e395209cc7b5138e03e694790488097006c0258fdf251e1ba482140c1800e0014060924f1086217c07c814f10520c4c7b98133864e04e207cc4610f42110c1a092ed0e9a088407c81fd064e070c5d28133048e056403d928f083d07f694790a88183030402541f383fa006c8108f5b20461f5412781f3251e409a0fec58f0da207f423082eda51e46620a2c03f01160514176801f00360044271861d1c623d740a48f5e8c3b18744e3928f09f740ec81881491ca9138e81a8e4f029240aa176c10f05da138c1278ba5123e3dba271c91f1f790bb627184610e9a03e494784fa828b00fc04582ed003e006c00886db20423d6c724901f20461f540a2824f03e619a481342ed85da1b462308fa885db0bb40fe8461230e4a848cc46278f72189c355d28f1219189e51a87cb1085187648f891889f7247c8e441f389ce0b0c0f98a3483fb244427382c300fe1fe2060c007000a13ec3df927f03fa22a427582c3048e27e435580c08b1f3e9c176c2ed0a3f24448c744e389c613ee947846123a9138e360891f12b10bb68c9918f0d12289a09cc30706b22a7c49b40f98f7e49fc3d1889b249e238416184e70e2222a405b80c301821b3c36882490c3a147c48d891709c603e440082ec816f139c23d403f816e00fc09c84a900220934927883709f62b342b3856d00c23ea43648f6289f73d747da88d11f4512a622580110f46202444084918ada27040a34139816e04e4005801f00360cd47ae4139816e) (ReplayFast.packedGroup 6 0x166c4968111024e043c02086710092161449d81c51a0a28cc26c84430b4a16342cc807f0a8a1e8c15d854f0002220444f8deb0cb2091c7968a05235d01b63388049125a043c0368a330b1901b649680410472049c338891f009201b488f82e9146644ca036c0410ce2012430183f3038a01b468284d9056216a403f924f057620dc518889f099a091c29c8a4d01550fce0208671009215b433286870b3227142c3832109b21ab41228bbb0a7209f405580a70a620fca2d4cfa70b471c2c7e4459da14e1c2c841459b8ebe3cb400b911e8b333ecc1748fc48b1b423c17490a28b0f2714416807e8afb3fac00e90c28adf406400e91568093247c0244303927634141818cc08183030472480111ff9030600d80c08ad73b5c0068e468ad33ccc00a903088e33cbc00a902c8883403c00a8f0e86bb0d7400f801d1fa90ed6891801d20110d76833801b1fb502269768900809301241cd808906ba00747ad825b8e163da2044c5850cda11cc2b480350882199468284710e7e02243a582e700920e6c2b5873d06620ed41de825b0ade1c2c80e8015161e3c722b7cb0f0e0d096e39e866d006a1dac173800b003a0064174856f04b63b622b7c1110e16406c7fc8fe7209e271c11290508ad715ac36d870b224a006c819456b803e10b600e842d0da915a61cd80490ad21c2c2448e93001e40722b4c4891d4e003c819455f891239740078fda8ab31224743800f201d144e3c488f289f7138c7c3801b1eb9138e00f801d1ead133e3858f1a874f1c942d183331db50cae195801f002639da195d10f00223a4a17bc8c320e9096e0988a032049081e3858f0a8093247c3368a33009219b422e8206809319b4519866d08ba01243858fd10eb23eea103c0491f461d647d54049923e0122052c21d165e087a024c049014a4a1c336858505ce096c103908884b719b41738585040e26ca052c0a5018e0124336845d0f46015417b918104b6460a17bc7590f46467412d919e814b19b40638049064e029422e82f7064e02943ac805505650bde38591be85671c2c8f2425b8586079a103c7a309ce0b0c05288e30ce507e692581e789ce226c471875b17e5052612d88ea8093081c52e80488207126c47b4049840e19c42398585125a24ec0e2811109b2110c1948049024e11740a4810302861c2c4488fa32422209c20282b31f55040e2c281c508e624ec02086711a0a199423880890b661cfc195845d19820b9c1d3832d0652110c26c8f911f761b5c4138ecf1fa2040c0fc8225122a24943c786bf114d0526338858508e624ec0e2845d0652110c26c81e70292460c267911a829311cc49681110292049a159c54f044a0ac415941e788e61c2c338858512760104682866508e202240e2845d125a0444194812705ce079c943805505ee16942a2854f0e26138c27d9125212a46f481981c30df20c4c58c44fb8b0a1c02271d1bf104e4792238c62d0dbe144a194c92d0222010433885851a0a0714178845d0b8a11c2181c6470a25081e48f866d040e0c0c22e914286071c2c22e9158840f19b4103875906061d64336870b146645d2128c493016d081e48f82070cda0b9c128924f106e11748a19075201e0ca43648111009a19f2128c2070cda16141288007087e110422184d9099f1e8c92e88810b7226ac32c42518b0a09442a485b90a9e49743d184d911022bcc4954303a29604c40d683031e1912ce24d88a6894f1c2c8ac4329a2b23e5419490c288c3157c4ce445b80321c9a1cdc66d08b9069e0d3839a82e706740b9443b803225aa20fc2f30c5d011e087804687831a1c27f43a5896e1a9a1cac56107490abe10082ae80df12b4037437d891225d219dc6050729025601480948667007c38a41038042040a191c4b30ad50c562ce8598861f004c612418b8bfa062a0c6c5fd0319092e3378ae8807f080401f41578cde163208ac01311b1012608a824b022a3e6c8b8830f0092055a187c473062a0c3a08ac333018e11cc2c3810f022a19c40368927064504560879153022a127478a81ff02ad0cce063833b0666466c7d4919916ca16e42e187db04a10cce2c280410ce211cc0e2806d1a0a110c2d285450a9e1c2c89e833323710cee06384731f3645c4187d16f16ca0c3c2dc83c106750c3e2e1841f06c20df4187925c883f2d948a643d19f261c2c7d04207840e44021aec5ef1f450ca61b0837c862b19a422e430f89ce41ea17bc4cf05ed092e338845c840f1c2c886414f8222053a0fec70b22ed053e2e58aee8293170c1e8925c826711242ad40f989be178a060c00f1ced013e00380050b5100fe04581330036013c81f804f026600fc0608011002e006c22d40c18036005c77080111ca2044400f902d098e2e8c249810f0ad20524221903716c603e2027c1330022006c00b801f007e022c02780c10222053a060c08b007e0304099801f002e006c008804f029e007c00b801b0022043c3ca84e320563b7c2538675098e210c5d185670ad2497c26088e908ca03ba027c1330022006c00b801f001600fc0278239022207f2027c133007e013c00580090022006c00b801f03fb0ab42be404f8266004400d8017003e002c01f810f009e3f6c3a88e4302c603ec3ce84c7123e12ac3be8ba30d56246414684930c1a2354625404f807e0304099808b021e004400d8017003e))) (q (ReplayFast.packedGroup 6 0x144c56e8949220600c44e390668ce3002c2b1d1f90a2514761e2862f021e001c02586e5024e002c889900320d600540078f051cfa131c05791330a3a3e2c33e895514ba441a28ec1630dca41ac02580fb01fe2e8c25583db09260a343a282bb05a2441c193822d107649b46259130878b002c19a415382a60db400585630a3902be26384c905521bc41e280ae8a3b0a5c158444d821e480a1b6c36d0e9a1a4402586df1af235d488790b30ce6447c89086710583137c28e89f90f462e9449b925d0e8e164c22688e30cee0b042df85bb0f491b7e353804b0dca049c34891130ace262496b91311742441c83586d90dbe3e2a373c58112111b7e83582ad0ace11743d18ba5126e39f4446824705760094474852124121b6e20b846b8a622ec21b6c153052e1a9c15842978ace1a4c2c2806f852e0c8c037846b06da266a353c4df0b6719344694515a27e44348388e83227a0c9c353436d8ba2021c2d98996867f04442ed863b17be301428a425982c609644c0836d067d0cae0058add06550bd634981b3055212f451882f517c51b460e6927d17be31fc28a429d853a0a1a365c69309fd1afe34884fe8d4f1be435346ad8d264b5a355c23b057334fc15c81a507ba0dc2353c45309e91a8e00a900a8d171a4c1ec83e505c22ffa0edc74903b519f626f84eb1f1519e615d828d15b519d6347822325ae1b3229ec111024e14f47f4467381161a3c338d2d72205151e446889b1102151a125d1410e1644620abd22f0d5d01a62c4832f049601a40ab43758ac20dd2103c2071dfd054e319910e826f153409b854a80d301a40a941378ada04da336c1870cd2055e2c48156813b02742a54669807208e22dbc66f007a0cbc2c485b68c9b1e8c446889b0dd118f6489862f800a279a316c9f90de61d1a301c01524a6180c404460d8ada2652304d27f248a221c449880c8c0715b44f645fd8b0626b22fac70b227d177634792d68b0b12d419185848b1716e494e4587897a29e20dfc1bf1456444a1bbc68b06ee0b7c4d4857e8b0b1f3c5ce455b89d627e20dfc1bf222513d64c68652837f147c0df44d588921fd2265c5db02224a720dfd113037e4442235c56700de1ad221fc4d90ab60aec37d81a4801b003422e41bfa202445488c90b1037e3e1427582c3134a39dc21f910f089211ac2a186e7100e419419081c113bd10fe27591150586269473b8025087e445c230c685096a04f42308418887f0b0c27586f90fea1bcc2cf41bfa23244540df910f0892132c77f843f000a001c08786d50d261adc308911711961be44528609048e39dc3218aaf01f616f426a816509ea119a21fd10f09963bfc530832b1cee094c22486930c22210c465880f0c121b1c21f44cb8d2606a20dfd119222a06fc77f84b7896e482a0dfcffd002a0d0422e91f31cee17840128567023248244748465037d1236342858309721232235c4eb14c9117612984530f4627e450988cd0d8e182221fcbc1087e1be4525443f941219e4249854f10821ad21b3c367050510f60d0898084d70ad4064826b177110a614688ce87c31c2c8eb41ab804603ec15a894f0356029c2658393046908ae00c8c44842f126c01dc6f9087900d601a803b0456085a1a2c97f11910ba68b28e8b220e45442c3846a842f00d401d866d0b0a1dac10b8345123e1174519864d0e16476c17491b2868b00d446e85850cda0f8401d92b9108a0d1421f858b085215942a285b90b661174660876b0ef2256c2ce8a330886136423f88931122226c3de926d0bba1e8c387898505d24604439917c8bbb1c2c38387a2868b00d401d866d0b0a10fc2c588dd07c24ae442284290cca1d2c2b285450bf61c7c18f8c2b07b20e241a2828316221cfa2e5c70b1dd9172600c8015203916960cf81128b4725a4329459d80460a8c07d87ea8b33009c4c145219292008407d81110a4217022c3c59b220d14861ed8744878f006410643b7893a48da1cdc28d16350d4e00c8b2c85cf09ac58d40358f8600d211dc69315b62f641db89a10b41031e3859094809b0f1c49792b680930d4c94a403587360134024866d05ce3dc42c28fa71f6628cc2cc823b0a921d4c7cc854f006a0c9c71d8a171f8501361cd804c80db3d0c00a9040809b012448f804d0cda0b9c2ce404d818e01b4024866d146601348bd918f232646441618520809b01243368a33123e01b41f9870b23ae41148ed88a305d2013475c452185d220542c3876a8607007400c8ede80db0124181866900da45448b28585149e459c174876b0a9200d42a78e8b03462204024915105d21dac01a83299d16004c3d1406d80da4a84181c04906061634036c32900d90c0e024830322a245943368585256a459c174876b0a9200d42a785211d150c0e03685850ce20bc40208671060501b61cd806c8b1b22dc8a3406d818e01b22c3c0351d2d01b63bc806c8a3f1d9c09d406d8f86247c024806d0b0e043c2c6917b228e464c7d39113003e147a2c6c9710b460714301834123de1c2c2c6459b8626404a2c6d16b109a47722c3c06d0092161c8bd914723263e9c1618049228e16143b58549006a153c74b8a15231d161e48f80490b46012448f806d07e616143b58549006a153c385804922d6477475c82c3142a475a1f9c70b236501b648f804900da0ac688981c58e1644da036c04900da) (q (ReplayFast.packedGroup 6 0x19bc0f782470d860c8416886351e8e281406b8acd1066070404445b78cde04ec07689708b1707640184563934617d229ec83510f514764d1917e8a2b162c23e44e389be004446944478022395a115c44b04551116023912c886f005c00d8ede885f1c2c8e3442d81fa12aa0deca2d0d49062e0de88f503161dd2201c49b135d0fc626f880087ab1a1496b43b7808e45021dac66f066d0e4e00b801b1db90db600b801b1dcd039e16880390e8a10dc59480e70e9d0cfe25283cc86672d6c418430f9e3a45ec8c0917f08d245f206bc03901be035c21b8240853b056c5ba88b2814f029c1c984aa849703ec01085c084931c2c8e842358e1646aa103c2db00722adc1228a8d162507ce16d8039156e0914589861b05fa036a0b1c44908963aca061c31d0e3d011e3608031027200d488881631f12011c354820703e5011e01a803102c63e2406191110272081c882808b224e012c85a9129138e41a44a8810f008e25248958f03094200ea103ca5d0271058e0618031006a44448008139005e058c882808b224e081c354911d0d22012c85a8235021e41a449b8ba50f7e0aec12387c1050e148414683b71e0508d601a8a61041a3c0a103c035006204e40b191050116030c012869123f24ae40d4c0250ace482408c846308ca03bc48485810e5e120443e876e82c71afc09c40e78c9207a2061c031006a04e473d80c302c644740d480e71f1107ce882808b0586449c5b289370b7228e483440e7806a1e8c44d888101ce449c35780b71e06124c24d8a7d2255039e10981d309264ae418780e6835300d40188163223a39ec888900102721afc8828861110244a445181a3121641a20bfc10f0b6d058e01a803102c6441473d80c3222244a41298ba511de41a20b1c031006a030c09c86e5224e1afc7c487a316ca139c44d85b908f6124c051415384261a3c1ea84ec827300c4057c035015d047e01a833e81ff0aec56d40af815e44ba061d001001e39ea057c70b2221013e917806a8063106c018911902a644d4027804b217a06a40028007021e4024837811f076a212c0078163015e131c740823501fe3e3c03184e1038618243e580bf0186210c07082bb14ba02a44c0910b22760c042499293064e2d242178a9881ff00c40a991350352047c1da804f0096212c804800f1d02131c0b1810f20de001c88c8ba301f603fc24983db0e8a0aec168910b064e08b4421856724be226409c411f806206a4087906f009e402488c804b217a054c89a924f0f461b1442f88810f9207cc8858327126e081c15d9123130244ec1ac84490ae60f3c1838a6b08ea047c0bf4207806206a40a991350f46226c38d800502b3159c0ac920883e7297402741a9806206a41da83c5035300c40d48f8f02a61e6c89a41a9806206a489187a3111a220442d913a835300c488c85e11d020d048f781a9221644ec22985e30ca6094c40784d9064e248415d906f01c224e20d4c6bf009d054e0188693009e022c332866f2215013e125803182a60fe40d4804b040e11cc26f8127009e002c00e8031000e043c3bf83a70daa12240b18a5d0d9a271c19384e301f603fc25583db05521d1440882bb03e6173a018c1530352081c02786d502a606a41038249009e012c239812709be0fe414e803100a216e4534835d09c6271c3664031809611cc093804f04920a740189109138e138a018ca2100160fe4004803106b90a7600583f90ac50926027848900662524199404f809611cc09384df07f2106c4b2810f022a297492e89f90e8e0d043df85b90b7616fc2228447089215b48f788950a8a27cc24e91150886092488483f11e0e013c4268f8c8493345468c83ee840f06a40a983f9040e00741249003011619d2124c01d0426400a103c1a902a6081c124822322250926348810f000a012c1fc841b14ba088c29e900320d6441c36c8f8b0cee228c73e82491e0a1d7421684a50a9e0d4489942078352054c109820704260db4883869107f2106c28a8a611cfa112c28e81e50672100c12991330df220545c282bb053a197228ec213226114567828a2d111a10b42a785490ada0e04898442d945a2204601913086db084c35f82078cfa27e42249130837f007480541a982a610b40a98207022206a4239812709be49744fc85c306d906a60a981a9222606fc36586731f0906fe20d81be8353081c0a981a90e161c6c89b8f910d26339c35041a9840e054c28e870b0352043c0888005226e443434986ab09b21a8450486b70a2a124c07d86df90d60732355c693021e41c480581110b7a3a0c45186a083531c2c89b8f0b0d2606a4350451d8e16147233bc6a1226114763659136840f14741038f8502a619ce2ad8449222919c634586aa8a3b1c2c28e433f8d260cfa28ec20702a63e442ad836d889244f2155c49d16c5081e4b2820708360db40df41e183c20dc2103c207056228cc15585c70ba2123432b89a8840f14740a9836d05621c2c3498515227a29840d482068a3b054c158870b0d262e84534913d0ac206a42bf82070a2712c4420436d8d960ac20a9c36d0016054c025851d221e42cc339911f09be19c4003810f0f8a0e9c28986771f0e271c52e91028cef058c07d80ff09560f6c15488ad10220aec16881832206110c19385428ce30db40a9851d221e19cc88f804b216619c47c3800b074e) (ReplayFast.packedGroup 6 0x2563d1889b0236025411541959d2e45ec0ca81f72325055e20d82ad02ba18c406b81570bc64662115ce9f251e3a720fbc347095102563d1889b111a106c2ad83e7032a046c74c809514ba460a0cace97012a45ea0abce9709c21a9c74e834711a504963858fd081af156c379869c817f001c109409589d6179a03fc6630129014e06b80070006014c19a878880a7035c01e805900a608ac05f812500fe38c432a8f5c80ff0c4c03f8e3f1eea3ee47e387a3079a22044a98194824b02fc02980d7000e084c4bb866b05a60adc0d2837107b60f745e98279047d02fe115805301ae001c02c86ad0f4602fc39b8e55208640c42708546817f001c189807f017e19543cd8eb6817f001c3cd91b080ff48d40fa405381ae0164115805300fe001c0ab407f80a6035c0038059042600f412d870b1c823ddc2938fce80a708ac02c80d700a61a742b687a31136156c01e80070a9a15242dc854f17e6058c8158ea1024a423a029c0590456035c0298007007a13ac20d869d13f215b432f85491fde39bc82c854f0249014e01e855b0f461a4c275805300fe178c225909080ff39743528e6280a70d04922869d0ab6164c927883709d6070c03f8571017e0aec15f82c503ee14940d28adb06b20a3442981bb23fa08242f4837f06160c4c0298c5307e908ae15680d683831b9414b41959f7208ac766415792ca38ec2548fb282873af422591b881af1c2c06b411b89c2050a071c5c3241d035e52e80d70036111a06bc05914ba035c7b48e5702ba1e8c446905109d6156c34e85e7088615b40a0903281af035c5558247121d035e1898a5d01ae39040008deb0c2a3f3a06bca5d00b219bc057c7a311360d04922924f10be20dc0578337016f0c4c36482470482090c15d8321060e0cbc05b87a90b5e42b205bd1dd12ce429a057c3130d2647f42f9920080b3297402c80ae8143044419540918cd622fa02cc03501ae3e943568a5d203e006c1c3805900e63a5404881f5051a046c8c34091806a035c7d286ad230a407c00d8a5d070e01643d1889b0222462c05b832b22f2126c0ba918880b3461478f805902ba07d40018033051a3a54411849309421274904851c80b33c7c80f801b230a462c3188091000600f401987a30682420474a889b0f76056c07186af08f60164405917881233c7c088901f003602444c9815722f1024608880091e3e407c00d8e95005a2d941fb80910b7207048c481950d621a1c05088ba870f407c00d9185231a434c2e18b6524ba462c26c868d05a60adc0e886990515035e01a8a5d0c02297401a86ad08121c2c217903d0626006c22d91ab070e47441a389a31506473c06b8f3e870f006c22d91ab070e006c24d877288b7009450c9209068e124c3b991d0812320044f2809088131c2c01a8a5d1d6200449278837006a297481e88d123950f0630a84090291057634682d3155613940fa815d05150ece385903c870f05d48e74373892616e4051436f80520eca195c02906690c3e24e91a6841b463c8c9919122f622c474b4047808e4022103c19f094a0a3c22d87e91895035e00b875512850226385909e80cf19bc95c806680d318bc8ce406783b2035c034811108e6049c033858b0cde043c04482db00720b440f78ab7083e081c7948ed91e4e061e2e1801b070d035e337808900d2019c06b810f02220b6c01c82d103de2adc456841f04f1035e09d8f2080cf07642c5801700d20444044866f01ae11cc9278837078207bc1238a0500ce465c8ce917f069226ba06bc58b00d2044404481870d5a0f0428a919080d3076404480d706e6083403483c1065625948ce40698b1619bc0f7824700d20224187849b06de15d453085b5204e3a74225853d16cd16d6044832b12c915d655680891e4e00b44d780450e090dbe24d90891dd6137c53086371cb50c3e044832b12ca4602106c37301ae162c00b8089061e0f04106917e861f162c00b808108e60224337869503de091c502836f061d0dce2da808901ae162c2db866f0b7604ec36181ef1e4245ec190824714c23a5c22583730ada15248c7854f0ae916d604485f50b9e035c2c585158cde04ec0f7919322f6091c12b918e83e71be422485b481af162c03480890c6a16fc06b8eeb1e4e137c2f08ed91c4e179479140d78c6a01a433785150c120b441e086c30bc20c840f981c101ad18261e090868a2b19bc25081ef048e281441b88990a2916fe31a80890bea173c2df86cb1e4117d633780f28b9f1b2c8c845bf811216ec2c5866f0dea20dc502824703dd16ee36590208b6f01a43659082853b268c88b41f3a04a0a7474d40898cde4ae4044412586260492044c70b01120444337810f05b600e416881ef156e107c0f98207915a09e20f9c58b0cde07cc0f7824707820e9c9279201106e0c4c1048ee7051e413a0f9c0890222061e356866f00cd02260ec870b011101a601c8069089902262c5808914c228642df866f00721b2c0c385b70b760b4455686c3040e0c843cf84d9038207ca2dfc01f002e3cd22ddceed215a425424e89af215516de2c5866f23ba3d1c8d983c103de476c123825723ad061e01c818700d219a20f9c84f1369022604484730cda19bc2db84d905a207ca2dbc08900721fec46940898e1616dc365858b0cde3ae41e081ef23b6091c04491b30896411449a86c88113))))) (q (q (q (ReplayFast.packedGroup 6 0xf5632385a70bbe265207bc685096a03da1e2c02b06690ed6002821287571c2c01a8eb0872712743d18809113622042b68acb080216e44d5438b8f8e31ea1c3c035250e462a1bfc65d00c614ea1b9c49d04b10d2e00988fe859b138427391a884970b34125428b8536086c179828284970a2c1258286837f004c0df880e868b112430742418032127451685ab1136090219bc7051f510cce009845c865f075c10d430b871610f2176c2ed19cd0c1e00987b085ff0bfc13b42eda48628d202fc05f050d0b762179184858b463c4399192857f199c1298453100a21d215bce2f04a63d32125c29b06d60212086c02f04950276086809c85630fe41a241db8c8e076a14ec3930bad0a16018844484d31a142c340f381e6014a033c06700a5099e100805284b7043c1764259821e196a0eac5ff03a906de40981b684ab28b40fb40ad871a02b2026cbb3009907b60f68035250e1112037c5850ace01ba121c50124f909062dc8478847f07b401a8225088907b69438030838b247445a41bfa49607da069c03520d102be7dd820d1f9d02464cf86a480b318940f6405380a602bc048911301a63e1402c9115006227dc14e413d8892222a069c053015e3e1402c910f0122444c270822b22261384887925d06e6034a057c053027a02bc2f6413d8e160714029813d015e06fc31941c580a602bc048813d00b20714093870b224a44dc270823f00e60954785423f822223fc74141c580621e8c0e2889b047e1cd42b1423fa24a046c88f420d8f4607de440888d10b504f604880af00b2014c15887d309c20014106409180b2014c048803081af1a8c78540af80b2014c947803080a702bc00d813d1eb604f405784fb027a02bc00d80d70e163da409e80af0036014c02c8a19251e18bc7b3413d815e006c00f81f7203a07dc057801b002e016476c84b7047e4082089c13d022507de057801b002e007c02982410e163b6c00d801f03ee40ca120c0af00b2035c11fc4e10457002c106c567241226fc20b40d781ae02bc00d80530e1610dc82281f78cde096206bc0af0036007c2ee80d7032b1c2c81940d7896e1c2c1b640af94ba02bc0ca8faf00b2014c06b8fa30d5a3e9c01981f700e605747618fad093a26bc7d441f79f4e3dec91785c300d62b2c7d6822b1d8506563378a3300b2035c0578a5d0d5a17bc3858fc91fa21e8c24d889b128627cc1a38fd282eb0a3c21d40b78ece1992057c175015e035c05b917f00b206548c887a10892465a0cad17f0d261e8c3529196816f035c057805900a61ab452e8195249e1e8c41b888d113602dc39a8ce7231d065602c917b2306138492e87a30b86226c1da880100e63c7205bc033016e1cd48c98aab0456091c5028f20816f45ec8c084e1100208ac78e40af816e0654385805900a600cc20d8a5d23b624fc469866f02220d1c057904e816f065405b80590e161e8c44685dd0122479467391e0832b02dc385805300b21ab452e80330f460004446889b0e6a0654555824709de475a0cad1dd19ce475a05bc70b01ae02dc52e91bc816f016402980d70d5a493c41b870b006602dc3468aab05a608ac123826904ce082450282dd010a0a3479a8369050902de38581f7068249143d1889b249e217c41b870b00660c4c398819500e6049c52e866f016d07de52e9032833b19e48fe419594ba3cd20abc4e11001035e029819d01ae07041a58fa7032a016206bc1f71346016402981f7033a00941ea815701ae464a0fbc053041a07dc115c347150507de02c819d03ee08340298033249e18b441b84e123223c845028247155508360fb819d00b2106c651862c83ef01640fb805282271324089419d80a600940ce8347066906760ce8053041a1c2c02c80250ace0cd420b844308ca118c404864d0ada24247e9420d833a1c2c0e08a5d1f91067602c819d0ef61fc467787a1092616e42b68443082a15320cec19d0696014a0fbc0250ace0c8c20b8871088617443068808833b016438581c101ae29748ee41578f46226c446880c82270aa43438b8b0d75014e089878900a604441e2811380b206740ab8e35022607dc10689631f46268c7d58849110248f40fa828d10623ea2106c1f7055a05720fbc11308e601640ce81571c6a014c20d8ca3022207dc47f8fa283ef014c0888113033a055c7d6891300b1044e0ce81571f4e014c02c819d02ae38d408885db0996258c7d1811310f647cc533854c82af05d402c805302ae06740fb80911d2e02440fa828d0666463a0fbc22b033a0164029841b022208fc28f917b0c6207dc465820c847f147c74b422b80b208fc1158052847f01640ce805302222b342b384cb0ada3a5c030918e833b06740298059047e012c12085ef022212a2120c04b139508fe0ce805302222b342b3856d00a627f402c870b1c8201847e7419d80a601640ab819c845704443e9419d80a60164385819c83ef112c92f8817092210820cec19d0096044428f91b309523ae20cec11109962b342b382ad0ada27f4385815d0d3a47720abc4e10222234a0a3c54f051a0eaa089c5db022223e40a34095833a044a029c0530182025435683b4812b014c02c80951c6a1ab47d38157055a05740cac6a71f59055e4b18fa3116a045424d849d1f5a3eac5c88ec2812b014c02c86ad02ae1e8c446819509c202542f185e722f9) (q (ReplayFast.packedGroup 6 0x9b400381110886091c2e2816b00f5058e036806909523c7c8c29179230e058c8c6849d0d220a4c8c488f71d2a008c39c826d00be1e8c44d8801250a328a0e4c1c911f60b9a0b1c49d07fa0f1c08890d28137129429e406d80da0b1412a806905260c0c947804b00ea134434887a3111a22040b1802304da12d403182bd033e0c6419991d3013612945698341831606e2199c75d0dfa339c3b84319a3b21bf48ea42bd9e823d146738ec882c7058c45a82bd094a47648e9800d1d690af67a08f45066638b212ac2c5057a01a40368303063209ec12a416787c609dc0b342558e163d1c12a91d686330b1415e806900da0c0c3d188810e16476c7a386fd23ad0b16034806d250e0b148d88293235e3cb48d6846b001a3ecc750830b80460c2a162c06d00d246cc38582bd80da01a415e917b060609ec106918e857b01b48c8806900da463c790880322f501b6034806d057a0a4c112827b0e161c1c16283c70e1609ec4b28f52858b1c2c4b291be857b01b403484c5058a0af4293827b1e4e137c09e8f22858b01a403682bd2302137c152868705de0a1c01182bb1d2626948be42bd844a01b2149c27b054a0af44ff8b2314fd01c63a5817680db01b403480710e1e0a4c162849d0ec61d7494391de858b37846f292872376137c3a3925d0ada16e42a687af0b860b048da42938e1e0a4c7a78ca519521c2c7a8804b1df60b047a442938d821472038c071002a01b43d1889b10022204250876300d20a4c3ae8b67128a1c2c002928701363aec18591e28527128400a87a3113611f42dc8763250e00541a087bb0e1646fc51c804b212643948db8ba5105614f4123839b1d49072e146853c80e301b4038801d02171c2c24d87a30ec6220423c407180da01a464a8c9900e24a1c79984df0e8e49742b685b90a9a044477a85c305823cba038c00b0f9a1ce413692871e66137c0388497093e042c77a8c99192a1c2c79a805f1e5e3b143fa87ef0df2113c161859f10aa072c1f7410b80961c2c3834071a50e3ccc26f800b0f9a09b439c8f3309a21c2c79a805f0cba3cbc0318c1680db01a4036807122fe0d243ae919680e301a426289850ec601c40028945250e4602038c06900da01c426287a3113626143b18801250e328c86d83fd0a7a0c648d04071898a26143b1928709ca4602036c4c51e4a3c744c288b508923c8a034c02b00e201a403682c5238501b601582c500d201c4036845a80d300ac162807100d20d840158f3b066a0ab49048567250e0054088810f09260a4c20b91cd21da426c29889c7174a143429e8fbf048e0a3458d810a86c300ac162802b06c2005422dc7a3111a100601592090ace1b6c4744361866a4a1c3178f4e80d301c40158069058a4622034c02b058a0cd49438068858b09ec19a415991362234015815880e30d84038845b1e6e0b1401583352412159c9438111021e124c20b91c5238201d484b84430df20c9c5d284f50a7a091c1cd8ea880e300ac34a82c506c2142c00a8071250e128434a802b2412159c20b84430a62493c3d18bb109a6232c46a889b132a1814400871701361ca434f92b9049101c60158695058a0d84285928700e10c660b7840100bd01c625080150d2a00ac19a82ad2412159c11c810f0526105c298850d0216066c070807116360a3418c450ba412159c20b85311762134c4ca86050e2e1ca438592b91e7d12d602f816f853605bc10d446b90f20b0c25a430b8e7209b402fc69100be0a84185405f80be087a136c26d12050d86162869500560cd490485670222105c2988bb109a626544748605110e1c7c38b8895250e0c2439492b908d601d43858f47002a0d82235c6952412159c20b8531176226542b68443127a48242498335022218bc23e8efd0b863d4a162c69500560cd490485670222124c20b85311762134c4ca86050e2e4a1c39492b9058a461423590d307fa4632162c695005648242b384170a622ec44ca856d0886124c19a88e91106221c3db926d112a0b1449e850b1e51158e349825e8a8f008c514446d8e72008c56d8bd9184e11b410f445da0663b9c401904a83ab1a4c0ea4459895a116422e44d79c46392c37e8e5087970a341e541d58bb2074c5ef81d509ad14f600a89d089af1a4c2ec92b90a8a16c426b42438ba2090a29dc02305dd11ae00a80351e3d0d863d1838b111a153c20b841908d623a2181c303002a3cb2071c36101c5149e13d83c68a4b1c2c79f451da50e3d3a28ad181009e4342285cf2700d61caa01bc10f006e23f2280cf83047a3dda276c5810a890c3e250830e89cb04444a2432f804e0cba04ac309012910b6224849b1092168c43d832123e61ef415f438b87162092173c08503920b9a0ebc02703ae10b40424109821212aa166c425084e026c22488751c6e0b3475044c9810a075c17344c58b923b6400e8f1c896b13ac48344a989223b7400e8f2a8923006400a902888f312449478f4f08f23d2a248cf4d1ea211e624d857288bb106420b84650a15116e81a80151e6d11168f1822523c110f6221887287ef13b419a43f593120fda1c2ca2b0ace482420b853107ea48242b384170a620cd40888385086f0f54237425b806e096a20ad28f2085102694790a488030a346144385898a0e121fbc567066a482420b84ed0a620fd6269864f08dd04d619d81350e2d) (ReplayFast.packedGroup 6 0x17dc1658166823b14f4868810ba1b21a6c21d40ef898a00dc3498f231e4a3c9c78e84490df2184446588d5114a288c33d82471c4e1d0458d80230162069c4398717092607ea061c0370d2602aa038c11d095a0cec0ed812d05420a6c0aa802b0d2601c4237831b082e0fac042871317a61cea055c02b07ee01ba034ca2b006d017e011920908b2174401dc581132900de01b805f204200ec11080c300d202aa061c03b018603764c48292818700dc02f902101571c2c822405f80be04c401d405f806a00ec02f8293015600dc1d98037015600ec13d805f0526030c01182a50d0e0a1c15d870b209640cc0df8e5681870bbc01d405f80be00ea055c03b006e3b6480f82a500be4074262849d0156282481140ab89c2137c7ad86eb204d017e13d83c4807700dc01d805f20421c2c320904480bf00d401b803b207e40d401b803b20423b7c820870b208a105437c800d1c9e008c136873900be3d8427582c30fea04cc2cf8443082640aa01dc035007602ac01b80dd006e030c01d80ab0c8209bc53182470e1640cc81e904b068a414206ec64101931c2c82740c3806a030c01dc035006e032401d8ee3207240bc1d49046807703240558037007640a476e84910936080481b88f715123934136870b250e096481d8fdd207a012c25a8ff1111e3d7a01dc0ab006e0374011826d01de4a1c250810b0e1600ea085c7a30ec622048188573209100ee250801908e21c1c2b484b500763d72077cedb1dc227dc76084b50e163b9a06ec03701ba12843e687a30ec6220426b83a3250e40c206ec7cd015600dc0858eda819300ac05580372412159c20b853109a62ec430289950e2e1ca495c83b3005648242b384170a622ec44ca84d30c0a1c5c39492b9250e110c2498335006e1004443889516c611f44e785c320a102ae01b9025019202ac01a8037203e407424d902313ee3d6c05a8e490c6e137c2169026815700dc064901d01563b64812902309361d72064c0350192030e32080c2819300d401b9287204e409476c84a1203e2d8c3798978815700d480f40a5844a46fa01bc035006d01a607780c8806f01a409880690c82037416e80dd025e029401b806904421664531831d048e02ac09f870b2366475c8ee82ed1f9102ae5318c230546009c13b82fd051602ac38184ab069e063451c8042825f01a4061c02702de48242b3833b01860a8c0978a62806f03740349191231e464c37c813722f611243fa8fa701ba463c0348037016a420c74b882b06f2288a09bd193231e009c0b785671f4e105c22187f4814b09bc0344071843e01c405240dd80d2190406e40c98d061e1c4a780c9056a04dc35c831b05fd051600e853e81df49cc344878706a20ad426186b90ac21b4c0778316826f1e1c13592b481bb01a409b815901ba051413781310e16472c8d58fc1239e085c8e8414581ba0514034416f804e04fc0b1415980d204dc06e814514c6091c13781310e160564270816f003a237c50982c323c505be8dc91bf08ae46f20accfbb1f9e3f4c1a28fd0828b009c1518a630b320c74097c3350ace044420b8539095503760348a630b320c746118221028a037413b80ab83422c3c1518131004e0f7417e88b903ae02ac0da818502b103760348599063a051461181a1161e298c01382a304be198c1378221120a0f7417e88b903ae06d40db81850a0e03d406e812f13d21cfa09fc0fb004e09b4576813f035602d490485670676030c3cc84aa82c70cd49048567098e04442608437082d04de0348027026e058c151859904de298c18e8247028a05ba0b1c13702c601a20b7d18b1f4a328c51a82c312be210c070889904a202aa0b1c26f2316166418e81312312298c61182a3004e08848c3827705e60bf41458703015612ac0c284930c0e08e401d82ad1f4a0566266852901b904de034859904de0c7409b81451946166418e8145184613241518a63048e09bc098802702b200740b1801d1426237c161919882c73ea430c8faa82b3058c0b7822b02b105be8bf918108ae45f20b1cfa31f5a0cd4115864c828b1ce461182a304e6167209bc0690b320c741108145003a0fe45318599054604c4013890505e60bf41458703015612ac0c681850926181c088854d099a15b409b852910de03741d04145844205120acca1302b20aec2ae41598f46056428a9182828b298c1238599063a09bc1518131004e241417e828b0e0612ac0c4833522fe4604749917d07da183a09fc037021902d6013803715da03ec01781ab102208dc0c1406d89c2223444d883f0ffd01a603680b51e6e01a48d1813f0526470c25284d10d224704025928500ea47140cf86f911ee3aa439c865d06822b6209fc163016a01b421740b584aa08d40b1806900da12a414984d1057a127402580b521d6096484c8ba5078e14f4123800512b902d624e88f700961a443d1924f016a0f1c45a889b1086153c0028007021e062c2218acb02de16e42a2814504da12d409f807b048e2e94114861d05863dba0a2cead028a197c36086f9033e197456c42bd9e723cec947849b1e7a00ec47b8ec7061638aa12ac23500d201b414984d11e560c3c8d391a50d22012c94790dd2352067c37c803b1f620e5c56c865d05360b2c143423580d2058c036823509521c2c79f91cb093a096447b909f07560f1c45a8ba50046))) (q (ReplayFast.packedGroup 6 0x45148a5849b135e452200bc051228a453404880171d0a004403f914b173a13642f1914880ff080409d807f2292103c7868453115e2e9c5024017812201448a68025002e11848a54017804a04ec03f91491e1a005c14785571a5e073431088c4812301448a291430122037c7868693037a4522048c0512286452c8a691490df2451422481751e1a007c34982010a3e156c7c985130122192c742833903ca103c5c240918d2602ac07d80210b7a13642cb84930dbd014601a802f817e0144017916900ba024205fc02f012201448b486e501de4582048c1fd005f0144048802f017e456c4c4915122ca112400f855b1f32404c189878706a24ad40a389f0817f024402e802f8122014405f915b22ce00bc34891652026042c745811d826e1992085c45311c900be8a8801f22ce456c10091650892404c18981b11e26012c2ad8f99005e41e40878ba1052a153c174402fa2a2456c8b2844922ce06c4789901302520f047458811005e208453040bf8122042c372914f22ba1a4439083b5017e17640e9901120ee0c4c1e081d51d1212ec2d685fd1435042e04886e5012203be10086910e420ed405f85d903a60754366927d092612ec26c80ef1412403c83a85ad0bca17f44c889f51d0d03be2ec85ab22a502464de8051116e02442c2809101be1a1c385915922e206f478d4091937a01440488297116d024602880ef094e22dc349801f0e1645d48b884490ab63e8480d831303623c6c08580911d21042e0558a61087e16f2077c51f116d0146085805122c203bc08e898922ad047600f916f089222d4249849d14fa3c62077c05122c2042c07791570d2245bc239866520320c4c49881371d1d03be8b9849b003e22d4224916e80a3042c028811d01de26248a740ef8216014408e801f025a1dcc7cb874d01de1e1c519854f202227c41898428825b124c24e8a7d1e2104764c484df025a2bac23982010096049c1a8854f0d9a403c3d183130716226c08e8f0e825b137c8a9801f0f46090444d8f15023b0a444f9405180a21a4408e812d22ba11cc3329011062624c4744813783522862096d14f003e457c24d87731f2e1a4423982010096049c8ae86f911ee3a2409684d9202200bc1038f10805f00bc07d8a6110c620440cd864908cd04b619e847b057622441e58286823b014408e88ef229d04768af801f09360962028c0510c7a137c3a684730402012c093811d22aa2bac8b6411d8402047420184df20ea366c6cb86cd076104768a9801f0a7d014647784df021e2e8451c854f0b7211fc2718891242249b408e805106ae45b208ed1551d0e454c14a86f912fe215c787410b83fa042c4de84df0e16406c00d85b2821726f426f870b22b2007c1e791708203497c4f740ef86a2458a06fca3104d212f40d98a0d0bf62f8c17a80fb0199036635a85610705035e252828f0a79032600683b68187005c00d8ec0813b053c04e81dd0baa0dd401780870202036205dc03f001a4a3c14240b79742162451c81e313320774500403786da035a006c0370ac60032055c10f0529003601b800d044201c6152846d17b209ec3428213016e16841f2816680d30c5c1dd8bd680bf008c13681c880bb0d443c386850bb204bc2b282c7062d003601a805f07f2003401b8a2b00ba11b4146806900e240e4826870f208e1124064830b0ab63d92038c05f006e0fe40ea805f001a00dc515805d08da0a34038806987f2409476c901f2046131481384a503e5017600680371456017c244869300d202ac81c904d1ca6411c22582530c22210c4658653101e288c33f83270d8e057c02e85e68157003402f803714561a4c03483f903aa01c638583f908ba40f2034c3f9006e409480f8e492046409c1f6830700d1017e01b807100be075400680710186017e02f803680e3003401b80710d2602ac05d4071806e088403880c3832a4072006c0370f86003205dc1d5006d01a637c80ba801b00dc06181d5001a03bc01b80c300d21c2c8d591cf2396147c25290f111ee0eac0e5846c801b01a438580ef006e030c28f800d08be47848dc84a5079a14f475e828d08d9003601b80690e16030c06f84931a5e136400688df2379003606f8069018600dc51580ef0e16042c252846b0019037e034870b01de030c06f875d2379037e03480c3006e28ac077870b021611ac3ae800d806e28ac0858fbb001a037c753410ba37e200c8f240ef80d2149401b8a2b018601a4110851f01de042c146846d025a08ea077c0371456030c03484931a5e1364077870b006e3d347a88f3508921be43fa8bc11d9e037c15b410b945603bc3858f4d1ea21c1c0f98f3481df1c2c7a9405b8f76016a034c035006e030c0ea80c300d200dc0778f1f2312461c8c59179094a042c7d282c3102a3a5428f846d0396434a085cf1f22f246242529187006e23dc06f8e9481df030c2628069006e1a4c07786d10216176c01b822104760a3408e919721ae026c8be411d826e112408e84a5233a156c7d54137a2fe46042358fa282173c8c7928f271e3a135476140ef80d2030c01b822101de042c06fc02308da09b439c802f089a0a840d381a1010a04bc0d283b9026e05ac06f899100f6140c1c687988217147c096828d034e04bc09b84930a7a434432f810b21ad04de69781cd0b8e160a097c7490ac21c5a096c69315b6) (q (ReplayFast.packedGroup 6 0x50473481b5214d064e2b38ba10192064c84590ab12663f9a0c9c567019205040c981b30886034408c85b914320cac23b8e2e8327137c0c99287234106ce11589f88327137c0c9928723c5064e0648733250e4142064d287019105062b38035008a05040db923b0052058a041c11105c6020a0a0c045001a159c0c981410ada06ca0a0c567006a05045668995117a04442fc8531038210da0c9c24d008a159c5d081bd0626278c19083272156064c229888d119a108c51182d70d8e0afc85641bda0963f9c22983271732211c1df41b7808a159c0c3888d001a00d40648385000a15242b68875227906ce74f919b00c2446a0c9c00d0326395c74187331cd1064e925923d001a194c1938fe711a241c20c3c00d006e1e8a09fd163203624f478d4065804a105c23184652412124c156923b0902061c2638193027e226c23d847d01ca13642dc818f0a8a18ac0324193806a1b9c8b1413f888604fc484856d017a18ac032886f031d04fe01a901b0f462a6400d818f027e443208ecba1004a227483d8193203100ee012833502321194231803b0d2204720c9c1b5002604a44c78025066a482408c844308ca118c2128887112a064c404896f12f249ec23e801509b216e42a28581010e146c3028f1b075e3c620c9c025066a0464221842524be06d4009898f006a049c0c9813f1de200540d94193a51e26248668193219506d6012841908b2174427641b390121e8c221889b0232275c23e41ab802a1efc29e8895051a27cc5ec80128333056c54388b282bf14cc3258687171502061af81d280a3084c13d80508027451c00981a9220d004e0408f13030e454401a915b22ca1124809801d002602d40c7855b14b6270a009c03522b6004c45b4081810206ac8a84081810200d41fc8199220e1c2c8b5829302bd061e0c3856706de459a0d8c187078a09ec8b341ab830e459c4c488b68333451c0cc803883534a1c01c401386523a2c0099013035207dc8b241a9a51e45a4009810f20f21e8c4468881119a112c0098da51b4245942128423080a11542b884db0aa61ecc983854f06a2459c37c88af0cf609743a14199a51e22da0c3c58d0332061c809801b0c82441a0ccd24f251e06648b2418783523c4c0d583c5220e0a3c0c391fc8357005480941a98e9a001446b8035023a0fd20ccc03522d2159c0c98011220d064e46a88cb0056207c3c98493087901660cc8059032506860d0915b09ce45820d0c4eb09c245a20c3c59b228d05c601c813580624412034c1451fa1017e034805e81ef093424d844b164a18fc43d83052465030e9438171015e030c07b814503da04d47d78f5b030e3eb209ac053031e07b40a2870b1ed224cc7e740c382e20514057805303da063c0618135051e00046f58209049e17c2061c171015e07b427d84b7018504d60b880af00a6063c0f681351d8612dc3498fa314da3ea209ac171015e014c0c781ed028a0704349870b1f7629b47e740f7828a16a2057c145006a02bc00281a70342159c90487930a6211bc3278c6907aa03dc09a41a1828a00d40d08035028a00340c780af021e00140d38859257606a438482ef068e197496b83390d26018c3858fbb1f9e3f4c7e88fc907422a4a0d4c3391eb63dac71a896302b64b5c349834700c6328c51b41a7801a0dec0c740af801a063c057803300460022057c145006a02bc0d0cfc10e163e92057c145078a0df40d0870b015d06861e2837d1f4608347d4403ba41211642bf803a831f0f440a2ca5d026e00d47cb8f59028a1a3c2ec81d317be0d6c4d68a2b086615141d28f95003a13f47cd4145826e3e647ac80351f2e4a3c7cf8af7031e3e740d081451f29068609b80350c7a3e5a0c7c035026e3e5c7ac8f9b11be26247ca418da472220a0c5c045001e15aa0c4c02710b20984197418582de0b4c33586ef03a1060e2848263063608620bac2a5176e2b820b7c4ff00a501463208050802f059c01a801682cf0034045416180720a120afd15b1e26459c401916482b3073c1b4850482ab07640294147820e1702024c3f90836011419c80132142112400690791a5a34a438590a70cde4b6496b90a3072a1e8c4fc88b50caa202444084db09d2128c024856d03460c541f740f9a11e424407c8e5c826f00fc096c00d03d9042e127824d1d7903f600d803f088d03be12780ee81e7003488e803f235503be1268eaa81db0034894803f2395036e0e289f8817f007c224866302c102b600c801d1dad024601a907680a31b940ea40398402014403382670cde13fc01a81ef01e61a4c1238073070e46248c280391e3e11a48c3407384ce13fc34982010cde4ae4079803500ce00e404880730e16473a048d2b9006a0922039c03503de091c95c80910e16472c2348f3e8073080413380ed05a20b6c03980390cde186c33781ef00720b4407680fd083e0be41648bd101b604440c781df030a152c24180ac80e701cc4564091a57200d42174051806a0046028914d228a005c8a3807f01223a1400886a6812301448a69145002e451c03f802513ce286203fc051229a451400b914709be450c03f8e850896179c31b86d7110e124c24d8f0d0a32452c1548a310d0e0aec36786f70d7501fe0289143003e014400b9147229a451403f9149135e1124249849d0f423c342798f9280ff01448a68017228e) (ReplayFast.packedGroup 6 0x450c01f9183250e4604027917b0d2620e200bc10f002d012651889dd141a1b7406f403b8e121a440ac401780e60094006804920ea020c01d80170e164254947866f21260bc42af80f8809301cc006804900de00ec385811114ba418a024c073002e00340248013004a0264041803b000a1c2c83e928f20f6045472c88f104da3ba424e877b096a063a024c02500e6003404c808300761c2c024809106f60222048c44b079a493c36287a313f2202424a849911961f2444084dd08ea10140f8859107de1eb43d5867b1a6902260248073004a003404c80831cc639a422492d90c4e399426f84b28093020c039803b002e429c337840905e201247304083806a01cc0068091007619bc95c808880e7020c01d803501a60284048805380a6076403940a1807e0222041c02506ba4a1c0338031083600ec01781370eda1c2c12790aa8077009400b907f0fae1f54041801d014241940339073007e422c943803a8143009483f87d5003a005c8418083000a00341779073210e0d1c24d90890ed24212034c0c300d1027e150836681170a840cb4017804a005a037c11120a9005e00b806f0106024401a800d01160222037c01700de020e01a908080df1c2c01a85dd213d005e0378083002e41d438585dd2129005e041806f0e160264356907d1456014400b82228133007c00e82f709120dec3bf408380de1ab4839406f801a01bc832907f055e1a4c536908480df003404580c70e1600340459071003e1a4c53690aa80cb1efc40e817d0ec206ea030c44b01b501661b1894b12e500562b5818b002a389201dd089009e420a012c567006a4a1c01d811113f6053c2ea8a19066a15241e2800b0ada15e41428087004a28cc34384bf0e5200e4208871d088614dc184828d031a109407791ff040900962b380250e9a00ec0888035250e0f1414285491432053c05082971742019458a87170e3e0c7c615872915ea0f641f2838904f2016414181ef05760182032c567004a1d3401d8111006a4a1c1e2828513f6028414b8ba110a22cac27b83d90732016414182bb05a2018601c870b006a009450c83c5050a01940308a590452103c74c40619432210c0308e9d02023a5a030c83b1bd6210c01a83c5050a159c2a4856d105e01844c5810123310196077822910761c2c6f58e9523121af478f403b8ace2e84012874d052e171430f9287006a00ec032856d0b0212040378b150e2e1c7c394872d0106124c20581910a62219c237860701321b0c04f8285024e0c7c615803907b20e240f4828302a60aec051829d07fa00d48c2903501721ccc8e040a3804a159c4748887111a2254925896f14b2262a04fc0250ace00d400681b10146047444e916e813300d4012874d052e187c2e280650b02020c298846f0816124c2b3803b090201bc38f8b1508862e841568099013e0c7c00681b1034e2a64051c70b2289027e1c883890855020e012874d0ace00d405186510a1d01be012874d0c3e01bc50380a280df0644302886680cb00ec012874d052e171430f92870ace2e841568035159a265445e80050a6a4af404180e90a62058c2ca86230132019428b84f7054d019658a871f0a220194331873f01ea0cc41de829907b22c3c18f4065813e097c6158b7880774a1c012874d052e159c519868700762b3445e827b02be019458a871f18561ae2032c6870f1e284201dc0250e9a17142b385810e521c5c3c685df010e12fc45d4029a142114c73040258052009401d8a19078a00d4033903d225e472c8c685511d6100ee01280290176159c01a80050232482401d806500ce06a489740658a620dec237403b8ace0464088803b0052193c1ea403b8052159c191806f0076001408c92090a6212142a285a7136d00ee014806f09960c8c47780250ace0ab494e8549078a12142e8848700a610441a1819a804b02ec01281c10025009605d8029004a3a4401a91630ace00ec002802b0a9244342b6806122e100ee23980bb0052009401a91630c7a45dc0b18384804b02ec014901b006a458c2b380251432482420b81110926110c86780651e3604fc00a853d0c0615b43d1828d06b2265444d8bd9051206ac43b8a5a805302ec01d80288133014c52b826510b2051a01dc567007500a637289890ace27f415680350132051401484430f26034408c8411024e014c3fd85b90656124c009877b019100a60a08099025e02640a2802909261b9401a8a9920223a2400787a3113611ec94781a0805302640a286e51312159c4fe803524122304051881f005215b42dc812700a6004c06484e10dda10820a0c0990dca004c097c567006a014c96b881f0f260e543304099813204bc0a0415382e62c0c54a8179152d04be2b38029082e4824298881b02a627f41568035251e061c2378189025e31a43c5871d0636075a0c4c3dd07b614c423782770c8e2dac286857a830f0b6c0c44141a51e02f601a81608133159c4fe82ad006a0fd4002929d0a9227fc2e98099017a0d0c0a04099806a0fd4002929d0ba6054c2b389fd13fe26241568411013210c40a0cba1033503268af8f1120221fcc88240bb806a02ec01a80c9231a00d4064903d0ace03b401a800d225e1ccc5d0909e8193064c0c380c9036605020c3c567096e01bc0c3888d11d2121446088e7082106ce8eb90450e6646520a0c5671742)))) (q (q (ReplayFast.packedGroup 6 0x15b4221873b035e089a02fc04f00ae001c278869300a2003c006803514560a141578a2680a7003c0068035009e28ac142805100a64072003c00f001a00d40278a2b050a1a4c028814b000e3c7c76c8f2314da014a003c00f001a00d40278a2b050a1a4c513804f001e001c14680ff1425015e002800f001a00d40278a2b050a059c02880170442044412790230dfe466c00d80571e4620940cf80070f8e0194101812080af003c0068035009e28ac142824f00a21a4c1108111000a005c37f90230036461c8cc86d91f52009412381290101001e007800d006a013c515828500a2408c029801b02ce466c1108111000a005c37f9187104a067c29e80db0f8e01941fd812b024500160078051006a013c515800d050a0444003800500be052c03c8077048e093c811918721ae3c8c0298879033e036c3df884308861f0402b4079801e003401a804f14560a14028806700ef01e4146807680f3003c0068035009e28ac142805100be052c1ff4077801e0144027800d006a28ac142805f0296031456d4067849a0f7a02fc00f00a200d40278a2b001a0a143498167022213c4157806700be01dc1468adb17b217dc3c183d7071e033493e85410e3d01de1ff8a85019d019e028800f001a00d40278a2b050a13c41578167002e0884088823b051a2a148c3845f23321b647d4405f809e13c43498035002e04a400380050a2603ec02f810d00f2019c321405f809e1a4c028800f001a00d45158285055e059c00b8221022204a40038247083e0ffc138828d07c617da02ec6930c89015e1168079057603840e38ada809f003c0068035012a014402780530111013e007800d0222049c02780510daa493c4658057231d013e028800f001a1b5494387a3119a015c0288035230e013c8cc405780a2003c00686d5002e493c421883707f200d4943803f044204a400380050d021f6430b8a59147e198c146830905760c84141886d0e8206bc21c844307ce01dc03d82fd06a9013e028800f001a1b5401f804f0eca466a028c00f001a07b40288057002e003c385805d0036014c399832713c6091c02f803f0252001c0d9810b250e478c49b87630db20aec24e8fcf0a423d3202fc00f00ba006c189805e8103144c0868643155e019e0b2846680bf005c0ce893680bb003c02880570e1600fc0129033250e414402e9045027602fc825405d803e00fc6858d0f0582412a02bc00f022200fc00b870b1ff21ccc22f40518e16003c01f801700a200d439991ca80a3003c008c03f006a0eca007c00f0022019c041400f81160044041800f1ff6122c947901900a2391c012900f00ae190476b405788960aac040801280a30094807928f20324054224805f202e1f8c0288012801f022c0088035001e015c142870b251e443202bc08300ba024402b801d0119024602b801d004a023e320844080af015c00987a311360244049827b0132026c0c784cf0f7e20743d1889b033e038c3df87c122ea128440083f1011e13648bb80e105b20c9204dc11b09c245d44008f1a8133005c3df881d24fe0444151859d031e070c476877a8127004c13d86410616063c012877b056225fc8aa40918f46226c13d8e8d0e163a443208e250942055c1f8853d031e148c747405d81060174028861280bb017400e802508820a8c236405d80ba0144046c025094d017602b805d011a11b414682a301363c52046c44901b501763d1870b11020234342809100ba45c2048c6e1079d02368b684fd22e9015e0888e6d004a15f4861809300ae044401290c30afa00d400980b5219227840c74057822200948618ef100ae004c24e875d2191015e0888025218615f4048400f804a022c00880830222015c04681ed001e3bc419f90cb0e16433c95a82eb00ba0454009400f8896026413d8f17001e22d424d801303aa133a04cc017000a16944b683c8811b020c04681ec812b4a1c14240938222024638590cf09fa4322046c44b001e005c002808d079222d41238493043a0254054408d802e112c070879680af003c00b80110222001488190c31b36365c0468f0f0546087c048821b01c2091c02b409182220014053408d801e022c00b8011010600142d2819f0f7e0c24186831103321f0410f821d0a9e0a3412387990a7a02341e4871d073217ac075845105aa15541cf83e91155022e008808300ce440403f827b2296403400e80911102022c8a44091947a4032045c5730dfa126c7868563002501fe012914280cf01fc0334089804a4072041c0350106451403f911080bf0d442a0805e810700d40419011200200d481b870b207a19bc96c835b004a0bc481c90352052040c726408381060014177823e810700d40418089004a453a041c08b061200d40038083003a044401a8005220a43148af821f0b320a34788819f0eae1294049854f0fbe1c7c46a886881170fe40888035002e001c0028089220a43148af928722c2457437c808b0cc6097c1cb8f110b4a067c2528e8906022b6426881d51379022e01a92b91391022601a80070107057403f828480230044003815d0071004601a9287002101fe003800500df1c24037821f063a01ce384866f032d01be337808a80a701bc0128035040201cc0298067250e01fa029c20100a6453a039c0170e6600fc38591b880df044401a801b04020094868917900ce) (q (ReplayFast.packedGroup 6 0x1a4c001816700260114126894d0fca005418989e30e160c84193825b213d0056001801b0d2646248c3918b1142233431c802507cd004e001801323123a548c3918b01860254127825722f1004e001816707561c2c0128081239647448e780f3069a3cfa003c00f00060034018801b0d260d9428f800f00060034018801b0d26059c00983130e160054010801717fe0aec0038f4d0e624782010c513003b028c2e88004802b000c0068031001e0c4c00d8167044248d411d40138a3e00940078003001a00c40b38013002a007422f917d232e035c060401d8036000c3498a6d0d0221e405f40178d26000c0b3800d057217da00ac00302ce003411086708027003c001800d0062006c20d86930146174400284b10a26004c43580211d2629b474c40138d26000c1108577020e3314697400f80060034023800f007e412c3859023001f000c0068047007e003c00f8035002a004c00e801720a240f47b4903309d60b0c08980f1209d005e3858016803b000c0068025074d005e001800d008e003c00f8088802b000c0068047001e00943c440138006003404a8081074d003e001800d008e093c50f8003001a011c01f824f001e082c91e80130e16009401a9033019640f2009c035004a407c065901c801f000c0068047060a409c01a8025203e40743b290210d2629b2003c24f24ae2962001c013004e00cc0118003002e1c2442c800f009202141b5800705460422003c013001e007400980170e12000c42c8049010a0b3c013803300460414007802b000e0dac05780150082018c1dc80d10672016401e803b0f9a0d640a6821f0cc621b4389802900e101260018929002d001e00b80130d1a07d41f5800680570a640bd401d84fe4b5a007c013004e00cc00b800310b200ec0d6804100461c2400a800f0cc61a3401582a1054609f4042832d164e083c0bb874901a2013c03b801d010d00ae0138003002e004c10d82310505009e001801700de004a011c003018a004a001c003004e008a001c0670006004c00b870900b9009e035866300ce004c00b8709196a0c74442402380d6198c00b801300ce00ec01a800302ba008c015802700161c2400a82190672012c0bf807307b2012404f8283048a039c02680af06b21cb4082806300b2017c014c5b9006a00a41e9885310fd00a601a86c50f921e8c44682cd083a02a403a81810051012600b8013000601ac03980650432198c024803502ba008c01580270e1200541688281045e007403b8087029e1e4404d839c80ef02342c089d48097019c00b80130092000c0ae806b0432198c01d871d0e3202440b683d9050608bc025406ba5ae004a033c0030026005c1f18072809f024c053856507590126001801302ba005c3848687054a012414381830511012e314860b23d100be27080a8803b1344082833906fd005e009803502aa0582009c025006a004c017915f2022453c00e8016805f004c01a914500960894017404b806a004c8a28015026203740334013a50e004a00cc0e510de22442b69211080e01da009c01900d6012c027870b004a0054009807f0d9a02ea03fc0252286403400a801300fe007429d80b1229501fe01280150026156446c8e8480d701fc00c806b002a004c012857d017501ae00a8013004a01ac05d808f01b2013a035c015002601ac05680ba80d700540098641009e01ac44d8a3d0e16403200cc07f004a0054009915700323c64098856f016245ca00cc015002600948ab849d00321dec0c780831d1e112c1c9407f806a05c2030c49d09be25e442e856d0073153c03b4017802a02c400940158d5a00d400a8a2b02e1005600a86930046020c12f846d054200e42ed8ad1023e005c04c824307b6173201cc0250d264a14356801501a61a4c12f8083031e022c027803500721b442dc86970d26097c356808b009e1c2c7869073022e403200ac693002a097c05e8051002b1ab4045804f002a00d438591451d0a018403f40d98e16450a002c00501b10276002809c80db001403640d3800a151a068c0050789033e002834a819b001419b40cb800a07da064c0050279031e0028168818b001455640c3800a1032060c0050e0902fe002858e817700144b240b9800a07fa05ac005019502c600289448153001446940a7800a27fa051c00505bd026e00281b8813300143584095800a1782049c00515dd02460028b2a811b00145714009800a0022045c0050425020e00280b081030014530407b800a337203cc00513b501de002854880e300142a5405f800a153201cc05f044a00e2033c70b009d0196002856113721c7202fc1ed0d5a01c202ec211054208cc042402f805e04d202bc005078d013e012804f22b1014e002849d1136220456589d9086901460028376809f013c00e901a809f001401a91630f4607dc8b840498d0e05d200bc68d0495003e0e7816e800f1a340c24005802e04a401a800f001a0144027869314560a1400280490182019c00384f100a6015c3408a6d0fba407c0a489ba80af013c0078051001a00d451582850092019c00384f100a603048c3805d1d3101260028321001e014401a804f14560034142869302ce005c11081110252015c00384f100920abc029805f230e1bfc8cc91970db2030c2de84d90a061acc0328883111a37ac92592270cf208a2032c4270846) (ReplayFast.packedGroup 6 0x11cc3858025237a02dc432804500010086012800b089a000c00a803f000a11cc0038ba1147202dc16c8565107a02ac04e85de8017002400580178026000c00a803f0e16009484a400b8012000c0098015007e0014005808100ae172a005d287002a00240098003007e26cc004801500060044009803f000a137c0078a0b13a5002600b800f002e000c0088015007e1a3437582d9130e2ffc010844d0012002c06a84f9042a025c17d80952046007480e4021802e004c7ec4017802a006c00280110f4602ec9438011004a460406591988023005c01080030022005200bc0210026005400180350142005c0108015000600fc24783aa802f00540108003007e02ac0118035002d008e00a80210626006c001803f000a00d4127820b247a1c2c01280f300a63cfa010c013002a001401a9081203e006c0129179004202ac1b98f1e804300d40018015007e461c127901f004a45e400d8013210200142398e9507ce09d441d8891174228e405b854f0b723e940d1887b00b611fa000c003002a00fc00284730001004e0238023005200940018129002a00140068221006a01041278013203e015c06180450085004e00a8003049e004c0028765003a032c343868d0fc248f48ce800f029228140108e9c8083011c0118029016600940018129002a00140068221006a461c8118057019a0114126844b02b60102023c023004a011c8bf8687044a001a023c01500060094011917d049e00a40098abd203a04a40068221006a3c7405f80810087056c1f680418672079406389cc807b02ec8c04023804a000c00a803f000a11cc3858327007a008c8de9033062621941df80019e6a000475340238006005401f8687014a0894011403d805a000c0028057064e1c2c012803d0006005401f800508e600c47a691e1000228c422281430576137c2a1403d8006005401f803523961ccc81e403b8006005401f800508e600c407b8f4d00023af2014c0250026000c00a803f000a00d40148039174a1e8c127806d002d00e63858003002a00fc01a8fbb1f8200c47e74029805200947d18033005a3eaa019c0351f4a005400282251f521d947d640298006005401f8005006a00a48c69187049e0e1c16181f9146900b60028013016100a6002802f0027009400a801b003e00a4385801280530abc00a40098dc607844a04005801228ac002800980120054014802d0062000c01f83e08063007c00180cb247a492c30b8305147d00b600a8029000600fc01283f2805300a43469193005a46440018015001200948bd918f049e112427788a51106232c1c088170ada00e432c4029802a00c40048025005245ea018c01b204100b600a8025005a45ec00f868700520022016c0250006005401f870b23661e148eb4015825a000a004c03500124614001800d224e00fc21740018102000c00681ed026e0004009801f002a3da2009c003026e40ca000c081000600340f68137003600040098fba802b000c00681ed026e00d4009800f207a4114346806d1142412a009c003001a07b409b8035000203cc01791b2800300fc01a80010156427c8c68733002d0026515800480030024000803f00264a1c1fc91dd058613ac00a8687000d00568ee91db0266475a009c05100090026040803f01563ddc0048fae8003020401f80151f5e0004009401588e608040008127047a02e401f801b005e427c3d1802d14620aec49b918c800300d400d8003007e00540188a3d000200b446380b11d7d00c60408a3d005a00bc034402d9102226c03c91ce802b006c001803f0d2a1a1c518802d057602040558a27002a3f3c3d490aa805b1a1c00d8003007e289c75e801b249e25340014015803600d4001803f239e1a1c51380ec800f003c003801b006a00540168031231600748cc4031801e006c001803f0e16474400e91e2805b00540018007007e46fc3859180804302047934015800600d400780070036001400a8023005a461401091870062030c45080528063000c8c3824f007e01144a683ed016e1f7455d9080805b001c0118015000a003c016801b005100b60118007002a00d40108023000e000c030800f09be282c3b2801501810086002800f00423e9c7d2802b8eca3ea2010c01b00424614014d18f003b0074001402180060b0c00d803f004246348c388a103cd009e791908501563a62011c015006a001c002800f22f645e4010c01b0175005601a800f000e001400d8003007e1c2c00a91c72366475c00ec8a10195005e38591ca802b1c2c00d803f017624cc8e54013807e020428080098e663f3a003c003001a00d41424005800e002434980a30b8e174424686570009002600380550006088400380df0d2600340098bd9034a0a7c17083db17a61e041e18271014600942e88065000a12e4697852f002a14ac0044013800e1a4c009865717be12bc0f58d2f0a5e14ac29686bb053e001c00182210d16037c0b3800d023e00941b883db17a609c400480158b122e8403d8d3b02a1004e349801c8013000c006822102d601f401680430011001e0038013006a00540078003001a07b400d81670e16472c8e889111f8100560038013006a003c001800d03da006c8c4918b1f4a461c00182c3001a07b43498167044203c439184d9051a18ec11d4013800e000c0b3800f001a04e434982e50036))) (q (ReplayFast.packedGroup 3 0x3438587a301fa02ac01b400780220054002868d000e01b4584800e800f001c346800100220054002802500123eb40158fa28013009400a8013000600fc3858fbb00423dda003c6870002000c00a803f000e04947d540078d1a1a1c0018015007e001c15980050022000c05a80150006093c01f870b23c1001e34686870022000c00a8005233a02d412791968003002c0018015007e00142398001015602da000c001000a002c5d0854f002a28e42dc83530012004401883f900424a1c00386871e9100860028ba10a9e28e42dc835307f20044385803a8003002c00480210d0e1a3400780150626000c00a803f000a) (q (ReplayFast.packedGroup 2 0xf40048007044a45fa004c0110002001400a84e1019e007c00980c9003212740134001800e000401280091f5600cc7d140098002009401c4007800200240128039002200040048025002a001c7d1801f003a3ea2004c00900220054002806d005a1e8c00d8088801300b400b8011002a00140368003007e) (ReplayFast.packedGroup 1 0x22005400280010006007c0174003804a001c0018015007e065400280110002138400a801b0151001e0128009000a004400a901d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40222 : (runProg 6 (evenMask 217) (s40222,get4 s40222 0) p40222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h69 h74 h85 h89 h105 h114 h116 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s40222 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3418,(R Z7206 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z883,Z4978,Z883,Z883⟩,⟨(R Z1734 u33 33),Z5749,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2386 112),(R Z6606 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z247,Z3641,(R Z7344 u89 89),Z247⟩,⟨(R u85 Z1083 85),Z5067,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1899,(R Z6036 u74 74),Z1899,Z1899⟩,⟨(R u113 Z2708 113),Z6802,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z3864,(R Z7490 u89 89),Z386⟩,⟨(R u96 Z1247 96),Z5203,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2017,(R (R Z6212 u74 74) u116 116),Z2017,Z2017⟩,⟨(R Z2887 u116 116),Z6949,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4871,(R Z7693 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5376,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u123 (R u105 Z2227 105) 123),(R Z6377 u116 116),(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,⟨(R Z3181 u58 58),(R Z7076 u116 116),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,(R (R Z7240 u74 74) u89 89),(R u65 Z62 65)⟩,⟨Z936,Z5000,Z936,Z936⟩,⟨(R (R Z1787 u3 3) u33 33),Z5832,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2429 112),Z6700,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z290,Z3675,(R Z7371 u116 116),Z290⟩,⟨(R u85 Z1126 85),Z5110,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1934,(R Z6078 u116 116),Z1934,Z1934⟩,⟨(R (R Z2756 u50 50) u53 53),Z6840,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z480 u9 9),Z4733,(R Z7525 u116 116),(R Z480 u9 9)⟩,⟨Z1360,Z5251,Z1360,Z1360⟩,⟨(R u48 Z2045 48),(R Z6250 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z6984 u89 89),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z677,Z4920,(R Z7729 u89 89),Z677⟩,⟨(R u32 Z1573 32),Z5480,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z6417,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 Z3250 123),Z7106,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3503,(R Z7267 u74 74),(R u65 Z130 65)⟩,⟨(R Z985 u81 81),Z5018,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1817 u97 97),(R Z5887 u74 74),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u48 Z2467 48),Z6747,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3763,(R Z7412 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨Z1166,Z5141,Z1166,Z1166⟩,⟨Z1963,Z6120,Z1963,Z1963⟩,⟨Z2787,(R Z6884 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z545,Z4767,Z7563,Z545⟩,⟨(R u32 Z1431 32),Z5272,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2116 105),Z6290,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3052,(R Z7010 u116 116),Z3052,Z3052⟩⟩,⟨⟨Z724,Z4936,(R Z7770 u116 116),Z724⟩,⟨(R u96 Z1605 96),Z5624,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2311,(R Z6504 u89 89),Z2311,Z2311⟩,⟨Z3322,Z7144,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z174,Z3564,Z7303,Z174⟩,⟨Z1016,Z5043,Z1016,Z1016⟩,⟨Z1853,(R Z5986 u89 89),Z1853,Z1853⟩,⟨(R u112 Z2487 112),Z6771,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z353,Z3824,(R Z7447 u116 116),Z353⟩,⟨Z1199,Z5171,Z1199,Z1199⟩,⟨Z1990,(R Z6172 u74 74),Z1990,Z1990⟩,⟨Z2828,(R (R Z6911 u74 74) u116 116),Z2828,Z2828⟩⟩,⟨⟨Z590,Z4816,Z7601,Z590⟩,⟨Z1485,Z5332,Z1485,Z1485⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6332,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R u57 Z3124 57),(R Z7045 u74 74),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z767,Z4952,(R Z7836 u116 116),Z767⟩,⟨(R u96 Z1647 96),Z5706,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2348,Z6549,Z2348,Z2348⟩,⟨Z3359,(R (R Z7182 u74 74) u116 116),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3427,(R Z7211 u74 74),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R Z906 u17 17) u50 50),Z4985,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1749,Z5764,Z1749,Z1749⟩,⟨(R u112 Z2390 112),Z6616,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z263,Z3647,(R Z7349 u89 89),Z263⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5071,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R Z1918 u97 97),Z6046,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2718 113),Z6809,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z404,Z3874,(R Z7495 u116 116),Z404⟩,⟨Z1307,Z5223,Z1307,Z1307⟩,⟨Z2022,(R Z6220 u74 74),Z2022,Z2022⟩,⟨(R Z2892 u116 116),Z6955,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z650,Z4903,(R Z7700 u89 89),Z650⟩,⟨(R u96 Z1546 96),Z5380,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u123 (R u105 Z2231 105) 123),Z6384,(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,⟨(R u122 Z3190 122),Z7086,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R Z7248 u74 74),(R u65 Z68 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5004,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z5849,Z1796,Z1796⟩,⟨(R u112 Z2433 112),Z6721,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3710,(R Z7384 u116 116),(R Z295 u69 69)⟩,⟨(R u85 Z1131 85),Z5119,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1948,Z6083,Z1948,Z1948⟩,⟨Z2764,Z6848,Z2764,Z2764⟩⟩,⟨⟨Z512,Z4741,(R Z7533 u116 116),Z512⟩,⟨Z1377,Z5258,Z1377,Z1377⟩,⟨(R u112 Z2058 112),Z6261,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 Z3033 123),(R Z6991 u89 89),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z689,Z4924,Z7737,Z689⟩,⟨(R u32 Z1577 32),Z5524,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),(R Z6426 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7122 u89 89) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z153,Z3512,(R (R Z7279 u74 74) u116 116),Z153⟩,⟨Z990,Z5024,Z990,Z990⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨(R u112 Z2474 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z333,Z3795,(R Z7417 u116 116),Z333⟩,⟨(R u85 Z1175 85),Z5145,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1969,Z6132,Z1969,Z1969⟩,⟨Z2807,Z6893,Z2807,Z2807⟩⟩,⟨⟨Z550,Z4773,(R (R Z7582 u89 89) u116 116),Z550⟩,⟨(R u96 Z1445 96),Z5288,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6298,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z7022 u116 116),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z738,Z4940,(R Z7783 u116 116),Z738⟩,⟨(R u32 Z1627 32),Z5659,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u105 Z2327 105),(R (R Z6512 u89 89) u116 116),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3326,Z7151,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z181,Z3613,Z7311,Z181⟩,⟨Z1023,Z5055,Z1023,Z1023⟩,⟨Z1866,Z5996,Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z6778,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3829,Z7453,Z360⟩,⟨(R u32 Z1216 32),Z5184,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1994,(R Z6178 u74 74),Z1994,Z1994⟩,⟨Z2832,Z6919,Z2832,Z2832⟩⟩,⟨⟨(R Z613 u74 74),Z4839,Z7608,(R Z613 u74 74)⟩,⟨(R u85 Z1501 85),Z5357,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u122 Z2176 122),Z6348,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3145,(R Z7052 u74 74),Z3145,Z3145⟩⟩,⟨⟨Z773,Z4966,Z773,Z773⟩,⟨(R u96 Z1651 96),Z5720,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2352 48),Z6554,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3380,(R Z7188 u74 74),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3433,(R Z7218 u74 74),(R u1 Z38 1)⟩,⟨Z921,Z4992,Z921,Z921⟩,⟨(R (R Z1759 u97 97) u114 114),Z5785,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2404 48),(R Z6656 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R Z270 u5 5),Z3661,(R Z7356 u116 116),(R Z270 u5 5)⟩,⟨Z1115,Z5083,Z1115,Z1115⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6058 u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6817,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3878,(R Z7513 u89 89),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1313,Z5231,Z1313,Z1313⟩,⟨Z2026,Z6234,Z2026,Z2026⟩,⟨(R u122 Z2985 122),Z6962,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z663,Z4908,(R Z7707 u89 89),Z663⟩,⟨(R u96 Z1556 96),Z5394,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),Z6400,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 Z3203 122),Z7094,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R Z7253 u74 74),(R u65 Z116 65)⟩,⟨Z968,Z5010,Z968,Z968⟩,⟨Z1801,Z5864,Z1801,Z1801⟩,⟨(R u112 Z2437 112),(R Z6731 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z299,Z3724,(R Z7400 u89 89),Z299⟩,⟨Z1138,Z5129,Z1138,Z1138⟩,⟨Z1954,Z6098,Z1954,Z1954⟩,⟨Z2775,Z6855,Z2775,Z2775⟩⟩,⟨⟨Z531,Z4745,(R Z7540 u116 116),Z531⟩,⟨(R Z1407 u89 89),Z5262,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2067 112),(R Z6269 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 Z3043 123),Z6996,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z695,Z4928,Z7744,Z695⟩,⟨(R u32 Z1581 32),Z5562,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),Z6434,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7128,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3531,(R Z7289 u74 74),Z159⟩,⟨Z996,Z5030,Z996,Z996⟩,⟨Z1827,(R Z5962 u74 74),Z1827,Z1827⟩,⟨(R u112 Z2478 112),(R (R Z6758 u74 74) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z344,Z3811,(R Z7434 u89 89),Z344⟩,⟨(R u85 Z1186 85),Z5156,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1973,Z6140,Z1973,Z1973⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6901 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z561,Z4779,Z7589,Z561⟩,⟨(R u96 Z1452 96),Z5303,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2151,Z6310,Z2151,Z2151⟩,⟨Z3108,Z7030,Z3108,Z3108⟩⟩,⟨⟨Z742,Z4944,Z7793,Z742⟩,⟨(R u32 Z1633 32),Z5671,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u105 Z2332 105),(R Z6520 u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3333,Z7166,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z186,Z3617,Z7319,Z186⟩,⟨(R Z1037 u116 116),Z5059,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1870 u116 116),Z6010,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2617 113),Z6784,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z374,Z3841,Z7460,Z374⟩,⟨(R u96 Z1229 96),Z5191,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,(R (R Z6190 u74 74) u89 89),Z2004,Z2004⟩,⟨Z2837,Z6933,Z2837,Z2837⟩⟩,⟨⟨Z618,Z4854,(R Z7622 u116 116),Z618⟩,⟨(R Z1515 u89 89),Z5363,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2207,(R Z6359 u89 89),Z2207,Z2207⟩,⟨(R Z3153 u121 121),Z7060,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4970,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5738,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2362 48),Z6570,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3392,(R Z7193 u74 74),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3441,(R Z7223 u74 74),(R u1 Z42 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z4996,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5809,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2409 48),Z6676,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z286,Z3668,(R Z7364 u116 116),Z286⟩,⟨Z1121,Z5100,Z1121,Z1121⟩,⟨Z1929,Z6063,Z1929,Z1929⟩,⟨Z2749,(R (R Z6833 u89 89) u116 116),Z2749,Z2749⟩⟩,⟨⟨Z473,Z3882,(R Z7518 u89 89),Z473⟩,⟨(R Z1333 u58 58),Z5243,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2038 48),Z6239,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z6967,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z669 u69 69),Z4912,(R (R Z7719 u89 89) u116 116),(R Z669 u69 69)⟩,⟨(R u96 Z1560 96),Z5416,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2253 48),Z6410,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3234 u59 59),Z7099,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R Z7260 u74 74),(R u65 Z126 65)⟩,⟨Z979,Z5014,Z979,Z979⟩,⟨(R Z1812 u97 97),Z5870,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2462 48),Z6739,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z310,Z3759,(R Z7405 u116 116),Z310⟩,⟨Z1147,Z5137,Z1147,Z1147⟩,⟨Z1958,Z6108,Z1958,Z1958⟩,⟨(R Z2782 u114 114),Z6862,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4758,(R Z7552 u116 116),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5266,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2074 112),Z6274,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R Z7003 u116 116),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R Z719 u74 74),Z4932,(R Z7758 u116 116),(R Z719 u74 74)⟩,⟨(R u96 Z1601 96),Z5581,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,(R Z6494 u89 89),Z2295,Z2295⟩,⟨Z3318,Z7133,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3553,Z7297,(R Z163 u3 3)⟩,⟨Z1004,Z5034,Z1004,Z1004⟩,⟨Z1844,Z5968,Z1844,Z1844⟩,⟨(R u112 Z2482 112),Z6766,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3818,(R Z7439 u89 89),(R Z348 u69 69)⟩,⟨(R u85 Z1190 85),Z5161,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1977,Z6156,Z1977,Z1977⟩,⟨Z2821,(R (R Z6906 u74 74) u89 89),Z2821,Z2821⟩⟩,⟨⟨Z565,Z4787,Z7596,Z565⟩,⟨Z1466,Z5308,Z1466,Z1466⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z6326 u116 116),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3115,(R Z7040 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z748,Z4948,Z7808,Z748⟩,⟨(R u96 Z1643 96),Z5697,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u105 Z2338 105),Z6536,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3341,(R (R Z7177 u74 74) u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z190,Z3632,Z7324,Z190⟩,⟨(R Z1041 u116 116),Z5063,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6030,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2648,Z6796,Z2648,Z2648⟩⟩,⟨⟨Z379,Z3860,(R Z7475 u116 116),Z379⟩,⟨(R u96 Z1238 96),Z5196,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2013,(R Z6198 u74 74),Z2013,Z2013⟩,⟨Z2841,Z6938,Z2841,Z2841⟩⟩,⟨⟨Z634,Z4863,(R Z7688 u89 89),Z634⟩,⟨(R u32 Z1522 32),Z5372,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u123 (R u105 Z2218 105) 123),Z6363,(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,⟨Z3158,Z7068,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4974,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u112 Z2376 112),Z6586,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3397,(R Z7201 u74 74),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3422,(R Z7207 u74 74),(R u65 Z19 65)⟩,⟨Z894,Z4979,Z894,Z894⟩,⟨(R (R Z1735 u33 33) u50 50),Z5751,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),(R Z6608 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z258,Z3642,(R Z7345 u89 89),Z258⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5068,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1900,Z6038,Z1900,Z1900⟩,⟨(R u113 Z2712 113),Z6805,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z391,Z3866,Z7491,Z391⟩,⟨Z1255,Z5211,Z1255,Z1255⟩,⟨Z2018,(R Z6214 u74 74),Z2018,Z2018⟩,⟨(R Z2888 u116 116),Z6950,(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z645,Z4874,(R Z7696 u89 89),Z645⟩,⟨(R u32 Z1533 32),Z5377,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2228 105),(R Z6378 u116 116),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3182,Z7081,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R (R (R Z7242 u74 74) u89 89) u116 116),(R u65 Z64 65)⟩,⟨Z941,Z5001,Z941,Z941⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5833,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R Z6714 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z292,Z3677,Z7372,Z292⟩,⟨(R u85 Z1127 85),Z5116,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1941,(R Z6080 u116 116),Z1941,Z1941⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6842 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z481 u9 9),Z4734,Z7527,(R Z481 u9 9)⟩,⟨Z1363,Z5253,Z1363,Z1363⟩,⟨(R u48 Z2047 48),Z6254,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 Z3030 123),(R (R Z6986 u89 89) u116 116),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z678,Z4921,Z7733,Z678⟩,⟨(R u32 Z1574 32),Z5505,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),Z6418,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3261,(R Z7118 u89 89),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z139,Z3505,(R Z7268 u74 74),Z139⟩,⟨(R Z986 u81 81),Z5019,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1818,Z5891,Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R Z6748 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3764,Z7413,(R (R Z326 u3 3) u5 5)⟩,⟨Z1167,Z5142,Z1167,Z1167⟩,⟨Z1966,(R Z6126 u89 89),Z1966,Z1966⟩,⟨Z2795,(R Z6890 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z546,Z4769,(R Z7578 u89 89),Z546⟩,⟨(R u32 Z1432 32),Z5280,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2122 105),Z6292,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7011,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z735,Z4937,Z7771,Z735⟩,⟨(R u96 Z1606 96),Z5649,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2315,(R (R Z6509 u89 89) u116 116),Z2315,Z2315⟩,⟨Z3323,(R Z7146 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z177,Z3566,Z7306,Z177⟩,⟨Z1017,Z5044,Z1017,Z1017⟩,⟨Z1857,Z5990,Z1857,Z1857⟩,⟨(R u113 Z2511 113),(R Z6773 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,Z3825,Z7448,Z354⟩,⟨(R u32 Z1203 32),Z5173,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1991,(R Z6174 u74 74),Z1991,Z1991⟩,⟨Z2829,(R Z6912 u74 74),Z2829,Z2829⟩⟩,⟨⟨Z591,Z4817,Z7604,Z591⟩,⟨Z1489,Z5336,Z1489,Z1489⟩,⟨(R u105 Z2167 105),Z6334,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3133,(R (R Z7047 u74 74) u116 116),Z3133,Z3133⟩⟩,⟨⟨Z768,Z4956,(R Z7839 u116 116),Z768⟩,⟨(R u96 Z1648 96),Z5707,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2349 48),Z6550,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3372,(R Z7183 u74 74),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3428,(R Z7214 u74 74),Z35⟩,⟨(R (R Z907 u17 17) u50 50),Z4986,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1751,Z5767,Z1751,Z1751⟩,⟨Z2401,Z6626,Z2401,Z2401⟩⟩,⟨⟨Z267,Z3649,(R Z7352 u89 89),Z267⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5072,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6048,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2719 113),Z6810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z405,Z3875,Z7497,Z405⟩,⟨Z1309,Z5224,Z1309,Z1309⟩,⟨Z2023,(R Z6229 u74 74),Z2023,Z2023⟩,⟨(R u57 (R u49 Z2911 49) 57),Z6958,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z651,Z4904,(R Z7701 u89 89),Z651⟩,⟨(R u96 Z1547 96),Z5381,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u123 Z2232 123),Z6386,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u122 Z3191 122),Z7087,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R Z7249 u74 74),(R u65 Z71 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5006,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1797,Z5852,Z1797,Z1797⟩,⟨(R u112 Z2434 112),Z6722,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3715,(R Z7387 u116 116),(R Z296 u69 69)⟩,⟨Z1133,Z5122,Z1133,Z1133⟩,⟨Z1950,Z6084,Z1950,Z1950⟩,⟨Z2768,(R Z6850 u116 116),Z2768,Z2768⟩⟩,⟨⟨Z518,Z4742,Z7534,Z518⟩,⟨(R u123 Z1395 123),Z5259,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2061 112),Z6262,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 Z3034 123),Z6992,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z692,Z4925,Z7740,Z692⟩,⟨(R u32 Z1578 32),Z5537,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),(R Z6428 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7123 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z154,Z3527,(R (R Z7282 u74 74) u116 116),Z154⟩,⟨Z991,Z5027,Z991,Z991⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨(R u112 Z2475 112),(R Z6754 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z334,Z3799,Z7418,Z334⟩,⟨(R u85 Z1177 85),Z5146,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1970,Z6134,Z1970,Z1970⟩,⟨(R (R Z2808 u51 51) u53 53),Z6896,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z556,Z4774,(R Z7583 u89 89),Z556⟩,⟨(R u96 Z1446 96),Z5293,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6300,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7023 u116 116),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z739,Z4941,(R Z7786 u116 116),Z739⟩,⟨(R u32 Z1628 32),Z5666,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u105 Z2328 105),(R Z6514 u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3327,(R Z7158 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z182,Z3614,Z7312,Z182⟩,⟨Z1027,Z5056,Z1027,Z1027⟩,⟨(R Z1867 u116 116),Z5998,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2614 113),Z6779,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,Z3830,(R Z7455 u116 116),Z365⟩,⟨(R u32 Z1218 32),Z5185,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1996,(R Z6180 u74 74),Z1996,Z1996⟩,⟨Z2833,(R Z6921 u89 89),Z2833,Z2833⟩⟩,⟨⟨(R Z614 u74 74),Z4843,Z7611,(R Z614 u74 74)⟩,⟨(R u85 Z1506 85),Z5359,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u122 Z2179 122),Z6350,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3147,(R Z7057 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z774,Z4967,Z774,Z774⟩,⟨(R u96 Z1652 96),Z5723,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2359 48),Z6556,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3384,(R Z7189 u74 74),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3434,(R Z7219 u74 74),(R u1 Z39 1)⟩,⟨Z923,Z4993,Z923,Z923⟩,⟨(R Z1760 u97 97),Z5787,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2405 48),(R Z6660 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3663,Z7358,(R Z272 u5 5)⟩,⟨(R Z1116 u21 21),Z5087,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1924,(R Z6060 u89 89),Z1924,Z1924⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z6829 u89 89),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z470,Z3879,(R Z7514 u89 89),Z470⟩,⟨Z1315,Z5236,Z1315,Z1315⟩,⟨Z2027,Z6236,Z2027,Z2027⟩,⟨(R u122 Z2988 122),Z6963,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z665 u69 69),Z4909,(R Z7708 u89 89),(R Z665 u69 69)⟩,⟨(R u96 Z1557 96),Z5408,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),(R Z6406 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3208,(R Z7096 u89 89),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R Z7256 u74 74),(R u65 Z117 65)⟩,⟨Z969,Z5011,Z969,Z969⟩,⟨Z1808,Z5865,Z1808,Z1808⟩,⟨(R u48 Z2456 48),Z6732,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z300,Z3733,Z7401,Z300⟩,⟨Z1139,Z5130,Z1139,Z1139⟩,⟨Z1955,(R Z6102 u74 74),Z1955,Z1955⟩,⟨Z2776,(R Z6857 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4751,Z7541,(R (R Z533 u3 3) u9 9)⟩,⟨Z1413,Z5263,Z1413,Z1413⟩,⟨(R u112 Z2070 112),(R Z6270 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 Z3044 123),Z6997,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z697,Z4929,Z7747,Z697⟩,⟨(R u32 Z1582 32),Z5563,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z6436,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7129,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3533,Z7293,Z160⟩,⟨Z999,Z5031,Z999,Z999⟩,⟨Z1828,(R Z5963 u74 74),Z1828,Z1828⟩,⟨(R u112 Z2479 112),(R Z6759 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z345,Z3813,(R Z7435 u89 89),Z345⟩,⟨(R u85 Z1187 85),Z5157,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1974,(R Z6146 u116 116),Z1974,Z1974⟩,⟨Z2818,(R Z6902 u74 74),Z2818,Z2818⟩⟩,⟨⟨Z562,Z4780,(R Z7591 u116 116),Z562⟩,⟨(R u96 Z1456 96),Z5304,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2154,Z6312,Z2154,Z2154⟩,⟨Z3109,Z7033,Z3109,Z3109⟩⟩,⟨⟨Z743,Z4945,(R Z7803 u116 116),Z743⟩,⟨(R u32 Z1635 32),Z5679,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u105 Z2333 105),(R Z6530 u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3335,Z7169,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z187,Z3618,(R Z7321 u89 89),Z187⟩,⟨(R Z1038 u116 116),Z5060,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,⟨Z2645,Z6785,Z2645,Z2645⟩⟩,⟨⟨Z375,Z3854,(R Z7462 u116 116),Z375⟩,⟨(R u96 Z1232 96),Z5192,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2006,(R (R Z6192 u74 74) u89 89),Z2006,Z2006⟩,⟨Z2838,(R Z6935 u89 89),Z2838,Z2838⟩⟩,⟨⟨Z621,Z4860,Z7623,Z621⟩,⟨Z1519,Z5368,Z1519,Z1519⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z6360 u89 89),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨(R Z3154 u121 121),(R Z7062 u116 116),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4971,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5742,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2363 48),Z6572,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3393,(R Z7194 u74 74),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3443,(R Z7226 u74 74),(R u1 Z43 1)⟩,⟨(R (R Z932 u81 81) u114 114),Z4997,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1765,Z5813,Z1765,Z1765⟩,⟨(R u48 Z2410 48),Z6686,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z287,Z3670,Z7365,Z287⟩,⟨(R u85 Z1122 85),Z5101,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1930,Z6064,Z1930,Z1930⟩,⟨Z2750,(R Z6834 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z475,Z3884,(R Z7521 u89 89),Z475⟩,⟨(R u122 Z1348 122),Z5247,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2039 48),Z6240,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6970,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R Z670 u69 69),Z4913,(R (R Z7722 u89 89) u116 116),(R Z670 u69 69)⟩,⟨(R u96 Z1561 96),Z5417,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),Z6411,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3235,(R Z7101 u116 116),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z7261 u74 74),(R u65 Z127 65)⟩,⟨Z980,Z5015,Z980,Z980⟩,⟨(R Z1813 u97 97),Z5871,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2463 48),Z6740,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z320,Z3760,Z7406,Z320⟩,⟨Z1148,Z5138,Z1148,Z1148⟩,⟨Z1959,Z6110,Z1959,Z1959⟩,⟨(R Z2783 u114 114),(R Z6870 u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z539,Z4759,(R Z7553 u116 116),Z539⟩,⟨(R u32 Z1425 32),Z5267,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2079,Z6276,Z2079,Z2079⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7004,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R Z720 u74 74),Z4933,Z7759,(R Z720 u74 74)⟩,⟨(R u96 Z1602 96),Z5583,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2304,(R Z6498 u89 89),Z2304,Z2304⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3555,Z7298,(R Z164 u3 3)⟩,⟨Z1005,Z5035,Z1005,Z1005⟩,⟨Z1845,Z5970,Z1845,Z1845⟩,⟨(R u112 Z2483 112),(R Z6768 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3820,(R Z7440 u89 89),(R Z349 u69 69)⟩,⟨Z1191,Z5163,Z1191,Z1191⟩,⟨Z1983,Z6166,Z1983,Z1983⟩,⟨Z2822,(R Z6907 u74 74),Z2822,Z2822⟩⟩,⟨⟨Z567,Z4789,Z7597,Z567⟩,⟨Z1472,Z5309,Z1472,Z1472⟩,⟨(R (R Z2161 u41 41) u58 58),(R Z6327 u116 116),(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R u57 Z3117 57),(R (R Z7042 u74 74) u89 89),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z749,Z4949,Z7811,Z749⟩,⟨(R u96 Z1644 96),Z5702,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u105 Z2339 105),Z6538,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3351,(R Z7178 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z191,Z3633,Z7328,Z191⟩,⟨(R u85 Z1070 85),Z5064,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6032,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6797,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z3861,(R Z7478 u116 116),Z380⟩,⟨(R u96 Z1241 96),Z5197,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,(R Z6202 u74 74),Z2014,Z2014⟩,⟨Z2864,Z6941,Z2864,Z2864⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4865,(R Z7689 u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5373,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2219 105),Z6364,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3167,(R Z7071 u89 89),Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4975,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5746,Z1723,Z1723⟩,⟨(R u112 Z2377 112),Z6588,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3399,(R Z7202 u74 74),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R (R Z7209 u74 74) u116 116),(R u65 Z21 65)⟩,⟨(R Z904 u17 17),Z4981,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5752,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),Z6612,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z261,Z3644,(R (R Z7347 u89 89) u116 116),Z261⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5069,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1905,Z6040,Z1905,Z1905⟩,⟨(R u113 Z2713 113),(R Z6807 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z400,Z3868,Z7492,Z400⟩,⟨(R u57 Z1258 57),Z5213,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2019,(R Z6216 u74 74),Z2019,Z2019⟩,⟨Z2890,Z6951,Z2890,Z2890⟩⟩,⟨⟨Z647,Z4875,(R Z7697 u89 89),Z647⟩,⟨(R u32 Z1534 32),Z5378,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u123 (R u105 Z2229 105) 123),(R Z6380 u116 116),(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,⟨(R Z3184 u58 58),(R Z7084 u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R (R Z7243 u74 74) u89 89),(R u65 Z65 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5002,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5834,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z6718,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z293,Z3684,Z7373,Z293⟩,⟨(R u85 Z1128 85),Z5117,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1943,Z6081,Z1943,Z1943⟩,⟨(R (R Z2759 u50 50) u53 53),Z6844,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z483 u9 9),Z4738,Z7530,(R Z483 u9 9)⟩,⟨Z1368,Z5254,Z1368,Z1368⟩,⟨(R u48 Z2048 48),Z6258,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 Z3031 123),(R Z6987 u89 89),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z679,Z4922,(R Z7735 u116 116),Z679⟩,⟨(R u32 Z1575 32),Z5508,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),Z6419,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3264,(R Z7119 u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3506,(R Z7271 u74 74),Z141⟩,⟨(R Z988 u81 81),Z5020,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1819,Z5934,Z1819,Z1819⟩,⟨(R u112 Z2472 112),(R Z6750 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z331,Z3793,Z7414,Z331⟩,⟨Z1168,Z5143,Z1168,Z1168⟩,⟨Z1967,(R Z6128 u89 89),Z1967,Z1967⟩,⟨Z2796,Z6891,Z2796,Z2796⟩⟩,⟨⟨Z547,Z4771,(R Z7579 u89 89),Z547⟩,⟨(R u96 Z1440 96),Z5284,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6294,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3077 u59 59),Z7012,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z736,Z4938,Z7772,Z736⟩,⟨(R u96 Z1607 96),Z5652,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2318 u41 41),(R (R Z6510 u89 89) u116 116),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3324,Z7147,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z178,Z3589,(R Z7309 u89 89),Z178⟩,⟨Z1018,Z5046,Z1018,Z1018⟩,⟨Z1859,Z5992,Z1859,Z1859⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z6774,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z356,Z3827,Z7449,Z356⟩,⟨(R u32 Z1209 32),Z5178,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,(R Z6175 u74 74),Z1992,Z1992⟩,⟨Z2830,(R Z6913 u74 74),Z2830,Z2830⟩⟩,⟨⟨Z611,Z4828,(R Z7606 u116 116),Z611⟩,⟨(R Z1490 u21 21),Z5342,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6336,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨Z3139,(R Z7048 u74 74),Z3139,Z3139⟩⟩,⟨⟨Z771,Z4958,Z7845,Z771⟩,⟨(R u96 Z1649 96),Z5713,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2350 48),Z6551,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3375,(R Z7184 u74 74),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3430,(R (R Z7216 u74 74) u89 89),(R u1 Z36 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z4988,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1753,Z5779,Z1753,Z1753⟩,⟨(R u48 Z2402 48),Z6628,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z268 u5 5),Z3651,Z7353,(R Z268 u5 5)⟩,⟨Z1095,Z5077,Z1095,Z1095⟩,⟨(R (R Z1920 u69 69) u97 97),Z6050,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 (R u85 Z2720 85) 113),Z6813,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3876,Z7500,(R u65 Z443 65)⟩,⟨Z1310,Z5225,Z1310,Z1310⟩,⟨Z2024,(R Z6230 u74 74),Z2024,Z2024⟩,⟨(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59),(R Z6960 u89 89),(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59),(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨Z654,Z4905,(R Z7704 u89 89),Z654⟩,⟨(R u96 Z1548 96),Z5389,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u123 Z2235 123),Z6388,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u122 Z3201 122),(R Z7089 u116 116),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3462,(R (R Z7251 u74 74) u116 116),(R Z87 u74 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5007,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1798,Z5859,Z1798,Z1798⟩,⟨(R u112 Z2435 112),Z6723,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3716,Z7394,(R Z297 u69 69)⟩,⟨Z1134,Z5127,Z1134,Z1134⟩,⟨Z1951,Z6086,Z1951,Z1951⟩,⟨Z2769,Z6851,Z2769,Z2769⟩⟩,⟨⟨Z519,Z4743,Z7535,Z519⟩,⟨(R u123 Z1404 123),Z5260,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2064 112),Z6263,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 Z3035 123),Z6993,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z693,Z4926,(R Z7742 u116 116),Z693⟩,⟨(R u32 Z1579 32),Z5543,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),Z6430,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z155,Z3528,(R Z7283 u74 74),Z155⟩,⟨Z992,Z5028,Z992,Z992⟩,⟨Z1824,Z5958,Z1824,Z1824⟩,⟨(R u112 Z2476 112),(R Z6755 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z336,Z3800,Z7419,Z336⟩,⟨(R u85 Z1178 85),Z5147,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1971,Z6136,Z1971,Z1971⟩,⟨(R (R Z2809 u51 51) u53 53),Z6897,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z559,Z4775,(R Z7584 u89 89),Z559⟩,⟨(R u96 Z1450 96),Z5298,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z6306 u89 89),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3105,(R Z7026 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z740,Z4942,Z7787,Z740⟩,⟨(R u32 Z1629 32),Z5668,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2329,(R Z6516 u89 89),Z2329,Z2329⟩,⟨Z3328,(R Z7159 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z184,Z3615,(R Z7314 u116 116),Z184⟩,⟨Z1029,Z5057,Z1029,Z1029⟩,⟨(R Z1868 u116 116),(R Z6006 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6780,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z366,Z3831,Z7456,Z366⟩,⟨(R u32 Z1219 32),Z5186,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1997,(R Z6182 u74 74),Z1997,Z1997⟩,⟨Z2834,Z6931,Z2834,Z2834⟩⟩,⟨⟨Z616,Z4848,(R Z7618 u116 116),Z616⟩,⟨(R u85 Z1507 85),Z5360,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2189,Z6352,Z2189,Z2189⟩,⟨Z3151,Z7058,Z3151,Z3151⟩⟩,⟨⟨Z775,Z4968,Z775,Z775⟩,⟨(R u96 Z1653 96),Z5727,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2360 48),Z6566,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3385,(R (R Z7191 u74 74) u89 89),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3437,(R (R Z7221 u74 74) u116 116),(R u1 Z40 1)⟩,⟨Z926,Z4994,Z926,Z926⟩,⟨(R (R Z1761 u97 97) u114 114),Z5788,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2407 48),(R Z6670 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z284,Z3665,Z7361,Z284⟩,⟨(R Z1119 u21 21),Z5091,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1925,Z6061,Z1925,Z1925⟩,⟨Z2734,(R Z6830 u89 89),Z2734,Z2734⟩⟩,⟨⟨Z471,Z3880,(R (R Z7516 u89 89) u116 116),Z471⟩,⟨Z1324,Z5237,Z1324,Z1324⟩,⟨Z2028,Z6237,Z2028,Z2028⟩,⟨(R u122 Z2991 122),(R Z6965 u116 116),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z666 u69 69),Z4910,(R Z7711 u89 89),(R Z666 u69 69)⟩,⟨(R u96 Z1558 96),Z5413,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2248 48),(R Z6408 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,Z7097,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R Z7257 u74 74),(R u65 Z118 65)⟩,⟨Z970,Z5012,Z970,Z970⟩,⟨Z1809,Z5868,Z1809,Z1809⟩,⟨(R u48 Z2457 48),(R Z6737 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z308,Z3756,Z7402,Z308⟩,⟨Z1140,Z5132,Z1140,Z1140⟩,⟨Z1956,(R Z6104 u74 74),Z1956,Z1956⟩,⟨Z2780,Z6858,Z2780,Z2780⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4755,Z7542,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5264,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2071 112),(R Z6271 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3045 123),Z7000,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z706,Z4930,(R Z7754 u116 116),Z706⟩,⟨(R u96 Z1599 96),Z5564,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),Z6446,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7131 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3534,Z7294,Z161⟩,⟨Z1001,Z5032,Z1001,Z1001⟩,⟨Z1832,(R Z5964 u74 74),Z1832,Z1832⟩,⟨(R u112 Z2480 112),(R Z6760 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z346,Z3816,(R Z7436 u89 89),Z346⟩,⟨(R u85 Z1188 85),Z5159,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1975,(R Z6148 u116 116),Z1975,Z1975⟩,⟨Z2819,(R Z6903 u74 74),Z2819,Z2819⟩⟩,⟨⟨Z563,Z4785,Z7592,Z563⟩,⟨(R u96 Z1457 96),Z5305,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2157 u41 41) u58 58),Z6314,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R u57 Z3111 57),(R Z7037 u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z745,Z4946,(R Z7804 u116 116),Z745⟩,⟨(R u32 Z1638 32),Z5686,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u105 Z2334 105),(R Z6532 u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3337,(R Z7174 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z188,Z3619,Z7322,Z188⟩,⟨(R Z1039 u116 116),Z5061,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1873,Z6014,Z1873,Z1873⟩,⟨Z2646,(R Z6787 u116 116),Z2646,Z2646⟩⟩,⟨⟨Z377,Z3858,Z7463,Z377⟩,⟨(R u96 Z1235 96),Z5194,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,(R Z6194 u74 74),Z2007,Z2007⟩,⟨Z2839,Z6936,Z2839,Z2839⟩⟩,⟨⟨Z622,Z4861,Z7626,Z622⟩,⟨(R u32 Z1520 32),Z5369,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6361,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R Z3156 u121 121),Z7064,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4972,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5743,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2364 48),(R Z6578 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,(R (R Z7196 u74 74) u116 116),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3445,(R (R Z7238 u74 74) u89 89),(R u1 Z44 1)⟩,⟨(R (R Z933 u81 81) u114 114),Z4998,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1770,Z5815,Z1770,Z1770⟩,⟨(R u48 Z2411 48),Z6688,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z288,Z3671,Z7366,Z288⟩,⟨(R u85 Z1124 85),Z5104,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨Z2754,(R Z6835 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z477,Z3885,Z7522,Z477⟩,⟨(R u122 Z1351 122),Z5248,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2041 48),Z6242,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z6982 u89 89),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z671,Z4915,(R Z7723 u89 89),Z671⟩,⟨Z1570,Z5453,Z1570,Z1570⟩,⟨(R u48 Z2255 48),Z6414,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3236 u59 59),Z7102,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R Z7264 u74 74),(R u65 Z128 65)⟩,⟨(R Z983 u81 81),Z5016,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1814 u97 97),Z5872,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u48 Z2465 48),(R Z6742 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3761,Z7407,(R (R Z321 u3 3) u5 5)⟩,⟨Z1155,Z5139,Z1155,Z1155⟩,⟨Z1960,Z6114,Z1960,Z1960⟩,⟨(R Z2785 u114 114),(R Z6873 u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z541,Z4761,(R Z7556 u116 116),Z541⟩,⟨(R u32 Z1426 32),Z5269,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2110 105),Z6278,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7005,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z721,Z4934,Z7762,Z721⟩,⟨(R u96 Z1603 96),Z5597,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2305,(R Z6500 u89 89),Z2305,Z2305⟩,⟨Z3320,(R Z7139 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3559,Z7299,(R Z165 u3 3)⟩,⟨Z1009,Z5036,Z1009,Z1009⟩,⟨Z1846,Z5974,Z1846,Z1846⟩,⟨(R u112 Z2484 112),Z6769,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3821,Z7444,(R Z350 u69 69)⟩,⟨Z1192,Z5164,Z1192,Z1192⟩,⟨Z1988,Z6168,Z1988,Z1988⟩,⟨Z2823,(R Z6908 u74 74),Z2823,Z2823⟩⟩,⟨⟨Z573,Z4812,(R Z7599 u116 116),Z573⟩,⟨Z1476,Z5312,Z1476,Z1476⟩,⟨(R Z2162 u58 58),(R Z6328 u116 116),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3118 57),(R Z7043 u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z761,Z4950,Z7814,Z761⟩,⟨(R u96 Z1645 96),Z5703,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u105 Z2340 105),(R Z6546 u116 116),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3352,(R Z7179 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z192,Z3635,Z7331,Z192⟩,⟨(R u85 Z1072 85),Z5065,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6034 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6798,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3862,Z7482,Z382⟩,⟨(R u96 Z1244 96),Z5198,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2015,(R (R Z6209 u74 74) u116 116),Z2015,Z2015⟩,⟨Z2865,Z6942,Z2865,Z2865⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4866,(R (R Z7691 u89 89) u116 116),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5374,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u123 Z2223 123),Z6366,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R Z3179 u58 58),Z7072,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4976,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1727,Z5747,Z1727,Z1727⟩,⟨(R u112 Z2378 112),Z6598,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3412,(R (R Z7204 u74 74) u89 89),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R Z7210 u74 74),(R u65 Z25 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4983,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5760,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),Z6614,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z262,Z3645,(R Z7348 u89 89),Z262⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5070,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1911,Z6042,Z1911,Z1911⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6808,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z403,Z3873,Z7493,Z403⟩,⟨(R (R Z1275 u9 9) u17 17),Z5217,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2021,(R Z6218 u74 74),Z2021,Z2021⟩,⟨(R Z2891 u116 116),(R Z6953 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z648,Z4900,(R (R Z7699 u89 89) u116 116),Z648⟩,⟨(R u32 Z1535 32),Z5379,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2230 105),Z6382,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u122 Z3189 122),Z7085,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,(R (R Z7244 u74 74) u89 89),(R u65 Z67 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5003,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5837,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),(R Z6720 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3708,Z7376,(R Z294 u69 69)⟩,⟨(R u85 Z1129 85),Z5118,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1946,Z6082,Z1946,Z1946⟩,⟨Z2763,Z6847,Z2763,Z2763⟩⟩,⟨⟨(R Z484 u9 9),Z4739,Z7531,(R Z484 u9 9)⟩,⟨Z1374,Z5257,Z1374,Z1374⟩,⟨(R u48 Z2050 48),Z6260,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 Z3032 123),(R Z6988 u89 89),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z680,Z4923,Z7736,Z680⟩,⟨(R u32 Z1576 32),Z5511,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),Z6420,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7120 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z152,Z3510,(R (R Z7278 u74 74) u116 116),Z152⟩,⟨Z989,Z5021,Z989,Z989⟩,⟨Z1820,Z5951,Z1820,Z1820⟩,⟨(R u112 Z2473 112),(R Z6751 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z332,Z3794,Z7415,Z332⟩,⟨Z1173,Z5144,Z1173,Z1173⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨Z2797,Z6892,Z2797,Z2797⟩⟩,⟨⟨Z548,Z4772,(R Z7580 u89 89),Z548⟩,⟨(R u96 Z1444 96),Z5287,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6296,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R Z3078 u58 58),Z7015,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z737,Z4939,Z7775,Z737⟩,⟨(R u96 Z1608 96),Z5658,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u105 Z2326 105),(R (R Z6511 u89 89) u116 116),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3325,Z7148,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z179,Z3595,Z7310,Z179⟩,⟨Z1021,Z5053,Z1021,Z1021⟩,⟨(R Z1865 u116 116),Z5994,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6775,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z359,Z3828,Z7452,Z359⟩,⟨(R u32 Z1215 32),Z5183,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,(R Z6176 u74 74),Z1993,Z1993⟩,⟨Z2831,(R Z6916 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R Z612 u74 74),Z4831,Z7607,(R Z612 u74 74)⟩,⟨(R u85 Z1500 85),Z5353,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6346,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨Z3141,(R Z7049 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z772,Z4960,Z772,Z772⟩,⟨(R u96 Z1650 96),Z5714,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2351 48),Z6552,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3378,(R Z7187 u74 74),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3432,(R Z7217 u74 74),(R u1 Z37 1)⟩,⟨Z920,Z4991,Z920,Z920⟩,⟨Z1756,Z5784,Z1756,Z1756⟩,⟨(R u48 Z2403 48),(R Z6654 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z269 u5 5),Z3656,Z7354,(R Z269 u5 5)⟩,⟨Z1114,Z5078,Z1114,Z1114⟩,⟨(R (R Z1922 u69 69) u97 97),Z6052,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),Z6814,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3877,(R Z7512 u89 89),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1312,Z5230,Z1312,Z1312⟩,⟨Z2025,(R Z6231 u74 74),Z2025,Z2025⟩,⟨(R u122 Z2984 122),Z6961,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z660,Z4907,(R (R Z7706 u89 89) u116 116),Z660⟩,⟨(R u96 Z1549 96),Z5393,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2242,Z6398,Z2242,Z2242⟩,⟨(R u122 Z3202 122),Z7091,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R Z7252 u74 74),(R u65 Z115 65)⟩,⟨Z967,Z5009,Z967,Z967⟩,⟨Z1800,Z5862,Z1800,Z1800⟩,⟨(R u112 Z2436 112),Z6730,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3719,Z7398,(R Z298 u69 69)⟩,⟨Z1137,Z5128,Z1137,Z1137⟩,⟨Z1953,Z6088,Z1953,Z1953⟩,⟨Z2774,Z6852,Z2774,Z2774⟩⟩,⟨⟨Z522,Z4744,Z7538,Z522⟩,⟨(R u123 Z1406 123),Z5261,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2065 112),Z6264,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 Z3042 123),(R Z6995 u116 116),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z694,Z4927,Z7743,Z694⟩,⟨(R u32 Z1580 32),Z5547,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),Z6432,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7127 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3530,(R Z7286 u74 74),Z158⟩,⟨Z993,Z5029,Z993,Z993⟩,⟨Z1826,Z5960,Z1826,Z1826⟩,⟨(R u112 Z2477 112),(R Z6756 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z343,Z3810,Z7422,Z343⟩,⟨(R u85 Z1185 85),Z5152,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1972,Z6138,Z1972,Z1972⟩,⟨(R (R Z2810 u51 51) u53 53),Z6900,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z560,Z4778,Z7588,Z560⟩,⟨(R u96 Z1451 96),Z5299,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2136,(R Z6308 u89 89),Z2136,Z2136⟩,⟨(R u57 Z3106 57),Z7027,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z741,Z4943,Z7790,Z741⟩,⟨(R u32 Z1632 32),Z5669,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2330,(R Z6518 u89 89),Z2330,Z2330⟩,⟨Z3331,(R Z7162 u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z185,Z3616,Z7316,Z185⟩,⟨Z1036,Z5058,Z1036,Z1036⟩,⟨(R Z1869 u116 116),(R Z6008 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6783,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z372,Z3832,Z7457,Z372⟩,⟨(R u32 Z1221 32),Z5189,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1999,(R Z6184 u74 74),Z1999,Z1999⟩,⟨Z2835,Z6932,Z2835,Z2835⟩⟩,⟨⟨(R Z617 u74 74),Z4850,(R Z7619 u116 116),(R Z617 u74 74)⟩,⟨(R u85 Z1512 85),Z5362,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2198,(R Z6358 u89 89),Z2198,Z2198⟩,⟨(R Z3152 u121 121),Z7059,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z777,Z4969,Z777,Z777⟩,⟨(R u96 Z1654 96),Z5733,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2361 48),Z6568,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3388,(R Z7192 u74 74),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3439,(R Z7222 u74 74),(R u1 Z41 1)⟩,⟨(R Z930 u81 81),Z4995,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5792,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2408 48),(R Z6672 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z285,Z3666,Z7362,Z285⟩,⟨(R Z1120 u21 21),Z5097,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1927,Z6062,Z1927,Z1927⟩,⟨Z2748,(R Z6831 u89 89),Z2748,Z2748⟩⟩,⟨⟨Z472,Z3881,(R Z7517 u89 89),Z472⟩,⟨Z1328,Z5242,Z1328,Z1328⟩,⟨Z2029,Z6238,Z2029,Z2029⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z6966,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z668 u69 69),Z4911,(R (R Z7718 u89 89) u116 116),(R Z668 u69 69)⟩,⟨(R u96 Z1559 96),Z5414,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z6409,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3233 u59 59),Z7098,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R (R Z7259 u74 74) u116 116),(R u65 Z125 65)⟩,⟨Z972,Z5013,Z972,Z972⟩,⟨Z1810,Z5869,Z1810,Z1810⟩,⟨(R u48 Z2461 48),Z6738,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z309,Z3758,Z7403,Z309⟩,⟨Z1141,Z5133,Z1141,Z1141⟩,⟨Z1957,Z6106,Z1957,Z1957⟩,⟨(R Z2781 u114 114),Z6859,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4757,Z7545,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5265,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2073 112),(R Z6272 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7001,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R Z718 u74 74),Z4931,(R Z7755 u116 116),(R Z718 u74 74)⟩,⟨(R u96 Z1600 96),Z5565,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),Z6448,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3317,Z7132,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3542,(R Z7296 u89 89),(R Z162 u3 3)⟩,⟨Z1002,Z5033,Z1002,Z1002⟩,⟨Z1834,Z5966,Z1834,Z1834⟩,⟨(R u112 Z2481 112),(R Z6763 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3817,(R (R Z7438 u89 89) u116 116),(R Z347 u69 69)⟩,⟨(R u85 Z1189 85),Z5160,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1976,Z6150,Z1976,Z1976⟩,⟨Z2820,(R Z6904 u74 74),Z2820,Z2820⟩⟩,⟨⟨Z564,Z4786,Z7593,Z564⟩,⟨(R u96 Z1458 96),Z5306,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2158 u41 41),Z6318,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u57 Z3112 57),(R Z7039 u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z746,Z4947,(R Z7807 u116 116),Z746⟩,⟨(R u32 Z1642 32),Z5694,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,Z6534,Z2335,Z2335⟩,⟨Z3339,(R Z7175 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z189,Z3620,Z7323,Z189⟩,⟨(R Z1040 u116 116),Z5062,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6026,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2647,(R Z6795 u89 89),Z2647,Z2647⟩⟩,⟨⟨Z378,Z3859,Z7467,Z378⟩,⟨(R u96 Z1236 96),Z5195,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,(R Z6196 u74 74),Z2010,Z2010⟩,⟨Z2840,Z6937,Z2840,Z2840⟩⟩,⟨⟨Z628,Z4862,Z7629,Z628⟩,⟨(R u32 Z1521 32),Z5370,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2217 105),Z6362,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3157 u121 121),Z7067,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4973,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5744,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2375 112),(R Z6580 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3395,(R Z7198 u74 74),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3446,(R (R Z7239 u74 74) u89 89),(R u1 Z45 1)⟩,⟨(R (R Z934 u81 81) u114 114),Z4999,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5816,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6698,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z289,Z3672,Z7369,Z289⟩,⟨(R u85 Z1125 85),Z5105,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1932,Z6070,Z1932,Z1932⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6838 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z3886,Z7523,Z478⟩,⟨(R (R Z1354 u74 74) u89 89),Z5250,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2044 48),Z6244,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z6983 u89 89),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z676,Z4916,(R Z7726 u89 89),Z676⟩,⟨Z1572,Z5459,Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z6416,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u123 Z3248 123),Z7103,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,(R (R Z7266 u74 74) u116 116),(R u65 Z129 65)⟩,⟨(R Z984 u81 81),Z5017,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1815 u97 97),Z5879,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u48 Z2466 48),Z6744,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3762,Z7410,(R (R Z322 u3 3) u5 5)⟩,⟨Z1158,Z5140,Z1158,Z1158⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨(R Z2786 u114 114),Z6877,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z542,Z4763,Z7560,Z542⟩,⟨(R u32 Z1430 32),Z5271,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2113 105),Z6280,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7008,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨(R Z723 u74 74),Z4935,Z7765,(R Z723 u74 74)⟩,⟨(R u96 Z1604 96),Z5603,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2310,(R Z6502 u89 89),Z2310,Z2310⟩,⟨Z3321,Z7140,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z173,Z3560,(R Z7301 u116 116),Z173⟩,⟨Z1015,Z5042,Z1015,Z1015⟩,⟨Z1848,Z5978,Z1848,Z1848⟩,⟨(R u112 Z2485 112),Z6770,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3823,Z7445,(R Z352 u69 69)⟩,⟨Z1193,Z5167,Z1193,Z1193⟩,⟨Z1989,(R Z6170 u74 74),Z1989,Z1989⟩,⟨Z2827,(R Z6909 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z588,Z4814,Z7600,Z588⟩,⟨Z1482,Z5317,Z1482,Z1482⟩,⟨(R u105 Z2164 105),Z6330,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3121,(R Z7044 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z765,Z4951,(R Z7833 u116 116),Z765⟩,⟨(R u96 Z1646 96),Z5704,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2345,(R Z6548 u116 116),Z2345,Z2345⟩,⟨Z3357,(R Z7180 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z193,Z3639,(R Z7343 u89 89),Z193⟩,⟨(R u85 Z1077 85),Z5066,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6035 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6800 u116 116),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z385,Z3863,Z7485,Z385⟩,⟨(R u96 Z1245 96),Z5202,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,(R (R Z6211 u74 74) u116 116),Z2016,Z2016⟩,⟨Z2866,(R Z6948 u89 89),Z2866,Z2866⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4868,(R Z7692 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5375,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2226 105),Z6370,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3180 u58 58),Z7073,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4977,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5748,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z6600,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3417,(R Z7205 u74 74),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40222 ok40222)
