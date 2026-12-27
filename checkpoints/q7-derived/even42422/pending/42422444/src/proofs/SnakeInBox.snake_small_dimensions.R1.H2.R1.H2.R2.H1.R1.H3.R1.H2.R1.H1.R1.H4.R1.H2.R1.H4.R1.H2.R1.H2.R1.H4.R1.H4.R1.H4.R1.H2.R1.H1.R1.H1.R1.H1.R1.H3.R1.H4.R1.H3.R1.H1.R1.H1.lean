import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s38976 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3547567) (lf 945846092506480676) (lf 1138823)) (node (lf 89464347826477860678565896) (lf 981896882039767116) (lf 9076707893861119770646) (lf 89464347826477860678565896)) (node (lf 1548449) (lf 9150422815860589019164) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 7896134305132256542774) (lf 14967070935) (lf 14967070935))) (node (node (lf 112160656195722) (lf 3359023) (lf 17248993398) (lf 112160656195722)) (node (lf 34637770743847) (lf 6641602564839673528336) (lf 9224317882944665042980) (lf 34637770743847)) (node (lf 59929625469003) (lf 837756400565698590) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506789159081) (lf 9298140910026889052236) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118209782161559) (lf 3539297) (lf 7305649318299359805448) (lf 118209782161559)) (node (lf 1098981675520925860) (lf 6346436649659320827928) (lf 137452510462026) (lf 1098981675520925860)) (node (lf 12544308438262509879316) (lf 7896125290236420390952) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722695729) (lf 891801246032773128) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 52228882882575) (lf 1135014318145765392) (lf 891803990382395412) (lf 52228882882575)) (node (lf 12550758555) (lf 7600977376260437671960) (lf 12550758555) (lf 12550758555)) (node (lf 14564270233) (lf 7379508373079091216430) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 141301337702420) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 3293463) (lf 891803990382395425) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 5756068777307456864272) (lf 93468823470106) (lf 6789194545579406164104)) (node (lf 179225630408775) (lf 8855419025868775440412) (lf 179225630408775) (lf 179225630408775)) (node (lf 1056857) (lf 7896107285733515526202) (lf 1056857) (lf 1056857))) (node (node (lf 113810124972175) (lf 3522881) (lf 1126008766681628705) (lf 113810124972175)) (node (lf 12819226791) (lf 7896026197850478526480) (lf 135251071254566) (lf 12819226791)) (node (lf 12322848423588720590862) (lf 1134993975972691998) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 15906726091) (lf 9150548947436481200212) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094462601) (lf 3457393) (lf 9224263824355973709832) (lf 101715094462601)) (node (lf 12819292327) (lf 7379472332187444281368) (lf 8707773038774536716358) (lf 12819292327)) (node (lf 52232641470487) (lf 9298140890235679752232) (lf 52232641470487) (lf 52232641470487)) (node (lf 1675407239156768820) (lf 725162012908371982) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 8191210140627843104910) (lf 107212585287704) (lf 15838576660) (lf 8191210140627843104910)) (node (lf 12685107381) (lf 1116976278928293912) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 900815591442022446) (lf 121510733439179) (lf 121510733439179)) (node (lf 138555311210682) (lf 891795194289332246) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 110511187370119) (lf 3440925) (lf 891806195512819754) (lf 110511187370119)) (node (lf 837765199746654346) (lf 684626316653428752) (lf 6272640672762163413028) (lf 837765199746654346)) (node (lf 57730333745223) (lf 8043537107742221467678) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105553) (lf 9298140900131284402234) (lf 2105553) (lf 2105553))) (node (node (lf 44531361898505) (lf 3293515) (lf 1157552661676752978) (lf 44531361898505)) (node (lf 11879702697) (lf 1080943083862753296) (lf 115460130095146) (lf 11879702697)) (node (lf 7583965261) (lf 9150368779262130241576) (lf 7583965261) (lf 7583965261)) (node (lf 110016824881924623630434348) (lf 9298239996915272777818) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 87421711769739) (lf 3506553) (lf 8559982882616152113166) (lf 87421711769739)) (node (lf 3825639449) (lf 9150368770466037219352) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 7527082324569524437036) (lf 122609976631447) (lf 122609976631447)) (node (lf 1684415537923154006) (lf 1157533965415399438) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 98967590600869) (lf 107212987940894) (lf 1099008059235991572) (lf 98967590600869)) (node (lf 4228309023) (lf 711654511487467548) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 7379535397975390371892) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 1157515274522755098) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11476787339) (lf 3375401) (lf 13557309514) (lf 11476787339)) (node (lf 103915460059301) (lf 7526983229984559317008) (lf 127554355527716) (lf 103915460059301)) (node (lf 58829174317131) (lf 7822230222052832739358) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781927) (lf 954873080621727816) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190542357) (lf 3342675) (lf 6051171642093026263048) (lf 46731190542357)) (node (lf 64325255864357) (lf 6198817661073102192664) (lf 8707809052178392956970) (lf 64325255864357)) (node (lf 50033618231379) (lf 7379535391378320605224) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135039063399170220) (lf 1157503178686709768) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10478020867438799962132) (lf 3383707) (lf 10066509844) (lf 10478020867438799962132)) (node (lf 67624059232283) (lf 7896026202248525037592) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 8043699245025388494892) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077785) (lf 141298250317844) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 100617059360903) (lf 954870335466537012) (lf 7305676347593705472022) (lf 100617059360903)) (node (lf 499761) (lf 8043564128240474112028) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 7896134304032744914996) (lf 14832804045) (lf 14832804045)) (node (lf 1056893) (lf 747687700647411745) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 172041) (lf 3260687) (lf 1062939679260966945) (lf 172041)) (node (lf 128104447402149) (lf 963886881576763476) (lf 7305649328194964455450) (lf 128104447402149)) (node (lf 2105529) (lf 8043681221830785957916) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 8043744286519220420662) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3506487) (lf 1157536168196784198) (lf 1171471)) (node (lf 11142112670088899641358) (lf 7895981161854204739600) (lf 93469628776486) (lf 11142112670088899641358)) (node (lf 14027432139) (lf 9150485867354883948574) (lf 14027432139) (lf 14027432139)) (node (lf 1080992019110232232) (lf 9298276018015710412876) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 819742003801809030) (lf 3260771) (lf 93467615510536) (lf 819742003801809030)) (node (lf 65424767508503) (lf 6862945483724127797272) (lf 135254024044626) (lf 65424767508503)) (node (lf 1098999269854716114) (lf 7896134297435675148328) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16175177961) (lf 945844441561317384) (lf 16175177961) (lf 16175177961))) (node (node (lf 86441664369572614550798350) (lf 878296495538143256) (lf 1062940778772611092) (lf 86441664369572614550798350)) (node (lf 9224227824150619963546) (lf 7896134288639582126104) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626206978123) (lf 810743598894448686) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732002875) (lf 135250735710228) (lf 68727732002875) (lf 68727732002875)))) (node (node (node (lf 2751602697) (lf 3424537) (lf 909818394999078950) (lf 2751602697)) (node (lf 8560118009301034123400) (lf 6420151563962208682000) (lf 111061009776666) (lf 8560118009301034123400)) (node (lf 127007486189767) (lf 9298239962830412316700) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827037) (lf 8043699252721969889338) (lf 1827037) (lf 1827037))) (node (node (lf 96217938911367) (lf 3227975) (lf 1157540566511796298) (lf 96217938911367)) (node (lf 1450033) (lf 8043618164838932889616) (lf 8707755006783841157158) (lf 1450033)) (node (lf 13893198023) (lf 7600833269868454576168) (lf 13893198023) (lf 13893198023)) (node (lf 1925291) (lf 1135023662786642004) (lf 1925291) (lf 1925291))) (node (node (lf 972865490711134344) (lf 3178869) (lf 9224434961141814099976) (lf 972865490711134344)) (node (lf 16577388711) (lf 7895981166252251250712) (lf 9224317901636362715206) (lf 16577388711)) (node (lf 52232641372183) (lf 9298275998224501112872) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104933028021) (lf 738668406630522894) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 270365) (lf 954870333855924252) (lf 909835981346619412) (lf 270365)) (node (lf 12685058221) (lf 6420178592157042720796) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 8043735274921919152174) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732084845) (lf 1157540563022135318) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 110512261177481) (lf 3473695) (lf 1157540564364312618) (lf 110512261177481)) (node (lf 1053944579064422538) (lf 6862891436130552741904) (lf 7748380198661611896868) (lf 1053944579064422538)) (node (lf 128107668906183) (lf 7895981169550786134046) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 1080966173606936634) (lf 1925351) (lf 1925351))) (node (node (lf 82209907429036952849072136) (lf 3457357) (lf 1157560358258262098) (lf 82209907429036952849072136)) (node (lf 11879686289) (lf 6346382606463792283672) (lf 135251339690026) (lf 11879686289)) (node (lf 7583965201) (lf 7600869298665473605672) (lf 7583965201) (lf 7583965201)) (node (lf 132507057873101) (lf 1135026961321525338) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 120407060603019) (lf 3219847) (lf 8707628892800135020558) (lf 120407060603019)) (node (lf 8120639513) (lf 6862999526919656341528) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 7896026213243641315372) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775440055) (lf 1157540562485264398) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368103) (lf 107213659029544) (lf 90170020102166) (lf 1368103)) (node (lf 8523341855) (lf 7822176177757792567324) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 7527172400960118521908) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131196) (lf 10335035418) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13624500363) (lf 3522857) (lf 14093918290) (lf 13624500363)) (node (lf 130304812884139) (lf 8043492064049366286352) (lf 137449960325156) (lf 130304812884139)) (node (lf 1486246156383649867) (lf 8043600158137004769310) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66528037642281) (lf 9298122893429356281928) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5704687637) (lf 3473751) (lf 9126969352) (lf 5704687637)) (node (lf 11363464596172608667668) (lf 6715326495137909162008) (lf 9224480015829785559082) (lf 11363464596172608667668)) (node (lf 120410953392339) (lf 9297996775047603634216) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175128751) (lf 1157507576733286408) (lf 16175128751) (lf 16175128751))) (node (node (lf 12684861595) (lf 3506559) (lf 1044919782924828692) (lf 12684861595)) (node (lf 11585104751533025091626) (lf 819738703521300504) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901705) (lf 8043735273822407524396) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 141298384551956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1035927981128999046) (lf 963877534855512118) (lf 108861718052886) (lf 1035927981128999046)) (node (lf 466977) (lf 7822230220953321111580) (lf 466977) (lf 466977)) (node (lf 14832738461) (lf 954862085505450036) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 1157518573728776228) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 10134560903) (lf 3440913) (lf 1157560355171254308) (lf 10134560903)) (node (lf 128105521160359) (lf 981902379597906006) (lf 9224110711864247484442) (lf 128105521160359)) (node (lf 9445588753034933305504) (lf 9298077833243826683932) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 963870384271835190) (lf 778321) (lf 778321))) (node (node (lf 43433863667727) (lf 3506491) (lf 1044943972181000225) (lf 43433863667727)) (node (lf 11879702695) (lf 7600842263873569800208) (lf 9076563787469136674854) (lf 11879702695)) (node (lf 15906611405) (lf 8043735266125826129950) (lf 15906611405) (lf 15906611405)) (node (lf 8255283307) (lf 8043744299713359953998) (lf 8255283307) (lf 8255283307))) (node (node (lf 963870386419851398) (lf 3211625) (lf 108860778528776) (lf 963870386419851398)) (node (lf 65424633159703) (lf 7822176175558769311768) (lf 137454523727976) (lf 65424633159703)) (node (lf 134155184283858) (lf 7896161319033439420456) (lf 134155184283858) (lf 134155184283858)) (node (lf 16174948529) (lf 1098966828892192776) (lf 16174948529) (lf 16174948529))) (node (node (lf 122606218076311) (lf 878304192119652376) (lf 909820588183601172) (lf 122606218076311)) (node (lf 4094124061) (lf 927825094578389016) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195851) (lf 8043618181331607306286) (lf 67626341195851) (lf 67626341195851)) (node (lf 69827243499579) (lf 1157509776696098838) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 22541666230281) (lf 3162395) (lf 1157552658723962918) (lf 22541666230281)) (node (lf 1342104577880981547) (lf 7526956208386795044880) (lf 134150754304026) (lf 1342104577880981547)) (node (lf 118211393151111) (lf 6420223629252828135454) (lf 118211393151111) (lf 118211393151111)) (node (lf 1826977) (lf 8043735281518988918842) (lf 1826977) (lf 1826977))) (node (node (lf 6420178585566483398790) (lf 3375433) (lf 1157554860163170378) (lf 6420178585566483398790)) (node (lf 7583703087) (lf 9150485859658302554128) (lf 8707773021182350671910) (lf 7583703087)) (node (lf 13893165199) (lf 6641611585233067819048) (lf 13893165199) (lf 13893165199)) (node (lf 1941613) (lf 981902374967394390) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3252619) (lf 9529622542) (lf 1269787)) (node (lf 135801968320663) (lf 6715398552731947221016) (lf 9224480033421971603530) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 7379481350381815316524) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 138555110105268) (lf 1157516373229092878) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1319069) (lf 878297595452440606) (lf 1098987168514752532) (lf 1319069)) (node (lf 16980091053) (lf 7526983236581629083676) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 963865986225324078) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 1157554856673509398) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 900812294115631238) (lf 3195173) (lf 1157559256062263338) (lf 900812294115631238)) (node (lf 59927477723179) (lf 7895909104260166680592) (lf 7305676355290286866468) (lf 59927477723179)) (node (lf 1044953874766045382) (lf 7379481342685233922078) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908967) (lf 8855355999663247949896) (lf 1908967) (lf 1908967))) (node (node (lf 14026940559) (lf 3457359) (lf 1157560359734657128) (lf 14026940559)) (node (lf 16174686353) (lf 7379400274593406222360) (lf 9076689890457726533674) (lf 16174686353)) (node (lf 14027448465) (lf 7379517376979811090472) (lf 14027448465) (lf 14027448465)) (node (lf 139104396091597) (lf 1135043453995942008) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 837756402579759242) (lf 3375485) (lf 111060204470286) (lf 837756402579759242)) (node (lf 16711622839) (lf 7822230218754297856024) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 8043618180232095678508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136356019617974) (lf 1125977980355747854) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 161631296618535) (lf 107213927465004) (lf 9076536757075279380502) (lf 161631296618535)) (node (lf 12819292335) (lf 7379472334386467536924) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 8043681235024925491252) (lf 8389369933) (lf 8389369933)) (node (lf 69827243728959) (lf 1157533966220705818) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 11611119755) (lf 3260715) (lf 15570313320) (lf 11611119755)) (node (lf 15906250925) (lf 6420223621556246741008) (lf 8707755005684329529380) (lf 15906250925)) (node (lf 129207314784459) (lf 7527109338470707314718) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361844068098088) (lf 9298239987019668127816) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 47832447000599) (lf 3178845) (lf 1044909887320129544) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 7600770210677578252312) (lf 129755660517446) (lf 93091568025198314593222676)) (node (lf 119861130453186) (lf 7822320299542938452008) (lf 119861130453186) (lf 119861130453186)) (node (lf 131957100691662) (lf 1157515273314795528) (lf 131957100691662) (lf 131957100691662))) (node (node (lf 1302559) (lf 878288798419763216) (lf 765702099425329172) (lf 1302559)) (node (lf 12685107355) (lf 8043618169236979400728) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 9298122878036193493036) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456441) (lf 1318932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 22542605918217) (lf 981891933633462330) (lf 129752439291926) (lf 22542605918217)) (node (lf 96718788214909369626001440) (lf 8043600157037493141532) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1080962875072053300) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 17248321572) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 11208351879) (lf 3162391) (lf 11140382753) (lf 11208351879)) (node (lf 101716168319113) (lf 1117024662070427760) (lf 7748380193164053757978) (lf 101716168319113)) (node (lf 1630279) (lf 8043735265026314502172) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 9298239977124063477814) (lf 761937) (lf 761937))) (node (node (lf 1216014783430770703) (lf 3408193) (lf 1157554859894734918) (lf 1216014783430770703)) (node (lf 11745452199) (lf 7527082309176361648144) (lf 115459861659686) (lf 11745452199)) (node (lf 43435743043599) (lf 9298140884738121613342) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266859) (lf 9150666037728258162766) (lf 8255266859) (lf 8255266859))) (node (node (lf 84626873552489231146975240) (lf 3285391) (lf 129751499767816) (lf 84626873552489231146975240)) (node (lf 12416639127) (lf 9297915701458217795608) (lf 137455329034356) (lf 12416639127)) (node (lf 48934106587159) (lf 9150548923247225389096) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727597867061) (lf 1125988426656464904) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 122608365592727) (lf 954870333587488792) (lf 13288128532) (lf 122608365592727)) (node (lf 8389107765) (lf 9150548914451132366872) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 7600959373956556062766) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067032763) (lf 1157518572789252118) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 84122371432583) (lf 3293467) (lf 1157562554328760358) (lf 84122371432583)) (node (lf 1342130966965370923) (lf 8043465042451602014224) (lf 7748524308352129875994) (lf 1342130966965370923)) (node (lf 8486466154191170060422) (lf 7379454321087469649950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810593) (lf 9298122885732774887482) (lf 1810593) (lf 1810593))) (node (node (lf 7600842271574581174406) (lf 3162443) (lf 1126010968322555978) (lf 7600842271574581174406)) (node (lf 3288670225) (lf 7896161305839299887120) (lf 9003056034351061729318) (lf 3288670225)) (node (lf 5436465225) (lf 7600842277067709333544) (lf 5436465225) (lf 5436465225)) (node (lf 68726792233005) (lf 9298276023513268551766) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 50031738740763) (lf 3408249) (lf 82472901722126) (lf 50031738740763)) (node (lf 3825655849) (lf 7600842268271616311320) (lf 9224480052113669275756) (lf 3825655849)) (node (lf 119311441649815) (lf 8855220876281263800364) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827109511255) (lf 10805690382) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 918841536971112478) (lf 1062960569982205972) (lf 29140078370853)) (node (lf 4228341807) (lf 8043492070646436053020) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 1116988373556199470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 1125988427595989014) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1269899) (lf 3227943) (lf 13288874054) (lf 1269899)) (node (lf 11068532865974057410596) (lf 6420178585559972954128) (lf 9224137738959569895460) (lf 11068532865974057410596)) (node (lf 8560262142083443769480) (lf 9297942726354516951070) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2023655) (lf 8855365006862502707272) (lf 2023655) (lf 2023655))) (node (node (lf 14026940553) (lf 3195219) (lf 1126029660020228204) (lf 14026940553)) (node (lf 1523892) (lf 8043483061248158040088) (lf 9002920928561263624234) (lf 1523892)) (node (lf 16174948553) (lf 7896026211044618059816) (lf 16174948553) (lf 16174948553)) (node (lf 1135039063399416012) (lf 141303082745889) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 981886983952621706) (lf 3473789) (lf 134149948997646) (lf 981886983952621706)) (node (lf 12416524441) (lf 7379517368183718068248) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 7896107278036934131756) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 141297310679060) (lf 2039929) (lf 2039929))) (node (node (lf 96218610196615) (lf 963877534318641198) (lf 7748380190965030502422) (lf 96218610196615)) (node (lf 516153) (lf 9297933718055750565916) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 7896125296833490157620) (lf 14832853205) (lf 14832853205)) (node (lf 14093889002893577273406) (lf 1157554856941944858) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13758603409) (lf 3391789) (lf 16375513121) (lf 13758603409)) (node (lf 15906349229) (lf 7895963147455695224848) (lf 8707773020082839044132) (lf 15906349229)) (node (lf 8634058123378647646346) (lf 8043618172535514284062) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789404841) (lf 1135017065716875336) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1252047979033067543) (lf 3440993) (lf 7305586267904576503816) (lf 1252047979033067543)) (node (lf 16443220149) (lf 8855148807692109463576) (lf 127556905664586) (lf 16443220149)) (node (lf 64327135158293) (lf 9298059825442386935848) (lf 64327135158293) (lf 64327135158293)) (node (lf 131956832059566) (lf 765700456466169864) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 34636696870927) (lf 900827137522073616) (lf 1107975676205760532) (lf 34636696870927)) (node (lf 12819325099) (lf 7896107267041817853976) (lf 12819325099) (lf 12819325099)) (node (lf 14564368585) (lf 9150666019036560490540) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360888) (lf 141300532297748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57728185999397) (lf 963880284506996808) (lf 8560181045397803286550) (lf 57728185999397)) (node (lf 1564833) (lf 7600896313666168111132) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 8855337975369133785142) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 909817295487451172) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1597575) (lf 3383707) (lf 1157540563961659428) (lf 1597575)) (node (lf 97318121824421) (lf 112163273293900) (lf 9224281846451064619030) (lf 97318121824421)) (node (lf 2105533) (lf 9297996768450533867548) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 8855364996966898057270) (lf 14967070927) (lf 14967070927))) (node (node (lf 112161729937546) (lf 3391797) (lf 17249026170) (lf 112161729937546)) (node (lf 25841409253391) (lf 7379472327789397770256) (lf 9076861023945032040484) (lf 25841409253391)) (node (lf 1495245659191222346) (lf 7527172388865490616350) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 136904835670185) (lf 981896877409255500) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 100615985488007) (lf 3162467) (lf 91268592222216) (lf 100615985488007)) (node (lf 1499191) (lf 6420223625954293252120) (lf 127557442535506) (lf 1499191)) (node (lf 12544308438262711230484) (lf 8043699242826365239336) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 13577380161132188794928) (lf 1157533965012746248) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 52231030431767) (lf 878287699444989976) (lf 909818389160312852) (lf 52231030431767)) (node (lf 16845856939) (lf 7896125281440327368728) (lf 16845856939) (lf 16845856939)) (node (lf 16711884953) (lf 7527082325669036064814) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979499) (lf 141302814277652) (lf 69827377979499) (lf 69827377979499)))) (node (node (node (lf 7305658333200028598407) (lf 3326231) (lf 891803996489564198) (lf 7305658333200028598407)) (node (lf 8560118009301034123428) (lf 5829855753602429288464) (lf 8707628899397204787226) (lf 8560118009301034123428)) (node (lf 179226167279687) (lf 9150566931048665137180) (lf 179226167279687) (lf 179226167279687)) (node (lf 729121) (lf 8043681238323460374586) (lf 729121) (lf 729121))) (node (node (lf 96217938911371) (lf 3547567) (lf 1126008769299300422) (lf 96217938911371)) (node (lf 11745419407) (lf 9150404794865009737744) (lf 137450094542886) (lf 11745419407)) (node (lf 14027448523) (lf 6420241649148895789096) (lf 14027448523) (lf 14027448523)) (node (lf 15906726059) (lf 963886876946251860) (lf 15906726059) (lf 15906726059))) (node (node (lf 119307280507017) (lf 3482023) (lf 8707773004689676255240) (lf 119307280507017)) (node (lf 12819292311) (lf 7527046284777389129752) (lf 9002920943954426413126) (lf 12819292311)) (node (lf 65426781003847) (lf 981877086199955496) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675405039931916340) (lf 1157507577135939598) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8191210140627843072142) (lf 878288799225069596) (lf 16375513108) (lf 8191210140627843072142)) (node (lf 12685107373) (lf 1134990677437808664) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 7822338317239982850094) (lf 138003542139091) (lf 138003542139091)) (node (lf 1135045110511911098) (lf 1157533965952270358) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 110512261111943) (lf 3473693) (lf 1157533967294447658) (lf 110512261111943)) (node (lf 1053944579064430763) (lf 5829873768000938803216) (lf 91270471270436) (lf 1053944579064430763)) (node (lf 57729259986953) (lf 9150341752166807830558) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 981886981804605498) (lf 1712289) (lf 1712289))) (node (node (lf 10035244966473436872712) (lf 3342667) (lf 1062964968028782625) (lf 10035244966473436872712)) (node (lf 11879702673) (lf 1134986279391297552) (lf 127554758180906) (lf 11879702673)) (node (lf 5436448785) (lf 783718702595293224) (lf 5436448785) (lf 5436448785)) (node (lf 13429788191944845393964) (lf 1080983765792981082) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 102815008792731) (lf 3539321) (lf 90169483231246) (lf 102815008792731)) (node (lf 8120639541) (lf 9297942723055982067736) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 7600869300864496861228) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537923153974) (lf 909805195020738574) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 11544101029) (lf 900827139132686376) (lf 1108015258624950292) (lf 11544101029)) (node (lf 8523341879) (lf 6862945485923151052828) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 7527109350565335220276) (lf 6241869909) (lf 6241869909)) (node (lf 139105067180221) (lf 747682203089248282) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13624270987) (lf 3424553) (lf 17248632906) (lf 13624270987)) (node (lf 11611234469) (lf 7600770206279531741200) (lf 129753378816036) (lf 11611234469)) (node (lf 58829979623499) (lf 8043591150937750011934) (lf 58829979623499) (lf 58829979623499)) (node (lf 15503777959) (lf 8043744296414825070664) (lf 15503777959) (lf 15503777959))) (node (node (lf 3556974613) (lf 3391829) (lf 78074452492296) (lf 3556974613)) (node (lf 33538661720085) (lf 6346391613663047041048) (lf 9076743933653255077930) (lf 33538661720085)) (node (lf 185823237144659) (lf 8043618178033072422952) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175161551) (lf 88519813005320) (lf 16175161551) (lf 16175161551))) (node (node (lf 10478164982626875818004) (lf 3408255) (lf 891795194289242132) (lf 10478164982626875818004)) (node (lf 67624193450027) (lf 8043600154838469885976) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385289) (lf 9150503889449974857772) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 91262015512596) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 819750800968704134) (lf 963877534721294388) (lf 7453250300183650320406) (lf 819750800968704134)) (node (lf 499745) (lf 6862999529118679597084) (lf 499745) (lf 499745)) (node (lf 16980353237) (lf 927840487741177908) (lf 16980353237) (lf 16980353237)) (node (lf 1056889) (lf 747687708901818404) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 303113) (lf 3293455) (lf 1157554857613033508) (lf 303113)) (node (lf 97318121824393) (lf 981901280086278228) (lf 7453223280784909303834) (lf 97318121824393)) (node (lf 1450145) (lf 900805695837372444) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 8855401025763917086774) (lf 14966972575) (lf 14966972575))) (node (node (lf 25840603766799) (lf 3359035) (lf 945864778902454305) (lf 25840603766799)) (node (lf 97318524510351) (lf 774698309201002512) (lf 7305676356389798494246) (lf 97318524510351)) (node (lf 14832738507) (lf 8043699237328807100446) (lf 14832738507) (lf 14832738507)) (node (lf 1117020816129196200) (lf 1117004866230616140) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 963857191877664902) (lf 3309923) (lf 7453250292487068925960) (lf 963857191877664902)) (node (lf 34638307581975) (lf 7379454317788934766616) (lf 137453047332946) (lf 34638307581975)) (node (lf 120960776315090) (lf 8855364989270316662824) (lf 120960776315090) (lf 120960776315090)) (node (lf 16175177905) (lf 1044909887320236040) (lf 16175177905) (lf 16175177905))) (node (node (lf 86441664369572614550765582) (lf 878297595049787416) (lf 1125991174495322132) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 8043708241229526974488) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 7896026214343152943150) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727731871803) (lf 141303753916436) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 4899086345) (lf 3473689) (lf 1157536166049300518) (lf 4899086345)) (node (lf 8560118009301034107016) (lf 6641512492847125954576) (lf 115459056353306) (lf 8560118009301034107016)) (node (lf 113812943986823) (lf 1080949680932519964) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 918836587021303866) (lf 1827033) (lf 1827033))) (node (node (lf 113810124955783) (lf 3260743) (lf 1157552661139882058) (lf 113810124955783)) (node (lf 3288719405) (lf 7600959357463881646096) (lf 9002902911963730853926) (lf 3288719405)) (node (lf 113813078204559) (lf 7822194198753371848744) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 8855419057754612645974) (lf 16846250187) (lf 16846250187))) (node (node (lf 972878685320454294) (lf 3277173) (lf 675618010907705358) (lf 972878685320454294)) (node (lf 16577388695) (lf 8043555118842196099096) (lf 9224434995226674561094) (lf 16577388695)) (node (lf 65427317907479) (lf 1116985075021316136) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905641074869) (lf 738678859104550926) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 270361) (lf 981891931620196380) (lf 945864778902454292) (lf 270361)) (node (lf 12685058205) (lf 6641539521041959993372) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 954858786970566702) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732019293) (lf 1044917583901630486) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 110512261243017) (lf 3490079) (lf 1157552658992398378) (lf 110512261243017)) (node (lf 1417261) (lf 7379400270195359711248) (lf 8560036937906308562980) (lf 1417261)) (node (lf 128106595147913) (lf 8043555122140730982430) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892547) (lf 9298276008120105762874) (lf 1892547) (lf 1892547))) (node (node (lf 10035389090458612408328) (lf 3490125) (lf 1157562557281550418) (lf 10035389090458612408328)) (node (lf 16174686381) (lf 6420169582758764707864) (lf 137450362978346) (lf 16174686381)) (node (lf 14027448525) (lf 7822230227550390878248) (lf 14027448525) (lf 14027448525)) (node (lf 132507057873069) (lf 9298276037806919712880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 120409073885339) (lf 3244411) (lf 9076563774274997141518) (lf 120409073885339)) (node (lf 12416639157) (lf 7379508360984463310872) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 819749698637578284) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 1157552657113350158) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30239724216359) (lf 900827139401121836) (lf 7305649325995941199894) (lf 30239724216359)) (node (lf 12819325111) (lf 8043537106642709839900) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 7600959377255090946100) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 10805788698) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10537279627) (lf 3162411) (lf 17248698450) (lf 10537279627)) (node (lf 15906218155) (lf 8855148803294062952464) (lf 7453376408669798318116) (lf 15906218155)) (node (lf 1486246157188956235) (lf 9150404802561591132190) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129453998121) (lf 963880279876485192) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1237015) (lf 3211609) (lf 891787497707831304) (lf 1237015)) (node (lf 11363716799950966136868) (lf 6862900447727854010392) (lf 111063962566726) (lf 11363716799950966136868)) (node (lf 981902380739748034) (lf 837761898123837480) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16174932143) (lf 725164211529007112) (lf 16174932143) (lf 16174932143))) (node (node (lf 14832345243) (lf 3539327) (lf 1098962979258581012) (lf 14832345243)) (node (lf 11585104751533025091610) (lf 7379535382582227583000) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 954857687458938924) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554777) (lf 93469293232148) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1035927981531652230) (lf 981891933365026870) (lf 111060741341206) (lf 1035927981531652230)) (node (lf 1056825) (lf 8043591149838238384156) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 963869284760207412) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 11006148641) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 11208302727) (lf 3457297) (lf 1125990077601628196) (lf 11208302727)) (node (lf 128104447402121) (lf 117660831432790) (lf 91269800181786) (lf 128104447402121)) (node (lf 1630403) (lf 918820094346887196) (lf 1630403) (lf 1630403)) (node (lf 1056863) (lf 8855419040162426601526) (lf 1056863) (lf 1056863))) (node (node (lf 1215997190170869775) (lf 3522875) (lf 1044943976006484038) (lf 1215997190170869775)) (node (lf 11879702671) (lf 7822203192758487072784) (lf 9224137740059081523238) (lf 11879702671)) (node (lf 1062970472298815690) (lf 8043744273325080887326) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742795) (lf 9150548944137946316878) (lf 7315742795) (lf 7315742795))) (node (node (lf 1253401) (lf 3309929) (lf 111059801817096) (lf 1253401)) (node (lf 11437260579666835849238) (lf 7895963151853741735960) (lf 135255768875116) (lf 11437260579666835849238)) (node (lf 134155184308437) (lf 8043735271623384268840) (lf 134155184308437) (lf 134155184308437)) (node (lf 9445818463007429755056) (lf 1157559253780561928) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 105014032031887) (lf 900827138058944536) (lf 1062942977795899412) (lf 105014032031887)) (node (lf 8389107771) (lf 7896161310237346398232) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 9297996778346138517550) (lf 67626072694859) (lf 67626072694859)) (node (lf 13946306041455445885018) (lf 738678859641421846) (lf 13946306041455445885018) (lf 13946306041455445885018)))) (node (node (node (lf 40133852274697) (lf 3195163) (lf 1157554857747251238) (lf 40133852274697)) (node (lf 10994736881380318609451) (lf 7600743184681767469072) (lf 135250265948186) (lf 10994736881380318609451)) (node (lf 8486466157489772093634) (lf 6641584558137745408030) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810649) (lf 954865384040333370) (lf 1810649) (lf 1810649))) (node (node (lf 7600770206283894702214) (lf 3457353) (lf 1157559258209747018) (lf 7600770206283894702214)) (node (lf 3288703017) (lf 900799098767605776) (lf 9224281855247157641254) (lf 3288703017)) (node (lf 14966972559) (lf 6715398561528040243240) (lf 14966972559) (lf 14966972559)) (node (lf 68727060930637) (lf 9150666042126304673878) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 32437673631771) (lf 3277175) (lf 891790796242714638) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 6862972505321892069400) (lf 9224435001823744327762) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 7527055302971760164908) (lf 119311441748167) (lf 119311441748167)) (node (lf 136355885252788) (lf 765700456868823054) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1319065) (lf 878300893987373086) (lf 1107994367903711252) (lf 1319065)) (node (lf 16980091037) (lf 7600770212876601507868) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 9150666020136072118318) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 1157559254720086038) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 900812294652502150) (lf 3326245) (lf 1157560355573907498) (lf 900812294652502150)) (node (lf 11068316686594672508964) (lf 8043483056850111528976) (lf 7453250307880231714852) (lf 11068316686594672508964)) (node (lf 972891882211819656) (lf 7527055295275178770462) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577798375) (lf 9298077857433082495048) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015049) (lf 3490127) (lf 1157562558757945448) (lf 97316511015049)) (node (lf 12550856885) (lf 7526974227183351070744) (lf 9224263843047671382058) (lf 12550856885)) (node (lf 14027432137) (lf 7527091329569755938856) (lf 14027432137) (lf 14027432137)) (node (lf 139104396091565) (lf 88519813898248) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 981871590655615114) (lf 3391869) (lf 115458251046926) (lf 981871590655615114)) (node (lf 12416622761) (lf 7896017195049270280216) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 7527172396562072010796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136356019486902) (lf 1125988427059118094) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 161631833489447) (lf 878301994572759086) (lf 9224110709665224228886) (lf 161631833489447)) (node (lf 12819292319) (lf 7527046286976412385308) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 900818889976905780) (lf 6241755165) (lf 6241755165)) (node (lf 14093889002893577470046) (lf 1157536165243994138) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 13758603403) (lf 3309867) (lf 17248878696) (lf 13758603403)) (node (lf 12684992677) (lf 6641584550441164013584) (lf 9076689887159191650340) (lf 12684992677)) (node (lf 120410416439435) (lf 7600896314765679738910) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621357445551554600) (lf 1080973870188331080) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 47832447049751) (lf 3318163) (lf 1062924286098046984) (lf 47832447049751)) (node (lf 12416622757) (lf 7822131139562495524888) (lf 134153707094086) (lf 12416622757)) (node (lf 1744981) (lf 7896107275837910876200) (lf 1744981) (lf 1744981)) (node (lf 131957100691630) (lf 747672307484598280) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 17044242358287) (lf 878296495001272336) (lf 11006148628) (lf 17044242358287)) (node (lf 16845873339) (lf 7527172385566955733016) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 963864886713696300) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 1056788) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727112241189) (lf 918844288233209928) (lf 135249997512726) (lf 57727112241189)) (node (lf 1564861) (lf 819740902544556060) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 1135006070600597556) (lf 8523604059) (lf 8523604059)) (node (lf 3285391) (lf 891802890870751265) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 13355835527) (lf 3211543) (lf 11141390374) (lf 13355835527)) (node (lf 128105521160357) (lf 1135039060579942512) (lf 8560036932408750424090) (lf 128105521160357)) (node (lf 47834058006599) (lf 9298113862040845713436) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056861) (lf 1080963974583681078) (lf 1056861) (lf 1056861))) (node (node (lf 96216999387271) (lf 3440961) (lf 1157559257941311558) (lf 96216999387271)) (node (lf 105015105904783) (lf 7822230214356251344912) (lf 127554489745446) (lf 105015105904783)) (node (lf 52232104534031) (lf 981871588641816606) (lf 52232104534031) (lf 52232104534031)) (node (lf 7181262891) (lf 1080977168723214414) (lf 7181262891) (lf 7181262891))) (node (node (lf 84628054252200188107210772) (lf 3375473) (lf 134149546344456) (lf 84628054252200188107210772)) (node (lf 16577405111) (lf 756688308737998872) (lf 137455463252086) (lf 16577405111)) (node (lf 65426915254343) (lf 963862687690440744) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305913909) (lf 1157562552315494408) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7010483411371519295630) (lf 963877532842246168) (lf 13556596756) (lf 7010483411371519295630)) (node (lf 4094009373) (lf 963853891597418520) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961290) (lf 7822320302841473335342) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 138004481663163) (lf 10066599958) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 92918464454791) (lf 3326235) (lf 11408850977) (lf 92918464454791)) (node (lf 102816082665643) (lf 8855121781696298680336) (lf 8560181047596826542106) (lf 102816082665643)) (node (lf 8486466157489704943750) (lf 7527028273677414498334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1777873) (lf 963872583295090746) (lf 1777873) (lf 1777873))) (node (node (lf 7600842271574514024582) (lf 3195211) (lf 1157562556744679498) (lf 7600842271574514024582)) (node (lf 7583703081) (lf 954842294296150032) (lf 9224434977634488516646) (lf 7583703081)) (node (lf 7583965263) (lf 7822203205952626606120) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314408012) (lf 1117010363788755030) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1270046982769180699) (lf 3424633) (lf 9076473702282449567758) (lf 1270046982769180699)) (node (lf 3825655833) (lf 7822203197156533583896) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 9297942734051098345516) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511223) (lf 17248141326) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3020234789) (lf 954870333990141982) (lf 1126010965704917012) (lf 3020234789)) (node (lf 4228341791) (lf 8855148809891132719132) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 1135002772065714222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 1157562553255018518) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1400971) (lf 3260711) (lf 13288611910) (lf 1400971)) (node (lf 97318390292645) (lf 6641539514444890226704) (lf 108862657576996) (lf 97318390292645)) (node (lf 1044953874766045320) (lf 6862999530218191224862) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1892551) (lf 9150512912042392404040) (lf 1892551) (lf 1892551))) (node (node (lf 7674638256168252850312) (lf 3227987) (lf 1157562559026380908) (lf 7674638256168252850312)) (node (lf 1523894) (lf 9150287705672744402968) (lf 9076707904856236048426) (lf 1523894)) (node (lf 14027399313) (lf 8855256902879259574312) (lf 14027399313) (lf 14027399313)) (node (lf 1135039063399415980) (lf 134151224172660) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1286173) (lf 3506557) (lf 135249460641806) (lf 1286173)) (node (lf 16711622825) (lf 7527091320773662916632) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 900814491930394668) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393833) (lf 141297579147284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005338443943) (lf 981891932828155950) (lf 8560036930209727168534) (lf 127005338443943)) (node (lf 516145) (lf 6862972507520915324956) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 8043699249423435006004) (lf 14832853197) (lf 14832853197)) (node (lf 14093889002893308837950) (lf 1157559254988521498) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13758734481) (lf 3440941) (lf 17248977012) (lf 13758734481)) (node (lf 8707709976289488486564) (lf 9150341744470226436112) (lf 9076707901557701165092) (lf 8707709976289488486564)) (node (lf 8634058124478159274122) (lf 8855274911780210950174) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608430249) (lf 9298113888429124780108) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1252047979033116695) (lf 3473761) (lf 84671522357256) (lf 1252047979033116695)) (node (lf 16443154597) (lf 9150296712871999160344) (lf 129755928952906) (lf 16443154597)) (node (lf 64327403610133) (lf 900812292907139112) (lf 64327403610133) (lf 64327403610133)) (node (lf 128658297176238) (lf 1157518571849728008) (lf 128658297176238) (lf 128658297176238))) (node (node (lf 52228882915343) (lf 918841536031588368) (lf 1125990074983677972) (lf 52228882915343)) (node (lf 12819325083) (lf 9150485864056349065240) (lf 12819325083) (lf 12819325083)) (node (lf 16711885013) (lf 1080958477025542188) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 111061479538708) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112224777) (lf 109964250038344) (lf 9076689879462610255894) (lf 57727112224777)) (node (lf 2105535) (lf 7822257242551085383708) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 9150485880549023481910) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 909817293339967524) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1597579) (lf 3211535) (lf 1044925280483049505) (lf 1597579)) (node (lf 101716168335525) (lf 963883583041880142) (lf 9224434968838395494422) (lf 101716168335525)) (node (lf 1515697) (lf 837755301054070812) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 9150512902146787754038) (lf 14967070879) (lf 14967070879))) (node (node (lf 112161730035850) (lf 3424565) (lf 909835981346619425) (lf 112161730035850)) (node (lf 34637770711055) (lf 7527046280379342618640) (lf 9224434976534976888868) (lf 34637770711055)) (node (lf 12249124504285802504266) (lf 7600959365160463040542) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1117024664621465800) (lf 9150666036628746534988) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 118209782210711) (lf 3195235) (lf 7453232278088559411208) (lf 118209782210711)) (node (lf 31339772698647) (lf 6641584554839210524696) (lf 129756465823826) (lf 31339772698647)) (node (lf 134704738771155) (lf 918826691416653864) (lf 134704738771155) (lf 134704738771155)) (node (lf 13577380161131920359472) (lf 909815644542287880) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 86441664234464075638292494) (lf 878288798956634136) (lf 945847186716147732) (lf 86441664234464075638292494)) (node (lf 16845856923) (lf 918817895323631640) (lf 16845856923) (lf 16845856923)) (node (lf 1794139) (lf 7600869301964008489006) (lf 1794139) (lf 1794139)) (node (lf 69827377979483) (lf 141303082745876) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1122313) (lf 3375385) (lf 1157533967026012198) (lf 1122313)) (node (lf 8560081976655523119240) (lf 6198790635077291409424) (lf 9224137733462011756570) (lf 8560081976655523119240)) (node (lf 179226167328839) (lf 9298140883638609985564) (lf 179226167328839) (lf 179226167328839)) (node (lf 663585) (lf 8855337977568157040698) (lf 663585) (lf 663585))) (node (node (lf 113810124955787) (lf 3162439) (lf 1157562556476244038) (lf 113810124955787)) (node (lf 12819226767) (lf 819734305474789392) (lf 7748524314949199642662) (lf 12819226767)) (node (lf 14027448519) (lf 7379472340983537303592) (lf 14027448519) (lf 14027448519)) (node (lf 2056427) (lf 9298140914424935563348) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007049) (lf 3506545) (lf 9224281838754483224584) (lf 119309428007049)) (node (lf 16577454263) (lf 7600833261072361553944) (lf 9076707920249398837318) (lf 16577454263)) (node (lf 47834326425623) (lf 9298239969427482083368) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675407238955171892) (lf 725164211931660302) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1318945) (lf 878304192388087836) (lf 16509747220) (lf 1318945)) (node (lf 12685107357) (lf 6198817663272125448220) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 9298077843139431333934) (lf 121510733439131) (lf 121510733439131)) (node (lf 138004414546106) (lf 909815645481811990) (lf 138004414546106) (lf 138004414546106)))) (node (node (node (lf 92919001391241) (lf 3490077) (lf 909820594022334506) (lf 92919001391241)) (node (lf 1053937981860438154) (lf 6420169578360718196752) (lf 7305658340891777351716) (lf 1053937981860438154)) (node (lf 99135754527527676485877768) (lf 6862963501421172195358) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9445732885817342951584) (lf 9150666026733141884986) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 10035389081661512728584) (lf 3375437) (lf 1157554860700041298) (lf 10035389081661512728584)) (node (lf 16174686383) (lf 5829873772398985314328) (lf 129753781469226) (lf 16174686383)) (node (lf 7583965257) (lf 7379508369780556333096) (lf 7583965257) (lf 7583965257)) (node (lf 13429788193594314162220) (lf 9298276025712291807322) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 120407194837147) (lf 3187075) (lf 91268994875406) (lf 120407194837147)) (node (lf 3825541145) (lf 783709906502271000) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 7822230229749414133804) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684412239320891446) (lf 909815644944941070) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12080971941) (lf 954870334661230632) (lf 1126029657402867732) (lf 12080971941)) (node (lf 4228243487) (lf 7379454319987958022172) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 7822257255745224917044) (lf 6241869901) (lf 6241869901)) (node (lf 139104664527069) (lf 1157516374034399258) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11476885643) (lf 3457321) (lf 14093533217) (lf 11476885643)) (node (lf 130303739125925) (lf 7822131135164449013776) (lf 134151425392676) (lf 130303739125925)) (node (lf 58829979639883) (lf 6863008537417445982238) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 8855401035659521736776) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3424597) (lf 738665108095533064) (lf 46732801155093)) (node (lf 64325524299813) (lf 6420178589958019465240) (lf 9224317886243199926314) (lf 64325524299813)) (node (lf 185823505580115) (lf 8855274917277769089064) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175161519) (lf 141296371138568) (lf 16175161519) (lf 16175161519))) (node (node (lf 10478164998020239958042) (lf 3441023) (lf 10334978068) (lf 10478164998020239958042)) (node (lf 67623924883483) (lf 9150404799263056248856) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901717) (lf 918828890439909420) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 91270269943828) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1035927981531660455) (lf 981891933230809140) (lf 8707628897198181531670) (lf 1035927981531660455)) (node (lf 1056829) (lf 7379508363183486566428) (lf 1056829) (lf 1056829)) (node (lf 14832803997) (lf 7896161325630509187124) (lf 14832803997) (lf 14832803997)) (node (lf 1056881) (lf 1157516374705487908) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 303125) (lf 3375377) (lf 1157559255659610148) (lf 303125)) (node (lf 128104984289447) (lf 1117009268907638868) (lf 7748371185964799000602) (lf 128104984289447)) (node (lf 2105521) (lf 7822338307344378200092) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 9150548930943806783542) (lf 778333) (lf 778333))) (node (node (lf 43432789811215) (lf 3391803) (lf 945864784204152902) (lf 43432789811215)) (node (lf 11879702699) (lf 6641611572038928285712) (lf 7453250308979743342630) (lf 11879702699)) (node (lf 15906480331) (lf 918821193858514974) (lf 15906480331) (lf 15906480331)) (node (lf 1117024664621220008) (lf 1135019264740130892) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 963870386419859607) (lf 3342691) (lf 8560054936911655288840) (lf 963870386419859607)) (node (lf 65425170161703) (lf 7527028270378879615000) (lf 129757942218856) (lf 65425170161703)) (node (lf 1098999269854716114) (lf 9150512894450206359592) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16175145169) (lf 1157552656710696968) (lf 16175145169) (lf 16175145169))) (node (node (lf 87421577519247) (lf 878300893584719896) (lf 11408850964) (lf 87421577519247)) (node (lf 4094124085) (lf 9150512885654113337368) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 9150404811357684154414) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243630683) (lf 137449758998548) (lf 69827243630683) (lf 69827243630683)))) (node (node (node (lf 2751668233) (lf 3490073) (lf 1157540564095877158) (lf 2751668233)) (node (lf 1400875) (lf 6862873421732043227152) (lf 127553684439066) (lf 1400875)) (node (lf 118210990497927) (lf 1134992876461064220) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 7896134307331279798330) (lf 1827025) (lf 1827025))) (node (node (lf 113811198697607) (lf 3293511) (lf 1062960569982205985) (lf 113811198697607)) (node (lf 3288719401) (lf 7822320286348798918672) (lf 9076689888258703278118) (lf 3288719401)) (node (lf 13893197967) (lf 7895981175048344272936) (lf 13893197967) (lf 13893197967)) (node (lf 16846250155) (lf 9150566962934502342742) (lf 16846250155) (lf 16846250155))) (node (node (lf 7969822190145161576584) (lf 3342709) (lf 738668406630416398) (lf 7969822190145161576584)) (node (lf 135802505322663) (lf 774702707247513624) (lf 9224317903835385970762) (lf 135802505322663)) (node (lf 65426780905495) (lf 1134999473530830888) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 1157515273717448718) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 270353) (lf 878294296917508126) (lf 1044943972181000212) (lf 270353)) (node (lf 16980091061) (lf 6862900449926877265948) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 8855401021365870575662) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019261) (lf 1044923634303172630) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 756688309946753158) (lf 3522847) (lf 1062942981353209898) (lf 756688309946753158)) (node (lf 59926672416811) (lf 7600761199080276983824) (lf 8707610890496253411364) (lf 59926672416811)) (node (lf 128107132035209) (lf 6641611579735509680158) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925315) (lf 1116994970625966138) (lf 1925315) (lf 1925315))) (node (node (lf 9731956873) (lf 3359055) (lf 1157554862176436328) (lf 9731956873)) (node (lf 11879653521) (lf 6641530511643681980440) (lf 7453376411968333201450) (lf 11879653521)) (node (lf 14027448521) (lf 7896017203845363302440) (lf 14027448521) (lf 14027448521)) (node (lf 139104127639757) (lf 1117024657439916144) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 102815008776331) (lf 3277179) (lf 9224137726864941989902) (lf 102815008776331)) (node (lf 12416639145) (lf 7527082313574408159256) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 7527109346167288709164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805189939383) (lf 1157559254183215118) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1324087980348211239) (lf 954870334929666092) (lf 7453223278585886048278) (lf 1324087980348211239)) (node (lf 12819325103) (lf 6641602571436743295004) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 7822320306140008218676) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 17248239642) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11611021451) (lf 3195179) (lf 15570108449) (lf 11611021451)) (node (lf 11879686309) (lf 9150296708473952649232) (lf 7748524313849688014884) (lf 11879686309)) (node (lf 1486246157188972619) (lf 819742002056183838) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 66527500509225) (lf 8855419050058031251528) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 30238650343447) (lf 3359067) (lf 909801896485748744) (lf 30238650343447)) (node (lf 11363716799950966136852) (lf 7379409281792660979736) (lf 115462009143366) (lf 11363716799950966136852)) (node (lf 117661972979906) (lf 7527172394363048755240) (lf 117661972979906) (lf 117661972979906)) (node (lf 15772278959) (lf 738665108095639560) (lf 15772278959) (lf 15772278959))) (node (node (lf 14832607389) (lf 878285499884830736) (lf 1107970178647539732) (lf 14832607389)) (node (lf 94905178124558541550600218) (lf 7600896311467144855576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901657) (lf 8855401020266358947884) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554745) (lf 141298653020180) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1384489) (lf 107214598553654) (lf 115458787917846) (lf 1384489)) (node (lf 401441) (lf 810733703289798684) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 8855419039062914973748) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 11007172644) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 13355786375) (lf 3490065) (lf 765703206922960934) (lf 13355786375)) (node (lf 97318121808009) (lf 1080983770423492698) (lf 7305658335394219212826) (lf 97318121808009)) (node (lf 1663171) (lf 7896134290838605381660) (lf 1663171) (lf 1663171)) (node (lf 778273) (lf 981884782781349942) (lf 778273) (lf 778273))) (node (node (lf 1216014782356914191) (lf 3350935) (lf 1157552660871446598) (lf 1216014782356914191)) (node (lf 105015105904807) (lf 7895990169053459496976) (lf 108862791794726) (lf 105015105904807)) (node (lf 1695823) (lf 8855419026968287068190) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 9298122896727891165262) (lf 7315742763) (lf 7315742763))) (node (node (lf 13745439023113) (lf 3178861) (lf 115457848393736) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 8043537104443686584344) (lf 137454792163436) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 954855488435683368) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1107974028146950152) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 918841536568459288) (lf 1107978974740693012) (lf 122606218076303)) (node (lf 4094074925) (lf 954846692342661144) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 837765196658720814) (lf 50033349713947) (lf 50033349713947)) (node (lf 13946297033705294348346) (lf 1157515274254319638) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 40134926016521) (lf 3244315) (lf 1157559255793827878) (lf 40134926016521)) (node (lf 1342130966160048171) (lf 7822104113566684741648) (lf 137449289236506) (lf 1342130966160048171)) (node (lf 7896134315035445444742) (lf 6715371534432717832222) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810641) (lf 8043744288718243676218) (lf 1810641) (lf 1810641))) (node (node (lf 7600842263877932630150) (lf 3490121) (lf 1157560357721391178) (lf 7600842263877932630150)) (node (lf 3288702993) (lf 918813497277120528) (lf 9076743931454231822374) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 7379481348182792060968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 9298239994716249522262) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 50029859676187) (lf 3342711) (lf 909805195020632078) (lf 50029859676187)) (node (lf 1515577) (lf 7379481339386699038744) (lf 9224435013918372233320) (lf 1515577)) (node (lf 135804250415315) (lf 7600842279266732589100) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908508340) (lf 1157518572252381198) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1319057) (lf 878304192522305566) (lf 1126008766681628692) (lf 1319057)) (node (lf 1564735) (lf 7822131141761518780444) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 9298239972726016966702) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 1107974029086474262) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 900812294652559497) (lf 3162407) (lf 1157562554597195818) (lf 900812294652559497)) (node (lf 90673421238059478307651620) (lf 6198817656675055681552) (lf 8707628904894762926116) (lf 90673421238059478307651620)) (node (lf 1044949476249747592) (lf 7895990176750040891422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257863) (lf 918844283602698312) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 3539279) (lf 1157559260491448428) (lf 114908697059465)) (node (lf 12483739828) (lf 7600761203478323494936) (lf 8560199070791429079082) (lf 12483739828)) (node (lf 16174948557) (lf 7600878305864728363048) (lf 16174948557) (lf 16174948557)) (node (lf 132507057627309) (lf 91270270689318) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 981886983952629915) (lf 3416479) (lf 127552879132686) (lf 981886983952629915)) (node (lf 12416622745) (lf 810731504266543128) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 7600959372857044434988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117028512710705334) (lf 1157562552718147598) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 161631833538599) (lf 900827139535339566) (lf 91269531746326) (lf 161631833538599)) (node (lf 12819226783) (lf 7822194192156302082076) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 7600977391653600460852) (lf 8389369885) (lf 8389369885)) (node (lf 14093889002893577470014) (lf 1157540563290570778) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13758734475) (lf 3326251) (lf 15839010924) (lf 13758734475)) (node (lf 130304812884133) (lf 7379454313390888255504) (lf 9224263839749136498724) (lf 130304812884133)) (node (lf 8043708269824413548682) (lf 7822257243650597011486) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361843598065704) (lf 9298276015816687157320) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1252030385236410391) (lf 3375457) (lf 1125974681820758024) (lf 1252030385236410391)) (node (lf 16443187381) (lf 7895918115857467949080) (lf 137452242026566) (lf 16443187381)) (node (lf 64327403610195) (lf 8043681228427855724584) (lf 64327403610195) (lf 64327403610195)) (node (lf 1080992568866095278) (lf 747686057956655112) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 34636696870935) (lf 878297594512916496) (lf 891802890870751252) (lf 34636696870935)) (node (lf 103916399583387) (lf 7600959361861928157208) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 8855419034664868462636) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 2105364) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57727112241161) (lf 927851487487967304) (lf 137449020801046) (lf 57727112241161)) (node (lf 1564857) (lf 7379535384781250838556) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 8043618185729653817398) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 891802896977936420) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 11208417415) (lf 3227927) (lf 11141128230) (lf 11208417415)) (node (lf 128104447385737) (lf 131954482593904) (lf 8707610884998695272474) (lf 128104447385737)) (node (lf 1468220762757857351) (lf 8043744272225569259548) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761889) (lf 1116992771602710582) (lf 761889) (lf 761889))) (node (node (lf 113809185431687) (lf 3473729) (lf 1107994370789785670) (lf 113809185431687)) (node (lf 12819226795) (lf 7896017190651223769104) (lf 129753513033766) (lf 12819226795)) (node (lf 12322848423588720623686) (lf 9298239963929923944478) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1941739) (lf 1117005965742243918) (lf 1941739) (lf 1941739))) (node (node (lf 84628054252200188107210760) (lf 3408241) (lf 135249057988616) (lf 84628054252200188107210760)) (node (lf 101717107859607) (lf 6420241640352802766872) (lf 7748542346939895201862) (lf 101717107859607)) (node (lf 48934106488855) (lf 8855419032465845207080) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 88520215658510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191075032088930599054) (lf 981891931351760920) (lf 14093533204) (lf 8191075032088930599054)) (node (lf 8389107757) (lf 9298239960631389061144) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 8855337970971087274030) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 138555311341786) (lf 10805755926) (lf 138555311341786) (lf 138555311341786)))) (node (node (node (lf 110510650499207) (lf 3375389) (lf 11409825834) (lf 110510650499207)) (node (lf 96218878664843) (lf 9150269686876188377104) (lf 9224263834251578359834) (lf 96218878664843)) (node (lf 1646665) (lf 7600815249972386922526) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 8855419042361449857082) (lf 2105561) (lf 2105561))) (node (node (lf 1187857) (lf 3244363) (lf 1044950569250865185) (lf 1187857)) (node (lf 7583703057) (lf 8043744265628499492880) (lf 108863060230186) (lf 7583703057)) (node (lf 5436465169) (lf 7895990182247599030312) (lf 5436465169) (lf 5436465169)) (node (lf 13429788193594314407980) (lf 1135024762298269782) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1270064574955225115) (lf 3449251) (lf 6051225688587089690638) (lf 1270064574955225115)) (node (lf 8120639543) (lf 7895990173451506008088) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 783720901618548780) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440148023) (lf 891790796242821134) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1315079681447624741) (lf 963877533244899358) (lf 1126015363751493652) (lf 1315079681447624741)) (node (lf 8523341883) (lf 9150296715071022415900) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 7527091336166825705524) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792886373586534460) (lf 738675003700289562) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1663115) (lf 3309863) (lf 17248600134) (lf 1663115)) (node (lf 11879686315) (lf 6862900443329807499280) (lf 111061680865316) (lf 11879686315)) (node (lf 1663051) (lf 7527082316872943042590) (lf 1663051) (lf 1663051)) (node (lf 1892519) (lf 927851482857455688) (lf 1892519) (lf 1892519))) (node (node (lf 1946361877) (lf 3277139) (lf 1157562559697469558) (lf 1946361877)) (node (lf 1482805) (lf 9297861658262689251352) (lf 9224281857446180896810) (lf 1482805)) (node (lf 16174948497) (lf 9150404808059149271080) (lf 16174948497) (lf 16174948497)) (node (lf 1080994218401956012) (lf 137449759055994) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 33537051025429) (lf 3539325) (lf 137448483930126) (lf 33537051025429)) (node (lf 16711622809) (lf 7600878297068635340824) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 7600977387255553949740) (lf 5973401673) (lf 5973401673)) (node (lf 66528440295513) (lf 90170758299668) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 100616656707719) (lf 900827139937992756) (lf 9076545764274534137878) (lf 100616656707719)) (node (lf 516129) (lf 7600842270470639566876) (lf 516129) (lf 516129)) (node (lf 16980353243) (lf 918833288486420532) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 1157560354500165658) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13758734493) (lf 3457325) (lf 16509747233) (lf 13758734493)) (node (lf 1433647) (lf 756683910691487760) (lf 9224281854147646013476) (lf 1433647)) (node (lf 1679437) (lf 9150422816960100646942) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 8855401037858544992332) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 100615985504407) (lf 3490145) (lf 6272631650169745866760) (lf 100615985504407)) (node (lf 134702591025317) (lf 9297870665461944008728) (lf 134153975529546) (lf 134702591025317)) (node (lf 64327672045589) (lf 7600977385056530694184) (lf 64327672045589) (lf 64327672045589)) (node (lf 1974385) (lf 10805641224) (lf 1974385) (lf 1974385))) (node (node (lf 52231030431771) (lf 963877532305375248) (lf 765703198936973332) (lf 52231030431771)) (node (lf 16845889723) (lf 9298059816646293913624) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 9298276000423524368428) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302006923448) (lf 141300800765972) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 89462576903014139050622984) (lf 954875284275494988) (lf 8560199059796312801302) (lf 89462576903014139050622984)) (node (lf 1548473) (lf 8043618171436002656284) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 900819989488533558) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 1157536165915082788) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 13020250246) (lf 3244303) (lf 1157552658589745188) (lf 13020250246)) (node (lf 92919941079177) (lf 981897981551394894) (lf 90170288537626) (lf 92919941079177)) (node (lf 1515681) (lf 7822320292945868685340) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 954863185017077814) (lf 14967038159) (lf 14967038159))) (node (node (lf 112161730035856) (lf 3359031) (lf 909835987185123398) (lf 112161730035856)) (node (lf 11142112670088899674126) (lf 7822194185559232315408) (lf 9224480012531250675748) (lf 11142112670088899674126)) (node (lf 1495254456089575501) (lf 8043681222930297585694) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 1117024664621465768) (lf 1080976069211586636) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 118209782145159) (lf 3228003) (lf 9224119709167897591816) (lf 118209782145159)) (node (lf 65424767508519) (lf 6715371531134182948888) (lf 134154512400466) (lf 65424767508519)) (node (lf 134705007206611) (lf 7822347321140702724136) (lf 134705007206611) (lf 134705007206611)) (node (lf 111225898279994892218925104) (lf 1157536164036034568) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86441664369572614550798358) (lf 878294296514854936) (lf 1044926379994693652) (lf 86441664369572614550798358)) (node (lf 138001260044443) (lf 7822347312344609701912) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278219) (lf 7822230230848925761582) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979451) (lf 141303619682324) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1677860873) (lf 3408153) (lf 909818389160312865) (lf 1677860873)) (node (lf 8560118005452542083208) (lf 6346364587667236257808) (lf 108861986488346) (lf 8560118005452542083208)) (node (lf 118211393167559) (lf 981870489130188828) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 9150485882748046737466) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113811198697611) (lf 3211591) (lf 945866983227408458) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 7822257235954015617040) (lf 8560181054193896308774) (lf 7010555477762724118670)) (node (lf 14027448463) (lf 7527046293573482151976) (lf 14027448463) (lf 14027448463)) (node (lf 1925323) (lf 1080980467258097748) (lf 1925323) (lf 1925323))) (node (node (lf 828750302635278472) (lf 3539313) (lf 8707908112678497615880) (lf 828750302635278472)) (node (lf 12282290327) (lf 7822194189957278826520) (lf 9224281872839343685702) (lf 12282290327)) (node (lf 65426781003799) (lf 1080956278002286632) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028053) (lf 1157509776159227918) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270367) (lf 900827138327379996) (lf 16778215444) (lf 270367)) (node (lf 16980091067) (lf 6346391615862070296604) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 7822347324439237607470) (lf 122610245066955) (lf 122610245066955)) (node (lf 2072701) (lf 945844442500841494) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110511187435657) (lf 3359007) (lf 1157536166317735978) (lf 110511187435657)) (node (lf 1053944578930204810) (lf 6641530507245635469328) (lf 7453232293481722200100) (lf 1053944578930204810)) (node (lf 12101532535098593320968) (lf 7822194193255813709854) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2900074) (lf 9298239979323086733370) (lf 2900074) (lf 2900074))) (node (node (lf 10035389090458612408334) (lf 3391821) (lf 1108000967859552338) (lf 10035389090458612408334)) (node (lf 11879686313) (lf 6198808653873847435288) (lf 134151828045866) (lf 11879686313)) (node (lf 5436416017) (lf 7527082322370501181480) (lf 5436416017) (lf 5436416017)) (node (lf 139104396091627) (lf 1117012562812010586) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 102814874558603) (lf 3195259) (lf 93468018163726) (lf 102814874558603)) (node (lf 8120639529) (lf 6715425574329711493144) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 810742499382820908) (lf 135804116164759) (lf 135804116164759)) (node (lf 1684415537855774774) (lf 945844441963970574) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12081004709) (lf 981891932425502760) (lf 6272631657866327261206) (lf 12081004709)) (node (lf 8523341871) (lf 7527028272577902870556) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 8043618184630142189620) (lf 8389369947) (lf 8389369947)) (node (lf 139104664527037) (lf 1157518573057687578) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13624369291) (lf 3506473) (lf 14094180434) (lf 13624369291)) (node (lf 12684992683) (lf 7895918111459421437968) (lf 135250937036836) (lf 12684992683)) (node (lf 1486237360290627659) (lf 7896026205547059920926) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642313) (lf 9150548940839411433544) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801187861) (lf 3359063) (lf 747672307484491784) (lf 46732801187861)) (node (lf 64324987297813) (lf 6641539518842936737816) (lf 9224434979833511772202) (lf 64324987297813)) (node (lf 185823505596499) (lf 9150422822457658785832) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175128783) (lf 725162012505718792) (lf 16175128783) (lf 16175128783))) (node (node (lf 10478164998020239958036) (lf 3473791) (lf 891797393312530452) (lf 10478164998020239958036)) (node (lf 11584834534455803985946) (lf 9297978751853001097240) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973385241) (lf 7822347323339725979692) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 91268122460180) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1035923583082487942) (lf 107214464335924) (lf 9224137731262988501014) (lf 1035923583082487942)) (node (lf 466993) (lf 7527082315773431414812) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 8043735278220454035508) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 765702107411333156) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 9597689991) (lf 3408145) (lf 1107975679092113444) (lf 9597689991)) (node (lf 101716168335497) (lf 116561319805012) (lf 8560027925209495666714) (lf 101716168335497)) (node (lf 2105505) (lf 8043699236229295472668) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 9298122883533751631926) (lf 778329) (lf 778329))) (node (node (lf 43433863553039) (lf 3440955) (lf 1157540566243360838) (lf 43433863553039)) (node (lf 97318524477583) (lf 7379481334988652527632) (lf 8707628905994274553894) (lf 97318524477583)) (node (lf 15906513101) (lf 8043708244528061857822) (lf 15906513101) (lf 15906513101)) (node (lf 1925227) (lf 954876379156611150) (lf 1925227) (lf 1925227))) (node (node (lf 963870386017198214) (lf 3178857) (lf 8707628889501600137224) (lf 963870386017198214)) (node (lf 65425170161687) (lf 7600815246673852039192) (lf 135255500439656) (lf 65425170161687)) (node (lf 134154915848402) (lf 927833890671411240) (lf 134154915848402) (lf 134154915848402)) (node (lf 16175145137) (lf 1157554855733985288) (lf 16175145137) (lf 16175145137))) (node (node (lf 105014032031895) (lf 878301993096364056) (lf 891806189405683732) (lf 105014032031895)) (node (lf 4094124077) (lf 9298086838244058185752) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 7822257252446690033710) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243630651) (lf 141304022384660) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 4899282953) (lf 3522841) (lf 1044926379994693665) (lf 4899282953)) (node (lf 32438747504683) (lf 7379382255796850196496) (lf 129752707727386) (lf 32438747504683)) (node (lf 127007083520135) (lf 6346436652957855711262) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105567) (lf 8043708259921224646714) (lf 2105567) (lf 2105567))) (node (node (lf 113811198828687) (lf 3342663) (lf 1062960573539254346) (lf 113811198828687)) (node (lf 3288719377) (lf 7896107262643771342864) (lf 7748542329347709157414) (lf 3288719377)) (node (lf 14966972615) (lf 774711503340535848) (lf 14966972615) (lf 14966972615)) (node (lf 15772246187) (lf 9298140915524447191126) (lf 15772246187) (lf 15772246187))) (node (node (lf 972878685320454280) (lf 3211639) (lf 765690004797292558) (lf 972878685320454280)) (node (lf 135802505322647) (lf 6641611576436974796824) (lf 9224434997425697816650) (lf 135802505322647)) (node (lf 103367511432038939215151174) (lf 6641611587432091074604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 138555110105300) (lf 747686058359308302) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 1319071) (lf 878296495940796446) (lf 1062958370958917652) (lf 1319071)) (node (lf 12684992669) (lf 7379409283991684235292) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 9150548926545760272430) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727731888189) (lf 1157552657650221078) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 900803498022609030) (lf 3178789) (lf 1157554858015686698) (lf 900803498022609030)) (node (lf 59926403964965) (lf 7822122127965194256400) (lf 93469494558756) (lf 59926403964965)) (node (lf 128107668906121) (lf 6862972508620426952734) (lf 128107668906121) (lf 128107668906121)) (node (lf 15705358530) (lf 7822338331533634011208) (lf 15705358530) (lf 15705358530))) (node (node (lf 11879456911) (lf 3408207) (lf 1157559260223012968) (lf 11879456911)) (node (lf 16174686377) (lf 6862891440528599253016) (lf 8707755008982864412714) (lf 16174686377)) (node (lf 16174948559) (lf 810740300359565352) (lf 16174948559) (lf 16174948559)) (node (lf 139104127639725) (lf 1135039055949430896) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 120409073901723) (lf 3309947) (lf 108861181181966) (lf 120409073901723)) (node (lf 12416639129) (lf 7600869289869380583448) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 7822257251347178405932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136356019618006) (lf 1157560353694859278) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1324087980348211239) (lf 981891932693938220) (lf 8560027923010472411158) (lf 1324087980348211239)) (node (lf 12819325087) (lf 6862963500321660567580) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 7896107282434980642868) (lf 6241820701) (lf 6241820701)) (node (lf 9445872510601273245884) (lf 891797393312587802) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13758505099) (lf 3244331) (lf 15570575464) (lf 13758505099)) (node (lf 130304007577765) (lf 6346436645261274316816) (lf 8560181053094384680996) (lf 130304007577765)) (node (lf 120410416455883) (lf 7379535385880762466334) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098120) (lf 9150566955237920948296) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 47830836387863) (lf 3391835) (lf 945830694041583624) (lf 47830836387863)) (node (lf 11363716799950764670996) (lf 7526983234382605828120) (lf 127556637229126) (lf 11363716799950764670996)) (node (lf 119860996235458) (lf 7600959370658021179432) (lf 119860996235458) (lf 119860996235458)) (node (lf 15503843503) (lf 738678858701897736) (lf 15503843503) (lf 15503843503))) (node (node (lf 990895282853224602) (lf 878287698908119056) (lf 747687700647411732) (lf 990895282853224602)) (node (lf 12685107371) (lf 7896044216647034552344) (lf 12685107371) (lf 12685107371)) (node (lf 103972048106303450790821912) (lf 9150548925446248644652) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775456473) (lf 270356) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 26940786663461) (lf 954870335869190202) (lf 127553416003606) (lf 26940786663461)) (node (lf 1056817) (lf 6863008536317934354460) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 9298140896832749518900) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 11006910500) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 10134610055) (lf 3522833) (lf 1157518573862993958) (lf 10134610055)) (node (lf 128104984289445) (lf 1135026965952036954) (lf 7453232287984164061210) (lf 128104984289445)) (node (lf 1728707) (lf 8043708243428550230044) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 9150666024534118629430) (lf 761945) (lf 761945))) (node (node (lf 1216014783430656015) (lf 3375425) (lf 1062958374515998790) (lf 1216014783430656015)) (node (lf 96218744414351) (lf 7379508356586416799760) (lf 111061815083046) (lf 96218744414351)) (node (lf 52232104534087) (lf 9150566932148176764958) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266891) (lf 963883578411368526) (lf 8255266891) (lf 8255266891))) (node (node (lf 48929945346069) (lf 3244397) (lf 127552476479496) (lf 48929945346069)) (node (lf 12416639143) (lf 9150341748868272947224) (lf 135256305746036) (lf 12416639143)) (node (lf 65426915254355) (lf 8855401018067335692328) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727597867093) (lf 1157560353292206088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 105014031999119) (lf 927848735823216664) (lf 1125993373518610452) (lf 105014031999119)) (node (lf 4094074909) (lf 8043744270026546003992) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 7527172397661583638574) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946306040904549089338) (lf 765700457405693974) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 1157560355305472038) (lf 40134926082057)) (node (lf 1342130966965354539) (lf 7895891089861657165840) (lf 7453376403172240179226) (lf 1342130966965354539)) (node (lf 8486430125394151096454) (lf 6862945487022662680606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105565) (lf 8855401027962940342330) (lf 2105565) (lf 2105565))) (node (node (lf 7600842271574581174410) (lf 3539273) (lf 1126010965704917025) (lf 7600842271574581174410)) (node (lf 7583703085) (lf 7896134284241535614992) (lf 9224317884044176670758) (lf 7583703085)) (node (lf 5436465229) (lf 7527055300772736909352) (lf 5436465229) (lf 5436465229)) (node (lf 62129722466349) (lf 1080981566769725526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 50031738724379) (lf 3375481) (lf 6272568603073497448462) (lf 50031738724379)) (node (lf 3825655861) (lf 7527055291976643887128) (lf 9224471044914414518380) (lf 3825655861)) (node (lf 119311441748119) (lf 7822203208151649861676) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 9529729038) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 900827138461597726) (lf 1044946171204288532) (lf 1351717)) (node (lf 4228341815) (lf 7895918118056491204636) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 1080959576537169966) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 1157560354231730198) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1171595) (lf 3211559) (lf 13288128545) (lf 1171595)) (node (lf 11068532865974057410602) (lf 6346391609265000529936) (lf 9076563786369625047076) (lf 11068532865974057410602)) (node (lf 1044953874296258696) (lf 8043564129339985739806) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257831) (lf 7896134315027861192776) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879456905) (lf 3162451) (lf 1157560360003092588) (lf 11879456905)) (node (lf 1491124) (lf 7895909108658213191704) (lf 8707773023381373927466) (lf 1491124)) (node (lf 14027432081) (lf 7822239234749645635624) (lf 14027432081) (lf 14027432081)) (node (lf 139104127393965) (lf 2105377) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 981886983818403978) (lf 3441021) (lf 129751902421006) (lf 981886983818403978)) (node (lf 16711622837) (lf 6863008534118911098904) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 7822320301741961707564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805122822326) (lf 88520752545812) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100617059377319) (lf 954870335063883822) (lf 7305658333195195957270) (lf 100617059377319)) (node (lf 860289795624386718) (lf 8043555121041219354652) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105181121517887267174711324) (lf 7822338320538517733428) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 115457138711704186634616894) (lf 1157552657918656538) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11611119761) (lf 3375405) (lf 17248911468) (lf 11611119761)) (node (lf 15906218149) (lf 7822176171160722800656) (lf 7748542328248197529636) (lf 15906218149)) (node (lf 8634004080183119200394) (lf 7896044219945569435678) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 1117002667207360584) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1252047977422454807) (lf 3408225) (lf 82472499068936) (lf 1252047977422454807)) (node (lf 12685058213) (lf 8043492068447412797464) (lf 115462277578826) (lf 12685058213)) (node (lf 64327672045651) (lf 9150485872852442087464) (lf 64327672045651) (lf 64327672045651)) (node (lf 131957100495022) (lf 1157516372826439688) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 52228882915351) (lf 878304191582781456) (lf 909817289648668692) (lf 52228882915351)) (node (lf 138001394393243) (lf 7822320290746845429784) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 9298140892434703007788) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 108862456250388) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57727649128485) (lf 954873085252239432) (lf 7453376400973216923670) (lf 57727649128485)) (node (lf 1564849) (lf 7527109337371195686940) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 7822320307239519846454) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 1157533966891794468) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 13355901063) (lf 3277079) (lf 17248337958) (lf 13355901063)) (node (lf 128105521160329) (lf 138551552360572) (lf 9224119719063502241818) (lf 128105521160329)) (node (lf 1468220762757857351) (lf 8855401011470265925660) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 1135007170112225334) (lf 729169) (lf 729169))) (node (node (lf 96217938927759) (lf 3506497) (lf 1157560357452955718) (lf 96217938927759)) (node (lf 11745452175) (lf 810727106220032016) (lf 134151559610406) (lf 11745452175)) (node (lf 12322848423588720623630) (lf 1080950780444147742) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16846266603) (lf 1135020364251758670) (lf 16846266603) (lf 16846266603))) (node (node (lf 84628054252200188107194376) (lf 3441009) (lf 137448081276936) (lf 84628054252200188107194376)) (node (lf 135802102669479) (lf 6641602569237720039448) (lf 8560199086184591867974) (lf 135802102669479)) (node (lf 65427317907539) (lf 9150566937645734903848) (lf 65427317907539) (lf 65427317907539)) (node (lf 1675407239156768852) (lf 141296773791758) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 8191210140627843104918) (lf 1135014318682636312) (lf 15570108436) (lf 8191210140627843104918)) (node (lf 8389107741) (lf 1080947481909264408) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 9150485876150976970798) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 138555311341754) (lf 10067386390) (lf 138555311341754) (lf 138555311341754)))) (node (node (node (lf 92919001325703) (lf 3391773) (lf 17248370730) (lf 92919001325703)) (node (lf 129205167038635) (lf 9297843639466133225488) (lf 9224434971037418749978) (lf 129205167038635)) (node (lf 57729796874311) (lf 7895963155152276619294) (lf 57729796874311) (lf 57729796874311)) (node (lf 1777825) (lf 9150566947541339553850) (lf 1777825) (lf 1777825))) (node (node (lf 26939175854089) (lf 3260747) (lf 1044950573076250706) (lf 26939175854089)) (node (lf 11879702701) (lf 9298239956233342550032) (lf 111062083518506) (lf 11879702701)) (node (lf 5436448841) (lf 8855220874082240544808) (lf 5436448841) (lf 5436448841)) (node (lf 13429734148749316948012) (lf 9150666044325327929434) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1270064576834289691) (lf 3473785) (lf 84671925010446) (lf 1270064576834289691)) (node (lf 3825639465) (lf 8043564126041450856472) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068499) (lf 7379508371979579588652) (lf 135804653068499) (lf 135804653068499)) (node (lf 69826975031351) (lf 891801246435426318) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413531813) (lf 981891931754414110) (lf 1062977062656868372) (lf 99517413531813)) (node (lf 4228309039) (lf 9297870667660967264284) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 819754096684089396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 738678859909857306) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10403045515) (lf 3326247) (lf 13556596769) (lf 10403045515)) (node (lf 130304007577771) (lf 7379409277394614468624) (lf 115459727441956) (lf 130304007577771)) (node (lf 50033081294923) (lf 7600869293167915466782) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 7896161336625625464904) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 3293523) (lf 639585915219591176) (lf 29139004497941)) (node (lf 31339638464533) (lf 702645113209454616) (lf 8560235099588448108586) (lf 31339638464533)) (node (lf 1728595) (lf 819747499614322728) (lf 1728595) (lf 1728595)) (node (lf 1135037413930401964) (lf 725157614459142152) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 51129237069845) (lf 3359103) (lf 9224434964440348983310) (lf 51129237069845)) (node (lf 1531963) (lf 7822239225953552613400) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 7822338316140471222316) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295481) (lf 90168610816020) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127004935774343) (lf 918841538447507508) (lf 93468555034646) (lf 127004935774343)) (node (lf 499769) (lf 7822203199355556839452) (lf 499769) (lf 499769)) (node (lf 14832853149) (lf 7822347327737772490804) (lf 14832853149) (lf 14832853149)) (node (lf 1056895) (lf 1157562553523453978) (lf 1056895) (lf 1056895)))) (node (node (node (lf 94568470151306) (lf 3506477) (lf 16510099574) (lf 94568470151306)) (node (lf 26941189349391) (lf 6420241635954756255760) (lf 9076743930354720194596) (lf 26941189349391)) (node (lf 59928820162635) (lf 9297996769550045495326) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803241) (lf 8855419052257054507084) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 100615582834823) (lf 3514795) (lf 90169080578056) (lf 100615582834823)) (node (lf 134702859460773) (lf 711652312464211992) (lf 135253487173706) (lf 134702859460773)) (node (lf 12544200349672429731860) (lf 7822338313941447966760) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129722695761) (lf 17248092168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 34636696838159) (lf 981891930814890000) (lf 11140382740) (lf 34636696838159)) (node (lf 138001528610971) (lf 900803496814116888) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 1135001672554086444) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 115459526115348) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 89464347826477860678582280) (lf 963882483530252364) (lf 9002920917566147346454) (lf 89464347826477860678582280)) (node (lf 1548465) (lf 8855274910680699322396) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 918834387998048310) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 945846087204503585) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p38976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc2469252a8031f843f286bca7e704fc41b87f3117e11b29e3c0f5103e1fcc42d81d2919b255448e481980120c449f888971132200c3fc888b11ce257c41f81670c1a185c2e485cf0ba617543ed88cd084220641b4813f10664f1c41a48198d224fcc2978818a7e713943c988db119f24c44a548cd914a229c3f687ef122a20cc09f93f306d1166e34893ff093a233446788030ff223d447786270a32166a9ffc5250a3a166c9fec62711da258447a53f7a7ee02029fdc5f70932147431388f70ff2231c24186c2a7f34df441953f788fa1b0a9fac05b04c601fa9e3c7ef0fe2206c46d93c701ed206636180f7122a251440c53f38d221b0a9f8c30506160fc29f6c961119921ae0b9886b06be4fb29f7c6590c9d4fb60148027050607349f5c30305b54f9e4a28914a7cb0bec16a537f85064dfc11a486b90d600a4141937f046121ae014802702e60a0c0e6830b060a0c0c0ad80bf035a0024005824b07364f940b3883f10861fe43fe889910fa0fc412c86950fca1f8405e808708fa0b6c1af8f4910d61fb448a86baa7cb05cc013802905060734182830b0736002c0d680bf0c360fc444c87f910f2096434a93e3a74607429e5c9050c8d1d5632c8754a78f139429753b5903e1fcc42d81d0a6b7220c44287f90ff6226442083f1269f186c0b341cd839a03d47e3c85b1b4b246440f4ce58fce34e46d24ce18b2e4f0a3fac7eb0fd2339c670866719c9029e0e487eb0fce18dc317840d07f61a943ce879f07061fd437886f3054e029c05684ad0b6e3f0620b80069df74f2c21048bd91e622b23fac6a50fce1e7c1c1835f0ca222f47e38fd71df61fd40f681f31f824e5c0e14ffd920e1fc49ad4efb8fce1e7c1c18fc70fd61a6c34a8fd3274a3f623fac659117a3f749f186a50fce1e743f587f51fa616b47ea85231ffa21b43f78857114e074477d84249ffb196445e8fdd0d4a1f9c3ce87f51fa616b47ea93e30a461e7c1c18fc706be16143f58f491e4e12b437b827d03a21fde42f84e70fee23827a4c28304711fd645e86a50fce1e7c1c18fc706be1e742c287eb0fea4f1a45ec659117a42023fac7eb10da21cc3f787f510ae23040e8846d1df709f424a86f6917b1a943f38f490f3e0d7c3f588bd0dee09f477d8ffd10de1fc49f34ffd8fd61f9c11c82310d361a5412586db21613bee35287e70f3e0e0c1fd81c9081a1fac45e86f7054e1e742c2835f0ca24f8c7a4934f0cb619643258f6d1df61d6c828938d27693bee02b936b03921fa431e862f08120fec7cc83330aaa0c442968e0c917b1a943f3879d0b0a1e7c1af83830ca24f8c7a4862f269e196c3258641092a12d445e90471ffa22ec3f788a70842110c9b38efa9ffb1fac3f3846d08ce1a4c23e86d9209d22f67a4862f0cb6190425a84950d4a1f9c3ce85850f3e0d7c328864b0392103420493e70fe221bc45e93e5046e3ff4125805703864fa6003800f04514f967a493e49ffb1fac3f3823708da092c7fe86db049e42c29f3c9070c8e4f9634d9062a69f1fac855904b0d364d3c9e3c23904fa1bdc24a938a9e934f8c328865b0cb21a943f3879f07060d7c3ce858503921fac31e862f081a0fec2d6854d1e924f9484085232786139c24a88d911b61bdc3f787f1054e215c453883503aa0744211830306224f149e38faea78b1fac3f493c490eb1fdc43a53e58fd609f437b8495095a4f0c82982831e9d3d2635287e70f3a16b43cf838306be1fac82493e504fa0a0c37b84ad1e914f9682487eb0fce4f9434a93a521894f969ac9048a7c71a943f3879f0706196c821835f0f3a16143f593e326b21a6c34a9089274a42629f1c65b0fd609f414186f71e821254256908927c31a6c9c553df88da4f769c38238a7b74dd421053d98fee217a9ebc85f084a4f563fb88aea7a7252440253d183da07cc0e19010a77312649dc53cf8fd61fa43428687087a07b421093cd83a24f2e45688f310b94f263288684a78f005c09f81710221385e3f587e90cd619b470b53c58cd619b475953c38a464f0621293bf89ce4ef645393bb929223629dcc69327154ede49888bc90a71fdc42953b5801a3fa29d3c7eb0fce4e9a9d9c51509cd4ec622c93af8022001a46fc8f311bd24264848646a75b1c749d5c64709ca242648493a9923223729d3c2650db54e9624686d8a747191c42b894912094e8628a874ea73f07cc0e9539d9212191a427c945109d4e6e3499380a6974d2c45e5399807a036a9cbc24b272b4d3c11b5393819a003c9c8c057016936e639f8db8a71f1cfc74ec73d1d394dee02b937aa71b1fa43f382fb0e614e2e9bc846ca6df4e142364d398fd61f9c9b78d38a713105c327538790e64e1647988c0a7073ff40f990aaa7034de4235537f90da4df63f7885703a14dee00d8006a6f34d5445e5377884a4dd69ae88baa6e71fa42a1874ea6e3015c06680b4a6df1fac3f386b70d7236d269ccd3b0d6634e29b6c31103a54dae00b8006a6d319349b3c05726cb003c003536380ae001a9b0c647084a4d7e482935d9292229a9adc86f046d4d66323934d04714d5e498886ea6934d2411c53558fe24d4e4838646a6a31fdc486534f8c8e4d36437934b9262241a9a4c1d5268f21b49a2c94910ad4d0e3f582990de54d0636d9032a67f19843a8533d898a0aec3358704a677190431e842708a1) (ReplayFast.packedGroup 6 0x19743274465a7f604dc0b980270012201418180f5103620743f787f110da201c04c846504724632402d3fb0b2a3fec0028001026e16140e6815b02e604c40758027017a0224004800b05b60b5c4a78805010e11f47bf91710d3608e44a3886d092a12643f7881b01ee1454278924927e249b27bfc00905ae0bcc16d83a103864b3c34d823910da1fbc40d80f70a2a13c48de91851efe3e04641541984061042967c2d705e60b6c1d0917d1ed63db48cb8c8384064b3a402c0050b0a00ac01380290012002c012824b00ea4efc641845f013220143f7886d282b08c48b84c8398762bbc6418353280b06cca01c58102594efe17993bf037e13bc2788ae10ae24ffe0d9812ca7f73fec9fcc05d27ed49e634a9278a7ef00248cd53f18cc610ea7fdc5c9026e07340ad8173004e03040d680bd0012002c03f824b0c2608c443687ef100a206c04c80f701ea0c0c7fd8413082a105c9a7859527771264976534fa69e49727fdc5150be212542c2800727763fec2ca849909e20b6c16b93bf2492008493653bf874609b417991bd1efe3e0496753bb88f61aac8d34ffb9ff64d3e16d934f05ad3fee9238ffb00424ffc935534f874609b417991bb1efa3dec967c37d0821253e0d783cf0335251e04c8469100a252445d49158c96198432f8023000d239e9dd8856918b4edc46d48a5827e1e5441c88f3129d21ae29293bf084520c632d864e8fdb1abc32747db88da4fcc45d835f0fde0b6c40d830301e91b16354864e8b370e7ca0645218d524fba254c8591262201a185c27d25050c16353841527dd0a1620a86af08f50736014802702e612a4435815b026203ac01580bf018206b405e80890012002c0e6827d050a023c185859b060a2294290846d08ce1a4c23e85d3090e021c04088c51192016c40187fd12be210c0b383e507220e7c3ea813f10661fbc40d80f506060b6c36292e704ee4962362c37d0f322e8c65081b303350c16004869727e611b41c888bb117e1fbc3f9881b129a03dc07a8305269e5034401879312be1f7c2fc87da8a4300a401384a902b600ac0d680bd0012229423684670d2611f42e984870102231c464800500b61fe43fe88f7123a210c0b383e507221c0c09f883110661fb43f7890f103619cc07b80f50a2a0c0c36285198a42146431348a5801222ec45f87ef0fe6206c41b93f08b3700242c285950b32166c02d918c8b3700a401384a9039203ac05e800b004a01fc2cd8612903319643ab459b84c64a0c9409287082e001c2cd80228c2700248c6459b8a8613c2185c27d02b6002400594030616166c34893f900fe0204125847d0c2610848c6826324ce496c92e865f08261b06353864e8c27002445288a711561fb43f787f3122a20cc40f813f01ea0e441828819281a1f94360459b82b6002c9fb84210b36184c03f8081128e098c967847111ce09224a3d2bd0826196c4a3847108de1bea9fbc009114e22ac3f787f31066207c9f8c13f01ea0e441b4934f278f258444544a986224f1a185c5850392056c0758009001600949fc807f0616106401184a904c6001c20a925c895312a49dac415257d12a69fc8006861701fc185826322ea104c8bb86af09510c2e95e8413257e0c2c353847a8c27166c03f861304c64b3c357925b25bf104c254c4a908f54b3e93e92838d520e0c12446138b364af4209865b128e12a430949478a5e4b722cdc00500b6017496692dd0cb614be352864e861712a495f41cd90d6056c0b98027005203040d680bd0012002c4a385c906160f940e681d110b2216c3f887f3100e207c04c80f70be211942cd9402839b00a40b994190052009c0b981cd06220c0c435815b017a0024005852f280612640e8885b0fe6207c07b85152506016c96f92bca50701fc967826304d649c494192e38cbe1d5a967d2cf25bf196c3ab92c8a59f494413b92ce8a5f00a429789150fda506a473c38324d114be185839f07ca251c0058009035a02fc4358029004e05cc0e694050a5e117c36146c589e24b7c97186510ead14be2e4800b001206b405f8029004e0734a02831102b6074424a8027018206b405e885b0fe6207c07b851527f614bc9fb461388f61aac965452f8002001402d805d25b64b3432f843a8617251c2e4800b001206b405f886b0052009c0b981cd280a0c2c182815b018202f4a06934f02ce200c41f884311ce1fe43fe889911924fc43f2852f03a2215442c87ed0fe224544038099282a119436294028a5f00a40b994190fca18843098029004e05cc0e68311018202f4004800b282a506c3f689150d82500c29793b501ed14be24c85950a5d506e42a81d0a82b117c2414947835a02fc4358029004e05cc0e680bd282a251ca0cc099282f201c3f8885903a15056185815b0012002c0e888570fde20cc09f8391269e200c44583690d221a5ca01d3f900fe0204a01826304d6498a9fcc05b00ba46424a3c02902e6251c1c893f8a827104c219537d8d4a1bc24a3c86b005205cc9fc8009035a02fc0148027039a4d3c401895f11160c14185940d06d20734185831128221e4c9be8946a8231f7c2fe87daa7f34fe409f540f8fbe1f6a9a7c83d112e4d3aa06c7e10baa0fc40b388992817255441f54098fca1c14a03c3f11242248c44e54058736094c43c887d0ff21ff444c8843269f4d3c9f85403a58a)) (q (ReplayFast.packedGroup 6 0x189c295876282b705cc09880eb004e00a405f81ad0112002400584650f02056c19a83f507fa4a346198ae106a60d345738ae9072e4fc480a8389045a0ba4442935b0ff60efc43d8ae504a608ec5714c3387fa0fd419a835506b20d3c9fc8c37186a30cc1c48397045a0ba4442935b0ff60efc43d8c3104a608ec6174f5f8afe1df241ac2f7038d166e09f88db039b24c441a415b804a009c07591bd02e600ac0058009035a0304014846528362bb457081cd017e3db41da83f307ee50bc0ad822104563d7c18086650d061c541908afb15d20cf4a15859b15e61cb457e415b817a06b40b980eb237a506c5708aed07f60fdc1f9815b037e021c57192cf07362bcc2e78167107e210c3fc87fd123a21f412c82fb15fe50a43ef86650d021c1457c542f804a002c00481ad017e009c0148ae100562bb41fd83f707e60ed43c08ae7072e50bc115868315f60d0c2cd935b05e22bf438a871b0f96178c579542f804e2b9c1cb83b502b602fc0d680bd0012002c9fa918d06ca2bac1e58ae9066e4efaa15c5650b9e140c47188e50ff21fec49c88410ece0f7c0b34f6d804a009c8de802902b602f4004800b1eda50ac8b9542d9fe23fb4208542b95c2056c9fa82f728553db6013802915c202f4004800b22e64fd40e382c704e63db2a15c78102620e247b68aeb04060d948be4f6d8f0204c47b6838906ca2baaa14c6b109a63e043898af90d6a2bf214ac2950491509e34f86dea84b0df4a11c32105b5049e0758126a8431a0c3bf541f8d3e1b72a0ec3a305b1506e075934ea7e30e5c9f852cf89a615e4967917ea83306cc9ff863d082150560b382f11082500e49e8884a7f70d648bd53218d5a193a8dec131011206bc0cd8131237a04dc99053f987220cd41aa8359069e30cc61a93f1876e4efe9ad82e8a70f195c327535187520b1c208534f8366049a990c3f9011206741ea862b0c0a182c9ff8b3f011e2e2a967c20908b54a360d7819aa4831a7c32751bd87f202240ce83cf07aa18ac30593ff230b2db40478b32a2f730e48b7c5810251405661b835915d53fa642283f10ffe227a7b4cf651ed210427c0c5e70f9d320e58c940519f126b680a90170821201601080068fe73144a028ae488cb07340ad80bd0012002c232805b00fe098c8bd916f05324a0a3edc837123221c2232c465039a056c0b98027011200244028f810fe6023c4d687da8fe704c40758027005202f4004800b0fe60c0c07a881b0fde20cc43688bb027e0d7c16c91850696092c1d48c830d3608d2641d2411fce3fa4190819b190610423f9c0bd00120b6c1af813f106e1fcc43888bf230a0d7c004800b049650527c0c80508ca07340ad8173004e02f404480091f02023c8de830301ea206c3f788bb08ce11b423e808704ee464a8dec00905b60d7c4d693f29f0303ac01380bd00123e0418180f510361fbc419886d117604fc1af82d906960bdc8c2824b04ee09b48c98235259e45f27c0c131005202f400482db05ae0d7c4a782f3027e20dc3f98871117e3e048c2c08708fa26b42354f8187420d7c125826d037e08c461883cd1ed930f641193510c8d20160058805187a01747bfc00922ed320e15f82c7186130f64028465039a056c0b9813101d6009c01480bd0112002c03f80810496493c92e8fed24861054246800724c61a546418235011e46f419081dd033631042378c3c990721b443887ef0fe6206c41b80f5027e207e181835f05b5201623281cd02b605cc04493f9026203ac0158027005202f4004802500fe09cc1368f7f060603d440d87ef106604fc1af82d906963dd48bf8f711f011196402859508ca023c09b8585039a056c0b981310112320c000881f011e09f401380bd0012002c8b8869b251a0c0c07a881b0fde21b445d9184a51b4a348b7481f82e6056c09b8465011e201401380bd0012207c18180f510361fbc43688bb231a1a6c8c2d18508d2092c96fc47d010d464e34d869323254b3e1908f6d9ed63db420851858d3608da40fc089026205cc0ad81cd0b0a04dc232808f100a16546418005000209f40758027005202f40048025103e021c23e918522fa4b3c0f1518584fa1a6c23488bb0fde206c07b851509e24614946c65d03d5320e05e8009001601fc040824b08fa320c8b88ffb8d3611a47bed387046d320e05e808108fa01fc075802700520024012881f060603d440d87ef117611a44d6c69b2319207e16d82d7129e06fc4d693be900b119413e8137039a05cc004800b1ff60004002805d100a207c923894724f9207e40f81c703860d2c17b91831efa3dec1909418903f0b6c16b83a105e6460c8dd8f7d1ef6320c0f14805811e00ac01380090016092c9a7830301ea206c40f87ef0fe621b4455928d248e494c11b868f10094a36125827304ee09b494682370d1e1a5421093212562198c327528da51a411482383171f013fee2328137039a056c0b98027017a002c03f808104963fec8de830301ea206c3f7886d249e497411b848d0d2a498a8dec27d05b60e8c92e9243091a09ec163865d03c93fee0ad80bd00fe092c232808f026e16140b9813101d600ac01380290112002401282771efe0c0c07a881b103e1fbc3f9886d1156463411b868f0d2a108497d92df25e13e0619084109eff0b6c16b894f037e0bcc61c8ae11ee2500a4a3c6a5100b) (q (ReplayFast.packedGroup 6 0x20fc3fc889907e20cdc1a1935b28ce1a0c3be832d0451321609d8c5180124592598c28303a12c66574808b16611c7617b8410885f09cc208421181d600949a7416382c6023c0468c5082c732140458d98828304ec075802b004e00a405f80c1035a0224004800b004a06bc38e8cb3066a0fd494681a30bda1814304860b02c6050c0a0821116362c545898b090fbe0ef43c8842f06a20d2c58b8b050e720e34476c7d70a3350fc1f8442f96361f7c5898b070e7e0edc582835728d508463168409080a0fd40d6808906a60d341ad941b1742084428c842f000d1466316862b0826114a217c1d900460a9c21786a9048e1bc4340871304ca0892108c1ad237a4d6c1db918482c703ac04481af07ea068c30486050c5217b420483fd035a08445638b1b162a2c4c3ef85c909fe058c588883d107e200c3fc88ed11ee189c28c855f0b3a2c5c3c0878528aa2c62108c0eb011206bc1fa81a30c161814316862b251a101419a81ad017a0d4c1a693bf0422264ca0d814d00fe1404003421180b210141fa815700fe140411d82a70422518a9dfc1ad27e23db48de935b072e0f0c9df4cb3996651be1e983cf05b551b60df822aa8d71d4c8d24915922a1d428bcd179037e020aa34c16b0c89519e5c6808f1681506ea0d8b7ea8cb11bc040545d882610ac003542f896a1a9c379537d899a116421481eb045132ce38e81af01d600ac013802901120024012928d034618ac316862f0c0a18243058cb30282050c16c83ab082250bc5858b1b162a2c3c5848791011e2c0c1628453234e196c9be542f875610440758089059e0b04a1782db28ba518419981dd041a518e003841308b1518648a874ea8bb1a0c22c877d0cbe1be2659c0eb011206bc0d186090c0a18bc31485ed0e3a04ec0138029018206b40048cb328ba2b1c58d8b1516261f7c2e484ff02c62c4441e883f10061fe447688f70c4e14642af859d162e1e043c887850e562c2458c83a10f95517665980eb011206bc0d1862f251a02f49a8943b80b201fa659c0eb011206bc0d186090c0a17b438e813b004e00a406081ad001250ec5d08cb3160a2b1c58b8b1516260e5ca2e4ba18fbe1f8c5d0545d8b9205842af881a9fd320044804cb3817a0224075928d035e068c3178cb30c0a3fa2a1dc0eb011206bc0d186090c0a18bc31485ed035a50ec5828ac716362c54589839702c21f7c2e4883d107e13fc40187f9162223b447b85190b3a1e043c8878516122c641d394558e4e1f2aa1dc089035e068c302862f251a02f46598fe8a8371f7c9fdcb5916960edc5b54fe980b2055a659c1af029a01fc16383a308211c760d780eb0112009438e83f5034618ac09448cb8ff624ea419c1631037189c41f895511ed1fbe66f83c719651c760d7812689ff170c27f43e59fd205820cdc89902b7255443c413b81d600ac0138029017e03040d680890012002c098817302b6066c1fa83fd080e4a341f28ac515c20d4c1a6835b15ce2ba457d87e3076e04ec41987ef103603dc0b7852b8b82177c2f28af715e613fe2f784fe876f0edc29545018476076415343e5880e03ac01293fa861f1f8c17888830ff2226449c83f1061e1d8a0cdc15b02e604c40158027005202fc060800900160094a0d819b158a2b8457681b128760fcc1fb83fb07ca05bc2f285e90bd62bcc5778afd22e606fc571839d0b96515457c84d90d021c4c35888ca87cb50ec1f98173004e009400481ad018202fc098815b2836066c56281b115ce05bc2e085df0bca17a42f58af707ca2bca241d45515dd0f965778afd07ca1f8438e945d0f161ee44ab89590ff61ff447288c90a02165424144ff8ab6138431384ff28bf23dc471c95511c551761da8aeb02760f2c4198ae915fe1fbc19b87df10360fc407b889f0ab617e447ec7ff11fa189aa2cc3cd28b22baa1f2c5cb28760ed40cd8025035a0304013817302b6506c1f2838d15d604ec1e5883315d22bfc3f7881b01ee156c2fc873f28b7189c47a880312be503aa2cc3b507a22ba457f94578fbe14aaa1dc173004e009400580c1017e00a4098815b2836066c56281b115c250ec1d5816f0bd217aca168aef15fa2b8ca22c39d288951562e586b71195514e2668073000e10aca27820d08a9514631584b4a89f10ac01154498fce1fa43f58afd15f62be42e6839d0e2e159435a850304b2239449e887aa85b0eac16381bf285950ee012800b001206b406080bf0052009c098817302b6506c0cd8ae1158a2b9ca1d9449289b0ebca25c1c722e551260d8816f082217a42f582c715de2bf457183992889511e2ac85730afe15e457a8afb15e60d0c38d85cd08c951162e886b911970964243887f11fe232aa21c3370e7e51061f8940f287f225ca1ec96112bd50ee004800b0fba1f9c3f48aff15fa2bec1cc871906860bc444187f911320fc41de83c3027603d4a1cc833286f252440d54358fba1f9c3f48aff15fa2bec1e3943387320d0ca18c7191865066e01280270262056ca0d80eb011206bc0cd819d07aa0fcc314860b02de3db2a17cb35011e2dd2a15c73b0e7e2e62a14d2810b2a49f2295c38d066e0fc429582e8a7f3255444153f1968a023c5c8535b9662023c5ae52cf8452008422c51bd965e023c5a74f6d9596023c56a4c3385e20fc4295c88312aa2262232c7e30a06238c3fc88f71272) (ReplayFast.packedGroup 6 0x76c3ab42ef930a06b405e80891082207431586330c7a15cc2bf857915ea2bec57987e309fe2bdc1778483110b23b40a4847307c9120e57d8af515d21cf444242ef95e626141d581b108224d441678ae315f246140a5814915d60bbc1c78482a30b0f9402e9453010522163a983d7029648ca40ec4cd130a20cc57a881d110a2bec3f18b6715e613fc57b87f107f65124a168ae296cf0eac0d885e502de0164476d45d000e07740114885899a1fa4a10872b0fe21ca45798af715fa1f8427f481d95d220cc57a94710fe72bec39e946a8fe306c45b3452b804a002c00480c1017e009c015814102c2049c0d680890a5605fc0c0808d0fe20b043f985590c7a15cc2bf857911da32cc40e940505b1207616081b1103a2d845cc8b93066e1f8c38d83b7061e2dbc1c58884903b0b040d880f316ca2d7c3f18343103a1c6c27f841108ca2d8c2e58f6d16b532ce4cb8b89190a4612476c98d25c51fce16080eb26b61fcc26688ed166632cc1e881d7190a0ccc00294609667181c2138b33082e153a659c1b119662d845cc87e3076e2dbc1d283cd08221d4c5cd873b1f1532ce0798b65103a32cc5b487530e723e2a659c1b108220f345b48b570e72157c5b18b678bbe32ca40ec3430fc60e2c1d983f116ce226438c87f911060bc23f9c2c10362265c6428b5d066e50c43f98b8d0fc60edc5b683a508221f9c40e8b8ea8630f345c8945716d94d6e075898d169e2ccc971cb5301e62d1c642c3d128692cce2668607084e155422c8653165f1bb432748ed899a0b043f486830fe620cc3be845907a24b8a3f8c08b01d606b40448841165e1fc42ac85730afe15e459e8b4116761f8c1a1871b09fe119459f85cb166e201e03982ee8fe31334045818102fe06b4a388b410fc60d0c4198b3d01e62c6440387f10fce2d0c40ec39928611fc60d887f10c89201e2ef85e5167e13fc59d47f186861f8c3018b3f168a1ce42af8b33280a0b1c6428b1c8abf0d0c3f188ec8a5700940058009018202fc013802b0282058409381ad01122614573852b04fa0b04a2c943515d2157c3f98afa8abf05840d88141004e02fc0d6800900161f8c1a183b726b62bac04c83a5100e10443f887e7103a2bf407b83990e32157c18754358582075c153822928231944362535b86861f8c0d883b715d60e9420887e715fe2bf41e1873b07321464a0847f383621fa4341841104560ebc0e3452b95ce06c407581ad011221043f9852b0ab218cc2b9857f0af2511c57a8afb15e62bf43f183430e3613fc1d9846515ee05bc2e5814905de2bba295cae7286a13340d8883315ea14aca388afb0fc64d6aa38c4cd0d06116a9bec7d70f72257c4b089508a5720cc57a8ae715d24df457d87e3076e2bac2959467874a13340d8816f028e5196a2e8452a6fb13343418459085610a49be81eb058e071c113544180fa2bba9add35b0a5619129adc3430fc617b43018af715fe1ce41e3935b280a2bac476c38d0f2223b2a02c1b1074a0f2c208535b878e0d0c3f182c715c632161ca9440906713342138452824f06c409343e589da16da0b0c141027600ac0138029017e06b40048161066a0f946428b0b18722f141aa835d02fe33144198cf6990b0cd41a9835906b62d2c5768ad1190a2dea1f2c161080a0fd419a8141027603ac0138029017e06b40448009004a4d6ca028ae1158e022c0bf808d16062c3ca3183e507220e5c1cd8b09160a2c041a5835704762c1c15380f30cba2c4c0f485730c0e109c2aa80011229518e3ef8b1aa80b101c8b7c0eb22dd4d6e0b08335028204ec01380bf0012002c1a9834d06b20d6c9ad80bd011250149fa9172a80b10141fa82a7040a45ca9adc1ad16324d6c04583bf158a2b9c4198afaa6b72b945658b2f168232160bf8833872e1f8c1f24211811e02345724161828204ec075802b004e00a406081ad001200940b08211161630e45e293ff030215642be858319e233dc2e787e3106508460b08141027603ac0138029017a0094a028ae1011602341088b02910b0f34208421180120094075940515c22c3c8b284cd00b2020410883f907f60f341e88155160e180c2ed80f30c8a15cc5894211a8760afc02c888502a105860a0802b004e02f40448211190a0584576808b166a264c16080592876001c0a88501879a14020b0cc8502824d6c0b053f1914e108a9adc05906f60542659c6030c892106659943e82c3058464280bd0012002c42082c728752106a1d81bf07522102389c6010c8913663f584d90e2546f6317863108213db630184cd07f60fe42ed846f0c8a12d4224935a9ec31fac389488580122212659c08f011a1fca0b0c211190a050409d8027017e0024012816119660f3402c81509967016405e808902a632cc266945d0c06519425a4cb399661f7c9f84161842232140a0813b004e02f4004800b02c20164160815100fe22161d18f751ee210420b0c05902c2054a420cf611eba10420b0c089017a02040b082ef89a6517430182e988de12d20b0c1ad1eda46f41cb816110821fec44282e905de0d0c38a94670fd215fca10541b879a0f44a0d54558d521bcaa1fcaf101162ce2659c3b5035a3db48de8cb3072e05842bf883f28ce1fe41a193bf91320fc29a6c647269a08d29adc2a1045146160798b5c99670fec1fb83b5035a3db48de839702c2)))) (q (q (ReplayFast.packedGroup 6 0x1a58cc1bf06012c5e400882e962b3e2c3ad8f828df31e2c7ef46f78df2192437b4afb8c7a103c204812b002204ba57cc38505b52bce02f815895db1fac3f3869d0db12ba632c86f0931f1f9c352879e922b0e140a848858cb604a2420c7e9106719643a7481d80b2001a403d3a303a91d4e3f3879d0b62029a2afc85f27aa108a295c40d07f6008400d82a689ff10341fd801d002e0a9a239c5450251119602f800688771a6c32343b784964d32187c7eb0fce1a8c36c414d879e05340d041618cfe1dfa0a0c2c7037e088209dc13b07260e3c5ec413b979e0e746014129882610ea093c4d308a50306317942e817f1334a32402b87f618bc0d040298056009c01480bf018206b40448009001600940a08161024e0cd4204812902762b84585808b02fe06040468b03161e518c1878b11110a15642b9857f16262c5c07984ff160e2c541a58b050e3611942e5880716190c3e2668987081206c407585e50af219143f88607162a2c6c58980f3160e0d441a58b17160a1ce42af8b0915f21d4c40e413b82520cd407581ad01120d4c1a6835b027614ac0bf8181011a0edc4c98b5916ea2d2c5bd80f30fc62de49fd88410ea620745bb85650e360c3c1cc8b7d0bd611ca40ec5e508e51d4e0a3800688e70ff438943b786b60d341a9833501d611cc48a83b7106620745b08b531732159438d830f072a2ca43a9838d04762dba3a9c35b17320d345b0840507ea0a9c102875317361cec93348338ae62cca1dbc35b069a0d4c2028335132e2d3c5ae8b8d170e1f8c2b2871b076e0c3c5b6839510662c9248ac51501e620745ae8b4716ca159438d84650fc6172c5a1880716b511ce1ad834d06a610141fe80eb0af224544c78b3313362d845a98b990fc60edc2398b6e931f0d6c1a68353080a0ff44cb8b4f16ba2e343f183b708e62db248ac57906b60d341a98409080a0ff40798b5d131e2d1c5b284cd0fe22d8c5b487390abe11cc5ab452b81120d6c1a68353080a0cd40d6898515ce2ba457d87e3076e40542958af30aca1c6c187839515c620ce2808071000d14ae4c2808906a610141fe84738bca06c40b78147000e1404a25413b869a04a41088b19287e04ec04580f3166a2cf42b98832827704a4108943f069a2c641ad835308120cd40d68aed15ce2bec3f183b7202a04ec57985650e360c3c1ca8ae308e615cc57a84650b965102239c4cd10661fc457a84ff15ed04ee108943f0bca15e4a334129836203ac1ac834f08e604ec66880f319e615dc094447386b206c4075917a827706c48b7412782c205040158027005202fc06081ad017a0224004800b004a04ec0938ae11616022c0bf808d16062c3c2958f750756261c0d880eb28c6245458888850c5618cc2b98b1301e613fc5838b1507a2104415f84730292001c57cc1e1289d11ce1f2847308de020a48ac3ab099a06c42f285790c8a181c58980f3160e0f4420882bf038645ca295c0eb160a14ac3ee87e70fd2320ca198b168a572c1458584cd130e518c2958b11110a156431585730afe2c4c58b84ff06861c6c58a84650b962c3423784b508522cba442cb11099a1fc44198b1509fe2c4a295cb0b0af22c2c26681b10bca19143038b1301e62c1c1e8944d08220afca2541db80b2020a09dc161028200ac01380bf035a00240058025024e04ec576808b02fe2cd40ed8f750a55210621881d900451c4e0d8816e8a570eac16081b108220f34177c3d105b5076e16081b11696506c0ed84110fba1f9c3f48b7d28662dea0edc3a505b104ee012800b0012030405f8027005605040b08127036204ec07581ad017a022429583ab05de05fc0c0808d03b6156431586330c7a15cc2bf85790e260b046598411079a0f443a9881d110a2d845cd8b6f28564df45cb8f6d108122161e8875317420b040798b4316d22d947b68739108348cc0a491788e27022c07581ad011221044c58b3d16822cec07987e3163213fc4428b3e83b702340c0817f035a02243898f7503b520765af80f31725076e16083ab036203ac20883cd07a2076c5d08af916662e445b68b5d171a1cec48a8b870aca4df45c585df0c021914269881d17012be61d581b10582104407583cd07a2076c5d08cb3099a1fc457c8b4316c22e645cd8b6f17262e5c2b2942b26f92d0e0798b5f09fe2d8a57cc3ab036217940b788ed80b205620edc68328421cac0ed877d0e2a1ca45998737171e2e445b68b870fc24b8a389c181011603ac0d680891082262c4198b3d01e62c645b38b3b0ab61c4c3ee87e70fd22d0c5a087170b9a1fce313945f0a051c4e26687f1167e13fc3f087e316862d04394942085df06b4044898505de321457487130ae615fc3f94713930a32143898af1166651c457487f38fe62bd2389c985190a2ba416087130fba1f9c3f487eb15fe2bf457d8af90bfa0f0c19e873b281e257c401889712360fc4382839d0cca51b45714713930a321457482c1075606c420883b5079a2bfc57585fd230a4d6c57d873b122a2bcc2b288ed26fa2bdc2ef8712a6fb1f7c2e187910907189c24187d6922b0eac0d885e5234a05bc02c8914a6b71f7c34194210e561df438a872915e61cdc57e92e387261e1c2e6937ca30b2bfc4c28c8515d22bd439f81db28d523b62fe87df09a62bbc40ec5cb28b5120ea1e88f483b70b04341877d0452) (q (ReplayFast.packedGroup 6 0x22665768a030fd23a2c3f38e8d0fd63a1c320863d0c6e103c20684090806226438c8ddd037e359435a8f0f173204bc0b78f85170a016408a8083000e3ec400b80da97331904207840d010e021402b80da913306dc3f48e8b0fce3a34320863d081e10342048899156a036c02b8e15182602142ea839f037e37741a18e1b01be2e6270dc1a928293856320840d081e036c04481b715da1f9c74687eb1d0e1f7431e86370812100c03b8d65056e1ad41ce8ed91e1e096443b887d10061ff44238959025e3e140b787bd170a0454098860d1f6206140c68c8c913318dc2078403017a22640df80870106384602c816e913318f420784091bba2e64178c7e91d160d0c3f38e8d073206dc31b840f080615b417880df182605bc02c889905d71fe444182ea91331fa4745834314061f7449c87670cca352c00342f18fd23a2c2b683430fce3a341cc87eb1d0e132415e81ad036e1f74317840f07f60bc444187f9101e209c44c80c702360fc404480eb02fe068c6464dff85e24fe44134dbf8d524d0a6a5c6410c7a10342048043259d337e010822899671fac3f48c858ca21a1a641c7eb0fd2195c104868698db240c3234bf38c8e4d2c2344bd98fd23a2c3f38e8d0812100c38a87190602377241fc83f12aa209a5d0c7fd12412e660978b84972f006406d4b8f8f021f9c74686370c5e100c1fd83890b7638ac3c58e82971b1034201805b04f52e2e3f587e9219e403410e868c96f71d9c223893f1167248c4594b538076001a597c019000d2a96206840927d127b60db8300923b1fac3f481bf0d1921a6400886880eb01d45a9863d0c6e144a0a4c21d038501d63f58e1b0fd238740c18dfd0cce15a426287e71c3e27b43ee863d0c6e103c20484030e2a01d46a582b70d6a0e74383891d123e1fe43fd895312761ef43b385d50b8e0d245f98e1516d205bc097812b02924eba03ac0750fd21f9c3f581830d0a1cc432b868d0e2a2cbc4f6840d0812100c0a081bf004a09ec02d8aa516ae2da2552c7eb1c361fa470e81831bfa199c2b484c50fba0d243b3893b0ff62dec0d5881117e601dc55282bd01952dee3f58e1b0fd238740c18dfd0cce15a43f38e1f0fba2d045bd86b3154a01ec6ff4b5795f6001a03ac7eb1c361f9c70f8b2f0fd238740c18dfd0cce43343598dff0d6a352c38a856913da18f4207840900f601f403a8aa517e62dec1a48b69190604ba5a9c7e71c3e1fa470e8e070e2e1fac70d81831bfa199c597840908062d5c6ff8b8d21aa1ad46a5807b00fa2a945f98b8b068e0d0c5a98cde971b1fa43f3872e96af1acc83b4183965e1fa470e87eb1c361f9c70f8b571bfe1acc0c18e070e2e1cbc86a41838306009431e864108a62e343f58e1b0fce387c5ab8dff0d662cbc31b840f08123e14097850b16d204547d88545021d2e363f58e1b0fce387c5ab8dff0d66060c0128b2f0c5e103c206840908060fec00d801f085a068ca0c8fb11c2231b40778b6896af2cbc83b8183004a1fac70d87e71c3e190431e86370d6a2f646a5807b154a116c03e866517e62e2c7038b57171a2dea5abc183004a1fa470e863d081e10242b68b5696f71f9c70f839f0baa1fac70d84c9057a06b43f48e1d0fba103c5bd4b8b8fce387c1cf85d50fd6386c26482bd035a1fa470e87dd081e1c5c2b28b7b8ece24e449d87f90ff620fc40888f902ca031c313813102f602240158c6c8307190431e8b7b0cca116c3f58e1b0fd238745bd866919be1f9c70f87dd1716012c0248b69154a06ac26481831bfe1acc06588150ffe249438141838fd6386c3f48e1d16f619a466f8049154a012c5b48043171e2e2c3f58e1b09921fa470e856d035627b4065880f1022204c3fc87fb0ffa20fc414889d11f604740c18bf316fb01cc003418381d61f9c70f87dd0c5e103c1fd85d5073e189c0b283f1030604c40cf8c6c96f72cbc3f48e1d0fd6386c3f38e1f13da190431e8637081e10245cb86b50d66352c6ff8bd91742124c02e807b00fa2a945f981ad057a17541cf8b99101e1fe441f816516f615b45b48b7d19074ebc0954bd98fd2387431e840f08120d245c78b5697431fa470e8e070aca1f9c70f87170fd6386c5cb86b31bfe1ad46a587dd0ece24ec3fd881100f62a9415e8b9980f62a945b2c1ad16c92e5e5979076971f0d1c1a48cdf00962da25c6c7150a252e2e15d82bd19be01245524b7d8c7a103c204812e96f704c43f48e1d0fd6386c3f38e1f0fba18f431b840f0806144c0b7871517e61d9c5a0893b0d6a1acc3fd8d4b1bfe204403d8aa516cf0af45b2c4c901952d8e2cc90a896c30af42648706968f0e643de4b41873e17543b387bd12722cce4aa8952965f1fac3f3869d0db21b6c5a086b10fd2387470d87dd1666337c1a382bb16c22cbc5a38766965f1fac3f3869d0db21b6c3f48e1d13da15b45b48afb165d2d863f387e91c3a387c31e86370e2a1c5c2898e0696af04bc5b44b4792761fec48f8707099201ec5524b338fd61f9c34e86db168227b43f48b330e62193c0df8651200e00347c14b3396661fac3f3869d0db610242018b4716a72c646df4b478fd238743f587e71682387c38c93c9219d2cce34e89ed16662d0e33d864e96831fac70d87e91c3a199c6fe866919be1994599c69d13da0b5c3f587e7081a102436d86d9037e08ac0218b2f80ea) (ReplayFast.packedGroup 6 0x131c317800f07f6103c00881a3193e004c00a80250ffe2e7c20684090446094c1538db701160e7479186591c210e763f581df002610341fd800f158200943fd80431ce6131c204822304a60a9c00a80c084a706dc3f587ff173e06ac3f38ecf045a098c6bd839d056a094c065887912aa203a060c7eb0c82030437b41df8ff61fac56087ff173e19042068409107a402c7398033201a405411481d903be030474d50158fd61fa49e4500d80021fac50e87e9002e00645528ee91c22194c342500b8fd61ffc5cf8ac10ff620f47fec63d0c82114a74dc7fb0fd61bdc49cc7eb081a0fec0ec82a7108f1aa4378483d80021fac3f4862f081e103420483fb003e006c01081a30452327c32a88470d0a3adca2e80ef1d36023479147fb8fd62b0400087ff173e06ac693803105723ff449c900b0ff6204406580c3097a022474d945d1079402e15c80310fd21fac76683490ada06ac3ee86410c7a20a4431893b023a03ac80584590cca07fc3b281c90e6e3842805c0010fd618bc20783fb28ba006c74d8ee10346023464f4ffd8ffe005402a87eb0fd2190431e8c8508a13e160d5811f01963db6414893d102138463f5863d0c5e10241fd855506663adc0788074908f1fac320840f081a10c400a842d1d36036c7398ac100660234770483d8fd61904206840f01b62b0431e84c708a639ca3ffcafb1d1603ac3f58a1d0fd21f9c207800700b6015c02c805d1c2200ac6158c9f1db23c9c19e807502023adc2fd87ff0266392416987308fff1f9c3f58ecf073e17540d487dd08060fec0b2883d108a200c3ff884712b6061c3dc83bb0f020e24724433d8fce1fac767839f0baa06a43ee86370c5e0f0419e8165107a211440187ff108e256c0c387b90bea1e042dd8ec2867b0f043f487eb1d9a0cf43f38ecf073e17543ee86370c5e04d476185bb0f02029c3dc831312a2221e4b088869e4f1f9c3f58ecf073e1754207802b193e03ac3f48ecd0fba18dc3178fdb1e9a04d40bc8ec30b761e0405387b9206a2544193880300ea221c19e83129db31fac207802b193e1f9c7678a1d0fd23b3431e86370c5e1c5438b87191d4e37c42868ed9022213c419382d30b76392405381331f893b663f5840f0056327c320862f09d2151476184b5026a3a6c7938fd309323f42708c637081e100c7084e8b881e102431e812a9037206c0b24e8791fe20b2597c063165d3a0e1cf8166968f1c645a34e2b9dfe41742219072972f1a140218686971f1fac5c78667172d2e3e3f58b8f1ce538766b288f49c2b189c414893d11f11ff63fe88129acb25844234c8d823e20fc0b3492f929224ba609c05900552f660368006956b4264862852321ad220e3f587e711062ad47674b8d8fd61f9c7678883171a001a5cbc66d1a4d2e3e3348cfa95db1f9c3f48ed10fd63b3c320863d08b639e433380331e192ad635b8d7e91071fac44149398fd61fa43468ecd173e349c739866d006e3c32441c6b30d7235ea175c7eb0fd2190431e840d0812088422986570d090ade5c788830e2a0adc33282eb0fd23a2c3f58e870fba2bb457d8b850ada1d9c49d87fb123e2e5c49c8ab517330af42648704972f32cc15b4b5781da1cf47db4aed85d62bb43f58e870fce3a345ab86b51aca2e345018006971f0bac57687eb1d0e1f9c7468b570d6a35945c68a030fd23a2c1a38d05171e001a441c2eb15da1fac74387e71d1a2d5c35a8d65171a100c206827b056e199450187e91d161f7431b840f0812001c57d8301170a377416c856d06920e04441816f01be304a49cc641081e1034204803b172e0882441c71907320bb43b3888312aa24e25c7c7e91d1618f42048349067a2e1403a803f01fe4ffa5abcaed05d6402c0068f8492a71fac3f4865704261a1a466c801102d0ade3f48e8b0fd63a1c4668d050cd23e0c175900715da0adc5c68a03000e2d5c5c28b8f1f5e254c08a800f1e192e3e008801d1e1a07c481849538fce3a342018aed081a0bac15b827b0fd23a2c3f58e87119a34143348b8d1406001c4a98fd7070238ac1c98b57170a15b41a3822d0fba18bc20783fb034632345ec83bb0ece0d9c9e3893692a70bac3f48e8b0fd63a1c4668d050cd2401c317840f07f604c45c7903103e23c34008800f12a52e3e3f48e8b0fd63a1c4668d050cd23f5c317840f07f6007400c89539f5e067c7a58173191923361758aed056e2e342068a03081208ac11187f98026001a178c1731e950ade1758aed0fd23a2c3f38e8d0fd63a1c20684091aca1ad486686670cd23954682822b004a01243f58e87156a132457687e71d1a359435a8ed9073a0adc17587dd01062f64065805b00ba01644078b8f0ff2254c3db42eb85d60bc40e1441d883a0d0e9af864685e34e34131824b0fd23a2c3f58e8705d634143348aed14061f9c74682f10686412c86686950f52434c29787e70c921e7c44cc64706be3ff21a1c7e90fd60bac64242f18fd23a2c3f58e8705d634143348c85219d0bae0db87e91d161f9c74687eb1d0e1f741788e550ad2131433388991aca06fc6ee871907320d0c3b382eb1271226615b86b5073a096438388cd10f10bc60db87e71d1a1fac7438899004a012455a81ad057a1324065880f0ff221e41788ddd037e359435a839d04b10bc644c804b170a012455a87e91d161f9c746871905e1))) (q (ReplayFast.packedGroup 6 0x132415e81ad0fd23b443ee840f0c7a18bc1fd80250022010c02081a31a5a2e8c6508669068e15b43828921124624fc4158765023a1cdc5bd467b8fce1fac320863d1d3e2e6433d801f08b2327c27f8651108d327e3f586f68cf71f9c74f8b990be22b0c3f5840f0c7a18bc20483fb025a068c5d18ca1011a3b8401886f71a5a352c33d8938973305fc25d87e70be22b0c15e81ad0fd23b443ee840f0c5e0fec01280110086068c6968ca10cd2023438280c916cf249440ac8ff102917c62078641081a4e62178c7e70fd23b440bf87dd0e2a0bc433285f115f62e8c1a4856d0ece24ec49e891f16ce327c5cc8ac2993f1fac3f4840f0c82103406d803d00761a325b3c7e70fd23b4438a85f115f62e8c1a482f10cca1f742b68767127624f448f8811035605fc04488131586026c04e8dbb1d3e0ac425d870490270af426480c68be30bc42f88813004a19943f3817f0fba2d9c5d18047158606b415e84c90196205447f89250e092d9e2f8802505e2199438a87e70fd23b440bf87dd03560d242b68767127624f44088c9f16ce2b0a64fc7e70fd23b442b683490be200940d5871505e219943ee8767128223fc416811d01d6204c22587eb081e18f431783fb019a01240d186871942194c5bdc0ef107b155475e4813a02a0bc22f8c8130fce1fa47688715081e102431e812f17460d2417886650fba15b43b3893b127a23e40d58a1f02fe18dc201883d16f6109c74f84bb0e5e142c2748ec9000e17c402c862702de17246164b7b85e220f432a87e70c7a287c3f486370c5e1cbc327850b000e13c402e80590d4a16ea41ecffd10271fa420482f10fd6103434686850cae4e3411042f19026100c31b840f05e205bc02c87e7143e001a409c7150fce1fa4768817f0fba2bec5d18349107a00944098b7b1cf1204e41e801515d90bc640987e70fd23b44178817f002a327c576c6410c7a1142409c7e710260bc241ec7e710272bec5d183c58fce103c320863d081a116c5768e79158638ac00d80da85e31f9c50f840f0c8218f4206840905e204bc5d18aed15864d8c06d42f18fce30b40d487150fd23b4450f817f0fba10241fd802519d60d242b682f10cce19a473c8d2d00922b0c15e84c90196203440a881312c223fc4918881128220ac3b1811d0e6e03ac003883d194203bc0768ebd1c3e4cec19981d71d3e07246dd808d078a0a22178c7e70fd23b44675856d0692009461681a90e2a287c3ee8767128223fc416811d000e1f9c41e805900ae32841788fd699d71f9c3f48ed102fe2e8c675804b1a5a19a48394ceb8fce1fa4768817f193f39e43339072991b0d1c1a48d2d00962e8a5bdc4c50cce15a45bd4c2b8ca6193a613c7eb0fd2190431784b50ca210ac3424c13849e401a422c5d51d0621143de4c058a8a042a422c95b11fe211241fc83f184e301409c8bc0907f20fc64081351c852e7e209883096af1f9c3d0484d84fa1bda400c80110992b063f587e70db52876a03870690f305fc3f48e4d0cd233aa41fc1370266326a3ffc365046d1be60e59030873b003c0ef42b780d2001a0efc061000d05fe3f387eb1d9e1fa476687ff173e06ac2b68349056e37c40ef883f0c6e103c201816f0fd605fc50e881c867b06ac2ea80df1d05077e3f587ff173e077c64f82b71be205fc50e8637081e100c003805700b221e406f8f5b02e63c7a15bc7eb03be327c1ce817f0fd23b343ff8b9f069215b43f38ecf143a18f431b862f081e100c15b8b8d16ae4e34003805700b22b040b78c2b0baa0e7c44d80e11d4e0cf407580ef01da3adc03a855109d20b4c76187a11c9204d437c433d8fd6100c31b840f02fe28741ce8b57000e01640b78c2b00ba1c540ef8c9f067a01d419382d31f2204cc7244b578fd605fc50e8b57000e1fac0ef8c9f0c6e103c201805700b201747a6816f1fb605cc6158f271f652d5e1ce8b8d056e1fac0ef8c9f02fe1ffc5cf87e71d9e28743f48ecd0c7a18dc20784030e2e3a9c286800726c6016402e816f18563b646098133026a392476182d309d201d45ab8eb698273f5c3ad8fdc962b2c547c34b8d8fd21984194875095831fac320840f081a1024012822b01b6349c0188ac0856f0e74204840319060c0438a839d190619940bf87e90fd63b343ff8b9f069215b43f38ecf143a1f743208637081e100c003805900ba05bc6158b410d622e3424982b6926f07f441588659246219244dc1ab1919222e1f8811d113620a649e882883bf20f40ef483f9856175406f8e83107e046a441c89b07e120f6207805718250e760bf87eb143a001c3f587e7081e10341fd805b00ae016441e82a7005636dc64f808b158201bc03682b70dc2220c827839d206521e60b78c2a907b1f9c3f58ecf0c6e18bc20183fb00b6015c02c805d1e62029c1c485bb1eaa39243c58ec29007196c362419b83360fc23fdc7eb0cb651521cec7eb081a0fec0448283054e36da1b3c651279d077e0bf87eb143a001a0bfc7eb0ffe2e7c0ef817f0136094e04e86f682ff1fa43f58ecd069215b43ee86410c5e103c20683fb01b6004400a8013007a00ec0d18b8f0d1a327c7d78f4b206238440bf81730e6e3f5c3b289371006222c12982a720960a0c6db42538fce1fac767822d070239241c9836683bf1fac3f487fb03be010c9e487eb15821fec0ef80431ce6) (q (ReplayFast.packedGroup 6 0x12542364e1fa7ae075221dc6510cba30b421d827d1c3e42ec81586991c9939ce3338d189c9b37c49f14e499d5e1e1c7584e1f985a10ec13e865d0cb21a6c70e835f26b13876646864b08120fec6db4dbb921a191a21dc65b185a196432e86510fd61bdc24a843b217642d484486991b764d846f9c64b0a2a148c27890a89b7742ec85a8699205616146dd8df10f2f191c4828907129224c44538857129610940e9873f0f2d37c68558c8d0c9607d49b28f069b773234325840907f60d7c6dbc2db19d74dac199443b8fd61bdc24a865b185a19743288c8d0c961a6c8418db719d636ec5528df1087624144858907129223cc49888a7118221bc2368469046e164c2608df3213243142788e118a2a10926f9c7eb0fd21f9c35c86b71a4b3b2c692866d1ce11306646864b0c8218f42604df19b1a4e526ddc6490fd61f9c36c86db08fa092c7fd4ceb8d3633ac6dcc7910f1604b26dbc69b0b0a33ae675846c9b1b092c866824f0386401a6bfc1050aa935ee1db86da9a971a549ca4d2d85064d32693c6d908fa2fca675c69b26f1323602d8c8c99671a449f14ca18b321a5c9c04c9f8c8e4d7c2104c2d8c9219043178c2c991b1924320862f00ba015c616cba30cb612d2555c16315552e8e3f5840d07f61bdc378865d054d2e663ef882512c2257c3ec4b8b835203841a2811e96f736346dc8dae95874d1c11944dd86460b6c1e7810888af137416880da88ab115431d8456943f0ecc3e642e989960ba2382c7e50e0924ee158870292431cb42f187ca923b1f9c1ab87290ef522de088810d00220d5409748b5873e1eea0b7c101069e05ba41ec69d0df520b633e867f00a119ee25f848688eb005c058418b8c4e38740c543c58ac203bc08d42f180ba11d20b7c5770255034e00780d3042a0142096c12d00ae1f9c50f93650fce0bc431e86370a263aa42078409025e2e8c0b78c2d01c23dd20b7c2f108121f9c31e86370a263aa43f48ed102de1c6c6f9840f025e2e8c33d812d00ae287c320800700360f142298e79123a20b46bf8ac300f220f20b7c7e7081e102431e812f17460bc431b85131d5204b450f84031e263e1c0708115185a3ecc0b780171039205e2af81d28983001c007845883030a5c124412d825a060440b84c1089619ea3b2c05b000d19ee17887e7081e18f431b840908060c04097867b0a2637cc5d188b51f0d130640b812d05e21f9c3f48ed102fe18f431b840d0812100c18087651be619a4696822b0446012c2608513174622d60728ea8902f04b43f387e91da205fc73c8667102e1d9617890cf200e1f9c20484030ec9205e3f481810fd6205a417cf4d1e961d6c7a74445868e0802096c1b703020bc43f387e91da205fc3f5840f0c8210340968ac301b6111473c8667171620bc40bc6550d09111617887e70fd23b440bf844b009220bc6968669219d04b6096802502fe132415e81ad030210643f387e91da2032c40b88a3116e22d473c86670ad2111245ac18105e2112c83d882f8fce1fa476882f10c7a18dc2898ea91eea13e483590730eb64204262c65f26e504b67ba87e7081e102431e812f174604b41788637098a20bc616482d8fce103c204863d025e2e8c3f48ed1124205fa0c0c7e7105a30b4320840d081e060406d88b5158524862b684c9057a06b433380330196111c40b88a3116d22d63f3840f081218f40978ba305e2190431b84530a2639e4754803301c23b92416c12d098b1f9c50f840f0c6e100c40e816e83031f9c3f48ed102fe190431e81810cca199c2288e7889830bc43f387e91da22e3458a41818fce1fa47688181191a0604262882d09821f9c45a8921124624fc3f48ed10fba211c696804b043a2e8c2b6867b0ecd22d60bf87dd0e09211e0f68cb2907b1f9c746817f0fd6092c35b86e120ed187e07085cf1135130601282f10fce1fa4768817f0c7a18dc30f8619099213045618e8d0092011c03d80791a5a2e8c6bf8c2d068e0e6c44d882f81c2211a416caed03011d967c1830105ce37ca262c17f0fce0aec15e8d2d00922b0a0c0c0250fce1fa4768817f0fba39e4262856903022e8c22388b511fe2494382933d057a34b40228ac28cf70bc43f387e91da218f431b840908060c042898df30e363aa20c0c18102fe1f9c73c84c5004a1fa4768856901d606ac1a4811d105e228c45b844683031f9c73c802505e2103c31783fb034632847458ba30cf6433c7a581811f5d19ee3f38e8b174639e401287eb0fd21a3410e87650fce0bc431e86370812100c1808df30cf63e1c07288468ecb1f9c7458ba30c5e0fec20781a3194239e401282f117163e540c08f2c8cf71f9c31783fb081e068c65082e71eb23c7c0c0c181105904b617887e70fd23b440bf87dd081e18f431783fb0cf639e426286670ad204b401280150022068c6508b7b219e3d2c84a8faf030220b45d18039007e2b0c69682bd068e1c144908923127e20f43b2482d834e1f9c3f48ed10ad205fc33384c505e21f7431e86370c5e0d240778ebd0aaa1cdc3b2893b128224f447f88f9105a189c08f84fd108f144c754483d8e6e14b441e412d82fe1f9c3f48ed10cf639e4333840f0c8218f4206840901b62b0c423801f025a2e8c01990151e19211e4238b7b8cf64052423c7e70cf638ac73c467b8cf610ac7fe867b085605fc3f385f11586) (ReplayFast.packedGroup 6 0xb6c18183331d9a1e342c285b508ee01ec15d83470976409484a90a51fee2e3c0f987390fea2abe3c38d288977103420482230fd2106c29190cb218240b48018dfb03e6199c6864347881a102411188dd2062336c86042bb881a102411187e9057612ec2919025212a0d1c7fb44bb881a102411187e9218240b48018347971e07cc67b42bb8fd61fa43f38e571cd639947348e6719e6388455784bb0cd20d1c15d83bd072606b4a04478d991a192c142878d02b2040e08180068f1b103420482230fd2302c3c68df3204a42548528ff7171e2d8c0f987391a3d1e363c688dd21a5302e2068409044610ec6058df3204a42548528ff716c63aea6f9cdf30a46432a605c78d1cae429424c90ba962b40e41888fba81ff3234324824504924a0c1c08ec705a6194420483fb0666103c21d8089005618bc31b85b9191a192c32487eb0c821bdc76684b508f201f407f48dd8fd223749e28e7281ff10ec646864b0c9211e403d87e70fd21cc431e862f0a9a18dc00393af01fe14247158ee51b3e1ce458a8c0b16fe037c6e94d9f9912367c0458ab09dcb37c472f8dcf16f203947c74ec7991a4a0c32482490702194431e862f0a9a2dec3f586f7092a32343258aed081a102411180071d8e334484a90d31fae33848604ec78df238ac0088ec71c4b1fa45c7873b0e7e389237cc7e91dca2e3c37c8cfa9dcb1cec39f8e668877197421d4ed991ba399c3348cf28877196c21d4ec7a0620c447d74b639d8e2d8c7ea4ec78b2e164c7e94d238fd205fc76386691a453b463f587e702fe3b043c38e3c89833f7c8658595217510ee21d84c11d9f192475fc7e707061e7a759c75b1c19130621d8f3b0cb2130274fc58509cd3a463ca88cf120d392611d86da9c771a443234ded8fd61fa43f38ec11a3a37b475f8719219d38e63f38e951d2e1e147484df18fce39ac73187851cd11e363f38e491b7238ec3c28e3889830a7c6f88c8d0c9209241c087eb0ca21bdc2608495095a1e34852908f1fa242242cb869727151e3631786370b723acc74f878c9d7707cc67a4df38fd237cc29190c11faa2e3c2cc87391d6f3474737866b1a3d1e363258c8d154a345c3c69037205a33847e24eb3a1ba432c7ef90bb1d4f16549e14df18c9637c42788c8d0c921fac31b862f053e1bdc12484ad070216ea6f8cc8d0c9618f4317936b0aa91e3621288a7129222ec4828ea7171e37c43c686469be33a9c5c786470fce1a5c3c18df11a413abe34b86469d4f3f5c8558ea18d2e16642364e498fce392471a4cf78e7233da749d355129539b62cb8cea9a3b1fac3f48e6d1d7e19b468e4cbf8fd61fa465f4e178cd2389a3fbc0170fed36ce68b8e17213d345e68b8db290df09f4403443b887621bc32e86490fce1e7c20683fb0812100c4d68385014d21be32c865d10dd3806700873b1d253a6e3f587e91d661cec7054e7789f21d6c7504e25a78a346270ecd171c2f423c2938fa29a2f148c2968fa891bb1fac68b48c184fa4d62437c43b1c2e19243f3879d0b0a1e7c1af87eb0cb60e140539037204a21bc2d684ad205a1bdc291827d09ce237448c8871047208c434a824b268121be32487e70f3e0e14053879d0b0a0d7c815869b0c8e1a6c3f5890b120e23cc49888c110de11b411c884d892a213270bc6490fce10ec3ce8f31014e16cc6164dfb971e1fac3f48d250f0e1fd4722866d1c4934963f587e90fce34926d9d0c90a4a3eda695c8bd0849345e68b93c51cc92e3e3f4817f171e34ac3358e769b1b19a43358d9e846719243f587e7212a1094453894910da08cc12586db1b19367677b80091ed132fe6d98cbf0cda36726fcc64b0b5e13c26dbc52d26c11fde0c681108f2f1fa40bf8ebb0cd2346a3c7c52509cd10ee21d8e9a8f131e243c7812c8877197432d86590ca210ec646864b0c921fac3cb84ad0dee11ec13e85851b6e16bc70e814f0fee40e481b9025205a1a642918ceb9212139a3fbc63d0c5e1534260864b191a2a94324847b0b0a3abc3fb909f19d60c0c1888ea71f451fde324864b191a11ec2c28ceb06063a9c3f587e91bf20c447d485230fee07449e28e650cd2399a6fccfb7219214943fb84e703a223649e2894927e133ae646864b08120fec6758cd18fd61fa46688e171bf219a46fd4eaf8c7a18bc2a690d1212a430429187f703aa0c0c1888faf1d4f005c0884db78c96323432e86590812100c1fd83891b6d33768698fd70d320d949a44cdb8fee07523cbc65d0cb21944324840907f63d547a58f3117461a6424a8eaf0cb63d0432c8f4f0cba3cc43288f4b0fd21f9c16d835f1d6e3a9c7618ecd1a56334439d8d290f0a1e5a668c7eb0fd2336c66e866719a13b3632d86511d93323432586410c7a4ec2761c65d0ca23af6646864b081a10249d782289d6f3d047a787eb0fd218f43178f230aaa0c442968e0d1c1619a433388169d5f0c0c1998ea71d534e8c0e94ea7991a192c0fa93af1dc110ee21d8e9b9d363cd274fc0171b613a6e32e865b0cb219448258c8d0c962a949b5904320a610341fd8409080626b43f587e90c7a18bc7cc855506660c442968e8d9c163a2e66c86691c193a0e3c3878527bd342e6858d0d0cce33ba695c7e9171e34aa6d8cc8d1b17192c0034b7b8fd22dec6d8873b0e72362a6d8c7e916f601d439e8db09cf3005c0c680ba9c9b))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc39c85bb09e633440ea845d08ee217c44a892d1912091c03d8ab1083612e42ae849d0a62234449188e8991310ec0448c8d0c9619243f587e90fce103c320840d04760b4c36d8731275e036c558841b214a426c84c87a90e3d2ac6644808d15612af63f58abd1a1a19b43348e589a1b1fac3f48e990cd6396a65fcb8f0c7a18bc20483fb0aaa0ccc2f8c5f111b92bb632d865115d9060e0c1865921012dee32481bd0c8e404434893a721ad060e32d865116f6060c320863d206211442604ba38b5e11ea5bdc65101fe19243a9843b03061cdc64682450112192c3f587e70c5e10241fd86f716f60c0c19981d51d9a217c260889521a632fc48685150f2e13c417486d896f71fac37b840f08760224646864904920e040158737048a18f43178b7b1746155476684c0830719440c14d0ba75e036a0c1c65b0305336e00f8006998303fc32487e70b5a1e720c1c183203d24ce212874511560c3e48c89328307103c21d8089191a19241248381005603fc76787eb0dee0d7c122864b0fd21f9c317818321a62e8c1698731219e32fc28a84f10b0a0ba418790cd0f2e1a443d48e90929b24644a64cbf9d9e434c84a8495084a229c4a48905188709ac3cb4ba3a12a3b3c8698495081e18f416b826b0f2e24144a488a7084a145429688b71f5d1e5e71d90cc8307103c21d8089191a19241248381005603fc32587e90fce18f431b87970a2a13b40c182d30e62144a0c1c183171e17c639f8cd08307192c21d8089191a1fa400385f117461ce439e8182974729ec0e58c6b01162a8a53dcc43011629ea3cbc62f0e6e3234325863d0f2e15547668ba31817041c0034ba3971e10ec04487e9081e19042068cd103961cec621808b14f6036c0088db08f2f1cdc3f4840907f623743cb8ecd06661fd40e5873b1a3103fe32d865d01fd2c567008e9689831fa42604abd8fd61fa468547f58fd61fa474647898fd2385c3fa46f983da4f8a25dd09521a2148c86040ff8cb203fa1a3c40307f6029c1c440ff8c7a18bc2a680ff213e0d1c21d903720a60a0c20683fb01120a9c32487e90ca22e8c86884950976345c7668ebd098332fc6c68cc10cce32d225dc7eb0fd236b46d784250cd24f321a3c0ff1d9e437481b909f0c7a18bc2a687e90fce194486883471a2e3b3475e8b8f0df209f4260830303aa217c44a890d097637ec32387890f061fd43348e4a8977434476790dd21921fa43f386370c5e0e0411d82d30b723f749e887310b2e12ec6f646f98ca2434476790dd219210ec0448c8d0c9619243f587e9081e190431b862f048a092437b8381096a16e40158fdd08f2165c03d8d1d097619a43358d9e8977347c3338cf4868f03fc32890d1213e18f4317854d068e12ec7668ebd11b912ee76790dd0876323432586490c6e18bc20483fb066612ec37786f9093242d423d85b9156b0e0416d46f98fce18dc3178e971d2a38e43c385b9070238b225dcfb708760224317840f07f6068c6468649049231541c081731fb90d1e76790dd219218f4317854d08760224646864b0c921fac20786410c6e09f412282490dee0e0425a85b900563f7423c859700f6324c0458abc81ff03fc20683fb08760224153863d0c5e153432487e70ca230b45d1849509763b3437c83031d7a2c546058cdb0506075442b894910da0d1c55a879f038610ec1418c8d0c96092c11a93af0d323c6c71590d319ef07d465a4ab586be0b4c118824b03810d1e60586490fd61f9c1a386db156a1a5411a824f2006148c7fb4cdba04a148c8164c0ba092148c8214b1591ba263e21d90952062143470f48dd8fd2237476c46f99d9a194420683fb087602241538b7b1d8614346688e250df114368258283206112ee21d808901fe19245d184950c7a18bc2a687e708120fec19984bb0f3a2be42c280a7204a4f0c81644bb85b610341fd843b01120a9c5bd8e1d0ca21fa41af898f271a143414184bb20963acc828450d8c7a18dc28687e9081a102420183fb206240b481a8e771ed1263e20683fb087602241538b7b0c922e8c24a8c2d0ca21fac3f487e70812088c1a386db131e35247058e0f1c1a336435a86692199263e21d82bb131e10949ae886c931f2c5425d90171fca40cc34c824f046d12ee14183111f310d1e32487eb0fce103420193a504f503fe07f86490c7a18bc2a68c8d09760d1c260898f15f7098c123498f84761e3616981c6898310ec044840f0c7a0b5c16d8381005622da1a3c4bb0dde3b3c07f863d0c5e153420483fb0666387432493a7191a0b6c3f587e70c6e18bc1c0823b0b720a141a38d491c16383c70486b516c6436a1a3c62f0c6e16e458a834716c63ac225dcc8d0c9203fc1318244857740941888fa281ff18f4317854d191a19243f487e70c6e103420483fb01fe09f432886ef04460aec1238383070216e414284bb06060ccc1698ecd0e6213046f99025212a42947fb909b16c607cc3ad8d1e898310ec26088dd212a40c43c690aa898318bc31b85b91be2130473144bb881e10ec044802b0c5e10342048651044618f42a684bb021a2bec08844bb9c3a10ec25d90311f5e42ac18890950f1b126470f44bb8fd21e5c74d8e8b068f18bc31b85b90fd22c5439d8b631d590aee206840907f603fc32882230dde09f431e862f0a9a323432586490fd21f9c31b823b131e) (ReplayFast.packedGroup 6 0x20da480c931122d15be4a4856e91f7252448845d7928a175a47cc945125123de4a2890e8c8f242c32346279202189a47ac8fb0c4d23c647c862691d723dc313489f91ea189a2ebc8f10bad15be475856e87e3227c1f8489d913a0fc2646c7eb00561bc20c2c1a70309061e0d381868313069c0c440c9835a0322174c60305d124863f3892098d71fa47af4a1f8fce287a178c41505e1204e0d6881296c31f945b04473803e11ca060c02b0181049e2bc8126829b06bc0a6414186a60502633c7e71f01036e0da80da88ef105423b41a3835e068a0cfc1af033d13b620b84ec89d7105c2754c438d3611aa616c7e5267910e62098438886b104c21a4437882610da277c41709dd13c620b84f088f7105423d412f836604ba095c1b3025511e620a84788f9f1f9c3e7477f8fd21dfa3bec7e90ef91dee3f4877a8ef31fa43bc47778fd21dda0cec1af033906860d781a08f9b1f9c3e647cb8fce1f2a3e4c7e70f91214602d885088af06d422b416f836605ba3fdc7fb081d0a1603482849817103c8214ba38cba36fa5bdc6a5086519be57684688867196c20986f508661bf421e866e90c724f44314aed89022bb258ac6fd092a1bd2576c47f1ec622861f886271fd22282557c4e7154716144864aa18b2a11b24b0c43d0841257e2c2858f0f4a1f641af895f046e25841288897912e0fc253dc3f1114622824c7c1f31d51254e0c680b29297196c258801b025124b602b80cd0105243635287a4920f063457949058d2e1a6434892d69207017c73c48ad8a4622b2175cc8300561fac3f4868712a60baa440c9611101211e42381d091d307b4754418180c20602456c5932781229e292936090bf16549c548578d5a3afa0c1c1830fd22c52428c6a304d6091a405d37508d91e26008881c8ea723cc40545f18a5a1092298c02b0c9d14362f88b8e8877165c273440f80561fac35486f10de60a7c3178641096a0d1e20a864e8467319c0468aa081ff0054003402b81fe00ac325863d0c6e18bc20684090ca2197432c865b1d7a088c2aa938d0a2613b20c1c7e903063a7403a41838e721cfc702402b8cba196c07f802b030610341fd843b01120a9c3f586510dee30b4818904b0a1a125466090d30d320d1c6fc8515131e207c1194347a0960d1c9f58cdc8057196c015840f0cca10341fd81830876022415380ff0c7a18bc32c8c2d20a640dc6fc82830aaa3b24260402b830610ec0448659185a3304015440f830610ec0448c2d0cb6330407f87370cca10341fd8183087602241538c8d0c9618f4317802b1bf2155476484c10ea6302c07f86650c5e1cdc31e8df90aaa3b245c785af19a21cec2078c8d0c964ebc715440f8fd21f9c73a87851cdd00ae332840d07f6060c21d8089054e3234325840f0c821024201802b07120b6c1998ec909821d4c68585308ea7415414190388a6313043f48dfb0a62199c3358a7a8a6337ec5c787e90fce1e246cf41838cba10ec04481830ca214c48188659206e196c81286ef01fe323432586490fd21f9c2078ecf15da40e45c78cbf157a12648158477174600ac3a98cd110a2091c6fd807b10ae19ac33388a690af37ec5c787e90fce2412428cecf20722bb432890310cb240dc32d9025191a192c32487eb0fd21f9c11d82d30db61cc481993af206a1ea477b875b088639d23a9c40f08760224324864b191a03fc0c186ef0a62196c812865120622bb455e849920562e8c0158659206e32fc18193af120514c607f86490ea610ec04481830cb214c486e865b213e194486886ef04fa323432587e90fce103c5768b8f157a126485a8477174600ac456824b047601ec16d82d91bf60c0c16e81d510be215c44a8949121a2144474890595621e263c486690f0e33e2474c66b16f522b607f86490ea643743f587e70db64f4465990d6914f2abc673479798d60234551453181fe19243a981830cb61944377827d191a14c484a90d30f2e091c16d830303aa217c44a890d18851e5e07f86490ea6434c21d827d191a192c3f587e706be08ec36d90cd0f2e1a444828907129224c44538857129607540e883111f5e22b424c90ab08f64ebc2c28f0d0f2a07c43d49007271a433a456c7e9271e1092298c0ff07f6060c32d86590ca21bbc13e8c8d0c961924204853107022e8c16d830306660754764885f157a225448688ad18162372456cb8f01fe19243a9843b0e7222b48528eaf211122b63f487e70932106c85d8e270f0e39d2298c65b0cb232343258aed197e14c44568c0b05b522b62988515087602240c186ef01fe19243a98aed157a196432d8cbf081e00ac328827d191a192c3f587e90fce08ec36d88e908f64ebc274872f12060c0c0ea885d10be23cc44a88ad121a24d4496909b19131d6c3a2492d8846110c7878e3b1e35240e3f4864108760224207840d01b62e3c32d865119a21cec7158ab091d303fc3248753087623a418181d510be2254486890309323abc8524903a17638ec85848e981fe192c31b86490ea618bc2dd84ef09e62e3c21d87e905ae334416e873b11d212648528fd10b323ada474c0ff0c921d4c85d90b10d22191c48289031292251442b892903a21c8c9c1938d216514c621d808903061bbc07f86490ea62bb45c78abd0bfa196432d8cbf01d6103c015827d09be323432587e90c6e18bc46e84f109da)) (q (ReplayFast.packedGroup 6 0x24bc47d935d0b0e1974352895f0e3a367c13e82a1054608d411c835f1a3e24c43ad8db11c12092c32780051a2e071c0e182ff03da081c6fd846b0b0a2d5c3e084110e26382e0da807e9b631a94498875b1b3e0a8c150895f1b623822498c65d0e8a24c418181ed03d13826979893d22b136c612586a50cba193c0028d17038e070c17f81ed040e37ec235858516ae055c0d88db09bf7092c23e86b70ce6020c71581b5082137e6209852e8e3b148c2938aa10e3a37e46fd4e018b2a489a6fdc64711be4bcc913859509ca13e48cc4df9a3d237ce17d8df1864e0b5a38ec95f1542148c38e4ded840e070238ed05d20b21c72391c75b0e4536c61bb890c911f223c3234d1d89324ddc2344d19a77a138a5cfc18d08e912ee2c386a512be347c68c84bb2796191c9ae88df1b3e25141518d1d247512ee26f87370a4612ec8498b9e9a33161c352935326ae367c13e82350496070c0eb8af886ff0dcc16c437786ee0dfa68bc2fd040a071265fc49517e52e7e32e85151a2e34641938b9f0542043c16b8373197d1c7657c8949062e0c8438e4cb389ae036a1bfc37f08212e2e43a8b4186be08da4afc65d0522080c0f3475f893217c22c3cb8b2796191c9ae88df0b0e32cc00c8021003a36fc4a28df10ebe078457c475f9bda09342c38dbf26a64d5c32388df0d4a19744af8db10ebe08e24afd3cb26ba36fc32388df128a2d046f8475fa6a64d5c3239385279624bc9ae86a50f021d1c3a287df078e1d7c37d8495084a11b47f9895e9bdb161c9a99357046e0d7c6f64df1a27a24f49044ded9b7e191c46f8aae9b7f148c29391ca99672e2c9a993570c8e237c3528cb31b3e09f46d88238926319c437e86b712621bc26d8c35f1271367e32e81e70df61bcc2678d9e9b5f125437d4dad89f245ca6cfc2cf1ec132ce2c3935326ae148c2938d1f239632cc13e823906be2e7a659c5870a46347c29391cb0cba32ca68fc6a50cba3436209864e8b0f161c380c24f1a3d161e636884f049e002c9a99357046e08d41dc827d120250043239385279623ec28a85230a2e149c28f8d0d0b0e36b432e81eb064e47a22c3c65d004210e444281e7087a12540f686750ce611b40de875f0e021bfc2ca8587071a3f244504d0d8a4e148c005865d1b3e34346d6c01d002643e26cfc65d004234325c5cce70c8e4e1446f8b8b241e16544a2846d0a2a148c24a926f1b1b00844424d1f8c8e4d4c46f9357046e0d7c5574b8b99ce1a9432388df17160e1429389389a3b109424c91409a33345c00e8cb29a2f148c29391f89a1b079c0f681bd05ba2522685c94508da145424a812899f311b4462894499cf00348cf4b158546079a35fc23508d21afc13e8b1499bb09f411a47c18f821e8a660c27d0dfa1bd265fc355082132ce19381ea973f0c9c16d4b8ba39e25561938af888671d6c9e5892f0e8907de21981f712aa191c46f8b8b128a484a5c5c52315424a525bdc8fd12d125564aa8b478d4a191c46f831296830c0c57c4aed85f62522550c6a5173d25562918c6d11f21a945cf894905ba0bec95591810eb613e439141f783ee490a498c49508d110ce0fb924b1262252490d8433111125261c282d892630bec95c918709f2191c219888f91be138a444c909128910ce28a85230a4e4a9c8ed865b003e04a424a8647066e4e14550921a866f007c0fcc413103907de0fb86a50c8e237c0fc8945243a0c4e1c2893883f31a942918b9f255107de3c0824f08660c0c9e5864726a631b49ae88fb270a237c9ab8901109e08d411b940104fa0efc0fc89450626223c49881f7037a139c19b8af924290cde212842308be19ac35f41f7877e0cdc1c6888906d61d6c9e3889703ee0ac4338493186be09f44aa488f95f23f0a444c38d06d6223ca01800d05d90c4e57c921a83f3148c28b85270a3e1cf4498866f0a2a2dec24a894908da11a40de858708fe00340fc8f6311fa22241894433849e191c9a988df26ae08dc1af893108662aba4aac6a50cb61d7648686fb0e87161472644338a4610cc337c00d230110ce352851f0a2e1454127935326ae08d411b83b904fa2404a008c6d109e191c9c293cb125e23ec3c08949037a003415681f90eba10cc3a1866f092a0f8c4af846c8ebb1d7433483930d7925261af82dd05b125162ca84e6927b1264212493b801a462249cc4e70b0a1e92498c00d230d1d76a0086690eba2bb435f466f8a2a2dec24a866e92570f0ca21484583522112494c3971c35248e3f08b40923306a4a06461f8ace187a108c211287d245e2b38b8a92231f9449d490f9d3605fa1e2c1ab078919ee2e5867a916b1f8445a48ff8fc62d1a479c02b127105863f4816091a70d4c9a84501858e1402451c7e928411d9e3f1876682cb06a40b241678352059a3ebc7df0fad1f663ef87d88fa71f7c3e947d58fbe1f52061c1ad018503160d680c48ec71f8c3b147b78fc21eda065c1ad0195031e0d680c68e0f1f94383411f8356047a08dc1ab023504660d58118823b06ac08e47b98fc21ee23dec7e10f791ed63f087b48f771f843dd47038fca1c0a449c8a31125225647f88d2909723fc425483b912a20ea411c895104520e64798838904323cc41048d192462342464c923119121f6491887c91cb24f447248ef92aa23ba463c955118d22364aa888c9217246449548379232) (q (ReplayFast.packedGroup 6 0x146e10e81c4861f0c3c42d45178cae3a5a217c86d046d0c4e17d8b4081a703447328aa101a24d4c9db864711be09f40698313085e146c9138595128a11ac28b851f168d146e700846c885f191c410824d0ca23a5c8a7805f085e125448180bb02e20a048f4442fa6a64edc8a7805f049a1cdc236858512920e1457c815905e6241c0c98332862709343288e972529034e126827d0ca23a5c141929481a32a8413e824d06264d4c32393b7117a1a9428d92ed260638b414180a701a6454c24a86a50d62015c9c880d1019e3d846c586f481a711a42f8859d0842419c8a991ed08fa033421e805708ea014404180d3032e086421745ef8d62367a2ced1150886108228dc13104fa1e049a98647276e22f49768e9d0506454c981851b092a240c2ce842308864dc488a459d8a5a47b228dc46908da10948349065090211fc2f7851b27fa167274ec6a51c5b1ac46cf92988e8705c407d43138d6212ec0fb828304fa191c45e88df06261d0c7168945244e108c2128495245a110c9b890fa9c5b4d4c9db85230a2e147c913859508d611b45a3c48108fe415c82d8e2c8e872d1c0989353276e148c29383850e850c4e32388df0d6212ec0fb82830626453c2918945227d0c4e32388df0d6212ec0fb86a506260a0c291914e8503149c1404e9b8a46108a74cc4cf086d3a5e10481e69d2b0f1c28cc5190fb12d060e382d904962d02748c35304513a3617d82d69d1716549a98647276e237c68542fd85fa071273cd3632289094612888c29cef00348d54db7893236da73ac5e30f9d39ae2a28473087213347354e738cba347a737c27d047139ae21c84f1089239624a3d0ff0abb00248b9424d849a105c4a3855c9cd31e943ce83a70f9d38261d687ce90bf0d443bd424d849a217c6d7c00d2339157673493cb268a191c45e8e090aba39ac92d86a51c72450c7378017001e472487f83110a5a074c6d781f50ca24982737c4170c8e22f471c9363228536be9a28daf03a939ae2ae885e9b5f09f46d74e698aba490a731c515084538262ae884f10bd22ce0fa81d290bf093492f484f8d4a196c9c4455d8aba22cc35f824f10be4d4c9e58c6d26ae4d144278235050639a40078e0922a9217e42f8647117a4a540058e392206003c8a24e3989324ee42128e0d8b0a1454278485f849e006c00a8e0d26a64d5c42f823491671574127824d26a64d5c11a800b0e02003c88a455d849a2a8471c855d0d7f194468f455d8cca093c9a9864726ae4edc48088bd046a500413e870120ca4bb4352865100161afc88a848108fe4dc424a846d084a10842ae85ef088e22cc47a4e399c72093c9a99357046a0a0c13e8c6d109e4f2c9a293b71cc6161423684951cd238249b891549cd3002c70491169cc74d4c9ab824f046e0d7c4864e5b801a437a72cc5a30b52191271cc24f15424d4c9ab823504fa08dc1af92950016440c5519353276e11b49dc849526e2451268fc6a52711319e9f38c6c90bf0a0c71c4701a5320a0c8a94587819e01fa126c85f18ce1c0412686b10b0e195c3528d1f24b634748a182a31cb134ae24c8d2a98cf1c0468f925b0c8e237c45e885f18cd39360b481509a3f347c12641f9804207e242fc24d0e02148c92d80210cc6145421c8129092a1ac42c3844b0892393442f92069c9b016405f47598f4e1e82380c24d0d62161c3ac87009c77195c148820d03cd36c691884f922c933e60a981b128d1224627c84e2911b165467c47598a2a148c2938647270a1d1432b8021025210e424a844b08da165400590f7066e43ea3a2c00d23310c363a98872860f1d643434281862203ea128c875046909363c08db10ca20c347128891279622349a2824d04a238ec183831103aa0a0c1408744860f0c1c8e4801722850c1e9a9935705060c1c7a44e3b8a46149c92d801f23912236352888c91231a94127888d8c8e4d4c9c288df26ae240411b823528021afc1af8283090211fc55785230a2e149c28f8e4d0036007c89c449b85060f0618881d4861b36c471d8e24860f191c46f8945279624bc9a293d30782075424d830d060e0dac448888d1096258c0c387d901261d040d687e3277d38ee71d935326ae08e41af93cb268a4fac0ea4745a796191ca1b892f11be03e407d87470e8a25140d583490bfe06243ef884b07e138ee3288e3b1cb609f47318e3b24b6399e3288df89cb70a0c28a85231cb6496a732c65104fa148c731c6a51cb1396e44284b1228539669e58dafa6ba163e6d7842487834f2c32393d3268a4e1404c81d508da0f04188858f06d6061c42588909caf0a0c0ea4e3b849e191c9a9938511be4d5c480823706be38ec5574743a44e453c8f489070e86240a71dc6a50ca2093c35f847f090208d4141823706be500428a85230a2e149c28f8e4d1c7610e2726d14f20ae47a444f93ed094211b42c28595120e489a71dc515110a112c2588e398016438a716c4a111a223d2713c343084538969218e21801a45fa70ec6890d0a0d6c70dc5750ef5385e9218e0d8016440a6d8c6b103ee1a946d893cb0c8e4d4c636934511be4d5c4278e091c1a251418992069c1b148c550925a9c1307cc127939f037a08dc1818dfb85ba0d7c16a4db199ce498268bc2830469319e273845f08492d5e1d68c669263110c211471d83da070a25dc4bb26a64d5c32393852796) (ReplayFast.packedGroup 6 0x206c6148143105e327240dc1a90736206a417c7dd034e0f24a2d41018fd61f9c31b87810c5e16d476085c516c604c40bf85f30fd23b2c3ee863d21021f4439d87391c323ad42a880eb020204145ce8c9d0356061c40086268a031f9c3f58667143600ac32786a90fce1fac3338a1b0056193c3328d21087a3494280878108060fec6338e4707122fcc3f387e90fd63b2c21e802b0c5e103420483fb109208a41158021271a10e421b854509621bb40d18f35105e358c6da484982621fac3f3817f087a00ac31783fb004a005421c84370a8a12c437681a31e6a36d464e8abf078e17fc263808b055e2122633c7e70fd6199c50d802b0c9e1e043328d21087a34943f48ecb0a021a4431b862f07f636e46368ec127ce16ec35d86bd08fa092c6338cbf002a10e421b88570a8a12c4376872f03463cd4672882f1ac732740458abe997f092c23e843d0cca00ac20684090452008421b903f0dda08bc6724c67887a34943328bf39c56190431793691b162e3606084b511e514063f387eb14361e0401586410c7a18dc31784c50c9e14047238db920c638ac82e93b926d2399a280c7e900561d44262840f081a102420183fb07122e3416982230452071c6c593690a0203025d1c7870d2e1fac7678dbb092a21d47374667a0c619ac5f98ba30a6241dc33386b50f521acc63385310fd2190431b840d08064e3413d84931ac5319e759905097472e8c35986970d5232fc6464ba38d2e14c43fd8ba304fa4f8c8194bf3a0c6199c29887e90fce190431b8bf318ce348435b8d7c9d131a5c3f58469188612546dc8e6f9cde1bda6bec4931d113486298907698cf199469046c398ce1b0a690c7e70fd235f4690903f1d671a5c6dd935310ea4edc77f884c9a43103420482631a4121363f58235109a11b2725c4950ded392647c8c6c9c3f4e242db4d29a7ba11a2424c18901921ff44244d2783e60742674cf0d00123e0a5f9c43d0fd21f9c692866b0cce34a2560c4951c3d215e31b862f09d216d2298cebf0fce18dc317853109be215c34f8d2290af349c6748ebb04fa1fac3f3869d1c92125456086d9049611f4135905504a31a6c128453199d214c46938ebb04fa1fac3f3885720aa1a6c9a99357046a092c370847d17e61254724c02b0fd63aca42bcce90a62432c20b802b0d46193a298cd270a62392442b90489c933aec13e869b1d9914c634f84170a6135ee18182dd05ad349e75f90629a471e7c3ce83850b6d33a669386991d7609f43f587e70d3a35ea128c25108d121e667488791b72348a693cd270d463aec3f587e71c9221446934d219746088a674c7eb0fd21f9c6908db90f0a391c725866919d134863f38ed11eb219a4690878719c53d663f487e71d8a1e1c71f4d2780561fac34e86f1092a3afc82386970fd61f9c6934f558d3a193a77bcef70e053d3668c84248e831d6c3a04f4182e6026279dc6a304d6016c1224f358826190420680db00b203fa793cb3311d53c7e9b788729e37164c2734f138b2633aa77fcdb9046d246e7f8800b1dfd24461c082488f5f008411042b18562244448d8925124e50f453d88fd0f5e1f62787d3cb11f619d2783d3db08d13bde5d089669dcb16141af87a09db3081c7634ecf8f0a4e2a766c7eb0fce1a7c6bd4ec98d42017424684769d8f004c0f34ec391a2259a75fc6a10fd61f9c9d24aa580322a9275ecebd1e1a07cc77b4ebd83e207ec8184ebb80561fac34e86f29d6f003c0284eb38d3a1bc2758c3510ef93abe0d688f511e21ff441480c907ce047a1f2c6330c5615f42bb83e49d5b17642dd4e9d80c6001a74bc02103d539e61ea81a09ceb15e42b894129ccf3ce479d86449ccb16c42774e3b887a1a2271cd103001245fa716c523084938067d78fad08211c7659993be83ef0a0c0fb424d811e0322053c0a7082e1a9412683138ca2193a126c313014e09340fb8e008ce316c427845ef81b6020a189c0a70bde3804141827d26a64d5c20b824d01a60c4c0038057049a4d4c9db9357279623ec35286b122b21d6c71685850b4611b43e784950f3e1bdc1af86fd046e19c4125871c9c5b1e7473a84ee9c03347c32d865d0c8e22f420b8e791c724a522f7c0a70bde0a0c20b936322a917be2f780a69b17105c40e45ef8d4a105c327865d2535167620b84648b1f0ea415f8410876f081c0e140d18cb610da053c24d01a2029c0fb40d18d4a034412686b108ba0edc32892991c760824641858f0a2d0ede35280d1049a0edc94c82071542191c98188bd25da17bc2ce84990546454a1dbc0a7076d2d1e3d2879f0bba3822557c72d0f45034606880a726a6191c9ab88df04720d7c2918aae89771d6c39041f78df207da068c0d1014e12ea5a0c4d51ec112ee37c83b7849a07de1db81c281a31a9412686b108ba034432881f7097638ec1048c830b1f0a840e281c305e60ea4208864f0c72190c0d881b5000a163a481c6390c8606c40da858f8926020225dce67252907de328824d0a2e37e494a40d385ee0dfa068c6b1097607da053caa101a2034c053451f8afa04aa053c27d25da147c32886a5049a4d4c32393cb26ae22f49a2858f0a2a14b448181ed0436085c0e9830315f2029c16d837d06e610440d981af021a3e9a481c1c50386092c1d4823706be41ac83391ed04da0b6c17983230821147e12685172531)))) (q (q (ReplayFast.packedGroup 6 0x206c021824b20c600ac3f581cf0de61bdc35280ab013a0ac445482bb1d66429215dc02b0fd61fa415d89610d090aee01587e9081a102420183fb1c0217c421293a121a10ac620180430496418c34d80010c6e4d5c9db8237109a11a41af858508fa2bcc389808083b33acc81c41cf8fd6392a060c0a9045a073a054c22d08061034298804304f60084641809b903641ca021c09b0086008405480c1038502a602180211036026c054802b0fd61fa460981278d0e03060ec80c08087026c054822d00561fac3f4840d08120fec15381270a2a0ac402186871826206c00f884106660aec286842b0ded0aee2988c80808700ac3f587e9081a102411080430445049e158809b015200ac3f587e90576206c0938b971825010e0218684857708b420683fb054e1fac00f80150f5e049c37b8431289e2372158c22d013610341fd82a70fd610240e18c2f045a026c0e7c40d07f60a9c060409b8152418c34d8003000200ac3f587e90c7a18bc00c801b002e003c40d8127038607b4552809b0d0a10f40e785550ea20c0c3ee41cf9082073c713840907f62104199890f0a621f9c84c82bb0d6a383a0e7cf1700123e2a093c02b0fd61fa4206840918260884343409b8136003c00d87eb00561fa4001800103862a9434280170a2a21046d986f7013a049a04dc017003614544208db3001e1fac01587e9000600040e18aa50d0a026c09340a9a0c61a6c001800100561fac3f4875f038607b427f80190036005c0078aa50d0a0ac413e80a9013608d44369345039e14544208db3024f13b40938082839f18f420493ff00561fa431781cf0ea215546248d731ade2ca46a480ed0e763eda0e7c303039e1eb2158c4ff001e006c31e87eb00561fa400180010ebe070c5528685087a102400b93ff103600640f690631a721bcc37b86a5092a02ac04e82b10ea21d3c18185150fbb1eb440b8f0300123de23d6c40d0812100c1fd8d9c85631a6c31e862f08120fec2aa8333056236cc278858508da0b6c5c588c285631fac3f487e70fba31245448d731ae235bc6b68b291a92069c1e485ff09920af42b68349281203b415887ad1f7534e68318d3d0fce34ec34d853100561fac37986f70d4a12541288e831a72436a27fc75f038608b43f5840d081213fc010852b185f00541148c270ded1d7e116802b0fd61fa43af8c2f09fe3cb4010852b002a1ebc7f28ef10d0e0a0c80381f5194530be01587eb0fd2103420480190036003c40d82210d0e401a3afc02b0fd61fa431e840d0812100c1fd875f0032006c00b800f10364ffc11086871d7a38047868b01022a3e0a3afc22d00561fac3f486410c5e10341fd84ff0042007c29580150f5e068c06d86871d7a30bc5378ca30116002c77044ffa0c61a6c116802b0fd61fa4206840908060fec40d80c104fa0a9c0ec84ff03c208d43438e010ea221b47a5909521a24d743af4db580be254a437c02b0fd61aa443786f29afb39040998c249af31ea46bace930f29358e03281589a4b20741c44d238a8a13c2672cfd91b16431266fc327021132fe02d8082993b165427247af881a102400a87ae982714c460990cc9903435c12790108d6705c413e80ba82ff05fc359812c98cf05cc09f943901f530f62938cea985330f407d4c1f8ea6191a5f9c17304720c3404c4b9d8f0a32025b1c069048d2afe02e8006957b01a41244a1b80663e1250cc27b00fd215e24c8f06903714c483b881b081e40fa40dc1010cca14c43f587e70c8218f431b881b0926114442b86b70d7239c242bc7eb0fce394435a8e529093148c447482f8d6e3b4240dc7e720c61a4c9a98eb326ae4edc11b884d06be16143d09082883b1ce420e4101820200ac68f81010d4a1f9c31b862f1a45201601084388ff700ac3f487508fa3098c0e147ab805637e2333c665028e2af22b4c69b0fce36ec3238875270a08e4772846c8a030f243ec423f8e6e1f5a080c1012105051e015840d0812051a0c3cdbb0c8e21d49c2884c828f10dc00a8cde82031fa43f387810cce05fc690869102021e143d48147030e08fc9c0872f216508fe3f586410c6e14c42498e7f02fe00ac3f488570e9e39f439c93812169061e29887eb0fd2190431b84931d09051e69081010f52199c0bf87870fd61fa435c81471c8a35e43f487eb143214c4015840d0806193c11f827b271a41ea0a3c1011a421ae4333817f0f0a1e043f586370c5e100c1fd8147026216ec7688d75071208ec3fd41478cce0404690869102fe051c2fe817f1d9e418a0a3cd2102023f3476b8569097e1eac3ee88eb028e502c3c086671a4205fc08087850f561eb40c387a902fe00ac3f587e90fce41ec397816510ae1d3c60f87392101061e3f581651841051e69081010f5615a43ee84bf113e359447e87a90cce05fc3c287810fd618f431b862f0a02051c2da8ed10286420464a87d10e72061c75580eb0aa1051e080866702fe1e143f5863d0c5e10241fd84171036051c0a1814b192a0f240c380eb21021cec39c8e131d560ccc40285549037348408087a90cce05fc3c287870f021fac3f487e71da2420439c8e3710ae1cbc83d4501928225a40bf87370ec60f64a0741019a421a44333817f0f021fac3f487e70fba18dc3178ecb0ad214042da8ec11b7217cc5b18c6d1c8e04c49f386bb0d7a12fc2e281010e6e) (q (ReplayFast.packedGroup 6 0x3e4c773882f836a06cc009882e908f06bc0d98cde908306bc0d8838102a120be103804c903706d40d78297016108ce29293c0839f06d455b81af14ce024454a87fb01da08cc075840707f20ccc0eb802d039d1fee0da81af03662e2451b808d15e91fd636d86dd075a1fc62f387ca8fd722f448947e98cc610da3f3c2990cba092400081ea8fbb18240ce47af81f6109441188ae8f5b15c43d5c60706cd1e5e2d68478829f0f3c302814f033d1cf69a2935d08461cf40e9475f80ae0334496874981021cee1d787128e37217c3a492408d0b15d43be46778d4a0c4a333c54709d919161ad88a282cb1754599940b02b61eec0b2836504ad190607e812a8c7b02e405a8609020a0f4c02f819e8c6f1a5411a462f8b060d74097458f8b0604aa2b4cf610f9a19dc29745318b061dfa295c64b0d0d143614c8f3a89ff1c2432886f0898b176c2f084ee8983021404084838592036a215c7090db900ae015858e882300ac735440f805633e2206c02b1cb10dde0158376881300ac3f844038056234a1fdc02b28090d9e015864485d700ac20842bb84be0912158cd7d1931010e09a8c028057010c20a802b0d8108866c98d950f0a364203ac4950841010e03a804283b313e49d541878bfe0f2424141838bfe0f24450417fa87a1f620a3cc0f191604cc71440a78d26029a096cba7189604dc62240758f5601d2093c4e90b6d010e0219082820302340458250815b033402740438fd21fac01580430d0a01d4225891b1a42010c641938d02021fa43f5802b00861a1c0f6868500ea418c34b87e720f6407c3d4812d27964f8c9a2827d03a61bdc39f873b015904069c680431906348432086370a6201d424987eb00561fa4342844b0d0e1e0483187e70c7a18bc840907b098a1ea42da850920d6164c7408ec11d8a3a9435b871b1aee05046f740c183ea0742056c4271d71010e056903f0086016c03a8413000d02b68399063015a164c11685851b72166408086970f02010c9a993cb26ae4edc47d8237018221e40f68673024e1adc74441278a623392060c0750826010c20183fb1a4902b63c080430c6e18bc05685bb1b1616d2056d0630d2e4e0483186970a62030405690c520c601d4021802b26a6191c9db88df08da12549d98128815b1a5c056818706be20ba060c0430f0208b483181271da2362c0bf80c10d6e3aca060d0630a62051c060417f8a6205fc721814786ca3f62093c40307f6362c1c440c18d2e4d4c5d188cf0f2902b69a980a9919e4d5c11b86b90f2901d640d807520e5026e1b2823880eb026c05480748137026c0e4840f0fd61904317840d07f612d415386f680eb01d440d840f20c602b48258c131d66434a056c40f08061034298827b0136072401587eb0fd2190431b84090d0e0884249892c80eb026c40d906300561fac03a86a50de609f424a80ad06ce4172056c40f0ad2412a054c02b0fd61fa4320863d0d0e1a1410e84528137026c175901e80eb1a94646404380561fac3f4840d0812100c1fd804300ea02a4207881b135a412c00c8126815301d4021840d0812100c1fd8021135a02a44208431030502a603a802100363cc4320840d002a036c31783fb003e068c01587eb0fd210241999037015210c42168685028e40c40808667171e334439d8ab0815301d4010840907f6007c1998043080610344d6802b0fd61fa40548687018210ac0c140a98042102400d80150fd610341148c27015901d601587eb0fd201d434386850152006c21580ad91e61bda054c7eb00561fa403a8685087a1a1c0f68043081e302c05480171f3202b482988410ff614541818816815b14b4188881681531fa43f5802b00ea1a1c320862f171901d60218075081e206c82540758392010c83186410c7a18bc206840907f6007c00a801b27fe068c06d8229015210f4215842d10820ccc05680751e463b847a781f5062230d466c80ef160d01d620483fb0392210419980750fea073c0fa8f1706223ba20e7cc3f1a12023453c407588120fec0e483330c7a4ffc2988075039e3ec47748fb70d2607d439e8f0e839f0c4407980f11e2e07d457040758fd61fa403a8e0319aa19a4702407580ea1fa43cb873920a6060e3548c8c815b10241fd81c910820ccc31781a30fd210342018f4b1c0243440c1831100ea08cc39c87968153072405488410862103400d800300561fac1fd864f0dee1aa415340a9881a10240e480150452190400d80db003e010c001906300560fec19980a9086202b40808667171e334432781cf0d52414a0e7c62f07f6068c3f483110e762ac479140ad8a621034204840307f6412c8668e0121a21a4c188886e8153103420481c9002a08a400d862f07f6007c0d1907308120fec0e48333020223742868cd11f6e3c5c07981f51871010e3f5840d08120fec11680a9015a007c29580150036010c37b8c270862513c1148841066603041418f4b0a1a3d3a060d0310a1a40da021c0ad002a02a43d680ad002a08b429580a9081a190431e8409008608a4674845b0981010e831804304961a6c11a886d268a211a056c0a90086418c40d80c1002e073c13e80ad191a1a94125869b046a21b49a2802b0fd21034204840307f607648188e0103aa0c0c188875121a10766125869b046a21b49a2802b0fd61fa434381ed03a207620e7c0c1002e) (ReplayFast.packedGroup 6 0x1d643f081b1036a294c0d78bb904420694321840b21b220fc2ff89430cca3d8461082bd0a31250e0d781b1177217fc3f081b514a606947658c21057a132453d88a112861ec43b34ecb835e06c45dc85ff0fc206d452981a50fb225944b4896b119629ec3b382af0f622f8447e86eb097a305a3eac3930fc21e9c0d781b117720eec0da8a53084e088431f8407034a190c20587a1107e3b2c7b0877d0efe308439b8715057a1f544b1896b166629ec3dc83410b9a2fac766c72b18313b2e11081b1036a294c0d78bb91d963c64019803118121a0c5e54ecb836a06cc7658ecd0d060132766c1b50366013a765c00f00223d4c0b98fb89d8b01540188f189d831a943d14ebf836a06bc52e82bd18f53af60d781b118fa04d46004043835e06c40214ebb835e06c40d98acf026a2baa75ccc230266325a71ac1330baa3262213c1af036206cc57b813315b1088631c84010f021f340da81af034a06c4321840b036620fc3ef8eb31d5631e45548e4117fa2dc42ff85d5084e0af415c82af1c7a338c1108f610cfe1a043758e3f1c4638bc2b68033098e023447a87fd0189109e0d88bfd0c7210043c087cd1c8217541cf81af18f217fc1e481b316e206d455487df034a190c2058eb907e229ec4b58943281e1cdc75d8e3d1ec219942138e3f0cfa388c263856b1141109e0d88bfd0c7210043c087cd1c8217543c181af18f217fc0d98b71036a2aa43ef81a50e7215b471a88fd0ece131c25e87a91c4610747178427212d3aee0d28a7b124e06cc5b881b5155218fc20384c91aee2284332856d0efa38fa75cc1af18f217fc1e481b316e206d455487df0c7e101c0d2834506760d241a08ce31bea38fc6e38eb51c7a132475c877d1cf21cdc3a58e31281e38d42ad8b7a9d73199434187051c4624942b588fc9d6b190c205867f1ec13ace0d781b10f221e1c1584eab835e06c43c28043808631fa106c32905ae0ca43528eab0cba1d4457c881906ae0834759879d06fa180432784150006105c2db81eb0c720a44175420d8cba1a941948eb306fa3aac3a88729041a07a40f280030522490417586391c11083632e83290ea220642ba877f0d4a3acc1be8eab17460584106864f15d20bac8de84150826190c25a4eb386520b6a755c3731b720eb416a4ea586960cca74cc523112128662058401036206d450c4e978bbe1c4a749cdad24c91cee2ef873a9d130dc416c4e85835206b40d38a43008e2eba741c6010a9d3a061aa857d025d39fe73f8f0b03e63bca73fc1f103f640ba73ec05301b52e363578b8c9cf30d5c395877e9c971aa472544cd887213340944e718d3e1e922cdc43b0b2e166a737c479099611ea735c69f0f7e1e8a734c38110f1399e17d87349cb30a6c14582ea9ca70b641a582da99071a8c6414e518d5639a2469c3cb038e234c0e24e4b853e09223d6c4cb098a13c43d684ee9c8f1a9c23d4e4586fa0c9416d4e4384121a2271bc1b503620202715c2fb0389221600a88849c4f0424086801f0a99386600b80b29c27148c2928fb49c1f3c2422190be9c0b06d40d9804c895706d40d7801b095602ca602c1af03663012361c7a90d85380e621869b1ef938064148882831317fc1e481889bf30e7c3dc4def8c7e18c433086630aa936e61b9879e9b670d4c1a581e8824f09dc0e340b98bb2180409340b7816e000405c4d9d86e20baa6cac44b002a10da6c9c003000a0b3416080b48a570b04162852a9aef0af426487049ae70d242b6811d0aaf3db406445538aae18ac2a94d71882e104c20a8607096a18ec2a64d6f8826105426684b49adb130c2e588f09a93104c316862b08a11d8e1a487629a770044088494f9a920b6c4a783cf0342150469d4d4987a604140d08d3b8c0a13c213ac5790ae210e2137c27504de0baa136c26d04e60baa26cc4d91d323d8258ac0190cba2c5269cc6a7095a11da692c52509c534862468277010533e610380130cae145c0e283b719d307a41e8834b00552bee02d8afa8fd31fa409485730aa133962ee87cc8477096c11d423d841200040e1823d0a2d08ee1308657041208ec0f283cb038a0d2c1754c4984c6312266fc4cf0dd6091412d82651ec1336635783d107962af2625c0690d5e30fc0e381c3048e0e846254cd58de21bec668c2c51ec131163048e788fa3098c3e88c27188a071a646cf270f71320e0008c49848e09140e181c7187e0e846244c4587423112640c6a90489312e3578879048a31261e68c4585820baa61fc1c706a6070a61ac219038530be10c81c4984f098c3e88353038d304e00b8c0b89e213bc2b88554980718240d047e980421fa25d3c207172d2e8e00c865d054607aa5cbc1c3075207122a5c54b021d2e3e10481c2971b01a423b4b8b8742071a5b1c7510eae2bd62ba877e956f0e9403f4ab186b20422487c6631d2d23ce3ad87eb0ce90a5e2c9890e8303018414b80190d5219744798180954b09241d1824492c31aa4123491b8cba084c76349138d52197437d490f88da231646284e691bb198c01081e711ba09220a5c3a502961c4a479c1e711bb09141e588d3869a21ba082c3d3020a18240d148a38d520a6432e88a911460f3c0a681a3048a00740f581e7063a21ba451c6a90532197445487e704920f4c45148a98c161bea451c065034121e63578b6290df0b1c1d182ea909b))) (q (ReplayFast.packedGroup 6 0x6bc1b48139026e06c44d1864308163d846478bbf07261f840da8a4303662b1411081a50c2212f42638bb3175e1bac3d9883f17522ef41de82af069214621ccc369044206d40d781a503621004321863908163aec3ac89b5175a297462083991d7a0d2435a8611099212f42638c7b18e631bc3758569107e313c02183c7055e0e7c28c46b586d23aec1cc8ebd0ada31040d781b10eb22eb42e481b514ba08840d2883f0be623f43138969119a204c3ec83db1d961ad463780311d9e30da409c3691d760e6475e856d034a06bc0d88759175a1724620883f0be6189c0da8a5d1d7e009c35ac8cd01950e6662081af0eb20da40d8881307321ad4465c5f3107d0e660d7875903622eb41b48ebb0c7e101c2b385610ad631d463b8c6f107e1ecc75f88cb0efa1dfc73c874b0e4e316c63280430732037c1a083c31231232e3d98ebf035e31ec40981b514ba19943418c370062032c40a89250e091ece321840b0f65204e0d781b514ba190c20584c9098e31ec63787b38cfa3d8235ac369035e06c43ac8bad0b9206d452e8ebb034a190c20588fd11d6189c4ad940b119a2c5c35a8c7b1ec23ad433e8c3718de0ae476546b586d206bc0d88759175a17240da8a5d1d7608842008639057a1ecc38a87cf008622d435a812d10260cf462d4813835e06d452e84070802032c0188301037e30da3d9c1af036a29740d88bad080218e46fc8c7f0f9e1c9c3948c7518b60d047684759836a06c41b4813514921ecc5ff84c9057a06bc41f87df0eb217d475d82210c7e101c0d284010c721f644b3896917421c14332890d0f9a010c2e388fd0ada3af43bf871512c62ccc4b481a50362171c3dc88fd0732159c5f1872b17f51ece0d781b1107e1f7c3ac81b506d204d452489a50bea3aec1108643081606cc7b08665191e1f6402187a112ca25a44b585c721b2232c3d98ebd1d6a19f47628bc28f6706d40d88a49034a0d242b6876711fa1ecc25e8a7b17f20abc3758bda8eb306c40d78ee486d306bc0d8836918f23b940d8836917fa06bc63c89f10c86102c4098e3d1ec2323c6be839f0baa06cc5b887591c7e15b41a48c41036a2aa411081a5107e17fc3ec896912d623f453d84bd055e364671786eb1b2114062ff8500991f100431c86770f99204e0d9836916e21d6471f856d069231044f881b117fa06d455481af18f2101c0d284010c72102c15e84c9191a35f43e68ee702fa0e5c1cd815d1b8e35447c280250062338c0df8141045609ec32b932082fb05f426482bd11420fc40af88151d0e204c0b9811a82fb0af40be4c8d857a0d241cf8c8d02fb05f40bd83f1102a204a646c39f0baa132415e856d069222843138179119a204a3accc4106d206cc5b881b117fa06d455481af18f2088431f8407034a100431c8c8f0eb20d141a08ce31b8e3ad471e883f099217fc64687cf0ef619146be87371c4617542b58186991b06cc5b881b117fa06bc63c81a50e2a1cac3948e311afa173c2b38c8c988306bc0d88b658fbe20fa3acc3691dce323c3ac81b316e206c45fe81b5155206bc63c82210c7e101c0d283f1277e20547438c971666388c7708ce30062245c7188c410efe19f45b28e3c9dc30da47738c8f0eb206d455482211d6a3b842648e3c9dcf06bc63c81b11dcb0f2441f4c8f83620da45fe81af18f2100431c8397073e371c6478d7c9dc306cc5b881b117fa06d455481af18f218fc0d283f1277e3a1c5998c971c4619146208e310b9e159c07088a102ee046a64bc8151d95310638a87271afa17543dc4759836a2aa415c82bd19c63ad471e4369844206d40d781a50362109c3ac8133072229a41b4860f0c42185c2b3856b0ada32446438c9707b220fc5bd8ed714f60ae415e8c411d9e325276bc63f035e0d141a08c4118c61cac3224b7b8c7e101c0d7896b12ba1f5c39b877b0e2a1c9c76b43d9835e06c45bd4369835e1d64099822103620da462083d9107d380640a80ca87b3109c1a281b5035e04cc53482b900620e440d287df077a29ec1f8896b102a032c30887d886d306bc3ac8133036a29a42138221034a06c420086391c020da41ec833b06920d046348c9718c63ad464a84c9107e309439b874b192617e43eb896911fa38d4647c7290f9d30960d78133036a29a41c8863f080e24743be885f1c6a326433287150f7225645d08d7686d306bc0d8836916f70ef441f43698eb204cc70081b5035e29a411081a50362100431c8369055e0af462b8c950dca3b3c3758c87191e20fc3d284c70bfa1f343ec8e3516f50da63ac81331c0206d40d78a690722109c110863f034a29ec1f8895d102a3b2c6438c2518c60da464b86450e2a1ca471a8ed78f7232621b4c759026606bc6128c63084e06d453481a51c020e44441882907e220547658c871d9e325444b93c714f62574200863906d21f3c3968ed1192130960d28759026638041c888831052109c06f8c25023d3b460708027023d0da63ac8391026608840d781b10802102c71a8c99116a1ee438c86b518c604b40df827b045a0da2767c64308161a047b04ecb8066131c0654e01835e1f943f18c951d6a325a612c759035e04cc21381b5004e29a2611c0310572380408f49438ffa032a3eac0eb03920cca3acc1b10eb2309431c8401121a1f323acc1af03622ee41dd842707261f5461183490ada) (q (ReplayFast.packedGroup 6 0x20fa0aec1b102662ff41c987e1028e06bc5dc83bb03662b640aa82210d6218fc20381a50f7625444ad895d287a29ec1a4834117b62fac41f85ff0fae23f439b85671d9a1dea0a3c1b102662ff40d781b514a626ac0aa82210986132425e81471842305c3648b9c826705540ae833b02660f640b24133836a06bc0aa815d026608840d887e50fc2308464c86d10da6021a19dc1b5035e05540ae813314d20af4610822103620ad409686cb055e315c4df86e90c9d05960d7815502ba04cc1c88427034a06c4200863902ca183c30b85670ada15ac6488bdb190e3b5c41f8a7b16f61e0475987270f9505960d7815502ba04cc21382210d6206c40b2833b06920d046348bdb18c620fc0be82b11c6a3acc45a895b12a250f419e85f919261d2c5fc8c2518410cf60da81af02aa05740998a69034a23f426487d718421cdc5fc417d8442100431c87290e2d05960da81af02aa05740998a690722109c11086b10c7e06940d88643113a29ec9df83f111922e844ae8e87192e321c0b2817d114238d42e9815f028e047c36880251842116c3328a1c82fb05540ae8133035e0e4411086b10c1a1c0c610817d05620da43dd417d835e05540ae813304421ac43688487191505960da81af02aa05740998a690722088435881b1098613240a38c210da21b541588165025905760aa8221036a06bc0d281b1036627c463c8b711552057438d884317b61f8c2b6883f079205f471e869d067a38bc5cec6e70c9d0cf60d28155035e31e40da8aa903662dc44218bdb0fc615b438d815d0362088441f83c902fa38f42ff833d0d6212f40468845056a354436982b10baa23f44ad87bc908b22743fe80c690871c6c19e815d036a2aa40d98b7102aa0884358863f080e069477388431db61dfc3328a1d1c7a058433e8ce300aa00c4788484382aa3b9c38d833d02ba06d455481b316e206bc63c82210d6206940d8883f0fbe210c71e82bd02fa29ec30b856712ba38c43de87271c81210e11089f118811c6e19e815d03662dc411086b107d60d241a08bdb1b8e1c6c394872b056238c407088448e3706cc5b8834917b60cec5ce834519c60f9c4f882210c7e101c200863902c21c6c71e87cb18460ac219ec221080218e438a833d1c821c5e73887ca867b0cf45ed87171c621c5438cc63f0c72144a19ec715036a2aa419e8d51056a308c71e87e102ba06cc5b881550c7e101c0d2877f1dce058433e8ce31c460d1464b83f0867b1c540da8aa90c7e101c2008c9505620cf415c82bd19c638f40b08bdb0e322c646e3433d992a0ac40da8aa9035e31e41108c231c7a1b5471484c3067a1ff4063808b011a364219ec221192a0ac40d98b71080e1004421833d1b8e09dc1804c238baa1f840da8aa903662dc40d78c7902aa0884358863f080e06940d88c8d09922f6c3bf866516c224945d088151846338c3228e23107e15ac2ff88f4992b088420086390d9e1e943e5415d82aa08841ef83e107360e5c0ae839f1aa2371c72086d31c7a32540da8aa9099206cc5b882210d6218fc0658f85102a159c2b689251c622f6c38386651cf132560da8aa90366009c5b84c8f8f7a130c7934a1d857a132450e4c7f836206d45298bfd02aa088415a82bd17ae1b4c6104c778da23aaa632c4c311d6231c2424bb5835e05541108e6b175605fc09a8ebb0e4e31d40708bb482ff05545d58ebb044239ac38a86b1035e06c441f817f0e4e1ca45fd8be301ca2ed67c685990f423dea0bfc1af03622eb41e485f500863aac2e3817f0f692eae1108e6b0e2a055435881af036204dc09c883f0f2217cc1de8bab177e0e4c3db817f82fe25425d5c1af036606c456287270e522ed45d580e51f190bb60d781b102aa20fc5dc83bb084e1c540d283611d661c9c3948c1917d60d0407293bf27f20bb2610c1af036230840998c94988324645fc4c238062032a5fcc63f080e1df4384822097b705545ed8e3e856305540d781b105612fbe132824297b706bc0d88eb8973b05540d781b11bea319409a8bee93db31b4392c8f90e4905560d781b102aa3f2a4d2c27d016d259e0308e4a92871a7438486510de524862a184f092331a749f748cb8d3a0c4a462c4ad1c8d1ee60da81af0f71219e15e870290271b1c32747b9800a000c05947b3882e0b6c32784f1064e37ba3d0c6a100ba123423c478b85b2248427747598c8618e420a8492895706d431f8643036612ac00780ad009a08742284705868a308a110c1b1035e05541108fca8d87231423545698b264e02222c6910d850e66002864e86d30da45ce8c7886d31e2c3c38c9a844318fc20381b5035e06940d884010c7206cc1108369073204e409b8ac5148611145dd87e5057a13242b4883f121a0ef43e687d9177e258c4b3943d0b8e0e4c5998ba1113e1ee4382856d0e2a19943bf8bbc8d6b250c47a456983620da40d788ca888b0da40d781b111960da41cc8139026e1ad42b481af0362268c321840b1ec2323c5df83930b8e1f840da8a4303662b1411081a511fa256c43387b9088a2ebc0198759177a3ad402a87a11e311d6638a81af036218fc31c87170a262ed2222c715035e06c44d1864308163d846478bbf0cca06d452181b3158a101c20087b31d9e2ef45d2871900620ae422289ed17551ad60d781b303622b142b5856d175e1ecc5de45698732) (ReplayFast.packedGroup 6 0x3aec1a487e3044206bc2618bf70daa2f3c15a883f079205740bd413b844205540998135047e06d40d88a490bea046475d83490ada1f8c0d781a502fe130c5fb86d1008604ec3c2883e827704d40d881b51492069475d85f5047e05fc2618bf70da2010c36a813b00620ae4358817b0f7605d44ab8829023908fe0d885c70b8a010c3688bf682ff00c415c817d82ee189c46680c882f706d40d88a490d62069430c84c317ee1b54368813b008629ec4ae87ba82f306bc0da8a5d02aa08840d8817b1d7e0ad409686d518e2130c0bc417b826606bc0d88bad0b9206d452e811902aa3aec1a487e304421ac40d2883f02ba05e426184c9097a31c463d8c730daa1b44375812d0086313c1cd87bb078e1c720bcc155026606bc0d8883f02ba17cc5d685c902323aec2b687e304421ac40d284010c7223f44ad88b50e2e010a0aec4010c721e043e58eaa828f00cc26386b4823304cc0aa82210d6218fc20381b5035e06cc08c8135026e29745758c7d028e0574322877f02c231bc3328c7b1d7e08fa0aec13302aa046409a81af026e31f42e482210d6206c438a8bb5107e010c2f98eab073e1ef44a8943d02ba0f6c3ec415d8e2a04640aa8133026e04d40d78c7d176a010c1cf85c904421ac43de895b028e06bc4da81b315d606d452e863f080e325c637868302f5051e0998155023204d40d7813718fa06cc57581b514ba172411086b1036230dc01881470e2a39ac5da883f00863aac1cf87bd12ae20a448b8c750e56316c06f8f8c828f05540998119026e06cc0d7813515d606d452e8031057231f431f84070efe051c06581af036a297431f81b315d600c431c88111052245c2898c74828f13242638c7b0cfa31ba08cc13302aa0884358863f080e06d40d8815d02fe1dfc0a3817d1d76292408c81790992131c5ff867d17e905e60da81b114922f0c01882b90562032208cc1b5036229245e1803105720d140d78bad080e18fc3bf86650d620694200817302f21c245ff87e516c2287449289271d0e21a408c8201036e0b8c1808be2856306d40d88a49178600c415c81af175a17d4203863f0efe19940d286390366205446689250e0e2ffc33e805517ea3b4c2b586270b86144c5fd417d880e18fc099817f0efe19940aa8221035e06c409c8ba502fa1c245dd417d835e06cc0d88155026604e456281b5148600c415c82210d6213240be8b60828f0554099815d080e18fc0bf877f0cca088435881470c8a0cec0da81b11d7629245ff82b117e90cee203863f026605fc3bf866502aa088435881b5035e06c40d9813914862b145dd8baf05630af411fc4c916c200cc0bece01124905760d781b11d7a04e45de4147826618fc20381b1028e30040bf8160828f04cc0aa863f080e06bc0d88139177a2eac0b0413382aa088431f8407036a06c409989ab17fa294c0a382b9057a2f2c610815d17b619fc0bdc9190ef905761108133028e05540d88bfd036a294c15e8c2102ba0ad45eb86cb05722f2c1578be107ce06bc5dc81b315b226ac20383f90ada05ec08e80eb01da03bc5f88c1d03ae0ccc3a6864e82f704cc0a38c7f056206c40da8a53056a2f5c110815517fa0af461086d5181e17441f086b1104e2ccc19d87ba82ef05cc0bd8e15023905760d881b514a60ae45e582b517ae06cc56c8407081600940198c090d0209dc1154147835e06c40998bb903662b640da8a5317fa26ac0aa8221080e102c0ae814702e608fc1ef838f071a2f5c5f586cf02fa2f6c2b68177023a00940188033179630240df8b43045505de0d88133028e06bc5dc8bfd02aa20fc0bb817b07762e6211fc1af03620554099815d028e2ee441f87df02ee05ec0b98bfd077606cc56c863f080e069411f82ed17b60cf444b8883287a20a43eb811d0e6e159c3bd872718310bb62b68349111508fe0d88133036a294c0d9802715b105de0d881b50266294c0d78bb9028e05540b9815d17fa0eec0d98ad9034a100431c878106c21f2c41f87df05da2f6c2b68349110620a40b2c0270239051e0ae8147036204cc5fe8155035e2ee41dd81b315b206d452981a5080218e40bb878106c21f2c41f87df05da05920bbc1b1026606cc56c81b514a6009c0ae8147036204cc5fe81af17720eec0da8a53044218fc20381a5019220540bb823f17b61dec19e891d1cd62fac76e838d07e108fe0d881b50266294c0a380c9102a05745fe81af17720eec0d98ad9044218fc3188407034a0fe43f183491ae60fc407580ed01de0e3c5f88c1d17ae0ccc2a886cf0f6505de0d881b50266294c0a380c9101a50f440a8bfd035e2ee41dd81b315b2055439b823f17b635cc0bb87d7107d08fe0ae81b102662ff40d78bb90776069419e836907e20e3411f4369836205540d78b64867b06cc0d8813315b20d0411fc17d17d505760a381b102662ff40aa81af17720eec0da8a5302ba183419d883f067a0f64064880d06d250f411f43d9836606c456c81b5004e294a1b4c33b036204cc5fe82b107261f840d78bb9077606cc56c82210d6218fc20381a5101e205459983f10f6e0d2438a877b17b50cf609981b1035e2ee40da8a53011a305c0458be102aa20fc19d814717fa088435886eb0a023bdc610416597b60d24422415d836204cc5fe82b1035e05540b2815c867706bc0d88155056204cc5fe81658f0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7025d8c52d01f52ebe6d7925e975b16cc23d4bab8d2a1a649424ba1a44a1a4491149ed892a27b25cec6910c8d2e660f5834d03cd2dee00590e884570b341154b719f8e0a025b2c0cd00992d86066807e968722bc47086d68457079c0f5834d04552cce8ba800922012c66005911095d339dc9364abd801a002c8764ab1801600348774aa98706091a524c443193d075e0eb8050943f24ac0264a1d85860baa4f8c00b001a43a24f6c27d272525761ea819e92b70a7c9c94957853207aa4a8d14312830034898492ba69e04ac2c08050924f15c428549258c5218cc2a7492380fe020c2f4871292270bac8de863f0a9d2446248836691c7180c75648dd8a2a363245ac43d0a2a0d82451c36f0752091a44fc47b08ee18042ed85b8910f01fc659808490d30ea413d486786ae1dfa422c6e108ae020a421c1b11c15210634c8c6c907f0a440f248318ae2144a40dc7a90d2227b2407c32903c920161d483a110f1060e0d381828fdb135c24947958f521e523f3c32b15f11f961e8802a8fc300c454b47d187960baa320c4890c811ef61d287128f771e641d387ca8f5711ec73787aa8f6f007418e8ab103d11ed6314862b0a251ece31a863b0a251eb60098d8a8f2f0d3c095478b96a203bc630474d89da1d34278478787aa068a3b1c2c301b51d362ec85128e973b7c0048f1c8e9305a4175473d896a180c30384f084e309e413882ea8e5b1654235472b86520b5a38ec749010514e61c188508893007c22485390871066e0cd82568e3717642f084788e3307cc38347178af61dda383c31103a60c3c644470580ba128c24484768e0714dc276428791020a1a36bc4250d9f125474f847a8d970e0c16c44278b5a109c364c7ad08f51a0e1c082d88a23007c21c450f8a2218cc28746458b261a5c9d5464189160d9a30cc6190d321a548af461780ba185a30cd14d0d22452230bc5ad084e1e842458e508c1f003489945ff84ba0a3412245f58d3607da0c1c7df030502a634a80a88be71f7c49541758ace05d2176c1ab05d917260d687048b8f0f2c6ce44118036304a0c3c1a7030d103e32a84108673016420740438672010a2dfc1ad1ad916f61e687d08b1f2374487417d8ca205f20bcc2bd02f1163635293ee844f1a8c5f7413b8e5204ea112c227080a08922a8c6a515d114c61328c8289ff01746904463869e19020c0c181174510a634e84fe884f1aac3cb441d80c2206a1f3c1af11450f7e35487e687b70a6448943d98702358a1ddc69b08d10ec6032891082c30d6c0b0439f8af639e21c9c01f18090da632a8d9486c3198c4024349905e33e219ec06510810cee1ae8530862b0d742c742b98d5e2af215ac5eb143d0ac620a87ec847f1cf433a42219d36148c68c41d786b204aa0bfc3b10bc61f320bec7090d0d05ee1b78e5882f313240638b6710cd05de2df86290b79059614881ea82ab14b4211414786560b5a09dc3ad06ae1f2c319877e827317743e54137857e0a9a099c1ab06824efa096c2770385046616083d103ae0a9a071c01505d1010e1e3856101e21cfc0e5811d062a221c4124027835e06c40aa883f023205540998027026e06bc0d981b102722b141a4856d036a290c3f182210d6206943c885f3077a010c5df85c707261eec4ad895d11fa29ec26184c9056a2ec45dd86d50259010e01383bd026617cc3c8811902aa04dc0d781b3036204e45628349036a290c3f18221034a010c2e28bb10da21b5c5dd812d057a0e3c28c4043844205540998027026e04e407183bd0be61e4408c81af036606c456283490ada1f8c0d28401113e189ca1e8b170fae1cdc39c8bb7008606bc0d981b1158a06d4521863f0c621544075816481c706c40da81af1486130c2648bb10da22eea021ce710f15009e08c87e30266055411086b1036a06bc0d281b11d7615b409d871501c604d42e48a5d107e17cc0138033098e051c0bb88fd07c20ad44ad87bd025a1b4c0214027826606bc0d88155044204ec73580e3026a26d441f85f3036a29742e4871502323aec2b687e30d620694637802708fa130c63288fd0b32117c231894112b631cc3b187b5010e107402186cf0c9e10a48514027826605540718135035e31bc0d88221027626d441f85f30b921c5408c8ebb069215b43f186b10c7e190c638802702ee1b24368804312461994418845082ef06bc0da8a5d034a31ec75f84c90d6905d6070815d823e140c4718826804f06bc0da802714b9038e0aa81331d7606d40d88a49004e06bc0d88155044204ec41f8133175a17d40da8a490e2a046475d83490ada1f8c35881a501c605745ff817507c20ad45e786d50da62fdc647804282eb06c40d28ebb036a29240d78bad0bea05745ff83c902fa130c0bd8c7717ed057615e84c902f9038e0d88155044204ec73581331d76171c2e1858d00862fec3968be301c63e3209dc155026604ec0bc81350362170c38c8bfa827706d40d8813302aa05e409a8a4902762ffc26482bd0bea046475d83490ada1f8c0d28627119a009c0bb80c8827706c4099815502f204d42fa81191d7615b43f18221034a08fc09d8bc302ba189c47e88cd12b605fc0ba8bce82ff08fc0d886b1080e1004369804311fe2c645f14175836a06c4524863f0c860ad4065802500662fd4340845a82bb04cc0aa8179026a06c40da8a490232) (ReplayFast.packedGroup 6 0x27c1e9814307f64a340d08351069a00443168e7d02fa352400346698d62011c81d861d07da0fa41f181ab035206940d680251442289c1d283fb0fa20d441a68a2b147a28940dc825510f621f44318959040223fc3348a3f14761b4465f44a9835606a40d682c3051628840a181a10c521ef212bcb7d15de1ac40d580470352069c56283a5035a288c81d83ed07d20f8c0d28303004a033406b80771e760fec3e88ae304fa0d34573812704ae2b8443d81b910c63ca425481fc95df06ac02381a9034e2b145be83a520762bbc2f582b5070e1c4a577c1ab008e069c5be8afd035606a40d38ac5074a06b451181a501ae01e403b83fb0fa22bbc571834d15ce070435c8ae1037240225bec1ab034e011c81d81a9158a06b451184638d5201dc1234047a0760d3c0d2804707a6118c07e862b0346067c5be864d07392df6030838107620b640158246808f0d3c0d481a7008e15f4095801116fa38f44d187649c7b016c06b8077000e0fec326824696fb06b40d389710ec9011e0d38047035a299401c89bb0ec9011e023816f09da2b7e8328f6f09f241e249fd0911f56149485e4047835206b40d3805b008e290c4d18adc808f0d3c0238adf07f624fa56fc25d01ae32fa49fc2d905f63dbc0068fea8ecf016c13182408c4708540e140478e2a011c56f862307da0fa40d481ad034e00940008011007e00e418a8a551486297c536807d0cda295c3b3893f10ca08040dc8a5b05a6258256fc1a9035a069c02d8007134601e44b84047835a069c21e804700823a144b88b7c85930ebc17582c70592013256ec039000d2aa628384ee8f0b06ac0d48ad915ba1e1456f47d186961f423fac69d0e161fd23f2c34b15521f949414e3b8f7e38d634f879e99f30b5c16c834d07f50a7614e8cf89c6338c471a85950b2e4c0271ad30b0b324bda718d2352456164c9144e2f9c5e48449068593241538bea1485990b2e49da14ac6af00d20de414a4e29803a042262dc4f1106213ba3d5c7ab256e48642cc92ae8f571eac2cb8593242d1eae62d921e8e371c6c3d54e238bb611bc2dd4e1580d21abc1224e1185e60c6c16b4e0186561d5a333c6670a8e0cac0a38d3b1bf33a0408645b98b7205da6fac3290cc21d5a6f7c2db1d4a0b626e3d299253e13e48bf45b98b72176c5c64d9d8df61bdc3288f609b2b05441e982da9b23098441a4d6d840635b25f1c0b117c602d26bcc38d1af135f62f287129af30cfc44b4d73803a0c9c0f14d6d84b6070a469c2fb05ae234c16c4d6387a20b141754d5184120712372c2090cae1b940f24d258102134404e84c09a4304bc08446c98c921b2423c47ab8ae21eaa3cec6a50f3913a62ec84e9124d326e0b980928be717e42f9422b8cb608aa0bac5cf02e9061e3ef8186881f007c2074c8780b6326a488c41512212e9e0098ba6884f1aac21344ab80ba12aa3ffc6990ffd318e34a8c6292af19744ab409b8d32026a554c6ad155117fe02d85fe815b003c0564bad80ce2eb2382c065190d112632a8448883b1a9c38241818302006420e4847803a211a68cc0cd1d6d031e40a80c6856f105415b495d88264dea4a5c015019a015c4a584b101664e4c304895c9a170a6432e81e699bf337c3794cf9851a0baa26cc2cf09b133a63df879c9827016c6094c1780b6305a671c061048d33760018c1e996716147234b2f882a2cba64fc7bf284d326e3568c1699331efc36d4c77a6ba4d142108c7703a12eb63558bac992f37fc08f4ac3838a071c0f6824b1586074264ac1c5038e081413644e38a46138a60fc657183d1e563488794991f323c993869b25a5323e34c86972599323649289269917165c99342b18ca20ac263ac6a318e9321e351826906ea091a641c1730b3523862ca88e11186342a63fc2fb024d31f632d8f5498f71a6c34b91e698f31c243444c7783da38ea63ac26b091a1b72115c22b0e12303a639c7bf0e6931c693b8697250131be34c869b265931a60b9813e98cb318c48292e698c71a6434d932e98c317942854c5b8b2a4aca62bd18b0d2e460a627c699240531261b28f4898830c0c08646bda7ce1af261bcb1712d52e9e4178ba6900320044b54c1d8ed21cca609cc131839309613181c698471da43a74c218dd61a220bfc73302fe1cc25d3cba71db2081c1db81e9038a0afc1e88db305d5307e28b8209038a33a40e14c1d8d52312260cc17327e5305e6248c1384c6210a607c4b105461bda17fc2ff038d2446355864e8fc723e439142ed8fc60bb245cc48f12211ec612782348ebf033449145d78d3645c22c5d3a31cad14a61258cdc89fb1a4c27e4437819a0202115c94b09620a8c5d18b15086e08ac31e4437929612c41518ba3162a18f4024843689fb1a548c844e587a20a9a21fc6330c76124c3af415f89f2139204ac17309321a4c68e885708d214a428e843f117622e49e9809501320abc06587fd11ea162c27e815f0f62175a604c2d1059e0142602c00d236d30061a8877e97ff00348b0480b8932202c49e4bfd801a466a5fdc51512792fe6004911a97ef125405d4bf5893222325f8c881051101d603a939297df1a448dd4bb182e62ec25f1c60b033d2f8624a8e1097b71a446bc4bd785963d825e7c4f91a492f2e60f809497870f443794bbfa40e00348b24bbda346003493244a9812612a40ea4bb58452)) (q (ReplayFast.packedGroup 6 0x6ac01c81a9034e2b1402083d300924a34023810515ae068c3058059035a288406b8ad5130608b403583a5159501ae0d581a9035a28844c180070ff2005401e8ad108363cf41419020809300e40d481ab035a28844c18011000e01240368ac8809306a40d581ad0072288403580490022260c0d38ac5008e010400383d3045a035c3c4806f00ba068456986050c162b6456a845f1e8601cc1d78aca80e709f41418d73204d01ae00881ab035200e44c181a7158a011c020810515ae001c0d68a21045a2b440298119159608bc567814d0c0a182c56c8ad5086a01bc02e841b15a6117c8424041835206ac0d68039019a288201cc03907a60694035834f01fa010406680d70e924a32020c03900d603f41a7804107a6011c0d281ad00e6067c0d1814302d24d9c4bb82eb12560b1c1608973045e25d2039c03900d601c607e862b0f2d01ae02081ab035a01ac06680570cd101ae01c83d3034a01c403b806b01ae01e403982eb02d20ecc0d086050c160bc423181ab0c9a26544ce8989133e265c36f86b908be42b2039c047045a00e403880d700e601ac03b810500820f4c0d5834b069a070412b807d000e362c209899b1312261c4c6820103720a9c7f98fff063e0c742928dbf23a1095e06b83d3008e08b40d5928d063a139403e846304032624117898a80fb2644003407387a6050c1fd8319251901c6020803907a6011c11681ab034a06b4164804d144e0d3408c8a29045e28b40a183fb03420b3c30586f6808300e41e983e307ba18540d581ad0026004400781a3251a18ac302813102861e5c020840501ae0ccc51c8a2d14821cdc3c8820106d5010601c801107a6003c94681a30c561e5c0b481430262182c30281050026011c116861d07ba18540d581ad09ca46f41a5834d008228e45198a2d148228a43c8822f0fb2289c4b1807d11de28c422f859e808300540d5807700f200f40e082f100e6010459b8b39167a2cfc0388b3480e706ac5958b2516522c8c590807188be106c8424041835608bc5b58b0916922dbc5b681b9008100e6023822d035606940d681a700e200e4511816900ee033406b8ae300e6004c2728ae5045e2bac3e8803b034e06ac5738ae315c2070412b4073835600e40d3807100b22614003404188363fca01fc3d1143900e60b7834f00e2011c0d281ad034e05a4039843906ea004c00a8011008200fc01c83150256297c52a8a6714da15f433684ed127e1a346b18a590d1608bc3298a5d07960cca1bac07100b20dd4038834f00e610e40b48047034a069c06b83fb05d60f4440e89b5045e26c221cc059035a069c52b89af15b901ce038816f069e06b40d3807712e2299c3c4812b0b0215f42768f9b20ca149c292907d20ae005432f843880e301cc038800f019a0dd60d681a712e2001a1b6c9bb000d05b64db800680e7015c038c36d00e600e4038834f008e069c03580d707f605b41ba822f09510dd64da800682db01cc06b806b06da00e403881a706ea0eac0b684a9935e001a0b6c07306da00e403580d702da0dd61a781a5034e0bac1e889b1000d05b61b68073008a01e406b806b007218941f681a707e60ecc0b6837518a630c46268c59037251121bac047045a0a9c1ba857d000e105c2854375834e1cd41ba8adf13761fe21bac16f09d901ce0d681a706ea298403985e900e2295c4b88047045a248c3de83f307fe29741178a59074b1fe41534375835a069c0388a5706da0d3c02384a914ba0e941fd82d314b605bc3de8a6706ea17942ef8a5914ca13ac53486b709c229540e081b91ffd1ade1058f3705064062254c07108fa020c00081ad034e295c1b68047045a08bc52c811900a216040d381ad045a295c1178a5907a20d3c0b7812b06ea0ffc1d7c327054d0dd60d381ad14ce11f452b81a51ac61c4c53585e50bbe17ac35b8a6509d629a437084e1218501c61b6834f035a069c1d7807712e201c43898633275e04aa1b6c1ab035a069c5118077035a069c0d58a23008e08b41f683e907ba18540d2802515c60db4575822f15ca04641e882c3054e2b840e4831705d60eac57381b903fa218c6f68fbd12ca0d943ec8afe86db069c0d58ae3035a288c4c28047045a0f2c1698ae700d6035c00387f900760a9c57081c115ca095e0dc8f2905063f82023d03b00b6011a04fc2c30ded011e023903b035606a41b68983073a12a40d481ab008e0db44c1809f04ae0f4c81d810506ea4ebc0d14375835606a431486050c16055c56a8285070e0dd43e687851ea242dc24c8885214112a60d481ab035a011c1b68a211306095c231c0cd12b10db612b846306da0f4c02381ab019a01e40d089590c0a182c20a8995133a265c22f905e88c70db412b903b0286118a1b6d03b008e095c1e9836d095206ac0d6866992da001a254c011001e4a340a1896086db095c1e98047207606ac0d281ad075e097416482eb0022003c1a8928d147a05141b68a38859301341a682c886db0f4c1f183dd0c2a06ac0d68105251a28dc0988143148228b43c8873906da080610087d6813f40ec04f88508403224c4b5409fa07609ac81d86a30d62095c1e9804707da0fa41f181ab035206940128245095219a404f88ff13062b244ac87050fa20bac5668351069a2b6c56381b904aa21ec43182010cda2b4401e800692b30f4c9d7928c91ff) (q (ReplayFast.packedGroup 6 0x1fea108c0f307da20bc10883ed0c7e03cc42386310aaa13c42c2882f0a96179429683ba8bcb03cc4238f211f4a3e5c24c93e08a9718fc07988470c62155427885850a963c847d28f970b3f1a6c405454b87da18fc07988470c6215542788643096a161420b882f0a96193c347874b0ff6202c78281151ef5152e32e80f284a3094482c44638cba3d520e7c029039d0fa6104865703c901c6002807087c721340048f5687773c540048f88873320bc1f4407180e2193a080c32b021103ce07980570201094683784431df9040627086310c8612d41fc813702020fb4324840b04ee367211acd1704634d1c72b410181e601c408042119eee002478040718c6218e43528071067104061cc80f389c218fc31881b5035e06cc0798101002e11d41f186ed0dde0424085832b27121532080d01b09c2416408080f3001e12a2080c4e101e604041f6824b080e06d40d7840108160fe405880b304fa1bbc37584950dda0844013835f0c9e105c489903d0d3608c4561886d037e0b4c9ae8c771c0a206421284211c26383a108c6310c72387c0d781b102a24e2423141a584fa2b02080c0f3036a06bc080827d0162003c1f4410181e61384843902904224114080886d268a07440f68f7b036a06cc0048f05001e0132080cfa5049606d40d782350d3242e412881a50162000c0804251846a1a6485c87b902010696118835f004e161411a86992172125437781a50b6208cc8534211a08a092c0da81af08ea0f8c13e84950dde084443681af036208d4118869906be42e40a881a4842306bc0d9935d268a10940ea851518810696318863904620d7c0138d1f0b6d04061fc823106be16346f740f382023d142a5902905060fb412580f30c6e09dc85740f382023d142a590290506138484383f9026e21b49ae93451cae07440f683e9036a06bc0d98055009a10f400884231f4a03c40798ae4820318541f684e107f204dc3188643096a152c080824b0c7206942c28e0306be084421a85b70d4a105c32780070cb23c746f7800900223b7a108c1af036205420d2c69b049606bc0d8802706be08dc4398153270a18fc31884351e4a1a943968f1d1e8e105c278864f0012196476f93af0aa904060da81b10366040424c90230506084452281a5145108461418499035e06c40d98211011a2ea40d2c0dd1eed0406125859f0bca18547fd8251077604041c883b9050609fc45d902326ba06bc0d9821108423b540da81af034a06cc21e8033098e3bd40658055102a06fc1f8834118bd185623e8e368bcb06bc0d88bdd01162eca2cfc1b5036206cc5488a33149a0a0c203840108160fe406e8f688a9713843188643096a0fe409b83ed080e06d40d781b10802102c0d99045135a410479984990a96298c51982770102413423e869310ae3474234843d0a2a03bc45d8f97268a043418181d303da00dc02a8ef88a9706bc0d98211093206d40d881b304ee0204826847d0d26215c68e8469087a00cc45d8ef9268a013c02a801103da3e5c07881d289cb004402744e189c22a8421a44e187da09dc27043e987d23c12270c059120512a67b880091df9118e31886390b6e0e142da44399e3e08d221ac6310c7216ec19c43ed9fda00347b843878c6206bc0d8863902a605441c385b487d300247bd4331803a18fc31881af0366104c20b8e2902160cc42a643e3836a06bc70c43dd8c8618e41358492875f00dc51a4163836a06bc0b1431f882a0c7a19cc0270c7e18c40d784010c860fe419c43a58c7e18c40d784010c860fe423886ab004e0ce619c838882c7058c1d28a8f0122297a1d2c1b5035e2aaa1bac1b5035e006415180b086d7007c2a5431f801e3a7218ec20505e6071218ac4430cea1fac21142f1838a21bc0e342c98cc2203a147c4f109de15c4303855484af1f243e785a30bc613ba100c5550e9907fe0d4872b073e0bec57a84ec83531df4342814d8af613b208cc20b051e3b1a082c0210522079c16786f681fb1f246728aa90f9903d62bb857d09d902962cc8c6681474cfc6fa807d8aea219a03cc9191ec101ce2b885e306cd01c602c805d0b7501be1e9810f0339012e1d687ca8093004408440478ba6173c4fe4041808248dc645931c808301049948599247101062ca8593247900e60d681a900720104023800f00de0f4c07e80cd12de01c402580071496028c052805f00c618f45268049033e294420d8605210a3f3c2788a530b2a422a038c06f00820d3c07e8047019a003c495406f808e00e40d481ad034e0334521406b88361282023c04100d6011c1e980fd0c16068a023c06b008200e40d481ad034e290c4d18e85008a2e94023866b17761b9c371864e808f06a401c81a7008206b4521804501ae3a140358047045a009403781c909ca2ea41418f3680df06a40d38ba507da0fa40ff886110c650f4440891f0352069c5d2849507da0f7430a81ad185a2eec3758ba917820a243ec8699179501ae03781a9034e00e4020806b02de2eda037c5150092010401c8047045a06a40d681a700de290c7428bb3008a035c20d8f3d00e22ea42728047008206b401c81a70352290c02280710606024c4048da5064e06ac0d380f51f4101c613e828320421974763406f808201ae1e980fd00e2068a024c041069e00e400a84350252363421e865f1d0a0f4c07e83328083) (ReplayFast.packedGroup 6 0x6d40d781b108160fe40d98009001a3bf47f693f5105e40f4153901b05062ea406e8ae481e70dac079810106ea011c185c231036a06c4a1d88431f96015c185404787ba011a080c63901e6137c31885b700b20e1c080437589be06c40d78bb903662bdc31f86391ee2142c0708c9081e710540798f3926ce12a2079c05d1086092c1b5848d20ea03cc1ba903d14321a5425481b5036620bc026901b03da4dfa1bac1b5036208d2079c1b5036203cc11ad3f507d903ce044805d1086092c1b5848d20ea137c11880f30c7e18c40d7840b07f206cc81e8a190d2a3dc40048efd105e005480d82a720b2153c1418525046a31540768b3c86d70e640da81b1010e020402d8046867b1a6c694433180c634e2185c1731e710a5e34b829685931a8436f425185323202108c1af03620842118c0f31f3904560308114842316bc033815283d3037c5bb41e184ca070a0e7c4951349058e1c182da822b0a7c94140f3822a10f407981e902c63b8a079c16301e606d40d88231022a10f40f44115839e045407981b503624fd40f0800b1fe90786079805b03c1073e08a80f3036a06c402d8081108609ac3ac8007275e007c780416381e6002c00481b503624fd47ae4115822a00247b8411582c6045420c81cf082e08420e7c63f0c6206bc0d9854d039e3c22118d3f50591084610880111df908463b280f282c7045420c80f3067a18fc31881af0366137c2a6810b0022058c1188eea82c7045407981630422148c0da81b100164fd4807421182c603cc21188ab2752084435683831271058e0d981af0c7e1064318811509be153408580110002389c181884701e63bd478a85231d3622ac45793a927b210ec0ea830b1e310456079833d035e06cc39b832b021a012416d85150706058c45593a904a23bac08a843b1e3109460d7866701e606d40d8825100164fd48004251835e06cc195810d0a2a03cc16d838302c622ac9d48211046303cc19e81b50362002c9fa8fbe842306d40d8843b00164fd48094163835e0cac0d98e63021904d62af81d481e7058c09a8331108e058c203840108160fe40798fe3001a3da2079c16301e63f9c0068f6a81e7058c10880f3004e06bc0d980010212015c1ba830306be1a6c1184211826a04020f0c41319b5058e09a8047108604d402380f3004e06bc0d980010f1a042209ac0f3004e06bc0d8840107f210540b1884703fe000400f801102a60e2435583130c7e190c22c8407081608a40d781b102a60fe41538251026a41bc80d81f51df904d60d781b118722f1467a81e1026a3c920f0c1b5035e32d461c808b14e9069665a8a7100662c0a0b1c1b5035e058a079c1b5035e06940798163802e018c25680b281e7069407981e1042200040088162842306940ffc415157d078642381a5082a07fc77a805d275d058e81e85af07f210042d6838905b60c0c79c82831cae21649ab816281e706cc0d780f30a2a042c00f810d0656419c83f852320b1058e0d886430982210c246824b0c6e41d2079c40b07f2211c15381a5035e06cc0f0832b01e60dac0248001082a18fc0d886430982114c23784711e72058c327865304a1078620583f9108e0a9c0d284150c7e18c40da81af0362190c0d98e2700ba020400393af08de007c083903d20363ce477e84530ff60a0c0b180331529069631881af036218e40d285b70b6a016448a41a5a0c20e4c02388470b0a101c0da81af0802190c20583f90366078482089ad034a1cf4799849908d6119c10888bb0a2a4d749a2810d02161084181801103a63be401a8037146511ae0da81b125bd06961fc84070802211c20589ad072641040d781b3002e0424181810b0a2a015c00b81b5035e11d40d280b283c3078402380571085078634d8393035e011c4238585036607842359023101614540858001108511ae34d8585036a06c421a92df188510d645d88c3268a107e43a83e39cae207c7a441e1808e0e4c79f88471e5e06bc0d98f1d1086000408581090012145418181e11dbd08c61188f4887772f3456480e517a90e6602e8e3686eb3c740068f2a86633dec0068ff8859300347774211893224f49ba846683ff00247b24097a82e025a0f4c1b5036613920f0c1b50366013402781ed087a205a0e7c0110215045678a85471e1104060d880471c1503ce0d781b3020101c614193e2808f03cc08a804706522e8a023c4e101e6045433083ed0c62101c32184b5039e011c038832903fe1d42038c43501e604543308631035e06c431c85b500e2054a023c63f105e190c22c86610e6e101c0da81af0362100431c840b07f21e042c686a50aa2105c19886fb19a2142c12889130daa27d44bc89a7136e27dc4fd89f9008e12f42ad8186839f03cc08a866107da08240e7832903d1073e10883ed09c203cc08a8661049606d40d781b10002000c0f0858d086a05440a9864f06be161434786e51c8637d4040843d0a2a11f40e78e031e6611ac70188bb20824d7424c841e84230fb40798209059204520e7c3ed073203ca08ac11501e6015c1ba411581e604543318021082601c4003411581e6211c1f681b707c60fb40798847042218fc31885550c8612d441781b1022a0eec0e78f051dbe3c2477184990ff630540708f4c839f0eec00481cf1e390eee292852d218d04567808f3f213a3ddc84681150a4e)))) (q (q (ReplayFast.packedGroup 6 0x69c0d5861d15c22c1c58d86090e7e2c4a2bec7df0c3634546678b1b01ca057482d844320e10f0e25f85ed10b21b1c2f683c31a2a32ec6658cab072a0aac2be88a090b3158c2b58b108afb172c3eb8cd70c0217cc2be484d8bda0f0c67f8cc7196e2c3467e8ca719a634142b181ab09720aac1ca85f30fbe228468086010fad212e2bf865b08a1211e32c8583059e3d84369865d1025199e32c858306ba2c2c66281ab0682199c67686d11682334415483ff059632d43738ca519f633bc1ca87df078e225ca1e85e70f9a17f43f7c7810fb1199e32c835d16161c5c67885670356160c2e586671ec21b9c36986e90fdd1c5e39387168b070d5c394877886bb160c1ae877c90270d6c0e382228fdf32946778cfb196a331458585fd096e1f7c1e3854b85560d042a546678552101416582c505a20b3c342877d0cce32d46528cf30ab2160c6628a7516160d041ca81ad098633ec366c7df078e17e445043c38fde0f0c1df8cc285c712fc2b185cb0cd20b8c45046c78b96158c47a88c90cf5152e1ca88a0875f152c1d78aac8a9700d40188b76899334540e58e06856b152c963407980f2163436640798d9a01e432783ff05960b4436384c9056a021a366c8130efa18cc32786c71ec20ffc35286cc902710144098f608faf1f5c2e285cb1a251f5e68185c319fd1cfe2fc87df07861cfc83e945a8d9b3d543e644c98bce1b343e643c987921f5a1ddc4c907751e1e00e83270dfd1cee316863b0a9d1cce34f8ce88dff0b5c0b2c2db02ca07ac6d983928d773924391462f81021cec041448f84ee123c64f44af86522be21ddc7330c5e0eea0aec56702b911fe34986ff08fe1aea057c60b015e1e1a23dc69708f5129625784a490870eac1bf482f8d2e126423d481f991203ec4118934902b0cb45b1480f901e442c34a9122901f1a6c349910e8593123416448098542367a3fdc31d284a034c3f9c26d05d6080c0e147ed83b613823f5c69d0fd5161e02b85868fd73b24246827709fe12b422b86dc8fcb0bac13687d1842e070a3dec33304060baa3dcd115001246723cbc63b28a10dae02b818d0f2e0bac1b58e4c8f2f015c14980cf08e9197e32f85430f2313c43c6c4ed099b04a426686030bb209d418547858a861d323acc2b3072a0fc215dc6a30575103e1d0840e8e9715fc3bd440d881a4e1a200c05d08011d261e581c7038a0d341d2473d8ca6308a39cc3f307fe0a9a26dc65909b51c6e1c182b985b20ae416d46eb9e7631d43758ec88e2713bc27685a10a6a0c2a388c1730a4a166a382c2c1054e0fd411446ef8eb63c3a15cc34b057221e466c802a83c31a8c13281e1048e09140e38c3f05820e4a2a8c6a50aa233543888b408347054c0d181568ddb13143f646e38532367a370d3bb22a5114e278845309dd1b26193890e8d870b64729802a8d73019457c84210d051ade16786b3869a0baa26dc6a50de500f626d803d01b51a3625c806a8cfb0df43d2467580020212336c3cb0749155e263856b00660d0406f8f84819335dc5b380c887df000c002895287d73abc1f583ef0aae047a335c5fd097223f2334c5630fe5199e33e8c6a813f0b4404f44c989922c7c0708d448993039c06f8b2683470f3c0d1406b8bee01aa064c4c9019114c61a085308c830394320464381de0472320c4c70682286a31fc53f09e10e4e1d083cd05d50a561c982611ada0a5418e82ea8c7b192470e463986863a6a31bc65118f118c611c827d107915863ef856103560f24077888a8c4b25a442581888c2b063408445e583e6440a2e3c1f321cd16f630386fa8b1f475c8ee852323b1059e1cb80df0ba6059c7b3940b026515f668885cb1a011296252830a834300348ca406f80de06822afce9324bd152e96084f9231914c6072811e893f12dc22f849e857b07d477640c9857a0322239c6631b1a1334301830a8363042c088857d0361112600b818d02150dde32a801f08e6348c2a283770892180c25e84cd0b4a0c2a272c6050c1213c2107c1d51f8e03ea105c20b041e0baa270c5eb07661c4a25ec4ed11c613c2255c417248112a600a8413029208745ec844b002a014223dc593271511be631890518ca1a4c96e446b89320a5a233d3d703a111664f9864e804f009c469403f804e00fa14ec027053901ce013807288a7009c38d4427804e1b22210c0270fc9103e01387d085e3009c178440d804e3372205c0271929101e01388b88807009c60f4401804e109a1fcc0270c8109c6013827082f7009c0bd426d804e09b21f6c0270b8d09be013826e87bb009c298423b804e08ea1d2c02710dd0e6601385bc8727009c6254387804e163a015c02700550dde013840e86eb009c206436b804e0dda1b3c027116d0ce601384028617009c1b342eb804e0baa140c6970b261b0a11ac2810d660f02118c3850f49084619582da836b018c46241b3865634ea0d8c34f025d06be1ca8a7a8203197c3a740f38d3611b2023c52d0e0d009e1b58027008e210c185805702023ce2013c1b5036208d481e80f30b0a009c1af836b046206bc0d8805d091a0ce41d29075143211ec34a8495122a3f2c7b880091dfa20bc255901b1e720a0c5f940f381e6419c1b581b503620dd479c81b31f960844023943a86eb0dac02b8843008e3dc4004800d1dfa12ac7f641b3846205cc080cf710112) (q (ReplayFast.packedGroup 6 0x17f425b81551fc200e408d4155878e1f7c1ae82df1142218c2ac81fd1d62046e0e58b58811f0acc1568d30805b06ac1ae85830e2e0094035833f005a393c6a98e551b2e03841ca882905bd00b60d5835d0b061c5c012806b067e00b40708829011e366472e8d55072a0b7a047c0e1162e172c2b381ab096e023c0738da0811f038441588650ace06ac19f808f01ce356c0dc81a703fa1c540e5877906a237f2073c7df0bfa189a016c02d1aad023e0d58b17011e03847308d57078e06ba070c5670a61023e3ef86210a623982035cdcd169636046e98d3f1b9637242b381ab068a0ab41e387df096e17f42e588eb1142231c1cd838f17ca37042f5814b1ba2010e22f848480631ac40218dcd169636046e98d3f1b9637242b381ab068a0ab41e387df096e17f42e588eb0c4e228447a88fd118e23341c788d112d21f640188a9708ae0224242849f08c235d2018c2ad00620932021c6b1008601ac0658d571506356c6988d551aa6159c0728031011e12dc2fe85cb07d5032e0dc80c7a1fe49840fa924280d71ac422b808900d60acc016406b83560cfc6ab8d5b1a6235546a9856701ca1f7c1e384b70bfa172c478945b11d623d441488c711a2046c24284a108c20d0c0aa402d867e0e540dc825910fe21f4743806b1cc2159c016853080d706ac3ef889d078e366c6cb8d990ace172c25b85fd11f9010e19f8b3516422dfc5ba8b73055a0f1c1ca81b90fbe010c51784570112096443b815b11024efc14482bd2009010e25b82ad067e06b404780c70eb100d6019884b108e196438b858306ba19241fb82a907fe101416582c505a21a143be87790382015431985590e2a01ac01a80cb01ce0cfc0218b3516422ddc5bc8a2f16fe0f1c1ca85f90fbe29ec27083c516e6130c2e586268087010c07083ae8087010c0d381a91505010e19f8e611b36355c72f87df078e010c1ca81b90eb237dc16f8e8710c604743ea81fc835314c44128829287a069c6ac8d5b1a6217e43ef83c70b7e0d846a941a7867e0e540dc81a681cf01ac6e68b4b1b9e2a5c6e985f900621f7c27083c51b92130c2e586b481971c5406583af01ce1f845a540e7867e03845908ad10372039c2e7892881c30cfc01880e515662a3c54187df078e0e540dc8c3281971c540658a2f152e06a454140cb819603846e68b4b17ca0d141cd861e81c306e487280e1180e039456840e181ce07a2065cb211a7e356c69883bb17a21f7c1e383970b9100d632c84050efa1de438a85590c66212c423835d05a201542c182cb03821a14019871701c200d406583410cba0f0c1dd81b921fd0f0e87885c721c90d0632c84050efa18cc1ff83c305960b443f641a5867e2e145918b37078e1d62065c0330cb20d742c187171096101434288470596070416880550efa18cc2ac87790e2a038401a84c700d60ffc15481a506820f0c6eb8b4d1bb237741a287df0bf2032c40887fd105223d427086430b8631740a28dda87870f142704341806a0b441658649010e1b4432e85ff21fe179489390f1221a093c1dd41a585960b4423e808705a20b2c270847d03b5038616582d100d60b141ff82a90c9206941a28037078606a454f8a9b151a2a743ef85f9078e0d040708a4709c2016412283c5153212fc36390ff049e44221e2c6d10f9a1b9c5d6849286831f7c08f8341104a2a64a1e836087872a1c5408a7f15122a2c07285310fbe17e41e38825287a0d0454283618da21fbc3e64341897e172c33442df8fbe0f1c44141a9868a0e540dc81a71526325c06f8a4f09c2016412290fd045e2a9c0a18abb14ca158455c41a781ca37fc29841a585a20b1416583ff055228dc5158a2714520cfc1ca870b14821f342fc83c70f020b7a035c1ad035628ac5138a2f03724014776844303ea3fcc1b08fe08067212c42386590e2e160c1ae8667034e101416886850efa18cc01981ad03562892019c2a907fe0b2c16282d1035221640198b13199a190453c403385a20b1416583ff05521c2c3e686e70cb61e04281803319623324667806b14e500ce3c083410a0621640d28caf194629bc1e380330fb230dc29843418a062c3c58d8b03144a01ae25c808f078e01ac76187d8834b0e5442c834101ca06943208a7c834b140c3c0805505be0f1c0d28cb9083643aa16fc7df0a3106a65888cbb199632ac6888341072a06a467f86d10f9a1b9c3c08d150a061f7c74a41a994ee332c23e85570fda2f220d3c65906ba1c5c423884b0cce21642c18f610dce1ac436886d30dd2196c0e081a70c6618ac2ba83c305be33fc68a8b111976332c6838cab1a2212fc3ef83c70bf20aac1a0841b072a29ec2f986cd12d6235466b87d70fb212741a8878108ba06a42da42df86ba1c5c1e188590b060b7c6638cb7161a33f46538d051a020d0407282ab09720e543ef83c70d9a17cc44185cf19a620a45e38351078a0ecc61d82e187a60baa16fc4bf0b960b7c1708d1b195a32f46668d090fbe0f1c2fe854a85c3172c25f850305c2106c6548d0f197233241ca82ab06821b32170d05b05c1140e2fb85f91a1d0b8625f86c685bf172c25f8b05161e2c0458d8b03162617f415583950fbe0f1c20d88f11142496c47282df05c2140a1e1c1ab161e2c4c20d9056834f1ac41ae871710b2160c3be87771d620cd438a87c50616213425f857d0786) (ReplayFast.packedGroup 6 0x249439d86090aea0c2a0d3c65b0a21038e00780e2834b1894280419b899e1bea0c5c00d225d062616682ea830f181c37841858d3610e20b2c0b3096605920c1cd210aa905b62c7816d255a149495a416d8a4e14b49524165894e0c2a0b0c3cd005505563df8e350f7e31cc397835702aa0df413841558d3e1efc3cf8c7307421efc397869f0db60d5c1be815482b747ec90084992275055638582ea8277031c2f2911682671cac194866102c904c630085550c6616ea08ec1630237108436540f180ca0e041d886c3048d039e17a82f905d503862d88e6512920e143528aae81bf01740968b5309fd0346175826d042a0702065c85107323cea047c29f00c2091403d80b480f3006c068406b801e015c0668be2807300742014037882e246201ad1ed09f24582019c033006a17342e78c10806b00cc60685d51cf500ce2e585d10ba6306a018c2a10df500b601c803700d60b4401a802d000a01e420a8033010a138431983a7011e1dd41bd8030811f25243e5406b805a10540198079000a020a01bc02d082a00cc03c8005010600d401b8eb105ad00de16880df0c5200e41d380370f961f34016864b0eda00c41e583cd0eae181c41e403781be17b40168417011e01ac209845100721054019803500f2071c001864d0c961e043cc80e10f7e33447b08cd503ce22a4154840505a2181c3be80510e6e039c01b800300a2192c0f3864d0236032c4e58459138627544bc89fb13f20e5419f81ad0986156c36640cb8ac6032c07884bf098e25ea08dc5cb0b862802065c9c901962742078c7df0fa6061c4b48971035a23f2073c9dd13c2277c4f389b30ac612fc2e5818681c300d43bf835105ad037e016800500f21054019830b0bd60212047c7270bc61422019c5e7006501ae03c8035005a000c325835b059e0584409877d00620a8403581ea80f30b2c3698f6080d70d4401a82cf1ec200c4369832d102500e601a82d8806f273406589c4806b00b41d6835702760e7c394858306761dfc31985750afe382436886d3006a070c18040358ab218ac31987370f02105c209864d082a192c16782eb10320ed41e883cb102a0cbc1e986fb0f4a08a43cb85b7007202240988035006e284c2fd89c0806f184430681870bf226f201ac003000a00dc03c806b14120db45078035133101e6001800513f205b44fd8035132501ae2e584bf0086284c4e089a101de3e7c0c540438fbe516a01bc9ff132a26e4501803581de0f24400818480671b4424940319ec21f1c175402d80f2192432c85830e2e211c01980351ec21b9c35886d10da61ba432d865d038200b401881ab00d6037c01b8d411a8e35140aa8d42806f160c38b808f006e15ac1a281ab0d6203c43ef83c701c2357c6b384bf0bfa039c45088f5072e0e344648bd51a9e17ac0a580431ad1039e1e387df0b8217142e98d6917aa052c2708d4f026205146bc8c471aca02440c440e18fbe15ac0d580e11d0e2c5c1f88397071a046c6ae8bd31a9a12e407385eb0296170c6b0411b81ca172c0ae82e522e503c66b580e5233e45fc0f9917281bf1ac403585830e2e023c01b80df0372490c0d380f10e2e132474783510d0a1de475187c708360bac1e582431c6608bc92840f1872a1f7c1e3811b0265037e01b856b068a06ac35887170b060d7406f8dd71bd2377c25f87df078e17f407880e711422c5c1cd838f023a2fa46e280eb09c2056c0a1878b1bc903c62e085c50ba6379c5f4814b1b8a0e3c117819a81bf15ac1a281ab0d62160c06f882710522c5c46380f10cf63772078c2df07360e3c33d8dd517ce370c25c80e70bd6052c2e18dda81bf00dc2b5834503561c5c2c18917023a03ac06f8de31baa1f7c25f86c702b617e46f040df8ad6047407581ab0e2e160c06f83b302b6060c0aa8dd901e2190c6de8c5d06a20b820c1c4b91bba37ac2fb841b20b61b1a0adc5750aaa154c30084ee81bf12e45f3818317d901ae2c18717011e00dc0d5806b01be36246c38d831b0a05563ef84bf02a9037e01b856b068a06ac38b81b9072a069c6d18dab1b4e1f7c0d2811f01be2f7c2f5825910fe056c33593bf0b8a0ef46d4814b1b1d06961ca81b90349069e1ca81b901c20696413811b82b60962035c56b035601aa047c0370ad606ac15982ad00d734dc6998d351a5e34f407084bf0b962c5c073403186ba00c415982ad163900c638b835d00622cec5a28b37011e2ce2018c7170b060d7401880c71cfe01ac0dc8b2302362c9a035cb51169a12fc063806b023606e45aa8b4f03071f7c0aac5fd0d8d046e2e584bf0ac62c7c5968b25067e1f7c1e385fd05c60b9445040318e2e0d740188b23164e2cb40478b2480631c5c2c1835d00622d445aa8b4d169e023e3ef84bf0bfa1b1c035cfeb203207cc836403186ba0cfc1ca81b92486072c0478031172a2d7c5c387df078e0d4401c8a7b277e1a1446a815b00d62e4a047c1cb03720e5419f835d170a2e045ad87df078e0d4401c81a5277e1a1444a815b170601ae346828304a900c62b1835d097e172c7f5925b1fde00c45b48b9106a2106c3428b9a80630f1c0c186cd114217b42fe8b8916ba2bc42ba8d7e805b211c32c8583006a3d8436981c110961c5c368865d0dd21ac4373803306ba1e9c018802500d60cfc047802d166a2c845bb8b7f16ea2dcc1ca81b90b96))) (q (ReplayFast.packedGroup 6 0x1c0434d85f98bf24f8a0a7c0c70c22053a0ddc499050606ea30ec32f1031186e26784b48c23178c30841bb830a03cc0dd88bb268a2cc2308c00d17fa12642ca85eb231908ce24c82328bd717ac1f1460d8d4a1776486879f0bba1f3a038c69b00e1053e2f18609029e0b8434d800b00e24bbc88b865b0c19053e0068651029e046c8c6414f801a4664146869b0016053c306c0151d15182600680c7233500b618181d504fa136c37d84cf005a12d4301879c8bf70974175456181ae248a07fc41301fd0f8e34d83e2855b2d1c16c428d882617ea12fc69f0706097c1468242818f100406382ad24bd031e2d980c6829f438c2b09118818f031c5df408f829e005c04745ff8a4a1eba2d9c5b30d5608c22fdc6552481031e26f80c6811f12b4047833088cf191c1f8c8df117a148c36b40c7818e0ab420a9367128d031e15691430bfe17ec156925f0e360ab49278415018e119c29181752391031e15686ab082a17cc233805d03920fc49ec80c7166117ee15681fb24b5159e9a985671b75119e2c6926687c7217443983e2855b0ab42008dae87834d9c87442ad855a01742fd86090a4a00344888383250609f41e0865923490ab6156841526ce27c2156c5fb0c22182400685250d56183402e91a5226246348cf828303e6119c24a8ec9055a11da304c00d0c11184600685fb0d56183420a8c2b2349183602e83f127b2003430483112262395c8c6460993e217cc8b045ff882a19da2fec311176115fe32c857e8bf707ec3a245f9837634b22b0c24f0ac117de00a81fe8be700440ff45ed80c20a7c64045eba70a03ca2f3c65b244d1796030936a87830f0442d8649275224e22f1c05b0239175601582488ba3016c3fc45cf8a5a10ca2dfc01d0b7d173638486da898f34ac323444b8a4e3c6a109c2131236112c610836880f3008403c8c0f098e2c522dbc47b0b6e3c6a2e5c0210d521b8a19cc339048510a624a84288aff4d149ae86a503a60744181827d10322f8437d45479c1a24f2266c43d10d5116e2a18921097a13b42668ead002a116a03ec147065601f4700433f8a8e15fa11cc69b0e1210a44a1849504fa31dc43688bb04720cfc236411b8236058a2e4c5231e25171e02d93ae8b8b130c1c483f50601170e34d8ea88237046c00293208b830424622810e8b7f0ca437f45b7892a23722c7c0e705b1160e291844311e624c22bfc32b1031078e32e8ba682c3081c00983b702c2078a1f4c3e902c22e3a2bec0d305d515ae2a2801f0f1a348a2b4c7b51d59159e9ab93d907c5158e349939c8ac31a54696455b870208420ebc1d7009d06560ca80b28ab3396c870429b85364a5a064c1f30191155e26786f2821744dc8f0849923c501be037810a8183110c77d80c0871f0e3c8cc45518e9e30043ab454b8e26169c277453180ba18ba22dc62d08b514662bc857309d911e6353847708f2128c16f44eb802e36d226bc5db0bc213aa05ac0b5016e005ca37819e8943135c3b142d1a35e46d43d491b081572d0416884a081430284055804e8a23134c228450986ae386a0bac31102e9026e1b2809b0a071f6c63445018caa12aa27fc3d10ded093633184ed049a13c220fc6611242150c12684ec868f4f6420f413ba1ee002c8e440c7818e04ea0fdc65b03e31a9c1a340c7818e07c40fd929a86c30d8489844d9a1ee00248b044c98fea3a4221dc43b11b64d5c37d827d0135131e34084d889870b6c1d082d6897f12fc999869925c112fe348869525c912760608cc10939116e315860108b6504a16fc5a705bd0c3e188936d061e1d1a258d17f22c243a48cf91a5234607d438344a196822f5c1ff8922893f002488c41f183e2031a24ec1f50ce508163e882ea8407080c10282ea890b1bbc45a843288e71b445ab420f86f20baa0bac1730506083a0aec523127903960ae817501ca2faa14dd2a30b264a62145c28b053600ac1c98ce288cb0dbc175407d80fa1d42126c0210499118634b8dba88bf006c232407183e601c222cc7c31b710c560fd831485770aec175443980d2114a12bc257075a0dfa215c5231cd9108619485210006255a20dc49911590fc62918b4287d70d4c1c943e7808a01221e4c35500550f1e02f80ba878b0d341e1c35305ad0e661fb839887771a7421541b5891a0cc20a7c069036a0cc42568967053e053c640807b016d0ece24a8cb28417082c76343af85b61e8c16c83ad06960baa089c11301590e6e1b28bda87330b345f1430d850609541868f40833b00348c141298fba06743058128872f1a6434d9300871b0e3404d4395801244421c7c00d24b50e3643a88e086db16540af43618012438a1aec00d23490d0600491a0867f0d7c551433b879e02c2196c16b09250b96006926085c700348d342e1801a463216fc5a106150b0e32d841324810af639887350af63ac211fc44303ea23ec11f42b78e1e32120a5c5df029509d615f82c3124509362ec827504990ace16c874905ad06ae0d582d6811f1aa404742ad8cb21542154c34d0f790a2634b856881470ca405141df8036077a12cc0011a49095634a87b0849b0084239422f86f63652082c65d020908ae00c822a81bf105406f41fd87ba0ada0f4c6031c45072e1a6866c80f312c403c41b98bba1eea0d7c6a90bfd06b60c083e68357004400b84ed129e37e20d4c7570ea2) (q (ReplayFast.packedGroup 6 0x111623e84448963110c67b44a9847e4f2a115c8df0b6d01e61158078890b015c2ed85df086d02964ae80a4820b0c74190810485eb0bd416b445ba20a00248c143c78e860f1a217c69b0d324cc220fc66724a5075e004917c81fb4a341e98756814b07ec052915103ae03f405284a902034fdc88940fd909e107c052865b01fa18c422d92fe81fb213c20f80fd03ae0404209865b1eaa11bc052856725b5107e07e80a50826196c2b58f55109e19a42378dbb083e0d1c18891e2883f11bc2c592be849b13f48dc40fd814a4a5c07e80a5083e4bfa07ec0a5109e4a5c209865b1eaa0294010824d0dfe03f42e58515060610ba219c31d0af910c62d7806708a510be97c92bf25fa0e5c219442d918212120ebc0a503ae0a460fd925c83af02940fd8bfc834f131418541858e961a1a0bac0d903ad05be2e282d6814b02942bc8101014a15e40b78c130c2505be052836108ba15e401381a709b205bc55084a50d2e38e4209865b1eaa0a0c2a1862d1b1601641f7817509e213b426b86410b0a1ecc2608495029606146f7824b07ee17ba0bac65b0a2a14cc29e8431085a0c2c2178e3909b212c4004911d2236151488b416f8cb615e4010824d0dfe0c746c5851506060c84082857d0c5a184c252859906ca319a052c0a50cb615aa052caa1002a362c32f84130eca117405284a9004e05bc10985150cb63d54237817523aa44e48fa866123bd05d622e846f0cc605d48ad914522aa0c441484663a42648c491692330a8b0c44219417582ea4a8498d92c90b3215120bac1730cc60c440ba80fb104219ca331d2a3253e4a2494e85698b320e6a109c4f10ad213b20b7c0150cc6093437f831d040e3b64190816f04da070402682f7007d029600a8d8b08261d945df86810d0a0294712869d12a1029600a84130eca1a0434d86850cbe0d746c58bbf1542198c12686ff0a2a0c0c10980fd177a10cc9888365014a455234ec65f06ba05d428a865b0f211a361af8bda8d0b2ffc8e4468185c2493a33dc6930d364b12316cc5121f5184e30991088af327c44a3444f889e49a22acc5590016002489645458506026a2a1c59901350d761ae9266834f1514276874d0af2069a080c62d0a8613b4159839f020119ce9628b9d259519b634d85668cd71a6c34b92ca8cd3104c40146678d361a5c92c4661868e1182283c69725d1135e26b849309a6132ca0944a5a23e00248d342bd825a049c17b8202820b35b46c882ea81fb104c3318f55083e008437f824d0a663ac418b832101fa0be416c83a7057903f607e82eb0e5e041428384a48afb257c2be4291a2b610cc8ac420b85d60a441054655a34610cc8d24643862e0c844af83ed05d60bdc16c425784ae0f8a320c4ed1cea1d32318c6a901e11216010866303d6079c18181ed090918be24a84cc84af2bb42d8838504ae3b02316c543004e1e143b781008c13125475041a78a8a069a1d7c67d075d0e66160839884eb0ffc13a40798cc601e2109c6570425170e20b846288731abc21c45bf8d3e326206fc0df0fd5169633085be87d70b041f5402b836e00aa266c6990c6110be386842e889f002c88f430186020ea44b040f1956a03c41e883b0889b445c004919e885f18f437844098b324e2a1f7c05906ef18a40b585a503450d0e015925e80e34d9c884402b8056003420b807126ce2dea015c02b1b5d0c3e02b936a83bf104c0ef41a58a4e0c3c0d28376846b149c9b688e7128900ae015807107de08d4292834315f20e14181939f10ba208446f80fb02e23a7c57943438056182411a852500e22efc2ca862f0d3633aa146c41318f902b60668a1e805700348b0860907de07cc0158af90606170c316402b93e208d430483ef00e200340f9802b0c5e1a6c02b9367019a02b48d2828d042215fc125835f085d02b61a180ac87df00ac67340ad8392148c74d8425087a12540568d190242364c111423580e2003420441138b2a2efa07cc527128a223446c8495286e4d1411a402b8d7e01c4015800d13e246742048af906d60fbc181916103da074c292885d102e208421e811301f10fbe00783ee881325748cc43ef903a033457c894906960e14007805f1a32287c227844d031a241c1f7840912290dae57c894906960c8c1b5402b80561afc6d7428d80fe210c491402b8056190211cc5230a4a47ca015c00d018e2efc038919b0b2a08e44ae919913e246840078057087e033405391a50056458426681d6805719440a3821106560df41b98751124620b43b8802b09b508e614691990ca208e2320c0710c5f003408a918c8bf30a0c2fc407180e22502280c525127901c60638071177e1404038862d177d14065fe8af906061402316c6b905c1189635286590eb9178e3df87c3060105761a1815c8a031a6c2c543e38b6203844a48af9070a3b041a583010f86095a1bbcb7126d90c563ad831486d314b438c430d801a44d2038c00d226201c44f841bb917a24c20d8c1b109d9066e35286590336136a038c5e300e1053e2968311103d01c6038814f018e00348cd918d03760f8c2c288bd17f613c2038c5e30c4a031c0a7830d001a031c8cf918d00e2466a186c3770a020da424a800d231a458418691a08c4b00340a786bf018e46b48c780712351053e0a789408c43239c9b646118cb63a2a0a7c5e3029e031c0e492f72582) (ReplayFast.packedGroup 6 0x82c0bb8e2f0cba03ac293817309ce236446d93d3286e073407d80f718d204f4181830906be0e441ef81ad004204a44878c9304fa3d040498495005217ac30f8629124e3242105d4250cba1a94085833900261bfc18b820b06e60dfc1d6879e86731a9432e8d0d1665095629e8578845714b440541bda396474c20d91cc835b4824928822b24e9042e08589508277112419c85c48217042c25689f0821706b409d844907c6042c0de825506ef0e5c21442558f5a2af209dc10b035a19743c381bd04aa04ec1bb842923d50dde32e87870d3647aa09dc65d0f0e14f409d4255835a042c116865d037a11245df8e7304aa14b4217840884ab05cc1cb8377072e113c12a8abc88134c6c12a92fe86ef004c37f830318510c061bb8c5a8217042c2108680834313b41cf8754821706b432e8787037a042c1f184490ba2068432a842923c5068608585d1037a0c0429681a086030c040de84c70216174422492be8603042c2e881ad08920f8c2e1846e821706b432e8787014a16741808449177e17148f38655021610248f145c58cba1e1c05282990d52171409884bd07b5171605284f10b7a302a180c59d037a06b42248bbf0602145429684bd07b60682180c65f02e60c0495f459d9ce606b2180c4990cba1ebc00583030dfe004c884425589320d942ef41bd837a06b432e8787014a47a20dec5c5035a39cc32e80a50cc606f497a8255177e002c3d6911084ab02942cc8365001a31a441b88bf10e201e48d741bd835a17143318e730cba0c045df800d0016167412780a508c20464429887506be095416c827d05ba06f40f68ec721d51676052859c8a070c8418b81dd056e0baa180c24f001a0c042cc87ff06ca140a331c0a5001a463c32fc65d082e1b122e2c1ad014a1124975459d8f5a44820e5c021026506b66d789410b3a072c0d685a5041a2ff432f84ad027506b60e5859d0cc606b45fe866b0b89197e24c800d0a4a0a5c8d3422b86ca08aa0d6c419035a18242e88553047238c45df8177192605cc32f91f28cc7072c2ce86a517fa12641ae8661a78616142ca8231177d17fe24c82330bfe16140b888ec8cbf47d420d91ea8ba30a641d8c6a9076116762ce853d1561167618281cb0cbe1a9c1ae841513e201742e8859d08cd197e32e89108a0f0174233442f885e141a13cc8af04f1195663d91e28a0f141c96d46418c821a6434a92048c83479c34891e4839700340e591988457149c64141cb9b5e072c0fd8aa117fa19ac323800d17fa08ac8d341cb8042072a304c01d064e255a1c6c697071917be13e86c88673047400094250d4a0a641c18d0b06721b2a2f5c0210fd1172e6708523092a10ea0f3c1e70b96494a2efc5991831176e5d592590d2249522e5c1e70d26495220fc667083e1a6493e45c582ba0d722dbc4991d4d16762cd87a11d92161424a86810d324c2c9e1931a8b37166c34c86952629166e96286912595162e34d842888b34b6422c92da8afb19ec95f869525f515165d086950d3248fa266c6950d324cda214c499098e38349c54279885238b209cc3bb0db209e409c4459983a4b52224c4150cba1b021f6c4991d41072e02d86a90532342c4ab8251039609221e3c00b21e90c0605291b483d7033c491405f80be0c04a1282a30cba2e8c0f58b148603017c35282a30032367c151891b0af107ae35286f308b21ada0f3c69b24f104661278d4a80f31824266405f830201e400c813300be2ba402f92bd00be2cbc647801902320a8c5d181e7177e0c9c00691b3236a46a48b1852706ca22342cd849502e202ee02b80ba83cf2e8c181801905462cbc02f8c8f02320c9c0f3800d236646a48b185271e360a5c46c8495286e0f1a0f3c00d23690466939927524d62e8c1938dbf1e25017e02f82a317460c9c190806b0af1017e3408019026619742bc81190546246c5d1830300322e642248b2f00be0fb4190858f001a0c041cb8655233d017e0c687b70032079c02f81ea89af176c2da4449a4be1a045978019026649a434c939d27520d742918f1b24b9017e02f818d0a8a11d426b8045089115ae292939d114e4ea43674185830a1a222a3c26f0db915160ac83fb02a5150e6be84ee8a7b004c0ff4533a752158a180c6850a5a0d72073c3f501cd019603283810d06394c18043b38d460eca073c4050632039a27ec3f11739135e30085b50c661532260c3470bd622bc2a344b18a0a1c0a256c0130265039e07382d6895349946d6884889471054031936a894314945fa449d8ace491a222c24b0889120e00c859c887321043d486bc82df05bc16d406780ce49720fac1f50b05019e712843900cd0ece1d988508873031c934869108721bac93142bb853a0aea21cc699249d0306348926280cf496c92e8e250182191c353830506ba031c934842b240e019c1f843b3891a1e8413581b90dbd0bd632388df0a4a229c1d984e6844b0c6c17a40c1a4c2490c26080c124be089490384550872161415c835f0c8e20e463485f32391089620a936722850306260822524be1a9c0608559095a43fc2218c6d1b7612a447b93d924ce196424e40c18112253c06084558ace493a060c08908aa01a487f844303ea30e425080c119de09f404584a31902120c53a44a183ea110c0448495012202345c684b1094229d20a7c173029d1306353843124bd))))) (q (q (q (ReplayFast.packedGroup 6 0x73a08dc4ef0f6a046a0e7cc6300ae51bc117837b07ca0b6c181802700ae105c9b58145016e146475481ed038601dc0e785150ca213b42bd868a828b029410040dba72e19d2067c0a5072a0b4205bc0db004e0acc17b82f3065a08a413682eb0386033c2c382c10fea05ac02b808303b6124c27784cb028a02da114c32d05660bcc06d805703920fdca37822f06f608a416d8159038604b418183d10b0a01dc63180b7092a08b420b86471b764e1407982b0865b0acc17982f701b6015c20b936b014a009c0e4821303d60fdc11481c3025a092c631840909de0cb4098440998c61ed4756832d023507ae02b826d03d60baa1ffcc63059b159c1b040db804e072415980db025a09dc26440db85660bcc17b80a5004e072463182cd07ee0ecc74882130386092c20484ef1d2e18042dd86330c6a131409780db07fd10260e483b304260fdc63180a50f661ed47408d7d106215c406d84c507ff020400084dd0aaa0cb6192889905b50b3615982f305ee009c05282eb04da070c16681db09de13b4300832d1b1650ec011814b020e0b6a196c5bb1d2e0ffa0edc7b3081250ec19681da8813084c6be883107ff131404343b3814a362c1bd83b300450f96a37837b0b562bca1f1c2eb04da188a1efc659064a2d8a168d1b523620b44392884087670c8c16d43af86f60b6a1d6c59302bd0e4634c869b23750e368cb86972321073e6dd93cb27b24d740ea81cf08490e1e1ff83a317690dfe353836286ef10a48a34291843a0a421b1c41727dd0d1e3358397257d0d0e3208c7b01be313c8f14339885e037c99c425b86f21192120c25b03860b0412043098c5618042a842c381be166a158d3d925f20a3c459936722250ab6310844a80e301c48a342918c6e1d2c0be428fa57e0d1c8a8427983f64bda12fc26d038509361148705059e136a106c65916c5082e95e869525e1081611c84e683e30a940cb80b083a34b4434d9324837b09bc10241ad83a60744181827d07ad068613e82a505260bac37c8b96815b003c05641638c921d4209cc1a105ad04a68c9824c82370294605411780ae10da089c0a5051d03f60078b6480bf017c01440ab89aa02aa021cb9d270a1ea434c8795273603cc3c983630902125c021409b888213ec28e8761022e15ba00fc01f12a101be27c8644805b1a646dd847b10ea18ba00fc01f00de497a00fc0291c4a00b492d866903f6007c16181e708a9007e148806f03f603f47178bbf083e196c934924f0506312404d88752392007c47040fd80b203fc2bc40c1870a0ab205cc7dd01f900b6037925f005238940898129005a1a9424c866124cd00b606081130252117432c811b027208cc016869b03ce471c0aa87331c021f9c05c41398b0a16544868385177d046e089811b025100b632c86a50932117420c846d101622ec28a93451066206439e802c82531174094411382721064014811302c6019c0dd927b083e494c1a38279035906ee32881f082c7106403382b124b9044e182925c818301bc01480c102260d0c92441138376058c089866d249d044e0b180c102261ac40de41138d4a498c0788113277106f6060853924c5046e32c811a82c7030409cc0c724b90306060806f060a497c094d269105e497207bc4992715030603780c101ee497c93385db095103de014841901ee117403386a70271030607b806f0766497c933926524d2498c0608b9d085622f490381631c5903de0378129083e082c07b925e825301bc106812903790836354927718e212649c580f11c5d082e93f81bda4f620bc9434163892a39a42228b8c81f7105c29040e98eb612ec074871e80df029492d8029037a01bc0638e2480df06f420b858d041606f435280fb082e00a49219267249e49741f181630706047424c8693177e0c0c00092631196097c93083af1c7616a42d192650eb6053c49991c90a2a13b403783e50a2503060609268841710a492e41398e12123409c87a0837b00a40528417037a1a3c0e581f98626019a0e5c69724d106f601480fb014a105c21480670ca21b1492741bb80523892085c173114903ee01480a501f6491408592710d2a159a085c0a501f649140859275018e19b4935410b814a491420b869911960d1c230806681f708b420b810b01f61944920858b03761a540f380c7249906ee6dd83470802491a0d6c22d0bb6127207dc0a501f504f634d84990981042e116810b0bb636ec1a3924282771a9c218410b814a105c46580fb80ce1a6c052842900cd00c6323852d037500a64a8810b0052497c018810b014a496a018c0fb0052042c32e925f0f0e4724018924f027a04ea018c65d0f0e4724933822d035a481c0de925d0d4e39cc93486991b76191c41188bd006106f68e492670a5a167c2cc8d1f24d106b61f1844906ee497209ec3e30ba2112420f92571b6e494a018c65d0be22ec424a830305b6130c018838881f712b42bc4029821600a48a1820d01f604f42929269060a11ac92e413d8b4a472207dc1cb24b500a6085914306ba042c12a802901f62efc2db925c81f7197407d83850f0e2be418191c90bfe4972094d2690836497207dc5d1083e03de0ae925c8053042c01481f924b500a626f820b04aa19740858bbf005203dc93491c924ba496c927801d0bde0e3207bc60905321aa40de805b070d00a60858255177e) (ReplayFast.packedGroup 6 0x9c20b802300e230942e3826300b60bdc08e8923039e084c0ed80d9010a14d429f81a680e3008c0138071067e02ac096812704ee086417b83e3039e024c06740ab882e008c01e9367014a4af495f857d06ed01c6011803d004e0294038812d03da087401b8047a57a4b248ef92c7008e4b0a038c41700464d9c01e8027014a01c408d8585013f4af496492bf0afa477c115914680e300f4011816308de01c2011c023190e0202049c32306fa0b6a011c023004e084c0ed85410a6e024c0408c2504c6016c17b8fc11246073c3768674812704b40938277080e0f1417b812f039e19d404384dd0311020601e8612804700f40118c870c25008e19f8e11014a00f40e4808105b60b6419282f703d6008c7e0805b0c250206708808106f20dbc0d782ea8103009c0408e1103920f7c04f4081807a0acc17b8237064a0b6c1bc861280e3029420b92bd257e10a48c6800900e100f6013809303fe017401e85af18b60acc245816b05e619d4117826c807b024c0ff80a501be10041168027082e072401e93670be602d401d811b0b4e051431d810701560b6c16c8def07a20bdc1fb81cf0ace1a9c6ce80e30cea092c040913f06ca4572055c0a5004e024c20080df082e00f49b385f3016a08b401d8107023607fc1af814b0156038c06d40ab8d4e02d402e80df08ee0acc05582f705e61bdc09bc3cd07c5041e11683430d321a5426686190a8a0ce4995814f26690206116859b272900ee02e8e1100760b6c16c832505ee09b42b082ea8077384405a805d0802009c01d808104da2adc1c4408180ba0fcc08381cf0a961224040403b9c2202d402e81ff0802009c06c803b0a96041c136838905ee0702083c32502722d8c2748426816b105c04ec6a7062500f601e81c9045a024c0ff805d014a100404e8023026e02d416d82d90632041c17b826d09e2073c1758923010a09d422b81e90ded04de0e4809303fe029404e802300ba0c8c0d585410a6e0fe423c409d807a0724116809306fe037c2008027094602746f780b587120ff404f409d8946046c2d381450c7601740ff840107ee3d8405a82db07a2027205ac4a30236169c0a2863b07ee3d8402e81ff08020f3404ec253016a14c201ec2b305ee08dc1fb81cf0392024c1bf81ff00ba029406f8027007a0b6c19183d1013a008a01ec2b305ee08dc1fb81cf0392024c1bf805d03fe009c05283cb026e008c0d585410a6e0fe412c808108ee115c01e863c826f0acc17b8237079a024c1fb81cf03920dfc0ff805d01be009c251809d8236169c0a2863b026e05044918085013a11c46ce41378b4e017420081c3066201ec05ac1e90169027e1c482f7070d024e0138417013e4d9c049878907de316c2d88137025a049c0f6821504320bdc175837b05b60c0c1cb8ea8826f027c0498027082e1e249b383ef18b616ac05b81450a3203d402a80a50f2e18ec02c822d0392124c09e8def029602145eb81370ded04f61fb837b1ec213fc16d405580b2146c10e814905e601541368077045d02de01384170f124d9c1f78c5b1c22025c13680b705b20bdc1f140b786e2052c17580d72875025e19283ae8127105c04f9367045a009c052824d016e04b4093827703da087410a821905ba0bdc17581cf019e1a7c1be867d05b616a4181832307a205143cf87970f4e1bdc2398087017a024c8a78e5710aa4d1447c93cb0d36074499184bb263d024e16d8323129e02940d6885d10aa1d4c47c80d1050604f40498097245205cc0ad91fd097647fa068d15522b212ec8ad40cf882e4d9c4a7821303b6150429b832307ce101c04340b7813e093405b80d30392033c06882db1bde0c641f140d1819e027c05b80d3059a0b3c18c82d301a10b3e06982d705e60f8a166c0cf045a105c04f9367049a02dc06981cf004e02940e4811b0b4616a43cd81450c761e5c24982cd080a0a9c6ce42cd84da0bac06b8086819f033c05bc417013e4d9c05b424d882e246412641639c22058a126ce11082e027c9b380b702c7034c72283e2816f08b42be8567045a15f48ae915122ae44fc9a983650b3202a4650409f804e105c05b809f15f201646c58e650b6219c42c681070f6a1044180409f816e034c0b18237014a009c0e4809f025a049c13b83c51d220b3c16081eb283e124462d82e90ded027e20b822d0afa027c18782cc813f009c05b80d302c6093408d85a30b52051431d8493039e029404f82b185e60aca04fc2eb04da07ac0438797013d093611680b701a6058c11b80270392384413681eb0c1a083412682d3038108de15982f30fc9058e05b8417004e07241fb8e4506fa0b6c16c83030646046c2c28163025a09dc92081ed1d2219e40e9941f10ba11f49c28c43020108a6004911282c702dc067c02706fa0b643528b46816f02dc15982f705e61f940528201016e105c0678c2b004e0c9416d837b042614540b183cd06be1a3c9e58dbb26ba21d42128237092a092c37b867f0385073e74b8542819f51bc1fb82b305e6009c0e480cf0766084c0ed83230a8214dc097810900020ffc13b8407110e138442240cf816e0acc20b80a5045a009c02b936b03b60dec1f281cf05b6051464783030a32033c474812c84030e548cc40cf814a08b464782dd019e13cc27685091d5207b4328868a83b7046c05281310425073e20b80b71196)) (q (ReplayFast.packedGroup 6 0x22b424a802f239215e49b39369019a192c27585cb177d00be2c98023055a21ac0f6843d005e346487f40cf804602fc0e480cf01a3105422e86a703f1033e02b8023045a196492d925d019e051c1958211002e0e8405580cd01aa031440c87510a760d5c175829309b6066c38784511811031606a8017018a048406840d5854a0f3c23a40d187120bac1498b9e819f1964011925f239214940559369019e49a4068855f111d034672280cd001e015c1128a1f03da15fc45d80d10c4a0a4c2c740d186e60e141d28922819f03340078057052e0a0424a847d272610ec0598117125a0a9490381430d85031626e861507110306007830b01aa059205fc41726ce02aa05bc6a1086102ae011857881370f443a8408180f209b417f83e280fb0554247850506ea1cca02cc059019a003c259819480f3086417e40478d262fba021d11f0be647d201dc05716c1008e0218079004e008c1c18d9104ca089c16d81c3069a0a72011c07901be010c03c80ab004604b410e81ed00760a340408046807702d404980d30075008e03c80ab016a010c01180b70521008e0558079016a010c34f828d0102049c096827705ba0bdc0f6803b01360df404987a50f3e16143d393eb0046074c42e885511be23e403e81d310ba4e1497b86e101e501f6068807d0bea466a05bc2b101a639140de40ab8c26010c03c869f024e0bdc17980ab0ca21c2405b81bc815701e409681ed024e0bcc17b82770086072474883f70e160b04a0f847d015602fc0f581010d3618b41b084350e5902fe26d869f03922be41c2805906060ccc0e9885d270a040434d8469188612542c286f502b2192c08140b786fa2f0c16d4081816a034c722803a80f3010c03c8081070601a46c88241013e4f947158cd90d6502060138081008602dc3094081808602dc06080bf0086020403c81fb019e1a54105849f0189033e06d81fb019d036e02e81fb00861aac004911d08ce4442062d1c321e647040fa91be8183010c01187b9016f02d406282f7016d02fe1828079808601e41c180bf05f60b6205fc04300f2027e35683831b221772040c081018202fa03cc02700f2010c06d8081813e034c071808105d5038e3288217056e1c3c3a5868881b701e402180db0183052405a80c081b701e402180bf8ca619dc352800505662d1c04f80d306fa0b4c17588190ea2085c38785750d1202fc3784079804e01e2062c0b5038e03061368273010101e6159804305ee0bcc03c80b787c602061be860c80f303048cd80c10252020405b80ab05e60bdc0218aa100f2036c062916a81b7191c46f89452332148c8d240c5a2d2459c0fa916c8183002405bd0e901560bcc17b8043154201e4407864711be0312040c0430d4a030203cc60d05a60832037c0c521d1010e609806f008607ec95e807900de010c35380b70be6020205bc05d058615ac8ef408180de184a03cc06f00464b02037c04300de0bec63f8e2b038e09cc0bf835b00f21054182809d0ef901be02181fb0086105406d80df01c601bc02e80b7275e4d9c04040e38d321a548e24081810207dc17a913281b7010c03782c3082a02dc9b3805d275e4e740fb93a9227245645e7914e816f010c03784a50d3202dc067c05d082a46640fb82f522620c3c8b040c5a236444474c911c816f1a640fb869900ba1054004836122220c3c17a84d8810307dc895407d82be081497940798c6615ec3e68e6680df010c01180df097e02ac011831f03ee454a021c0432596009c01192c1056a191495f4043804e01bc0218079068e4bf4011919b03b238c402c80ff020101be021807900de1a6c0fb895d226101be037869b0826002488d8015103a1844918406f8d36104c011806f094a005440e8e3103b1010e03c804325d6466c11492fd2336008c27c834703b236ec424888f1c624bfc28a852523d60204147404380fa46647b98f6f234e468c05b84f509ee164c34d8647273a0a2423d88df129a12dc24b8f1b11ea148c4648043090d02de32291a680fb01f49799319001202dc88d409b80ae033400782a5013502de34d8dbb051211ec417887508fa12548ac892d0a524e4a03ec4f900fa191497a407d89f2008c34d806f10924eac447931b1c62145429291f50ace0cac3fb915c80f301f4011919d260e4bdc985841318de4d4c4678009222a005440e922b1c620d943ca93050cb601e203ec02325ee008c03e919c816b0bcc617407d80464c1c0118c6f261601f4055821d0a36052409682dd04964c143d485630872242c37e8651060e1c82055c0230f7101f601192ed18de1ee403e812d024e09dc0fb821905ee454c1f181a100ae0334007809b8162064c491407d804a008c9859303108223e46379353119e24049e5906920ca4c143d4847f01d24c2432c807d23da026c0218e310b22162402a86270ace1f244669153018a4d9c0668980813f0bcc10d81c4810306340d9407986ca4d5c9db807880ab0bdc744403d882e232a01dc2eb04de188a011c023007601641c08d91184e2ad43b3824107a20baa01dc027004600f4052841701024d9c3c480b7023616142d785ab028a146407a8055007604b40f680468077029404f4023804600ec038cc2504c6385440282f3053900ee01180a5007a009c20b808126ce17cc05a803b257a4b2491091df258e451c0a792c28047) (q (ReplayFast.packedGroup 6 0x4a2434a869925324a740318061253d018e95185ad0e65018695187150c2d010e2e687f1077500d6006802b078d00b632d86590c9600d401180f3005a4bb492f930900564c2c06892c100864bdc34b93cb131e08fc18891150b8e47b2021c02d006a03cc32c802324be00ac98580d125824c24325806900864c14348898f06222ac49d791ec808700b401a802324be00ac98580d10dd64b02016c0350cb61964021806301f600b401592cb01920e5c2cd865b01c6008c3258649089e01740da93af07e245748fa885d093500b632d80350086008c00f8061249e1a6c01640fb806a010c068807480c7008c93392c90056034498d40438cb200d4011835d006a196c03180e30c62010a071c02324b600ac97a404380c600d4011804301c649a2021c52300c603cc01a864b0c9200ac91a80fb00d2023c5a1915d0016208c2fe804281f700ac91a81f31c624c049e18235093247d42f2915c80c700d432d863101f601845fe80630c62192403480ff0dd613f491740ff80d2018c29180f3006a196c31880fb00c207cc3c080230c9233845a1849527b20a1444f81d326da16e4181862b0c0a0b5c1b3868480c7196c01a863101f6018432592eb0bce165c58c86eb0b8e4bc4348806280c300d4011806124b903ee34b939d275203ec34b802324b610ac5df40fb9e36148c3a240f3806a008c32d86590ca24c3c977926100564c4406892c301e618c491640f3a60610ac0798697261a1bac97c4071805601c207cc36f06f20aea071c02300e3045400f4061806a008c32d86510cba1174033403581c601c432c865d2542148c328929b00c200d432480f90886440c07f939d10924ea42798507252e057478d91452546003c07d40ffa542148c34d86950d324a5c94e92a302aa13cc7a684951d9103ee0aa80a7253903e607186590cba4a840388061006a088431c84f30d2a1a6494e81552545018632d865d00c24a52038c65b0cba4a52030c0610cba4a240388e2480c3038c32c86510cba4a8494d9289252e148c31892130b2a251446c88db26ba073449e8931228a440c14f896700c2003c1af8383027e4a8c0b88bf7115903ce348842a81c7197494c40358ca2197432c865b01aa008c5d786510cba196432d80d500460e3c32886590cba196c06a80e90046192c0718e93005600348cf91a3234e07d41b4803521d200440688765231903a6011835c81c7008c29180e322e6467c8d1802b062a1c64874916126ce17cc2e39131231a0d1c2fc40e380462ef401182e509c6235c47c88d9125e148c3918d7b191103566e3929f254245fc94a92992536035474c924311ae0b9c3f140d58046371c94f92a122fe4a5494c929b0eb63a6429188d911ae223c9ae892f11f224c464487410e461c7c881830305ba1e0c61782d52546071c0e2837d0749034634c801a819f1a3415c40ad858e02b205fc1af017d03161828bfc817f17b44b38267041d028604e801b060a4afa04ec0a1013a02fc3a280230c622efc2ca938b01ee12544a8895b13e102fe04e80a1017e03ec73b40bf801600346d78417078210a489840a1803601d6011868080af00ac96592bd105e191c005914711be442402b8075019a3c6c1818525018a477a04ec6590036008c0e4801f0142019c0679253082a0272050c023003e196400d80a1017e033e0d785ed12ce099c1bc82eb06361dc43a840a188ba008c00f80cf0af206bc4b383790bda099c175826b053e18c402b80cd00d64e4c23a843f0242129c22880a0819f006c05fc023249d027604e92528037006c05f80c9003627c400a8413103a0c3c4a5401b819207ec01180c9019e4974011801f0cb6006c2098e8b08be2efa067c0c9014a008c92f40c9805a008c00f80bf8bf200be0118950805b02fc016802e80c730f48f4402d819200b420a8062802f005c26182db02221fdc0cb8388819300b497692eb00564bd42c98089004607240318b19004a033406d897f01921ac40bc8a150e121c2c97781f3131e271c18183c304450326116802325e2093c4e780cf058e0b2c4e380c91429033e13d88692839018e9b38b18805b00b406784a300c5033e20a93671561018e031841526ce002c17a90f6805b015c6d7802d019e4bfc0159301045a03549b39369019a036c32585cb245203440c680c5173e241c0a9831905260fea068d2ff01a247aa06acabd019f033c071802b045a015c06680d5018b031416d40e39b5e00b4011802b0016113c2e4911c819f36bc0168553047200ac067936701b628442c9931b01a247d206dc177090a01642da40cf847200ac0118f13089d00b601680db028e08b410883a100560cac0678abc81b736bc01691eb157a038c1af80da81c703cc55e402d9b5e00ac11680230cb200b40a3832b04220e841af80cf0232038a067c057019d00b601682db060601d44f8402d81d20d7c08c8659005603e48fa802d23e103e61af80f3a6b227b445340e986be046432c802b0046038e005844f005a446206dc2db01ab0c0c03a40c589860312068c31100e9033e06680c480eb4f2c754935d268a07b40ea8d1904fa10f403a402f817e008c0e480cf01a2008c92f925b24ce148c92e802f24d203541b58889177d0356011926900ae497c93380892392035487f800f01f2481c0d283851ca607b405640d580461572017c02324ba) (ReplayFast.packedGroup 6 0xa9c1c280db010609ec02c811702a61b540c680af0de101660678417019619340788405054e0164729800502d60302041c0cf082e032c32680f1080a0a9c02c80cd1ca60014041943b0bd203060a180c1024a03f41f58cf880a3033c32680f1082e032c02882a705d60dc40b486c30075014613e864d01e2105c06580030826001420a864b05820b1406b82bf009a0144041943b125610f42c0847d09a614442f48c61092614ac18586db03220a4c00f81871a7606cc181885f123a1c542df82d906be36bc007866508261054068801b01c604d4291914b10ae1162071c413257903468a2929701a20cf424c866e81a34a2c948841b252502d605a805507c5033e1e883ae8197192c07140bd868a226c08f83e1126d00c6007803081470c741938df102c20b6a038c0290cba01c204fc00f279501c65d3836080cf003c3234065801e2422017c00f005e01948a28023003e029405e406580c600a2017c04722ba033c01780a3019645140118065177e034404f91590b322f6c1af806705b10196038802f0146032c8a28023013e0192038c00f005e028c065807081a3105c01788cb22ad033e8a880d1001e028c017805d0196451400d809f22b2105c46586a708a616148a380cf22ad0346023915c81970d2401440c984ba1582051c0a301924512051c02f00520c740518657041210340c280cb1aa21b9420182f70a05032e70d814d0ef503260118558813f00bc20b9411013d02f604e80c4805f00bc8a28029063a02f416b82db02c20d8205ec00f017a00bc8a280a322b20c0c193832922aa44e42e7915a817b02948a740a38052027c0828e8c813f003c04f807180e2451204fc027005101c6011801f0036062a033c2dd008e457400780a5228a0324011801f0f522e7440d8c6d1b764d4c00588bd09e623e49ec88cf09de13b439085850a2a15945ed879306be0ef416d8303229e108c0e981d5273e109425c844703de0a1c4584063863a0ca4395802705b60fa405140479ce6451401ac0230056007a007c0470206018c22e8347001e00d40798046801f003c004800b0bae018a023c067001e002c02380350196490a033c0630d36011c04f4063806a003c031841500e207ec12a88cb0016019a038c06301be00d2031c00f0012018c0388047006a460c1c8831d071a03446b6825a80c701c4023806323060e4407d838c80e3018c038800f001645da038c07101e600d2038c071008e003c00480bc80e301c407c8103008e1a3c60b92468207143401a40f9806a03e40fe80fa81f3011c01a80df2485011e007800b0046007c01a81b500c603e40238023039503e6015802322ee1a6c021917081a30a6411340c786aa0d640e240bda3061a6c8be40638012003a01ac03500c602f414a80fa817b018c05e800f004a1a3c60b8e16817b003c0058023006a018c047801e80c7003c03186950681018e0078063017a031c011800b0bb5031e9498691251d02f601a8b2f058600a2031c0bd00c600d205fc02d0a5d02f601a8e73018e027e0eb800e80e3002c00740618542145c40440358afa00d40308027013d01860688035004600ac02181e6808f008c7bf800e8087008c0384035801e0024023400f8232040c05f8061017a1a449598023001e007c01a8042817b018405f803502324ac4011800f003e040c0214061820600d405f81190d2e1a4c95d8023001e007c021c00d008d00d601a869700c204740f0811080230fd400883190242043c6018108806b00d408c80bf00c204740f0800f0252007a01ac06110a20184347811d020e091413e80f907fa010c0078035017e0e040978923017a47ac0118bbf003e3014693885d0ea6326c186412f8022048418c85c0820f09ac03040f980c2047434780f9020d010e08e80610d1e010c083812f04d20e9c2e6412f853a250a083c247049209a414e4043820600d410f817d0ee6018434783fd04d6010a01ac1070046003c00f80bf157a041c011800f003e1a5c01a41298206003462b411d80b60182083c119017e040c08391048233018407d811907ba0a644ab822705a6049a08cc68f00c203ec32e82990232000411e8d0b1012255c5cc820304c2090c16982f082330184347811581f6094414c82490476197466f83da817f01843478c17017e1bac030410d8a6e0c6408640bf817e1a44088c00f003e003408191a6817f003c00f800d2341003e030808f00c20a7c007810300c2044434b80be8223040c03091250d223cec89141078d2e441a023c04723721a5c8e240bf8d263cec894400f92ce0de41c0829f001e02fc066806b063204841e1804c818f008c063410382060184083868f15f5041e1c1806082070184038806101ff03ec712407380e61ecc277407389de13c43da807281a303ec068893b0d26067207dc181005103469268693248d01d628785531b8e05b4504406180c2008c03a802b01a21a6c92740d180c2008c03a80c70056497203ac0d100ea0182068c69900c2008c934869905c5018607d80610c261a5488c406180c203440f1802881a30344597806081f70344030825501be034603080d101f6078c34d868081f71a6c88440f3a84a10cc001846281a30184068911281c72e9c02f40d18cba2e9c02f841726ce00a2030d28900c21a6c94b406180c24a2434c92a309be018e016891080c3)))) (q (q (ReplayFast.packedGroup 6 0x154c012805713b100ce01f803b0006001401a80cd008202c40c98032808300d4152803e806b00fc01a80b305dd00d60088023082e032c01f803b23aa00d402084130c9a1054325804f0093155c25a4041882e104c002864d082a18ac095898b008201241e989b101de2764741808513b5012620b84130c9606a41eb4041879e0f2c4d880ed13a500d620984170c9a00ec01f864b006a0f2c3a887570aea16f42a740358022008c01d84170196475401f91450c9a305c944827f006a01040138dc6806b0ed420b80050c9a1054325851f0a1e0124029876b18c2142c31485d90f8217840d180b90ed20e7c3d58035135626740b38a0080a7192c3a74049882e104c6464041882e032c00880230076475494c84150826105c326864b252a1494504873b0df616f425a403f802209b441a83e2807719340088c170046105c0658005004a03ac020803b0102097c13683e300ea014c10e81c707161ce41d587790a1e371c03f89d713de2734506804507720aac176899880770104326864b007600fc0c7819907aa01ac37d403f81160124020803b0c9a192c01f82db01661bea01fc3f30c9a192c01f86fa8117010401d8d71064634ea024c0110046105c06580410076451420980050c9a105432580491a760f441e5804f0de6133c25a8603010a276c4df808b12fd013e326864b0df5012602080030092048c2b9804e809335c40088023082e032c8a28413000a193420a864b0a9a18040248085016616f2042c7a502b21eaa024ca07137e02344bf403b819a065c02c8d3b007615dc02440418006001402080cd03e2014e008826d07c602b40e34041813a004420b8005082a192c020809b0102097c13683e300ea08740e383ab00a60c2426b80848137104c32684150c960cbc3ab86fb0de616f430d4075802209b45c583e280a7010404e80110046105c0658005082a01d4040826d07c6071c1d5805280eb1934325832f0eae0f5c37d818f00e9010604e80110046105c06591450c9a305c00284150c961ce405983e307ee0f5404d832f0eae1524050815900ea1eac3788a07137e0104046876912fe03641f3812d1ec1028620b8005082a05dc2da816b02a1027632680a1016602743d240a18022104c32684150c9602840cd86fb121a1e7425a83a70b7a18741f140b38c9a004460b841701961ce409b409d813a0286209864d082a192c0cd86fb0c0612d204ec585082e032c3268011182e008c325873907c60cbc3ab85152532003c675405382ae014a035c413000a105403540758826001420a854900d712d431a84d109961c7202bc4170826154c0b6897d13d20abc06183bf17e22032029c7ab0081014620b841300e9010620b8dc70a1e282a01dc4170006104c00280b31a76181c2a6403593c626cc077898c8067105c0018413000a192c066806b016201640d44011801e105c06580030826001402880d1002200cc01d8035019a01645f1833301421934145817b05b100d6007801b177e104c002864d003e014c01a83cb07a2092495e40358826105c01a8415008205dc9468333137e015c0b9860e80af003c2098415013a47da029c30300a6036c002864d04922a9412283cb0bf5014e00780350036105c20a8e31228e4b0495f823323bd00ee00780330022034400d8051177e0b6c1af803b00a6015c01a84172596451c960871123bd015e16d84c305ae000c00280cf07320fdc07e806b07921d7a029c00f00a200cc01d80d10036038a01dc2db098600141bc80c8806700440688051082e000c209841507ea00cc060835506a60d2c01a928d00a605dc21e803b008226fc4ce89eb01da47a201dc00f003e104c20a803b013a2ff201dc00f003e10545df80570c722ff48ad84a123e500ce1fe840507ea03440288003000a193401282d705b20c0c1a7834d06a200ec0268035071200cc12280db84fa003c4034057801e00d420b8413082a38c48a992f701ee4bb2019c035003e0cd41fe841704d601ec03b817f0f92143c0198daf001e105c287841502ee38c44f2899d142e282c9d680e48023014402b80110632030416b4057800a193406d82db05b20c8c02b85d5048d015e00780d1003603e4927800f082a034400d8057257d03e607c80d081b7034402880fb01b603e6007801b082e4b0206dc00f00a203ec068801b01b6493c0688057801e104c00d805681b7003c02880fb01a2006c20a8bbf24a6003c00d8415082603ec966802b01b603e207dc00506f20dbc06440f9801e4b7421592da81b7003c00d80050c9a105495f814706f2228c064c0c905d5034620b80cb1c49033e06782d7007700ec1a7834d01f900ee1e583fb05d60e8c01d40cf819a000c00283a101820e4c19d82ea81830d541a980fc815b0eac01d4059800600141e883d30161014620b80cb1c4a0144007801b006a007c32680f1276a062c007801b0c9a03c420b8413257a4b0441792ca80a301440018005019a2e7c0588059080a03040a180ad0b0d030602c84050006014400280cd0162064c5cf841701960b6c199864d01e2104c0418e24815f149494a4083801e028202cc00300a2001406680b10326016416c8e5305d605a41d4803a80b3000c0288005019a02c432680f10c960dc40a18117007609ec36a86f280a3193407884170196001420a864b019e014420283fd1ca6) (q (ReplayFast.packedGroup 6 0x1a005c001002200cc030802b008600340338753270a002c98586e122a60fb404680290b0a0f640b8809904fa0ec2005c03300c2010c015806711be0034008803722ba164c3c79139005600cc030800d006e0044011801f0016011201bc00100ce22f422e803300c2010c0468501105e01e471891f50ab64c6a006c03300c2008c008801f001a466c000803300c2008c008801f1b5e00cc015801100d21aa40308023003e022401b80e8805300cc0148060802300cc0308011015500de22e80c480670004170924f00464a240168612805f287c03683b68007192c001802f06421bfa017c31d08160bdc3f9402b8402016c000804d2529005e00080168053008c5df40178692017a000c02f0276005c00080330076208c00580290056010405291092442020c2f992c90bfa477a017c0290066005c040800d005601048c84029805200ba019c0a500824af4015c00f0001005e014801f004600060008017000900a6037800100460272000c00106420c5c014802b0c86077412f402b806600a600083210cba1e1c0238095006e09540148073054639cc01580ba806f00dc0008321062e0bc416c40378cba0004190831705ee011c3c382a904bd000632e8ba305ae130c37f80290002004c179803707ee018c15081cf03ca06fc4434037974600a432e8203107e0baa002c0052539005e2e180170082009c0484017806e005a015c0970979005e00b804b001e00ac20b806b005e004403a807d220600f494d8031061e475203ec01700d600bc20b80b080eb012c00785c3254101ae025800f0056020403540178096003c0158ec9002e12549508067117a17c401e91d5253617cc03a9102802f02dc06f801680d7170c94b404b8096010420b84632511012e01180a0805700ac0528041001e463c05280410056003c011800d24a100ae2e1808a802f00a40088017008e00ac020806b02de046c18b83210b4209c4164802b009606e416c401780e600a40158041064e05bc023802b008202946f88327015e005c25880e705f20b6c0c1946f071101ae01581da80c70deca1140478266018c039402b8d3e105c015864f00460294465865d06c64a6c94a92a101be01f40969297253e07b4040806b228a110c056402b813600ac0598401252e029494a80930102011a04dc0b30082026a059c65d095502c600c9362815f13942a081b0815b004488140a180821a0204ec0111c71026e921800f249d025e052813102250256272819e81231a040078e24808b0114871404180c2008c052841701220e74017838f01020102048c0ab00c1023e00f806f802215e2020c06f008201bc03486af05720184011808f005e0d7c22985850076024403786af00c2008c0788bbe812320ec634868480df01840118bfd24b90196037911480b7008c1c7400780b6001a030c061000201940484061812203fc6b686a90532255c03081c7081e090a030c0910cba0a645cc80ff1ada098413282eb01fe024435480608127004470b40919c42304c921408b814a4a52043c0a504f10196354811480b3105c065405580b24a7a026c1e300bd00fe8f791e9047224c2016c02d174d001600280271c49001602a806524264a646e38e39000a207401f801523aa013494a4065a53e015494c917f1b8e38e40328c9d11224a5c2f985f7015e475202ace2500aa304c944405581220cfc8ea8e251c224a7c8bf8e390012021c951805506be0b6416d82f7064a0f8a043c011228a45fc70880a5252a406480e86b10802095c0698e45252e484c11b82eb039e09b494d80d7010e11f404a40558022451470887a90116484c02a809707c5022e04585850b3213bc278863f252e15c41fc805d08f1024671c80a5252a4a7c008914501024a5c2f984010276046c95192130b0a0e6a039c019005101465fc91a28067120c014401b95f21a7c1c289490696006c2f1879e803702440698aed0046161434f807312922be41a5801b0066255419b8093037a0352019c12d0d3e01cc57680d300462be4154942500a202fa00dc12d01a6008c34f894915f20d2c2d98097095e00cc35b801b0a8d024634f823080e70e1407085b100e61e8a026c525009d006e23e804c801f003c00d408d801e03da045c00f021502260078466810b003c2634081801e10a203fc00f05e901ee007842c80f3003c0ae4077801e1aea03ac00f149101ae00786ee80b3003c0ec4057801e4eaa029c00f2715013e007888e809b003c9c04049801e4e72022c0050b8d010615c836f06f21abc0348453086210740d7808f05be0bac4a780f5021900fe00287888077003c6dd403580ca2242019c097016a116a008c00526cd001e0038005804a000c20b80cb002206dc01180050432031c61a8079185e013403b807b0a1e371c1ab89a9133227f44e28a0d0ba615b406e80bc800b104c32684150c9600fc01a800507aa013c3058048800b00440118417019600d48a28413007600cc0b68553007e475400289bd02e601045028091011a27644be80b307a227a4076899b008a070c03b81512425010601d80350826000c20a8797008212d46b781748083104c20a80350f2e105c01d80330aa6032c008802302da26f401f91d5000a19343018a11010a0f2c4f480ed0256266a01ac03f054a033401f80590112104c01d841701960044011803302da) (ReplayFast.packedGroup 4 0x48aa008c039014611340238df3001a00449899317234a14cc02383ad06da4c6c4aa9232802337cc0518051000e01249d48327003a003400891a1014e469c2b49165002b000c40e4011800e3a6427c802b00ee37ec03d400d80020044023801525ee4bfc00b8df30019005e000919b25ee47ac2938035004e4bf200ac0010022011c29e8027002a01249d4801703f6019200bc047013e4d7400b81fb007e00ac02e807e802f00740ff40158002004429e8047010e4c0c9849115005600c48f6800101461ee2008c01703760402005c08f0016004401280df02010046000808f000a00b4047800b01be444a006c04725fe4bf497c919b09f2013c03b852705ba37c48f5400b800a023c00680070002002c915845d004e011c07982bd06424c1c9848e3126160d94008930300f6014c5d186e0801b023c002800d002309dc5c7400d811e00140238027001a468c004911b040e04b2006c7fb0002002c09382dd002204b40f68277076e1174718844d000e015c27c90e9234e46942c18365001900466d8922d00ee48ca006c07b0055002e03182bc800b00040478023000a037c013917f001a484c00d829b001500360008023004e45fc06f929725321654005c00100aa4a62002c08f00460012003c00b0066018401181df003e27c4019800b002a))) (q (ReplayFast.packedGroup 2 0x2a41b2801521f5000e0038019002e0044023800d001246848d29161014e149c8d3859308960a0446d80a9000620741b291648033005c0088047001a008400c802b00e208e40424017800200443dc8013863a004c1038059005e1fe2008c0070002011c006801d1be6004498293072612029c9858569002a) (q (ReplayFast.packedGroup 1 0x60008e2100050006002800100bd00160db8003811e00140058007001a011c0088013002e00640019119223a43dc0538527223e164c225828111b6) (ReplayFast.packedGroup 0 0x800f000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38976 : (runProg 6 (evenMask 217) (s38976,get4 s38976 0) p38976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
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
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h57 h70 h73 h74 h89 h98 h114 h119 h121 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s38976 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z6374,(R u65 Z24 65)⟩,⟨Z1015,Z4604,Z7375,Z1015⟩,⟨(R u96 Z1650 96),Z5145,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z5681,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u70 (R Z295 u66 66) 70),Z3536,(R (R Z6564 u34 34) u98 98),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1159,Z4800,Z7551,Z1159⟩,⟨Z1932,(R Z5267 u127 127),Z1932,Z1932⟩,⟨Z2673,Z5809,Z2673,Z2673⟩⟩,⟨⟨Z548,Z3764,Z6797,Z548⟩,⟨(R Z1359 u74 74),Z4937,(R (R Z7747 u34 34) u98 98),(R Z1359 u74 74)⟩,⟨(R Z2161 u34 34),Z5384,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2853,Z5994,Z2853,Z2853⟩⟩,⟨⟨Z742,Z4044,(R Z7218 u74 74),Z742⟩,⟨(R u89 Z1509 89),Z5021,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2286 112),Z5511,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3105,(R Z6208 u74 74),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3428,Z6413,(R u65 Z130 65)⟩,⟨Z1036,Z4733,(R (R Z7424 u34 34) u98 98),Z1036⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5183,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z5711,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z335,Z3619,Z6597,Z335⟩,⟨(R u119 Z1192 119),Z4843,(R (R Z7595 u34 34) u98 98),(R u119 Z1192 119)⟩,⟨(R Z2002 u55 55),(R Z5312 u127 127),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2713 113),Z5840,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z599,Z3829,Z6855,Z599⟩,⟨(R u89 Z1397 89),Z4956,Z7771,(R u89 Z1397 89)⟩,⟨Z2202,Z5410,Z2202,Z2202⟩,⟨(R (R Z2968 u50 50) u57 57),Z6106,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z774,(R Z4120 u127 127),(R (R (R Z7252 u34 34) u74 74) u98 98),Z774⟩,⟨(R u96 Z1546 96),(R Z5055 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,(R Z5550 u127 127),Z2326,Z2326⟩,⟨(R (R Z3154 u121 121) u127 127),Z6257,(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z176,Z3454,Z6458,Z176⟩,⟨(R Z1089 u81 81),(R Z4750 u127 127),Z7489,(R Z1089 u81 81)⟩,⟨Z1826,Z5203,Z1826,Z1826⟩,⟨(R u112 Z2484 112),Z5745,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z360,Z3668,Z6632,Z360⟩,⟨(R u96 Z1232 96),(R Z4900 u127 127),(R (R Z7645 u34 34) u98 98),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z5337,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2758,Z5864,Z2758,Z2758⟩⟩,⟨⟨Z646,Z3863,Z7076,Z646⟩,⟨(R u32 Z1425 32),Z4976,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,Z5434,Z2228,Z2228⟩,⟨(R (R Z3020 u51 51) u57 57),Z6136,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z4252 u127 127),(R Z7284 u74 74),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1578 32),(R Z5072 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,Z5598,Z2348,Z2348⟩,⟨Z3190,Z6296,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3508,(R (R Z6538 u34 34) u98 98),(R u65 Z232 65)⟩,⟨Z1126,Z4775,(R (R Z7525 u34 34) u98 98),Z1126⟩,⟨Z1874,Z5240,Z1874,Z1874⟩,⟨(R u113 Z2616 113),(R Z5773 u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z472,Z3706,Z6734,Z472⟩,⟨Z1322,Z4921,Z7668,Z1322⟩,⟨Z2084,Z5363,Z2084,Z2084⟩,⟨(R Z2786 u114 114),Z5960,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z692 u6 6),Z3881,(R (R (R Z7178 u34 34) u74 74) u98 98),(R Z692 u6 6)⟩,⟨Z1476,Z4996,Z1476,Z1476⟩,⟨(R u48 Z2249 48),Z5476,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3066,(R Z6180 u74 74),Z3066,Z3066⟩⟩,⟨⟨Z979,Z4444,Z7334,Z979⟩,⟨(R u32 Z1633 32),Z5110,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z5626,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6349,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3386,Z6381,(R u2 (R u1 Z37 1) 2)⟩,⟨Z1019,Z4652,Z7402,Z1019⟩,⟨(R u96 Z1654 96),Z5152,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),Z5693,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z300,Z3578,Z6572,Z300⟩,⟨(R Z1173 u55 55),Z4807,(R (R Z7568 u34 34) u98 98),(R Z1173 u55 55)⟩,⟨(R u70 Z1954 70),Z5274,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R Z2677 u114 114),Z5814,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R Z559 u73 73),Z3771,(R (R Z6819 u34 34) u98 98),(R Z559 u73 73)⟩,⟨Z1370,Z4941,(R (R Z7752 u34 34) u98 98),Z1370⟩,⟨(R Z2183 u98 98),Z5391,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u119 Z2867 119),Z6002,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z748,Z4064,(R Z7222 u74 74),Z748⟩,⟨Z1516,Z5030,Z1516,Z1516⟩,⟨Z2303,(R Z5520 u127 127),Z2303,Z2303⟩,⟨Z3114,(R Z6226 u74 74),Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3434,Z6418,(R u2 Z153 2)⟩,⟨Z1040,Z4737,(R (R Z7445 u34 34) u98 98),Z1040⟩,⟨Z1797,Z5188,Z1797,Z1797⟩,⟨(R u112 Z2472 112),Z5720,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z343,Z3645,Z6604,Z343⟩,⟨Z1201,Z4854,Z7600,Z1201⟩,⟨(R u119 Z2015 119),Z5319,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z5852 u127 127),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R Z613 u74 74),Z3842,Z6877,(R Z613 u74 74)⟩,⟨(R u89 Z1401 89),Z4960,Z7781,(R u89 Z1401 89)⟩,⟨Z2207,Z5415,Z2207,Z2207⟩,⟨Z2985,Z6113,Z2985,Z2985⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4164,(R Z7257 u74 74),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1556 96),Z5059,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,Z5567,Z2333,Z2333⟩,⟨Z3163,Z6268,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z186,Z3464,Z6468,Z186⟩,⟨(R Z1094 u81 81),Z4757,Z7494,(R Z1094 u81 81)⟩,⟨Z1852,Z5216,Z1852,Z1852⟩,⟨(R u113 Z2511 113),(R Z5749 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z378,Z3675,Z6648,Z378⟩,⟨(R u96 Z1241 96),Z4906,(R (R Z7650 u34 34) u98 98),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z5344,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2763,(R Z5868 u127 127),Z2763,Z2763⟩⟩,⟨⟨Z653,Z3868,Z7113,Z653⟩,⟨(R u32 Z1432 32),Z4980,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2234,Z5448,Z2234,Z2234⟩,⟨Z3034,Z6144,Z3034,Z3034⟩⟩,⟨⟨Z936,(R Z4312 u127 127),(R (R Z7310 u34 34) u98 98),Z936⟩,⟨(R u32 Z1582 32),Z5081,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z5608,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3206,(R (R Z6309 u34 34) u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3515,(R (R Z6543 u34 34) u98 98),(R u65 Z239 65)⟩,⟨Z1130,Z4779,(R (R Z7530 u34 34) u98 98),Z1130⟩,⟨(R (R Z1894 u5 5) u33 33),Z5253,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2646,Z5777,Z2646,Z2646⟩⟩,⟨⟨(R u2 Z479 2),Z3721,(R (R (R Z6754 u34 34) u74 74) u98 98),(R u2 Z479 2)⟩,⟨(R Z1328 u25 25),Z4925,Z7687,(R Z1328 u25 25)⟩,⟨Z2110,Z5371,Z2110,Z2110⟩,⟨(R u119 Z2820 119),Z5968,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u70 Z705 70),Z3885,(R Z7196 u74 74),(R u70 Z705 70)⟩,⟨(R Z1488 u25 25),(R Z5001 u127 127),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2259 48),Z5489,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,(R Z6184 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R Z986 u81 81),Z4492,(R (R Z7353 u34 34) u98 98),(R Z986 u81 81)⟩,⟨(R u32 Z1637 32),Z5120,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2389 112),(R Z5637 u127 127),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6356,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3394,Z6396,(R u65 Z116 65)⟩,⟨Z1024,Z4676,Z7410,Z1024⟩,⟨(R u96 Z1658 96),Z5163,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R Z5697 u127 127),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z320,Z3595,Z6577,Z320⟩,⟨(R u119 Z1181 119),Z4818,Z7576,(R u119 Z1181 119)⟩,⟨(R u70 Z1970 70),Z5293,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u49 Z2686 49),Z5823,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z564 u73 73),Z3794,(R (R Z6839 u34 34) u98 98),(R Z564 u73 73)⟩,⟨Z1380,Z4945,(R (R Z7758 u34 34) u98 98),Z1380⟩,⟨(R (R Z2187 u74 74) u98 98),Z5397,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R u119 Z2876 119),Z6018,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z763,Z4080,(R Z7230 u74 74),Z763⟩,⟨(R u32 Z1522 32),(R Z5035 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2309,Z5537,Z2309,Z2309⟩,⟨Z3121,Z6236,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z158,Z3441,Z6428,Z158⟩,⟨(R (R Z1063 u5 5) u17 17),Z4742,(R (R Z7450 u34 34) u98 98),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1809,Z5194,Z1809,Z1809⟩,⟨(R u112 Z2476 112),Z5733,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z347,Z3652,Z6612,Z347⟩,⟨(R u32 Z1210 32),Z4865,Z7607,(R u32 Z1210 32)⟩,⟨(R u119 Z2022 119),Z5327,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2734,(R Z5856 u127 127),Z2734,Z2734⟩⟩,⟨⟨Z618,Z3854,(R (R (R Z7043 u34 34) u74 74) u98 98),Z618⟩,⟨Z1406,Z4967,Z7817,Z1406⟩,⟨Z2211,Z5421,Z2211,Z2211⟩,⟨(R (R Z2994 u114 114) u121 121),Z6120,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4200,(R Z7262 u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1560 96),Z5064,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,(R Z5576 u127 127),Z2340,Z2340⟩,⟨Z3175,Z6276,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3489,Z6484,(R Z190 u66 66)⟩,⟨Z1104,Z4762,Z7503,Z1104⟩,⟨(R Z1865 u98 98),Z5225,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z5757,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R u70 Z383 70),Z3684,Z6668,(R u70 Z383 70)⟩,⟨(R u96 Z1247 96),Z4911,Z7658,(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z5353,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2774,(R Z5872 u127 127),Z2774,Z2774⟩⟩,⟨⟨(R Z665 u73 73),Z3873,(R (R Z7129 u34 34) u98 98),(R Z665 u73 73)⟩,⟨(R u96 Z1446 96),Z4984,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,Z5459,Z2238,Z2238⟩,⟨(R (R Z3047 u121 121) u127 127),Z6165,(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4368 u127 127),Z7318,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1603 96),Z5092,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),Z5612,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3224,Z6316,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3522,(R (R Z6547 u34 34) u98 98),(R u70 Z281 70)⟩,⟨(R u70 Z1137 70),Z4785,Z7534,(R u70 Z1137 70)⟩,⟨Z1905,Z5259,Z1905,Z1905⟩,⟨(R (R Z2650 u50 50) u51 51),Z5784,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z522,Z3742,(R Z6758 u74 74),Z522⟩,⟨Z1333,Z4929,(R (R Z7736 u34 34) u98 98),Z1333⟩,⟨(R (R Z2135 u73 73) u121 121),Z5375,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R u119 Z2834 119) u127 127),Z5976,(R (R u119 Z2834 119) u127 127),(R (R u119 Z2834 119) u127 127)⟩⟩,⟨⟨Z724,Z3984,(R Z7203 u74 74),Z724⟩,⟨(R u89 Z1498 89),Z5007,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2269 112),Z5497,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3087,(R (R (R Z6194 u34 34) u74 74) u98 98),Z3087,Z3087⟩⟩,⟨⟨Z992,Z4536,(R (R Z7357 u34 34) u98 98),Z992⟩,⟨(R u32 Z1642 32),Z5133,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R Z5649 u127 127),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3322,(R (R Z6364 u34 34) u98 98),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3422,(R (R Z6409 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1029,Z4712,Z7416,Z1029⟩,⟨Z1765,Z5173,Z1765,Z1765⟩,⟨(R u48 Z2462 48),Z5703,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3615,Z6584,(R (R Z326 u3 3) u5 5)⟩,⟨(R u119 Z1187 119),Z4829,(R (R Z7590 u34 34) u98 98),(R u119 Z1187 119)⟩,⟨Z1990,Z5305,Z1990,Z1990⟩,⟨(R u49 Z2699 49),Z5832,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z586,Z3823,(R (R Z6843 u34 34) u98 98),Z586⟩,⟨(R u89 Z1389 89),Z4950,(R (R Z7767 u34 34) u98 98),(R u89 Z1389 89)⟩,⟨Z2193,Z5405,Z2193,Z2193⟩,⟨Z2959,Z6026,Z2959,Z2959⟩⟩,⟨⟨Z769,Z4096,(R (R (R Z7248 u34 34) u74 74) u98 98),Z769⟩,⟨(R u32 Z1532 32),Z5044,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z5543,Z2315,Z2315⟩,⟨Z3141,Z6248,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z172,Z3447,Z6448,Z172⟩,⟨(R (R Z1068 u5 5) u17 17),Z4746,Z7454,(R (R Z1068 u5 5) u17 17)⟩,⟨Z1815,Z5198,Z1815,Z1815⟩,⟨(R u112 Z2480 112),Z5741,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z351,Z3661,Z6626,Z351⟩,⟨(R u32 Z1218 32),Z4883,Z7620,(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z5332,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2754,Z5860,Z2754,Z2754⟩⟩,⟨⟨Z634,Z3859,(R (R Z7058 u34 34) u98 98),Z634⟩,⟨(R u32 Z1418 32),Z4971,Z7848,(R u32 Z1418 32)⟩,⟨Z2224,Z5427,Z2224,Z2224⟩,⟨Z3005,(R (R Z6130 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z894,Z4220,(R Z7267 u74 74),Z894⟩,⟨(R u32 Z1574 32),Z5068,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,(R Z5585 u127 127),Z2344,Z2344⟩,⟨Z3181,Z6290,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3501,(R (R Z6534 u34 34) u98 98),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1121 u6 6),Z4770,Z7511,(R Z1121 u6 6)⟩,⟨Z1869,Z5233,Z1869,Z1869⟩,⟨(R u119 (R u113 Z2612 113) 119),Z5764,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R u70 Z392 70),Z3699,Z6686,(R u70 Z392 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4916,Z7664,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z5357,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2781 u114 114),Z5934,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z670 u73 73),Z3877,(R (R Z7134 u34 34) u98 98),(R Z670 u73 73)⟩,⟨(R u96 Z1456 96),Z4992,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z5467,Z2242,Z2242⟩,⟨Z3052,(R Z6172 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z968,Z4400,Z7325,Z968⟩,⟨(R u32 Z1628 32),Z5100,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),Z5619,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3235 u55 55),Z6332,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3528,(R (R Z6557 u34 34) u98 98),(R u70 Z288 70)⟩,⟨(R u70 Z1141 70),Z4793,Z7541,(R u70 Z1141 70)⟩,⟨Z1922,Z5263,Z1922,Z1922⟩,⟨Z2661,(R Z5788 u127 127),Z2661,Z2661⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3760,Z6770,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1340 89),Z4933,(R (R Z7742 u34 34) u98 98),(R u89 Z1340 89)⟩,⟨Z2146,Z5380,Z2146,Z2146⟩,⟨(R (R u119 Z2838 119) u127 127),Z5982,(R (R u119 Z2838 119) u127 127),(R (R u119 Z2838 119) u127 127)⟩⟩,⟨⟨Z738,Z4012,(R Z7213 u74 74),Z738⟩,⟨(R u89 Z1503 89),Z5015,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2279 112),Z5503,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3100,(R Z6200 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z1004,Z4568,Z7364,Z1004⟩,⟨(R u96 Z1646 96),Z5140,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z5668,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,Z6370,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3341,Z6376,(R u65 Z27 65)⟩,⟨Z1016,(R Z4620 u127 127),Z7376,Z1016⟩,⟨(R u96 Z1651 96),Z5146,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z5683,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z3564,(R (R Z6568 u34 34) u98 98),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1160,Z4803,Z7559,Z1160⟩,⟨(R (R Z1946 u6 6) u34 34),Z5268,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨Z2674,(R Z5810 u127 127),Z2674,Z2674⟩⟩,⟨⟨Z555,Z3765,(R (R Z6808 u34 34) u98 98),Z555⟩,⟨Z1360,Z4938,(R (R Z7748 u34 34) u98 98),Z1360⟩,⟨(R Z2162 u34 34),Z5385,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2864 u55 55),Z5996,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z743,Z4052,(R Z7219 u74 74),Z743⟩,⟨(R u89 Z1510 89),Z5023,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2287 112),Z5512,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3107,(R Z6212 u74 74),Z3107,Z3107⟩⟩⟩,⟨⟨⟨Z139,Z3430,Z6414,Z139⟩,⟨Z1037,Z4734,Z7429,Z1037⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5184,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z5712,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z340,Z3620,Z6598,Z340⟩,⟨(R u119 Z1193 119),Z4846,(R (R Z7596 u34 34) u98 98),(R u119 Z1193 119)⟩,⟨(R u119 Z2006 119),Z5313,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2714 113),(R Z5842 u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z600,Z3830,Z6858,Z600⟩,⟨(R u89 Z1398 89),Z4957,Z7773,(R u89 Z1398 89)⟩,⟨Z2203,(R Z5411 u127 127),Z2203,Z2203⟩,⟨(R (R Z2970 u50 50) u57 57),Z6108,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z775,Z4124,(R (R (R Z7254 u34 34) u74 74) u98 98),Z775⟩,⟨(R u96 Z1547 96),(R Z5056 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,Z5552,Z2327,Z2327⟩,⟨(R Z3156 u121 121),Z6260,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z177,Z3455,Z6460,Z177⟩,⟨(R Z1090 u81 81),Z4751,(R (R Z7491 u34 34) u98 98),(R Z1090 u81 81)⟩,⟨Z1828,Z5205,Z1828,Z1828⟩,⟨(R u112 Z2485 112),(R Z5746 u127 127),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z374 u6 6),Z3670,Z6633,(R Z374 u6 6)⟩,⟨(R u96 Z1235 96),(R Z4903 u127 127),(R (R Z7646 u34 34) u98 98),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),(R Z5339 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2759 u50 50),(R Z5865 u127 127),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z647,Z3864,(R (R Z7085 u34 34) u98 98),Z647⟩,⟨(R u32 Z1426 32),Z4977,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z5435,Z2229,Z2229⟩,⟨(R (R Z3021 u51 51) u57 57),Z6137,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4276,(R Z7285 u74 74),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1579 32),Z5077,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z5599,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3193,Z6297,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3510,(R (R Z6540 u34 34) u98 98),(R u65 Z233 65)⟩,⟨(R u70 Z1127 70),Z4776,(R (R Z7526 u34 34) u98 98),(R u70 Z1127 70)⟩,⟨Z1879,Z5242,Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z5774,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u2 Z473 2),Z3708,(R (R Z6738 u34 34) u98 98),(R u2 Z473 2)⟩,⟨Z1324,Z4922,Z7671,Z1324⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5368,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2816 119),(R Z5962 u74 74),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R Z693 u6 6),Z3882,(R Z7179 u74 74),(R Z693 u6 6)⟩,⟨Z1481,Z4997,Z1481,Z1481⟩,⟨(R u48 Z2253 48),Z5478,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,(R Z6181 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R Z983 u81 81),Z4448,Z7335,(R Z983 u81 81)⟩,⟨(R u32 Z1634 32),Z5116,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2386 112),(R Z5631 u127 127),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6350,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3388,Z6384,(R u2 (R u1 Z38 1) 2)⟩,⟨Z1021,Z4656,Z7403,Z1021⟩,⟨(R u96 Z1655 96),(R Z5156 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z5694,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z308,Z3589,Z6573,Z308⟩,⟨Z1177,(R Z4812 u127 127),Z7569,Z1177⟩,⟨(R u70 Z1959 70),Z5280,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R Z2678 u114 114),(R Z5815 u127 127),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R Z560 u73 73),Z3773,Z6821,(R Z560 u73 73)⟩,⟨Z1377,Z4942,(R (R Z7753 u34 34) u98 98),Z1377⟩,⟨(R (R Z2184 u74 74) u98 98),Z5393,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R u119 Z2870 119),Z6005,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z749,Z4068,(R Z7226 u74 74),Z749⟩,⟨Z1519,Z5031,Z1519,Z1519⟩,⟨Z2304,Z5526,Z2304,Z2304⟩,⟨Z3115,(R Z6228 u74 74),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3436,Z6420,(R u2 Z154 2)⟩,⟨Z1041,Z4738,(R (R Z7446 u34 34) u98 98),Z1041⟩,⟨Z1798,(R Z5189 u127 127),Z1798,Z1798⟩,⟨(R u112 Z2473 112),(R Z5724 u127 127),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z344,Z3647,Z6608,Z344⟩,⟨(R u32 Z1203 32),Z4860,Z7602,(R u32 Z1203 32)⟩,⟨Z2016,Z5320,Z2016,Z2016⟩,⟨(R u113 Z2724 113),Z5853,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z614 u74 74),Z3847,(R Z7037 u74 74),(R Z614 u74 74)⟩,⟨(R u89 Z1402 89),Z4961,Z7790,(R u89 Z1402 89)⟩,⟨Z2208,(R Z5416 u127 127),Z2208,Z2208⟩,⟨Z2988,Z6114,Z2988,Z2988⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4172,(R Z7258 u74 74),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1557 96),Z5060,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,(R Z5571 u127 127),Z2334,Z2334⟩,⟨Z3166,Z6269,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z187,Z3465,Z6472,Z187⟩,⟨Z1095,Z4758,Z7495,Z1095⟩,⟨Z1854,Z5217,Z1854,Z1854⟩,⟨(R u113 Z2513 113),Z5750,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z379 u6 6),Z3677,Z6652,(R Z379 u6 6)⟩,⟨(R u96 Z1242 96),Z4907,(R (R Z7651 u34 34) u98 98),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z5345,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2764,Z5869,Z2764,Z2764⟩⟩,⟨⟨Z654,Z3869,Z7116,Z654⟩,⟨(R u96 Z1440 96),Z4981,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,(R Z5453 u127 127),Z2235,Z2235⟩,⟨Z3035,Z6148,Z3035,Z3035⟩⟩,⟨⟨Z941,Z4332,Z7311,Z941⟩,⟨(R u96 Z1599 96),Z5083,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z5609,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3207,(R (R Z6310 u34 34) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3517,(R (R Z6544 u34 34) u98 98),(R u70 Z275 70)⟩,⟨(R u70 Z1131 70),Z4780,Z7531,(R u70 Z1131 70)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5255,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2647,(R Z5778 u127 127),Z2647,Z2647⟩⟩,⟨⟨Z512,Z3726,(R Z6755 u74 74),Z512⟩,⟨(R Z1329 u25 25),Z4926,(R (R Z7733 u34 34) u98 98),(R Z1329 u25 25)⟩,⟨(R Z2131 u73 73),(R Z5372 u127 127),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u119 Z2823 119),Z5970,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u70 Z706 70),Z3886,(R Z7199 u74 74),(R u70 Z706 70)⟩,⟨(R Z1489 u25 25),Z5002,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2260 48),(R Z5493 u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3081,(R Z6186 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R Z988 u81 81),Z4496,(R (R Z7354 u34 34) u98 98),(R Z988 u81 81)⟩,⟨(R u32 Z1638 32),Z5122,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),(R Z5642 u127 127),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6361 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3395,Z6398,(R u65 Z117 65)⟩,⟨Z1025,(R Z4692 u127 127),(R (R Z7413 u34 34) u98 98),Z1025⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5164 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2459 48),Z5698,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3596,Z6578,(R (R Z321 u3 3) u5 5)⟩,⟨(R u119 Z1184 119),Z4819,Z7577,(R u119 Z1184 119)⟩,⟨(R Z1971 u98 98),Z5298,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u49 Z2687 49),Z5825,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z565,Z3799,(R (R Z6840 u34 34) u98 98),Z565⟩,⟨(R Z1381 u25 25),Z4946,(R (R Z7761 u34 34) u98 98),(R Z1381 u25 25)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5398,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z2892,Z6020,Z2892,Z2892⟩⟩,⟨⟨Z764,Z4084,(R Z7233 u74 74),Z764⟩,⟨(R u32 Z1523 32),Z5036,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,Z5540,Z2312,Z2312⟩,⟨(R Z3126 u57 57),Z6238,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩⟩,⟨⟨⟨Z159,Z3443,Z6432,Z159⟩,⟨(R Z1064 u17 17),Z4743,(R (R Z7451 u34 34) u98 98),(R Z1064 u17 17)⟩,⟨Z1812,Z5195,Z1812,Z1812⟩,⟨(R u112 Z2477 112),(R Z5737 u127 127),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z348,Z3656,Z6620,Z348⟩,⟨(R u32 Z1212 32),(R Z4867 u127 127),Z7611,(R u32 Z1212 32)⟩,⟨(R u119 Z2023 119),Z5328,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2748,Z5857,Z2748,Z2748⟩⟩,⟨⟨Z621,Z3855,(R Z7044 u74 74),Z621⟩,⟨Z1411,Z4968,Z7826,Z1411⟩,⟨Z2217,Z5422,Z2217,Z2217⟩,⟨(R (R Z2996 u114 114) u121 121),Z6122,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4204,(R Z7263 u74 74),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1561 96),Z5065,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,Z5581,Z2341,Z2341⟩,⟨Z3176,Z6284,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3496,Z6488,(R Z191 u66 66)⟩,⟨(R Z1116 u6 6),Z4763,Z7504,(R Z1116 u6 6)⟩,⟨(R Z1866 u98 98),Z5226,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2603 113),Z5759,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z385,Z3686,Z6672,Z385⟩,⟨(R u89 Z1281 89),Z4912,Z7659,(R u89 Z1281 89)⟩,⟨(R u112 Z2067 112),Z5354,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2775,Z5875,Z2775,Z2775⟩⟩,⟨⟨(R Z666 u73 73),Z3874,(R (R Z7130 u34 34) u98 98),(R Z666 u73 73)⟩,⟨(R u96 Z1450 96),Z4985,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,Z5464,Z2239,Z2239⟩,⟨(R (R Z3048 u121 121) u127 127),Z6166,(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4376,Z7319,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1604 96),Z5093,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R Z5616 u127 127),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3232 u55 55),Z6320,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3524,(R (R Z6548 u34 34) u98 98),(R u70 Z282 70)⟩,⟨(R u70 Z1138 70),Z4786,Z7537,(R u70 Z1138 70)⟩,⟨Z1912,Z5260,Z1912,Z1912⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z5785 u127 127),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z531,Z3756,(R Z6759 u74 74),Z531⟩,⟨(R u89 Z1335 89),Z4930,(R (R Z7738 u34 34) u98 98),(R u89 Z1335 89)⟩,⟨Z2136,Z5376,Z2136,Z2136⟩,⟨(R (R u119 Z2835 119) u127 127),Z5977,(R (R u119 Z2835 119) u127 127),(R (R u119 Z2835 119) u127 127)⟩⟩,⟨⟨Z735,Z3992,(R (R (R Z7205 u34 34) u74 74) u98 98),Z735⟩,⟨(R u89 Z1499 89),Z5012,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2273 112),(R Z5498 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3093,(R (R (R Z6195 u34 34) u74 74) u98 98),Z3093,Z3093⟩⟩,⟨⟨Z993,Z4556,(R (R Z7360 u34 34) u98 98),Z993⟩,⟨(R u96 Z1643 96),(R Z5137 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R Z5652 u127 127),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3324,Z6365,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3424,(R (R Z6410 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1030,Z4716,Z7417,Z1030⟩,⟨Z1770,Z5176,Z1770,Z1770⟩,⟨(R u48 Z2463 48),(R Z5704 u127 127),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z332,Z3616,Z6592,Z332⟩,⟨Z1188,Z4831,(R (R Z7591 u34 34) u98 98),Z1188⟩,⟨Z1992,(R Z5306 u127 127),Z1992,Z1992⟩,⟨(R u49 Z2700 49),(R Z5834 u127 127),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z588,Z3826,(R (R Z6845 u34 34) u98 98),Z588⟩,⟨(R u89 Z1390 89),(R Z4951 u127 127),(R (R Z7768 u34 34) u98 98),(R u89 Z1390 89)⟩,⟨Z2197,(R Z5407 u127 127),Z2197,Z2197⟩,⟨Z2962,Z6028,Z2962,Z2962⟩⟩,⟨⟨Z771,Z4100,(R (R (R Z7249 u34 34) u74 74) u98 98),Z771⟩,⟨(R u32 Z1533 32),(R Z5046 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2316,Z5544,Z2316,Z2316⟩,⟨Z3151,(R (R Z6253 u34 34) u98 98),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z173,Z3449,(R (R Z6453 u34 34) u98 98),Z173⟩,⟨Z1070,Z4747,Z7455,Z1070⟩,⟨Z1817,Z5199,Z1817,Z1817⟩,⟨(R u112 Z2481 112),(R Z5742 u127 127),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z352,Z3663,Z6628,Z352⟩,⟨(R u32 Z1219 32),(R Z4888 u127 127),Z7626,(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z5333,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2755 u50 50),(R Z5861 u127 127),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3860,Z7066,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1419 32),Z4972,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2225,Z5429,Z2225,Z2225⟩,⟨Z3006,(R (R Z6132 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u2 Z895 2),Z4228,(R Z7271 u74 74),(R u2 Z895 2)⟩,⟨(R u32 Z1575 32),Z5069,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,(R Z5586 u127 127),Z2345,Z2345⟩,⟨Z3182,Z6292,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3503,(R (R Z6535 u34 34) u98 98),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1122,Z4771,(R (R Z7522 u34 34) u98 98),Z1122⟩,⟨(R Z1870 u98 98),Z5236,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z5765,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z404,Z3701,Z6688,Z404⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4918,Z7665,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),Z5359,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2782 u114 114),Z5943,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z671,Z3878,(R (R Z7135 u34 34) u98 98),Z671⟩,⟨(R u96 Z1457 96),Z4993,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R Z5472 u127 127),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3054,(R Z6176 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z969,Z4404,Z7326,Z969⟩,⟨(R u32 Z1629 32),Z5104,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),Z5620,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3236 u55 55),Z6340,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3530,(R (R Z6560 u34 34) u98 98),(R u70 Z289 70)⟩,⟨Z1143,Z4796,Z7544,Z1143⟩,⟨Z1923,Z5264,Z1923,Z1923⟩,⟨Z2664,Z5800,Z2664,Z2664⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3761,(R (R Z6783 u34 34) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1342 89),Z4934,(R (R Z7743 u34 34) u98 98),(R u89 Z1342 89)⟩,⟨Z2152,(R Z5381 u127 127),Z2152,Z2152⟩,⟨(R (R u119 Z2839 119) u127 127),Z5984,(R (R u119 Z2839 119) u127 127),(R (R u119 Z2839 119) u127 127)⟩⟩,⟨⟨Z739,Z4016,(R Z7214 u74 74),Z739⟩,⟨(R u89 Z1504 89),Z5018,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2280 112),(R Z5505 u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3101,(R Z6202 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z1005,(R Z4588 u127 127),Z7368,Z1005⟩,⟨(R u96 Z1647 96),Z5141,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z5669,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3333,Z6371,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3384,Z6377,(R u65 Z30 65)⟩,⟨Z1017,Z4628,Z7391,Z1017⟩,⟨(R u96 Z1652 96),(R Z5147 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z5684,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u70 (R Z298 u66 66) 70),Z3566,Z6569,(R u70 (R Z298 u66 66) 70)⟩,⟨Z1165,Z4804,Z7560,Z1165⟩,⟨(R Z1948 u6 6),Z5269,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2675 u114 114),Z5811,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z557,Z3767,Z6810,Z557⟩,⟨Z1368,Z4939,(R (R Z7749 u34 34) u98 98),Z1368⟩,⟨Z2165,(R Z5389 u127 127),Z2165,Z2165⟩,⟨(R Z2865 u55 55),Z5998,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z746,Z4056,(R Z7220 u74 74),Z746⟩,⟨(R u89 Z1511 89),(R Z5028 u127 127),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2295,Z5513,Z2295,Z2295⟩,⟨Z3108,(R Z6216 u74 74),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z141,Z3432,Z6416,Z141⟩,⟨Z1038,Z4735,Z7433,Z1038⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5185,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z5713,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z341,Z3642,Z6600,Z341⟩,⟨(R u119 Z1194 119),(R Z4848 u127 127),Z7598,(R u119 Z1194 119)⟩,⟨(R u119 Z2009 119),Z5317,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z5845,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z611,Z3831,Z6862,Z611⟩,⟨(R u89 Z1399 89),Z4958,Z7774,(R u89 Z1399 89)⟩,⟨Z2204,Z5413,Z2204,Z2204⟩,⟨(R (R Z2971 u50 50) u57 57),Z6110,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z777,Z4148,(R (R (R Z7255 u34 34) u74 74) u98 98),Z777⟩,⟨(R u96 Z1548 96),Z5057,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,Z5557,Z2328,Z2328⟩,⟨(R (R Z3157 u121 121) u127 127),Z6262,(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z184,Z3456,Z6462,Z184⟩,⟨(R Z1091 u81 81),Z4754,Z7492,(R Z1091 u81 81)⟩,⟨Z1843,Z5211,Z1843,Z1843⟩,⟨(R u112 Z2487 112),Z5747,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z375 u6 6),Z3671,Z6636,(R Z375 u6 6)⟩,⟨(R u96 Z1236 96),Z4904,(R (R Z7647 u34 34) u98 98),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z5342,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2760 u50 50),Z5866,(R Z2760 u50 50),(R Z2760 u50 50)⟩⟩,⟨⟨Z648,Z3866,(R (R Z7097 u34 34) u98 98),Z648⟩,⟨(R u32 Z1430 32),(R Z4978 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,Z5436,Z2230,Z2230⟩,⟨(R (R Z3023 u51 51) u57 57),Z6138,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4288,(R Z7286 u74 74),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1580 32),Z5078,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),Z5601,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3201,Z6300,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3512,(R (R Z6541 u34 34) u98 98),(R u65 Z237 65)⟩,⟨Z1128,Z4777,(R (R Z7528 u34 34) u98 98),Z1128⟩,⟨Z1885,Z5247,Z1885,Z1885⟩,⟨Z2628,Z5775,Z2628,Z2628⟩⟩,⟨⟨Z475,Z3710,(R Z6750 u74 74),Z475⟩,⟨Z1325,Z4923,Z7672,Z1325⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5369,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2817 119),(R Z5964 u74 74),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R Z695 u6 6),Z3883,(R (R (R Z7192 u34 34) u74 74) u98 98),(R Z695 u6 6)⟩,⟨Z1486,Z4999,Z1486,Z1486⟩,⟨(R u48 Z2254 48),(R Z5480 u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,(R Z6182 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R Z984 u81 81),Z4452,Z7338,(R Z984 u81 81)⟩,⟨(R u32 Z1635 32),Z5117,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2387 112),Z5632,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6352,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3392,Z6392,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1022,Z4664,Z7404,Z1022⟩,⟨(R u96 Z1656 96),Z5158,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z5695,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z309,Z3591,Z6574,Z309⟩,⟨(R u119 Z1178 119),Z4813,Z7570,(R u119 Z1178 119)⟩,⟨(R u70 Z1960 70),(R Z5284 u127 127),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R Z2680 u114 114),(R Z5816 u127 127),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z561 u73 73),Z3774,Z6823,(R Z561 u73 73)⟩,⟨Z1378,Z4943,(R (R Z7754 u34 34) u98 98),Z1378⟩,⟨(R Z2185 u74 74),Z5394,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u119 Z2872 119),Z6008,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z761,Z4072,(R (R (R Z7228 u34 34) u74 74) u98 98),Z761⟩,⟨(R u32 Z1520 32),Z5033,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,Z5529,Z2305,Z2305⟩,⟨Z3119,(R Z6230 u74 74),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3437,Z6424,(R u2 Z155 2)⟩,⟨Z1042,Z4740,(R (R Z7447 u34 34) u98 98),Z1042⟩,⟨Z1800,(R Z5192 u127 127),Z1800,Z1800⟩,⟨(R u112 Z2474 112),Z5726,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z345,Z3649,Z6609,Z345⟩,⟨(R u32 Z1206 32),Z4861,Z7603,(R u32 Z1206 32)⟩,⟨(R u119 Z2019 119),Z5321,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2725 113),Z5854,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z616,Z3849,(R Z7039 u74 74),Z616⟩,⟨Z1404,(R Z4965 u127 127),Z7802,Z1404⟩,⟨Z2209,(R Z5417 u127 127),Z2209,Z2209⟩,⟨Z2991,Z6116,Z2991,Z2991⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4192,(R Z7259 u74 74),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1558 96),Z5062,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,Z5573,Z2338,Z2338⟩,⟨Z3167,Z6270,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3467,Z6474,(R Z188 u66 66)⟩,⟨Z1099,Z4760,Z7496,Z1099⟩,⟨Z1863,Z5222,Z1863,Z1863⟩,⟨(R u113 Z2516 113),(R Z5751 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3680,Z6656,(R u70 Z380 70)⟩,⟨(R u96 Z1244 96),Z4908,Z7652,(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z5346,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2768,(R Z5870 u127 127),Z2768,Z2768⟩⟩,⟨⟨Z658,Z3870,Z7117,Z658⟩,⟨(R u96 Z1444 96),Z4982,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z5455,Z2236,Z2236⟩,⟨Z3045,Z6160,Z3045,Z3045⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4344,Z7312,(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1600 96),Z5089,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z5610,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3208,(R (R Z6312 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3519,(R (R Z6545 u34 34) u98 98),(R u70 Z276 70)⟩,⟨(R u70 Z1133 70),Z4781,Z7532,(R u70 Z1133 70)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5257 u127 127),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2648,Z5779,Z2648,Z2648⟩⟩,⟨⟨Z518,Z3733,(R Z6756 u74 74),Z518⟩,⟨(R Z1330 u25 25),Z4927,(R (R Z7734 u34 34) u98 98),(R Z1330 u25 25)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5373,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u119 Z2829 119),Z5973,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u70 Z717 70),Z3976,(R Z7200 u74 74),(R u70 Z717 70)⟩,⟨Z1490,Z5004,Z1490,Z1490⟩,⟨(R u48 Z2261 48),Z5495,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3082,(R Z6188 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z989,(R Z4512 u127 127),(R (R Z7355 u34 34) u98 98),Z989⟩,⟨(R u32 Z1639 32),(R Z5126 u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,Z5643,Z2401,Z2401⟩,⟨Z3318,(R (R Z6362 u34 34) u98 98),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3397,Z6402,(R u65 Z118 65)⟩,⟨Z1027,Z4696,Z7414,Z1027⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2460 48),(R Z5701 u127 127),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3613,Z6580,(R (R Z322 u3 3) u5 5)⟩,⟨Z1185,Z4820,(R (R Z7588 u34 34) u98 98),Z1185⟩,⟨Z1977,Z5303,Z1977,Z1977⟩,⟨(R u49 Z2688 49),Z5826,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z567,Z3810,(R (R Z6841 u34 34) u98 98),Z567⟩,⟨Z1385,Z4947,(R (R Z7762 u34 34) u98 98),Z1385⟩,⟨Z2189,(R Z5402 u127 127),Z2189,Z2189⟩,⟨Z2946,Z6022,Z2946,Z2946⟩⟩,⟨⟨Z765,Z4088,(R Z7236 u74 74),Z765⟩,⟨(R u32 Z1530 32),(R Z5041 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,(R Z5541 u127 127),Z2313,Z2313⟩,⟨(R Z3130 u57 57),Z6240,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨Z160,Z3445,Z6440,Z160⟩,⟨(R (R Z1065 u5 5) u17 17),Z4744,(R (R Z7452 u34 34) u98 98),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1813,Z5196,Z1813,Z1813⟩,⟨(R u112 Z2478 112),Z5738,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z349,Z3658,Z6624,Z349⟩,⟨(R u32 Z1215 32),(R Z4875 u127 127),Z7616,(R u32 Z1215 32)⟩,⟨Z2025,Z5330,Z2025,Z2025⟩,⟨Z2749,Z5858,Z2749,Z2749⟩⟩,⟨⟨Z622,Z3857,(R Z7045 u74 74),Z622⟩,⟨Z1413,Z4969,Z7836,Z1413⟩,⟨Z2218,Z5423,Z2218,Z2218⟩,⟨(R (R Z2997 u114 114) u121 121),Z6124,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4212,(R Z7264 u74 74),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1572,Z5066,Z1572,Z1572⟩,⟨Z2342,Z5582,Z2342,Z2342⟩,⟨Z3179,Z6286,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3498,Z6492,(R Z193 u66 66)⟩,⟨Z1117,Z4768,Z7507,Z1117⟩,⟨(R Z1867 u98 98),Z5229,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2604 113),(R Z5760 u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z3688,Z6680,Z386⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4913,Z7661,(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z5355,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2776,Z5903,Z2776,Z2776⟩⟩,⟨⟨(R Z667 u73 73),Z3875,(R (R Z7131 u34 34) u98 98),(R Z667 u73 73)⟩,⟨(R u96 Z1451 96),(R Z4990 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,Z5465,Z2240,Z2240⟩,⟨(R Z3049 u121 121),Z6168,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4384,(R (R Z7322 u34 34) u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1606 96),Z5095,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z5617,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3233 u55 55),Z6324,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3525,(R (R Z6550 u34 34) u98 98),(R u70 Z283 70)⟩,⟨Z1139,Z4789,Z7538,Z1139⟩,⟨Z1919,Z5261,Z1919,Z1919⟩,⟨(R (R Z2652 u50 50) u51 51),Z5786,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3758,(R Z6763 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1337 89),Z4931,(R (R Z7740 u34 34) u98 98),(R u89 Z1337 89)⟩,⟨Z2139,Z5377,Z2139,Z2139⟩,⟨(R u119 Z2836 119),Z5978,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z736,Z3996,(R Z7206 u74 74),Z736⟩,⟨Z1500,Z5013,Z1500,Z1500⟩,⟨(R u112 Z2274 112),Z5499,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3094,(R (R (R Z6196 u34 34) u74 74) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z999,Z4560,(R (R Z7361 u34 34) u98 98),Z999⟩,⟨(R u96 Z1644 96),Z5138,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z5658,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3326,Z6366,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3425,(R (R Z6411 u34 34) u98 98),(R u65 Z128 65)⟩,⟨Z1031,(R Z4720 u127 127),Z7418,Z1031⟩,⟨(R (R Z1786 u33 33) u51 51),Z5178,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2464 48),(R Z5706 u127 127),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z333,Z3617,Z6594,Z333⟩,⟨(R u119 Z1189 119),Z4832,(R (R Z7592 u34 34) u98 98),(R u119 Z1189 119)⟩,⟨(R Z1998 u55 55),Z5308,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z5836 u127 127),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z590,Z3827,(R (R Z6846 u34 34) u98 98),Z590⟩,⟨Z1394,Z4952,Z7769,Z1394⟩,⟨Z2198,Z5408,Z2198,Z2198⟩,⟨Z2965,(R Z6102 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z772,Z4104,(R (R (R Z7250 u34 34) u74 74) u98 98),Z772⟩,⟨(R u32 Z1534 32),Z5052,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,Z5547,Z2318,Z2318⟩,⟨(R (R Z3152 u121 121) u127 127),(R (R Z6254 u34 34) u98 98),(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z174,Z3451,(R (R Z6454 u34 34) u98 98),Z174⟩,⟨Z1071,Z4748,Z7460,Z1071⟩,⟨Z1818,Z5200,Z1818,Z1818⟩,⟨(R u112 Z2482 112),Z5743,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z353,Z3665,Z6629,Z353⟩,⟨(R u32 Z1221 32),Z4889,(R (R Z7643 u34 34) u98 98),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5334,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2756 u50 50),(R Z5862 u127 127),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3861,Z7068,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1420 32),Z4973,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,(R Z5430 u127 127),Z2226,Z2226⟩,⟨Z3009,Z6133,Z3009,Z3009⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4232,(R Z7277 u74 74),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1576 32),Z5070,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,Z5589,Z2346,Z2346⟩,⟨Z3184,Z6293,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3505,(R (R Z6536 u34 34) u98 98),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1124 70),Z4773,(R (R Z7523 u34 34) u98 98),(R u70 Z1124 70)⟩,⟨Z1871,Z5238,Z1871,Z1871⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z5767 u127 127),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R u2 Z470 2),Z3703,Z6712,(R u2 Z470 2)⟩,⟨Z1307,Z4919,Z7666,Z1307⟩,⟨(R u112 Z2076 112),Z5360,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2783 u114 114),Z5951,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z677,Z3879,(R (R Z7136 u34 34) u98 98),Z677⟩,⟨(R u96 Z1458 96),Z4994,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z5473,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3060,(R Z6178 u74 74),Z3060,Z3060⟩⟩,⟨⟨Z970,Z4432,Z7330,Z970⟩,⟨(R u32 Z1630 32),Z5107,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2377 112),(R Z5624 u127 127),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3264,Z6344,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3531,(R (R Z6561 u34 34) u98 98),(R u70 Z293 70)⟩,⟨Z1148,(R Z4798 u127 127),Z7545,Z1148⟩,⟨Z1924,Z5265,Z1924,Z1924⟩,⟨Z2671,Z5803,Z2671,Z2671⟩⟩,⟨⟨Z544,Z3762,Z6794,Z544⟩,⟨Z1348,Z4935,(R (R Z7745 u34 34) u98 98),Z1348⟩,⟨Z2155,Z5382,Z2155,Z2155⟩,⟨Z2840,(R (R Z5990 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z740,Z4028,(R Z7215 u74 74),Z740⟩,⟨(R u89 Z1505 89),Z5019,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2281 112),Z5506,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3103,(R Z6204 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z1010,Z4596,Z7371,Z1010⟩,⟨(R u96 Z1648 96),Z5143,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z5671 u127 127),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3335,Z6372,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3385,Z6380,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨Z1018,Z4632,(R (R Z7401 u34 34) u98 98),Z1018⟩,⟨(R u96 Z1653 96),Z5150,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R Z5692 u127 127),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z3572,Z6570,(R u70 (R Z299 u66 66) 70)⟩,⟨(R Z1172 u55 55),Z4806,Z7566,(R Z1172 u55 55)⟩,⟨(R (R Z1950 u6 6) u34 34),Z5272,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨(R Z2676 u114 114),(R Z5813 u127 127),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z558,Z3769,Z6817,Z558⟩,⟨Z1369,Z4940,(R (R Z7751 u34 34) u98 98),Z1369⟩,⟨Z2168,Z5390,Z2168,Z2168⟩,⟨Z2866,Z6000,Z2866,Z2866⟩⟩,⟨⟨Z747,Z4060,(R Z7221 u74 74),Z747⟩,⟨Z1512,Z5029,Z1512,Z1512⟩,⟨Z2300,Z5514,Z2300,Z2300⟩,⟨Z3109,(R Z6224 u74 74),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3433,Z6417,(R u2 Z152 2)⟩,⟨Z1039,Z4736,(R (R Z7444 u34 34) u98 98),Z1039⟩,⟨Z1796,(R Z5186 u127 127),Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z5714,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z342,Z3644,Z6602,Z342⟩,⟨Z1195,Z4852,Z7599,Z1195⟩,⟨(R u119 Z2013 119),Z5318,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z5849 u127 127),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z612 u74 74),Z3832,Z6869,(R Z612 u74 74)⟩,⟨(R u89 Z1400 89),Z4959,Z7775,(R u89 Z1400 89)⟩,⟨Z2205,(R Z5414 u127 127),Z2205,Z2205⟩,⟨Z2984,Z6112,Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4152,(R (R (R Z7256 u34 34) u74 74) u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1549 96),Z5058,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,Z5559,Z2332,Z2332⟩,⟨Z3158,Z6266,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z185,Z3460,Z6464,Z185⟩,⟨(R Z1093 u81 81),Z4755,Z7493,(R Z1093 u81 81)⟩,⟨(R Z1844 u34 34),Z5215,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z5748,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z377 u6 6),Z3672,Z6646,(R Z377 u6 6)⟩,⟨(R u96 Z1238 96),Z4905,(R (R Z7649 u34 34) u98 98),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z5343,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2762,(R Z5867 u127 127),Z2762,Z2762⟩⟩,⟨⟨Z652,Z3867,(R (R Z7108 u34 34) u98 98),Z652⟩,⟨(R u32 Z1431 32),Z4979,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,(R Z5442 u127 127),Z2231,Z2231⟩,⟨(R (R Z3025 u51 51) u57 57),Z6142,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4296,Z7308,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1581 32),Z5079,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),Z5603,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3202,Z6304,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3514,(R (R Z6542 u34 34) u98 98),(R u65 Z238 65)⟩,⟨(R u70 Z1129 70),Z4778,(R (R Z7529 u34 34) u98 98),(R u70 Z1129 70)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5252,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2645,Z5776,Z2645,Z2645⟩⟩,⟨⟨Z478,Z3716,(R Z6751 u74 74),Z478⟩,⟨Z1327,Z4924,Z7681,Z1327⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5370,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2819 119),Z5966,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R Z697 u6 6),Z3884,(R Z7193 u74 74),(R Z697 u6 6)⟩,⟨(R Z1487 u25 25),Z5000,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u48 Z2255 48),Z5481,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,(R Z6183 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R Z985 u81 81),(R Z4468 u127 127),Z7342,(R Z985 u81 81)⟩,⟨(R u32 Z1636 32),Z5118,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z5633,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6354,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3393,Z6394,(R u65 Z115 65)⟩,⟨Z1023,(R Z4672 u127 127),Z7405,Z1023⟩,⟨(R u96 Z1657 96),Z5160,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z5696,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z310,Z3593,Z6576,Z310⟩,⟨Z1180,Z4816,Z7573,Z1180⟩,⟨(R u70 Z1966 70),Z5287,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2681,(R Z5822 u127 127),Z2681,Z2681⟩⟩,⟨⟨(R Z562 u73 73),Z3793,Z6824,(R Z562 u73 73)⟩,⟨Z1379,Z4944,(R (R Z7757 u34 34) u98 98),Z1379⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z5396 u127 127),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R u119 Z2873 119),Z6012,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z762,Z4076,(R Z7229 u74 74),Z762⟩,⟨(R u32 Z1521 32),Z5034,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,Z5535,Z2306,Z2306⟩,⟨Z3120,(R Z6232 u74 74),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3439,Z6425,(R u2 Z157 2)⟩,⟨Z1044,Z4741,(R (R Z7448 u34 34) u98 98),Z1044⟩,⟨Z1801,Z5193,Z1801,Z1801⟩,⟨(R u112 Z2475 112),Z5727,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z346,Z3651,Z6610,Z346⟩,⟨(R u32 Z1209 32),Z4862,Z7605,(R u32 Z1209 32)⟩,⟨(R u119 Z2020 119),(R Z5326 u127 127),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2726 113),Z5855,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3852,(R Z7041 u74 74),(R Z617 u74 74)⟩,⟨Z1405,Z4966,Z7811,Z1405⟩,⟨Z2210,Z5418,Z2210,Z2210⟩,⟨(R (R Z2993 u114 114) u121 121),Z6118,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4196,(R Z7260 u74 74),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1559 96),Z5063,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,Z5574,Z2339,Z2339⟩,⟨Z3168,Z6272,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3488,Z6476,(R Z189 u66 66)⟩,⟨Z1102,Z4761,(R (R Z7502 u34 34) u98 98),Z1102⟩,⟨Z1864,Z5224,Z1864,Z1864⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z5754,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨(R u70 Z382 70),Z3682,Z6664,(R u70 Z382 70)⟩,⟨(R u96 Z1245 96),Z4910,Z7655,(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),(R Z5351 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2769,(R Z5871 u127 127),Z2769,Z2769⟩⟩,⟨⟨Z660,Z3871,(R (R Z7128 u34 34) u98 98),Z660⟩,⟨(R u96 Z1445 96),Z4983,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,Z5457,Z2237,Z2237⟩,⟨(R (R Z3046 u121 121) u127 127),Z6164,(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4352,Z7314,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1601 96),Z5091,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z5611,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3210,Z6313,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R (R Z6546 u34 34) u98 98),(R u70 Z277 70)⟩,⟨Z1134,Z4784,Z7533,Z1134⟩,⟨Z1899,Z5258,Z1899,Z1899⟩,⟨(R (R Z2649 u50 50) u51 51),Z5780,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z519,Z3735,(R Z6757 u74 74),Z519⟩,⟨(R Z1332 u25 25),Z4928,(R (R Z7735 u34 34) u98 98),(R Z1332 u25 25)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5374,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u119 Z2832 119),Z5974,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z720 u74 74),Z3980,(R Z7202 u74 74),(R Z720 u74 74)⟩,⟨(R u89 Z1497 89),Z5006,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2266,Z5496,Z2266,Z2266⟩,⟨Z3086,(R (R (R Z6193 u34 34) u74 74) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z990,Z4528,(R (R Z7356 u34 34) u98 98),Z990⟩,⟨(R u32 Z1640 32),Z5127,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),Z5645,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3320,(R (R Z6363 u34 34) u98 98),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3399,Z6404,(R u65 Z125 65)⟩,⟨Z1028,Z4704,Z7415,Z1028⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5167,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2461 48),Z5702,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3614,Z6582,(R (R Z323 u3 3) u5 5)⟩,⟨Z1186,Z4828,(R (R Z7589 u34 34) u98 98),Z1186⟩,⟨Z1988,Z5304,Z1988,Z1988⟩,⟨(R u49 Z2698 49),(R Z5827 u127 127),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z569,Z3813,(R (R Z6842 u34 34) u98 98),Z569⟩,⟨(R u89 Z1388 89),Z4949,(R (R Z7766 u34 34) u98 98),(R u89 Z1388 89)⟩,⟨Z2192,Z5404,Z2192,Z2192⟩,⟨Z2958,Z6024,Z2958,Z2958⟩⟩,⟨⟨Z767,Z4092,(R Z7237 u74 74),Z767⟩,⟨(R u32 Z1531 32),Z5042,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,Z5542,Z2314,Z2314⟩,⟨(R Z3131 u57 57),Z6246,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨Z161,Z3446,Z6444,Z161⟩,⟨(R (R Z1067 u5 5) u17 17),Z4745,Z7453,(R (R Z1067 u5 5) u17 17)⟩,⟨Z1814,Z5197,Z1814,Z1814⟩,⟨(R u112 Z2479 112),Z5739,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z350,Z3660,Z6625,Z350⟩,⟨(R u32 Z1216 32),Z4877,Z7617,(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z5331,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2750,(R Z5859 u127 127),Z2750,Z2750⟩⟩,⟨⟨Z628,Z3858,Z7056,Z628⟩,⟨(R u32 Z1414 32),Z4970,Z7847,(R u32 Z1414 32)⟩,⟨Z2219,Z5424,Z2219,Z2219⟩,⟨Z2999,(R (R Z6129 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z883,Z4216,(R Z7266 u74 74),Z883⟩,⟨(R u32 Z1573 32),Z5067,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,(R Z5583 u127 127),Z2343,Z2343⟩,⟨Z3180,Z6288,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3500,(R (R Z6533 u34 34) u98 98),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1119 u6 6),Z4769,Z7510,(R Z1119 u6 6)⟩,⟨(R Z1868 u98 98),Z5230,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2605 113),Z5762,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3697,Z6684,(R u70 Z391 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4915,Z7662,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),Z5356,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2780,(R (R Z5914 u34 34) u98 98),Z2780,Z2780⟩⟩,⟨⟨(R Z669 u73 73),Z3876,(R (R Z7132 u34 34) u98 98),(R Z669 u73 73)⟩,⟨(R u96 Z1452 96),Z4991,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,Z5466,Z2241,Z2241⟩,⟨(R (R Z3051 u121 121) u127 127),(R Z6170 u74 74),(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨Z967,Z4396,Z7323,Z967⟩,⟨(R Z1624 u127 127),Z5097,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2373,Z5618,Z2373,Z2373⟩,⟨Z3234,Z6328,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3527,(R (R Z6552 u34 34) u98 98),(R u70 Z287 70)⟩,⟨(R u70 Z1140 70),Z4792,Z7539,(R u70 Z1140 70)⟩,⟨Z1920,Z5262,Z1920,Z1920⟩,⟨Z2660,(R Z5787 u127 127),Z2660,Z2660⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3759,(R (R Z6769 u34 34) u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1338 89),Z4932,(R (R Z7741 u34 34) u98 98),(R u89 Z1338 89)⟩,⟨Z2142,Z5379,Z2142,Z2142⟩,⟨(R (R u119 Z2837 119) u127 127),Z5980,(R (R u119 Z2837 119) u127 127),(R (R u119 Z2837 119) u127 127)⟩⟩,⟨⟨Z737,Z4008,(R Z7207 u74 74),Z737⟩,⟨Z1502,Z5014,Z1502,Z1502⟩,⟨(R u112 Z2275 112),Z5501,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3099,(R Z6198 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z1002,Z4564,Z7362,Z1002⟩,⟨(R u96 Z1645 96),Z5139,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z5665,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3328,Z6368,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3427,(R (R Z6412 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z1035,(R Z4732 u127 127),Z7422,Z1035⟩,⟨(R (R Z1787 u3 3) u33 33),Z5179,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2465 48),(R Z5707 u127 127),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z334,Z3618,Z6596,Z334⟩,⟨(R u119 Z1190 119),(R Z4837 u127 127),(R (R Z7594 u34 34) u98 98),(R u119 Z1190 119)⟩,⟨(R Z2001 u55 55),(R Z5309 u127 127),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u113 Z2712 113),(R Z5837 u127 127),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z591,Z3828,(R (R Z6847 u34 34) u98 98),Z591⟩,⟨Z1395,Z4953,Z7770,Z1395⟩,⟨Z2201,Z5409,Z2201,Z2201⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6104 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z773,Z4116,(R (R (R Z7251 u34 34) u74 74) u98 98),Z773⟩,⟨(R u32 Z1535 32),(R Z5053 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,Z5548,Z2319,Z2319⟩,⟨(R (R Z3153 u121 121) u127 127),(R (R Z6255 u34 34) u98 98),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z175,Z3452,(R (R Z6456 u34 34) u98 98),Z175⟩,⟨Z1077,Z4749,Z7482,Z1077⟩,⟨Z1824,Z5202,Z1824,Z1824⟩,⟨(R u112 Z2483 112),Z5744,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z359,Z3666,Z6630,Z359⟩,⟨(R u96 Z1229 96),Z4899,(R (R Z7644 u34 34) u98 98),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z5336,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2757 u50 50),Z5863,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3862,(R (R Z7072 u34 34) u98 98),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1424 32),Z4974,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2227,Z5433,Z2227,Z2227⟩,⟨Z3018,Z6134,Z3018,Z3018⟩⟩,⟨⟨Z920,Z4236,(R Z7278 u74 74),Z920⟩,⟨(R u32 Z1577 32),Z5071,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2347,(R Z5597 u127 127),Z2347,Z2347⟩,⟨Z3189,Z6294,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3506,(R (R Z6537 u34 34) u98 98),(R u65 Z231 65)⟩,⟨Z1125,Z4774,(R (R Z7524 u34 34) u98 98),Z1125⟩,⟨Z1873,Z5239,Z1873,Z1873⟩,⟨(R u113 Z2615 113),Z5768,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,Z3704,(R Z6731 u74 74),Z471⟩,⟨Z1321,(R Z4920 u127 127),Z7667,Z1321⟩,⟨Z2083,(R Z5362 u127 127),Z2083,Z2083⟩,⟨(R Z2785 u114 114),Z5958,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z678,Z3880,Z7166,Z678⟩,⟨Z1466,Z4995,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z5474,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3061,(R Z6179 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z972,Z4436,(R (R Z7333 u34 34) u98 98),Z972⟩,⟨(R u32 Z1632 32),Z5108,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2378 112),Z5625,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6348,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3533,(R (R Z6562 u34 34) u98 98),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1151,Z4799,Z7550,Z1151⟩,⟨Z1927,Z5266,Z1927,Z1927⟩,⟨Z2672,Z5807,Z2672,Z2672⟩⟩,⟨⟨Z546,Z3763,(R (R Z6796 u34 34) u98 98),Z546⟩,⟨Z1351,(R Z4936 u127 127),(R (R Z7746 u34 34) u98 98),Z1351⟩,⟨(R Z2158 u34 34),Z5383,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2852,(R (R Z5992 u34 34) u98 98),Z2852,Z2852⟩⟩,⟨⟨Z741,Z4032,(R (R (R Z7217 u34 34) u74 74) u98 98),Z741⟩,⟨Z1508,(R Z5020 u127 127),Z1508,Z1508⟩,⟨(R u112 Z2285 112),(R Z5508 u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3104,(R Z6206 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z1014,Z4600,Z7374,Z1014⟩,⟨(R u96 Z1649 96),Z5144,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R Z5679 u127 127),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3337,Z6373,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38976 ok38976)
