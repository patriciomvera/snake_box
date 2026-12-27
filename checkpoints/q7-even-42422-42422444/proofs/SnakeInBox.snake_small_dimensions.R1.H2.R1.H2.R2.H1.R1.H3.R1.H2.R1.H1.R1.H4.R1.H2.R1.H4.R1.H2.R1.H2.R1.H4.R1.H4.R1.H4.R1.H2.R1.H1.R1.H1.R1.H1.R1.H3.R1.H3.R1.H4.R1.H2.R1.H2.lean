import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s23124 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9371765730346996776988) (lf 1138823) (lf 1138823)) (node (lf 168228903354419) (lf 1098987171535028294) (lf 168228903354419) (lf 168228903354419)) (node (lf 1098999269854716100) (lf 9003074050948594499626) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 8255135803)) (node (node (lf 6420178585566483398790) (lf 9372026945722454507560) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1126004373065261210) (lf 9224281842053018107918) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9224371956933029675210) (lf 3375385)) (node (node (lf 87421711769747) (lf 9372026969911710318676) (lf 87421711769747) (lf 87421711769747)) (node (lf 1728707) (lf 1099008059235991572) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 3539273)) (node (node (lf 100067236438150) (lf 1157516374034399258) (lf 100067236438150) (lf 100067236438150)) (node (lf 43435743043599) (lf 909818389160411174) (lf 43435743043599) (lf 43435743043599)) (lf 68727597867093) (lf 878297596391964716))) (node (node (node (lf 13355901063) (lf 8043735265026314502172) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258007) (lf 1157559258746617938) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 1126010965704917042) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658419772)) (node (node (lf 14161240211) (lf 7822257255745224917044) (lf 14161240211) (lf 14161240211)) (node (lf 12685058221) (lf 765703198936973332) (lf 12685058221) (lf 12685058221)) (lf 14832853149) (lf 3211559)) (node (node (lf 51129237069845) (lf 1157507577135939598) (lf 51129237069845) (lf 51129237069845)) (node (lf 113812943986823) (lf 7231889371298733047830) (lf 113812943986823) (lf 113812943986823)) (lf 1117024664621220008) (lf 3473761)) (node (node (lf 1342104577880981547) (lf 945847192018108454) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14966972559) (lf 7748542329347709157414) (lf 14966972559) (lf 14966972559)) (lf 1135041812513849524) (lf 9372026932528314974224))) (node (node (node (lf 109962438312080) (lf 8043591150937750011934) (lf 109962438312080) (lf 109962438312080)) (node (lf 3825639449) (lf 1157562559697469558) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 9224480030123436720196) (lf 5973385241) (lf 5973385241)) (lf 9445881521099733975230)) (node (node (lf 1252030385236410391) (lf 9150666024534118629430) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325103) (lf 1044928579017981972) (lf 12819325103) (lf 12819325103)) (lf 14967070935) (lf 3457327)) (node (node (lf 86441664369572614550798350) (lf 10804936724) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107132035269) (lf 9224480004834669281302) (lf 128107132035269) (lf 128107132035269)) (lf 139104396091565) (lf 3211639)) (node (node (lf 1450157) (lf 1062942981353209898) (lf 1450157) (lf 1450157)) (node (lf 185823505580115) (lf 891806189405749290) (lf 185823505580115) (lf 185823505580115)) (lf 135805995245751) (lf 9372026936926361485336))) (node (node (node (lf 13758603409) (lf 8043699237328807100446) (lf 13758603409) (lf 13758603409)) (node (lf 33539064487963) (lf 7305676343195658960910) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626341195803) (lf 9076861044835752968266) (lf 67626341195803) (lf 67626341195803)) (lf 3449251)) (node (node (lf 7896026205551489900678) (lf 9371927876426256826426) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564857) (lf 909835981346619412) (lf 1564857) (lf 1564857)) (lf 106390194915959185433296928) (lf 3440961)) (node (node (lf 1319069) (lf 141304022384660) (lf 1319069) (lf 1319069)) (node (lf 114912724082885) (lf 8560199061995336056858) (lf 114912724082885) (lf 114912724082885)) (lf 17047339182) (lf 3441021)) (node (node (lf 3288719401) (lf 141303753916466) (lf 3288719401) (lf 3288719401)) (node (lf 46734814781461) (lf 7453376411968333201450) (lf 46734814781461) (lf 46734814781461)) (lf 136905775554777) (lf 9297870667660967264284)))) (node (node (node (node (lf 1597579) (lf 7822257242551085383708) (lf 1597579) (lf 1597579)) (node (lf 64324987412501) (lf 1157562556476244038) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 9224480015829785559082) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663513274)) (node (node (lf 7600842271574581174406) (lf 8043618180232095678508) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094124085) (lf 882787994900283412) (lf 4094124085) (lf 4094124085)) (lf 9224362949183415074970) (lf 3490073)) (node (node (lf 120407060603027) (lf 9298276023513268551766) (lf 120407060603027) (lf 120407060603027)) (node (lf 5704884293) (lf 1126034055449444372) (lf 5704884293) (lf 5704884293)) (lf 66527500509225) (lf 3162451)) (node (node (lf 1384615) (lf 1157533966220705818) (lf 1384615) (lf 1384615)) (node (lf 14027448523) (lf 7748515307749944885286) (lf 14027448523) (lf 14027448523)) (lf 1675405039931916340) (lf 954873085252239432))) (node (node (node (lf 13490069639) (lf 9298140883638609985564) (lf 13490069639) (lf 13490069639)) (node (lf 101717107859607) (lf 1157559260223012968) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 8560199085085080240196) (lf 122609976533143) (lf 122609976533143)) (lf 139105067245805)) (node (node (lf 46731190542357) (lf 9372080995515052818484) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091053) (lf 909818389160312852) (lf 16980091053) (lf 16980091053)) (lf 16980353229) (lf 3408169)) (node (node (lf 990895282853224602) (lf 1157552657113350158) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1646665) (lf 9224137731262988501014) (lf 1646665) (lf 1646665)) (lf 1007691) (lf 3178857)) (node (node (lf 95669055742090) (lf 1157559255793827878) (lf 95669055742090) (lf 95669055742090)) (node (lf 7583965261) (lf 9076707902657212792870) (lf 7583965261) (lf 7583965261)) (lf 69827109511223) (lf 7822122132363240767512))) (node (node (node (lf 1663115) (lf 9371765731446508404766) (lf 1663115) (lf 1663115)) (node (lf 8120639513) (lf 1098956382188765198) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 9224281872839343685702) (lf 14564384981) (lf 14564384981)) (lf 1056889)) (node (node (lf 87421443301523) (lf 9372080996614564446262) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292319) (lf 1125993373518610452) (lf 12819292319) (lf 12819292319)) (lf 17114587351) (lf 3277107)) (node (node (lf 122606218043535) (lf 141300532297748) (lf 122606218043535) (lf 122606218043535)) (node (lf 8560262142083443769540) (lf 7453232287984164061210) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 138554573168812) (lf 3375481)) (node (node (lf 1941677) (lf 1157560355573907498) (lf 1941677) (lf 1941677)) (node (lf 120410819158163) (lf 1062942977795964970) (lf 120410819158163) (lf 120410819158163)) (lf 1117028513516011702) (lf 6420178592157042720796))) (node (node (node (lf 112160656195722) (lf 8043735266125826129950) (lf 112160656195722) (lf 112160656195722)) (node (lf 34638576050203) (lf 909805195020877838) (lf 34638576050203) (lf 34638576050203)) (node (lf 67626072629275) (lf 9224480033421971603530) (lf 67626072629275) (lf 67626072629275)) (lf 3383707)) (node (node (lf 10330573028833030774804) (lf 9372080998813587701818) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548465) (lf 1126008766681628692) (lf 1548465) (lf 1548465)) (lf 2105567) (lf 3547567)) (node (node (lf 1409192) (lf 882794047717539862) (lf 1409192) (lf 1409192)) (node (lf 13758980293) (lf 9224281848650087874586) (lf 13758980293) (lf 13758980293)) (lf 13577380161131920359472) (lf 3359103)) (node (node (lf 7583703085) (lf 945863684692525124) (lf 7583703085) (lf 7583703085)) (node (lf 64327672045589) (lf 9076689890457726533674) (lf 64327672045589) (lf 64327672045589)) (lf 9445854497302006923448) (lf 6862963500321660567580)))) (node (node (node (node (lf 1171591) (lf 9150422815860589019164) (lf 1171591) (lf 1171591)) (node (lf 16443187381) (lf 1157554860163170378) (lf 16443187381) (lf 16443187381)) (node (lf 65427317907479) (lf 1062957271447273522) (lf 65427317907479) (lf 65427317907479)) (lf 2072701)) (node (node (lf 1225023081257508878) (lf 9372026947921477763116) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 4094074909) (lf 1098960780235292692) (lf 4094074909) (lf 4094074909)) (lf 8389369947) (lf 3375389)) (node (node (lf 6862900449933387776138) (lf 9372081016405773746266) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 112163609419970) (lf 7231871356900223533078) (lf 112163609419970) (lf 112163609419970)) (lf 136905372803273) (lf 3293523)) (node (node (lf 1450153) (lf 1098966830100152346) (lf 1450153) (lf 1450153)) (node (lf 122609439695047) (lf 9076680881059448520742) (lf 122609439695047) (lf 122609439695047)) (lf 134706483601589) (lf 5829873768000938803216))) (node (node (node (lf 11342651537) (lf 6862945487022662680606) (lf 11342651537) (lf 11342651537)) (node (lf 1107989974287311014) (lf 1099008062255956076) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8191327264458147414166) (lf 9224281871739832057924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872510601273245884)) (node (node (lf 5704491029) (lf 9371783759039157452854) (lf 5704491029) (lf 5704491029)) (node (lf 4228341791) (lf 1098969576328445972) (lf 4228341791) (lf 4228341791)) (lf 6376087631) (lf 3195179)) (node (node (lf 52228882915351) (lf 1107974028549603342) (lf 52228882915351) (lf 52228882915351)) (node (lf 12101532535098593321030) (lf 9002893895968383074326) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 8389533805) (lf 3408241)) (node (node (lf 1351112876781576234) (lf 93469293297706) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 7583965201) (lf 9002956955159259398182) (lf 7583965201) (lf 7583965201)) (lf 1684412239320891446) (lf 7822131139562495524888))) (node (node (node (lf 11476885643) (lf 7822257243650597011486) (lf 11476885643) (lf 11476885643)) (node (lf 16711622839) (lf 6272640660667535507470) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 9224471024023693590598) (lf 16711885013) (lf 16711885013)) (lf 2105593)) (node (node (lf 100615985488019) (lf 8043708259921224646714) (lf 100615985488019) (lf 100615985488019)) (node (lf 516145) (lf 115454224252948) (lf 516145) (lf 516145)) (lf 778333) (lf 3424565)) (node (node (lf 8191210140627843104910) (lf 141302814277652) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113813212455051) (lf 765696602404110362) (lf 113813212455051) (lf 113813212455051)) (lf 17114734799) (lf 3473785)) (node (node (lf 11879702699) (lf 141300398063666) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 7305793452179133595690) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528440393833) (lf 7379409283991684235292))) (node (node (node (lf 1171471) (lf 9298140884738121613342) (lf 1171471) (lf 1171471)) (node (lf 67623924949019) (lf 7453376396575170412558) (lf 67623924949019) (lf 67623924949019)) (lf 121510733373595) (lf 3440913)) (node (node (lf 32437673631771) (lf 9371900864724097204300) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105529) (lf 1098989367538040852) (lf 2105529) (lf 2105529)) (lf 1810593) (lf 3211591)) (node (node (lf 1324087980348211239) (lf 1157552657650221078) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 130306155323589) (lf 7453250308979743342630) (lf 130306155323589) (lf 130306155323589)) (lf 16577896691) (lf 3473791)) (node (node (lf 11879702701) (lf 1098986072023400516) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319301) (lf 8707773023381373927466) (lf 134704470319301) (lf 134704470319301)) (lf 69827377979483) (lf 6862972507520915324956)))) (node (node (node (node (lf 10134610055) (lf 8043699236229295472668) (lf 10134610055) (lf 10134610055)) (node (lf 31339772796951) (lf 1157562556744679498) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 945864778902454322) (lf 135804250415303) (lf 135804250415303)) (lf 68727732019293)) (node (node (lf 1187983) (lf 9371864819434403758126) (lf 1187983) (lf 1187983)) (node (lf 8389107741) (lf 909811792090447892) (lf 8389107741) (lf 8389107741)) (lf 6241755165) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 88520216551438) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 179225630408775) (lf 8707610882799672016918) (lf 179225630408775) (lf 179225630408775)) (lf 136355549880520) (lf 3318163)) (node (node (lf 15637881001) (lf 882796797234806822) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 8707755006783841157158) (lf 122609439694991) (lf 122609439694991)) (lf 139104664330421) (lf 8043492064049366286352))) (node (node (node (lf 92369178460294) (lf 6862972508620426952734) (lf 92369178460294) (lf 92369178460294)) (node (lf 1107989974220062870) (lf 1126029660020228204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 8707908145663846449220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093889002893577273406)) (node (node (lf 30238650343447) (lf 9371900852629469298742) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243487) (lf 882798990016725012) (lf 4228243487) (lf 4228243487)) (lf 6376054815) (lf 3457325)) (node (node (lf 34636696838159) (lf 88521021014036) (lf 34636696838159) (lf 34636696838159)) (node (lf 128106595147973) (lf 9002956946363166375958) (lf 128106595147973) (lf 128106595147973)) (lf 68727060930605) (lf 3506545)) (node (node (lf 11879686315) (lf 909820594022334506) (lf 11879686315) (lf 11879686315)) (node (lf 14027432137) (lf 9224434977634488516646) (lf 14027432137) (lf 14027432137)) (lf 140204444672215) (lf 9371765728147973521432))) (node (node (node (lf 13758505099) (lf 9150422816960100646942) (lf 13758505099) (lf 13758505099)) (node (lf 12416524441) (lf 7748380186566983991310) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 9076743951245441122378) (lf 16711884953) (lf 16711884953)) (lf 3285391)) (node (node (lf 6715326495144419672198) (lf 9150548933142830039098) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 466993) (lf 135247849472020) (lf 466993) (lf 466993)) (lf 761937) (lf 3506491)) (node (node (lf 270365) (lf 141303619682324) (lf 270365) (lf 270365)) (node (lf 981896882577490058) (lf 945840589646479386) (lf 981896882577490058) (lf 981896882577490058)) (lf 17047617742) (lf 3219847)) (node (node (lf 11745452175) (lf 141301337702450) (lf 11745452175) (lf 11745452175)) (node (lf 1744981) (lf 8707746001783609655338) (lf 1744981) (lf 1744981)) (lf 113643749955258445950812216) (lf 7895918118056491204636))) (node (node (node (lf 1216014782356914191) (lf 9371765736944066543656) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 138001528610971) (lf 8560199055398266290190) (lf 138001528610971) (lf 138001528610971)) (lf 138003407855819) (lf 3211543)) (node (node (lf 1270046982769180699) (lf 9372081008709192351820) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9445588753034933305504) (lf 1108000964973576212) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1712289) (lf 3342663)) (node (node (lf 100617059377319) (lf 1157559254720086038) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906480325) (lf 9002776811174164250662) (lf 15906480325) (lf 15906480325)) (lf 16577880275) (lf 878304192388087836)) (node (node (lf 16174686381) (lf 945864784204152902) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217476) (lf 8707809052178392956970) (lf 990910679573217476) (lf 990910679573217476)) (lf 68727731871803) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 1204359) (lf 7379535384781250838556) (lf 1204359) (lf 1204359)) (node (lf 168229171789875) (lf 1157559257941311558) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 9076861027243566923818) (lf 1761367) (lf 1761367)) (lf 140204713140467)) (node (node (lf 7600770206283894702214) (lf 9372080988917983051816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227824150619963546) (lf 9224434964440348983310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8191345281055680184474) (lf 3408153)) (node (node (lf 102815008792731) (lf 9372081013107238862932) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 1108015258624950292) (lf 1613893) (lf 1613893)) (lf 66528037642313) (lf 3293515)) (node (node (lf 1384489) (lf 765700457674129434) (lf 1384489) (lf 1384489)) (node (lf 52232104534031) (lf 945847186716246054) (lf 52232104534031) (lf 52232104534031)) (lf 68727597867061) (lf 963877534855512118))) (node (node (node (lf 13356032135) (lf 8043744272225569259548) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 1157560358258262098) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1126029657402867762) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658288700)) (node (node (lf 115459056910483) (lf 8043618184630142189620) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685058205) (lf 91262820859924) (lf 12685058205) (lf 12685058205)) (lf 14832804045) (lf 3260711)) (node (node (lf 10478164998020239958042) (lf 747686058359308302) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 927851487757353094) (lf 7453250300183650320406) (lf 927851487757353094) (lf 927851487757353094)) (lf 1007725) (lf 3490145)) (node (node (lf 102816082665643) (lf 1157540564095877158) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 8560199068592405823526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135043461982617780) (lf 9372080975723843518480))) (node (node (node (lf 1171595) (lf 6863008537417445982238) (lf 1171595) (lf 1171595)) (node (lf 8120639541) (lf 747675606019375118) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 8707773038774536716358) (lf 8120901705) (lf 8120901705)) (lf 2105473)) (node (node (lf 1252047977422454807) (lf 9372026953419035902006) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325087) (lf 1062942977795899412) (lf 12819325087) (lf 12819325087)) (lf 14967070927) (lf 3162419)) (node (node (lf 86441664369572614550765582) (lf 107762944606228) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027399365) (lf 6272640667264605274138) (lf 14027399365) (lf 14027399365)) (lf 132507057627309) (lf 3252619)) (node (node (lf 15906250925) (lf 1157554858015686698) (lf 15906250925) (lf 15906250925)) (node (lf 185823505596499) (lf 909820588183666730) (lf 185823505596499) (lf 185823505596499)) (lf 140204310192311) (lf 9372080980121890029592))) (node (node (node (lf 13758734481) (lf 9371864810638310735902) (lf 13758734481) (lf 13758734481)) (node (lf 67624059232283) (lf 7453250295785603809294) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694859) (lf 9224434997425697816650) (lf 67626072694859) (lf 67626072694859)) (lf 3482023)) (node (node (lf 1253401) (lf 9372026955618059157562) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 1062958370958917652) (lf 1564849) (lf 1564849)) (lf 1827037) (lf 3473729)) (node (node (lf 1319065) (lf 1157516373765963798) (lf 1319065) (lf 1319065)) (node (lf 14027432139) (lf 8707773014585280905242) (lf 14027432139) (lf 14027432139)) (lf 1974385) (lf 3473789)) (node (node (lf 3288719377) (lf 137449758998578) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158293) (lf 7748524317148222898218) (lf 64327135158293) (lf 64327135158293)) (lf 136905775456473) (lf 9371657643955939688476)))) (node (node (node (node (lf 1597587) (lf 7896044218846057807900) (lf 1597587) (lf 1597587)) (node (lf 11363716799950966136882) (lf 1157540566511796298) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 47834326425623) (lf 909834881834975282) (lf 47834326425623) (lf 47834326425623)) (lf 1144052860663316666)) (node (node (lf 7600842271574514024582) (lf 9371864818334892130348) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094124077) (lf 909809593067159572) (lf 4094124077) (lf 4094124077)) (lf 9224371956382669815962) (lf 3522841)) (node (node (lf 102814874558603) (lf 9372081014206750490710) (lf 102814874558603) (lf 102814874558603)) (node (lf 1459212463857270853) (lf 6125012669280108625942) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1621361844068098120) (lf 3195219)) (node (node (lf 15637749927) (lf 945844442769276954) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300559) (lf 8560172046994641551398) (lf 114912858300559) (lf 114912858300559)) (lf 1675407238955171892) (lf 1144026468625399884))) (node (node (node (lf 11342651527) (lf 9371927859933582409756) (lf 11342651527) (lf 11342651527)) (node (lf 135802505322647) (lf 1157560359734657128) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 8707773037675025088580) (lf 135804653068439) (lf 135804653068439)) (lf 139105067245757)) (node (node (lf 3556974613) (lf 7896044233139708969014) (lf 3556974613) (lf 3556974613)) (node (lf 16980091037) (lf 945847186716147732) (lf 16980091037) (lf 16980091037)) (lf 14832738461) (lf 3424553)) (node (node (lf 1302559) (lf 1062938032275816462) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 882787994900512790) (lf 48933166964805) (lf 48933166964805)) (lf 1007659) (lf 3211625)) (node (node (lf 102266125508746) (lf 1107976778603741222) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436448785) (lf 9224281855247157641254) (lf 5436448785) (lf 5436448785)) (lf 66528440148023) (lf 8043483061248158040088))) (node (node (node (lf 10403045515) (lf 7379535385880762466334) (lf 10403045515) (lf 10403045515)) (node (lf 12416639157) (lf 1107963581577723918) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 9003074066341757288518) (lf 14564384969) (lf 14564384969)) (lf 1056881)) (node (node (lf 100615582834835) (lf 8043681238323460374586) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226783) (lf 107756703334420) (lf 12819226783) (lf 12819226783)) (lf 14967038111) (lf 3309875)) (node (node (lf 7010483411371519295630) (lf 111061479538708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1663051) (lf 7748380193164053757978) (lf 1663051) (lf 1663051)) (lf 131957301805228) (lf 3408249)) (node (node (lf 1433647) (lf 1125993376136511530) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 1098971775351799850) (lf 133605361377491) (lf 133605361377491)) (lf 1144050661371592886) (lf 6641539521041959993372))) (node (node (node (lf 112161729937546) (lf 8043744273325080887326) (lf 112161729937546) (lf 112161729937546)) (node (lf 67624193450011) (lf 1125977980355887118) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439179) (lf 9224435001823744327762) (lf 121510733439179) (lf 121510733439179)) (lf 3244303)) (node (node (lf 14563877015) (lf 9371864833728054919240) (lf 14563877015) (lf 14563877015)) (node (lf 1548449) (lf 945866977925742612) (lf 1548449) (lf 1548449)) (lf 1826977) (lf 3178821)) (node (node (lf 1474728) (lf 1157533965952270358) (lf 1474728) (lf 1474728)) (node (lf 130306960629963) (lf 765703199473877030) (lf 130306960629963) (lf 130306960629963)) (lf 111225898279994892218925104) (lf 3383707)) (node (node (lf 3288670225) (lf 1157552660737228868) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 9224263843047671382058) (lf 64327135043605) (lf 64327135043605)) (lf 9445854496202495295672) (lf 8043555121041219354652)))) (node (node (node (node (lf 1237127) (lf 9297996768450533867548) (lf 1237127) (lf 1237127)) (node (lf 16443220149) (lf 1157559258209747018) (lf 16443220149) (lf 16443220149)) (node (lf 65426780905495) (lf 1098986069003108402) (lf 65426780905495) (lf 65426780905495)) (lf 68727732084845)) (node (node (lf 10035389090458612408334) (lf 9372080991117006307372) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8389107765) (lf 1125982378402168852) (lf 8389107765) (lf 8389107765)) (lf 6241869853) (lf 3391773)) (node (node (lf 8043492070650799079562) (lf 9372063014101892137072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 116561655931074) (lf 7305658333195195957270) (lf 116561655931074) (lf 116561655931074)) (lf 136905372803241) (lf 3342675)) (node (node (lf 1515689) (lf 1157560354500165658) (lf 1515689) (lf 1515689)) (node (lf 13893198023) (lf 9224254833649393369126) (lf 13893198023) (lf 13893198023)) (lf 139104933028053) (lf 6862891436130552741904))) (node (node (node (lf 13490135185) (lf 8043537107742221467678) (lf 13490135185) (lf 13490135185)) (node (lf 1107989974287310998) (lf 1157559260491448428) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061571222) (lf 8707809066472044118084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087)) (node (node (lf 46732801187861) (lf 7527172402059630149686) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 1107976775717404692) (lf 8523341883) (lf 8523341883)) (lf 8523604059) (lf 3244331)) (node (node (lf 34636696870927) (lf 1125988427059118094) (lf 34636696870927) (lf 34636696870927)) (node (lf 12101532535098593321028) (lf 8707754997987748134934) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 7584194605) (lf 3441009)) (node (node (lf 11068532865974057410602) (lf 141298653085738) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14027448525) (lf 9076743931454231822374) (lf 14027448525) (lf 14027448525)) (lf 1684415537855774774) (lf 8043492068447412797464))) (node (node (node (lf 13624369291) (lf 7896044219945569435678) (lf 13624369291) (lf 13624369291)) (node (lf 12416622761) (lf 7231871352502177021966) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 8560235117180634153034) (lf 14564368537) (lf 14564368537)) (lf 2105585)) (node (node (lf 118208171532435) (lf 7896161328929044070458) (lf 118208171532435) (lf 118208171532435)) (node (lf 1056831) (lf 127550328553492) (lf 1056831) (lf 1056831)) (lf 778329) (lf 3359031)) (node (node (lf 8191210140627843072142) (lf 129753177489428) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 120410416439435) (lf 7231889373497756303386) (lf 120410416439435) (lf 120410416439435)) (lf 17114734767) (lf 3506553)) (node (node (lf 96218744414351) (lf 108862456250418) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 7453367404769078444074) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528440393817) (lf 7526983236581629083676))) (node (node (node (lf 25840603766799) (lf 9371927861033094037534) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924883483) (lf 8707754993589701623822) (lf 67623924883483) (lf 67623924883483)) (lf 122610245066955) (lf 3457297)) (node (node (lf 50029859676187) (lf 9371927886321861476428) (lf 50029859676187) (lf 50029859676187)) (node (lf 1450145) (lf 1107996566926999572) (lf 1450145) (lf 1450145)) (lf 2105561) (lf 3227975)) (node (node (lf 161631296618535) (lf 1062938032812687382) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027432133) (lf 7748398214159633039398) (lf 14027432133) (lf 14027432133)) (lf 16846332147) (lf 3506559)) (node (node (lf 11879702697) (lf 1157559257807093828) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771141) (lf 9002920928561263624234) (lf 134704738771141) (lf 134704738771141)) (lf 69827377979451) (lf 8043564128240474112028)))) (node (node (node (node (lf 11208351879) (lf 9371864809538799108124) (lf 11208351879) (lf 11208351879)) (node (lf 34638307680279) (lf 1157552661676752978) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441649815) (lf 945866977925742642) (lf 119311441649815) (lf 119311441649815)) (lf 68727329366109)) (node (node (lf 1712273) (lf 9372026949020989390894) (lf 1712273) (lf 1712273)) (node (lf 12685107381) (lf 1062934181702746132) (lf 12685107381) (lf 12685107381)) (lf 8389369885) (lf 3359007)) (node (node (lf 8043618172539877081226) (lf 141302814277665) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 179226167279687) (lf 9076545764274534137878) (lf 179226167279687) (lf 179226167279687)) (lf 136355549880488) (lf 3375457)) (node (node (lf 1400875) (lf 891803996489564198) (lf 1400875) (lf 1400875)) (node (lf 13893197967) (lf 9002902911963730853926) (lf 13893197967) (lf 13893197967)) (lf 1135043461982863572) (lf 9371765723749927010320))) (node (node (node (lf 109961364504710) (lf 8043564129339985739806) (lf 109961364504710) (lf 109961364504710)) (node (lf 3825655833) (lf 1157562559026380908) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 9003074065242245660740) (lf 8120901719) (lf 8120901719)) (lf 17114816759)) (node (node (lf 47830836387863) (lf 9150548930943806783542) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341871) (lf 891806189405683732) (lf 8523341871) (lf 8523341871)) (lf 8523604047) (lf 3506477)) (node (node (lf 52228882882575) (lf 91270269943828) (lf 52228882882575) (lf 52228882882575)) (node (lf 13490512069) (lf 9224317875248083648534) (lf 13490512069) (lf 13490512069)) (lf 62129722466349) (lf 3539313)) (node (node (lf 1417387) (lf 1157536166317735978) (lf 1417387) (lf 1417387)) (node (lf 16174948557) (lf 9224471006431507546150) (lf 16174948557) (lf 16174948557)) (lf 140204444672183) (lf 7822257240352062128152))) (node (node (node (lf 13758603403) (lf 9297996769550045495326) (lf 13758603403) (lf 13758603403)) (node (lf 16711622825) (lf 8707610878401625505806) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 9224317903835385970762) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 8855419042361449857082) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1056825) (lf 137447141163028) (lf 1056825) (lf 1056825)) (lf 729169) (lf 3350935)) (node (node (lf 270361) (lf 135250735710228) (lf 270361) (lf 270361)) (node (lf 981897982089117834) (lf 7453367395972985421850) (lf 981897982089117834) (lf 981897982089117834)) (lf 17047617710) (lf 3375485)) (node (node (lf 11745419407) (lf 141302814277682) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369477) (lf 9002893906963499352106) (lf 48933972369477) (lf 48933972369477)) (lf 113643749955258445145505848) (lf 8043492070646436053020))) (node (node (node (lf 1216014783430770703) (lf 8043618178033072422952) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001260044443) (lf 8707773007988211138574) (lf 138001260044443) (lf 138001260044443)) (lf 120410684874907) (lf 3227927)) (node (node (lf 1270064574955225115) (lf 9372026966613175435342) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1614019) (lf 1062977062656868372) (lf 1614019) (lf 1614019)) (lf 9445732885817342951584) (lf 3424585)) (node (node (lf 96218610196615) (lf 1157560354231730198) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611405) (lf 9076563787469136674854) (lf 15906611405) (lf 15906611405)) (lf 16846315731) (lf 981891931620196380)) (node (node (lf 16174686377) (lf 1157540566243360838) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716114) (lf 9002956957358282653738) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 8523833435) (lf 9371756723147742019612))))) (node (node (node (node (node (lf 1597575) (lf 7527109337371195686940) (lf 1597575) (lf 1597575)) (node (lf 168229171806259) (lf 1157560357452955718) (lf 168229171806259) (lf 168229171806259)) (node (lf 48934106587159) (lf 9224434979833511772202) (lf 48934106587159) (lf 48934106587159)) (lf 140204578857179)) (node (node (lf 7600842263877932630150) (lf 7822203208151649861676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126003273486385306) (lf 747680004065902612) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 9224371956933029675162) (lf 3424537)) (node (node (lf 120407194837147) (lf 9150666042126304673878) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 1126029657402867732) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642281) (lf 3391821)) (node (node (lf 57727649128487) (lf 882794047985975322) (lf 57727649128487) (lf 57727649128487)) (node (lf 52232104501263) (lf 7305793449980110340134) (lf 52232104501263) (lf 52232104501263)) (lf 66528305913909) (lf 1144021519950659638))) (node (node (node (lf 10268844167) (lf 8855419025868775440412) (lf 10268844167) (lf 10268844167)) (node (lf 93696104730989123407855638) (lf 1126015366369067090) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 8707755023276515573828) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672121417788)) (node (node (lf 1946361877) (lf 9371864822732938641460) (lf 1946361877) (lf 1946361877)) (node (lf 16980091061) (lf 882796790993436692) (lf 16980091061) (lf 16980091061)) (lf 16980353237) (lf 3309863)) (node (node (lf 10478164998020239958036) (lf 1157516373229092878) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 963880284776317062) (lf 8707628897198181531670) (lf 963880284776317062) (lf 963880284776317062)) (lf 893003) (lf 3514795)) (node (node (lf 102816082649227) (lf 1157552658723962918) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965263) (lf 8707773021182350671910) (lf 7583965263) (lf 7583965263)) (lf 2023543) (lf 5829873772398985314328))) (node (node (node (lf 1269899) (lf 7896026205547059920926) (lf 1269899) (lf 1269899)) (node (lf 3825541145) (lf 765690004797292558) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 9002920943954426413126) (lf 5973286937) (lf 5973286937)) (lf 1056895)) (node (node (lf 1252047979033067543) (lf 9298276005921082507318) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325179) (lf 1098971775351734292) (lf 17114325179) (lf 17114325179)) (lf 14967070879) (lf 3195187)) (node (node (lf 122606218076303) (lf 141300398063636) (lf 122606218076303) (lf 122606218076303)) (node (lf 14564270277) (lf 7231871359099246788634) (lf 14564270277) (lf 14564270277)) (lf 139104127393965) (lf 3277175)) (node (node (lf 1548461) (lf 1098971778372239402) (lf 1548461) (lf 1548461)) (node (lf 120410953392339) (lf 945849385739501610) (lf 120410953392339) (lf 120410953392339)) (lf 1144050661371822294) (lf 6198817663272125448220))) (node (node (node (lf 13758734493) (lf 8043708244528061857822) (lf 13758734493) (lf 13758734493)) (node (lf 34638576115739) (lf 8707628892800135020558) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 9076897073632771997770) (lf 50033349713947) (lf 50033349713947)) (lf 3514795)) (node (node (lf 84628054252200188107210772) (lf 9298276008120105762874) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564833) (lf 1098987168514752532) (lf 1564833) (lf 1564833)) (lf 1827033) (lf 3506497)) (node (node (lf 1319057) (lf 1157518572789252118) (lf 1319057) (lf 1319057)) (node (lf 121509793849541) (lf 9002920919765170602010) (lf 121509793849541) (lf 121509793849541)) (lf 13577380161132188991536) (lf 3506557)) (node (node (lf 7583703087) (lf 141304022384690) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045637) (lf 8707755008982864412714) (lf 64327672045637) (lf 64327672045637)) (lf 9445854497302812360920) (lf 6862945485923151052828)))) (node (node (node (node (lf 106662426919046) (lf 8043618171436002656284) (lf 106662426919046) (lf 106662426919046)) (node (lf 93091568025198314593337364) (lf 1044946175029739594) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 945863679390810162) (lf 65426781003799) (lf 65426781003799)) (lf 1135045111048782010)) (node (node (lf 1187857) (lf 7896161321232462676012) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 945838390622994452) (lf 4094124061) (lf 4094124061)) (lf 6241869909) (lf 3244315)) (node (node (lf 102815008776339) (lf 9298239996915272777818) (lf 102815008776339) (lf 102815008776339)) (node (lf 117111747322053) (lf 7453178242589612261398) (lf 117111747322053) (lf 117111747322053)) (lf 1621357445551554600) (lf 3227987)) (node (node (lf 128105521160359) (lf 1157552657918656538) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027448519) (lf 8707745999584586399782) (lf 14027448519) (lf 14027448519)) (lf 139104664576213) (lf 1144046259834699888))) (node (node (node (lf 13490135175) (lf 9372026939125384740892) (lf 13490135175) (lf 13490135175)) (node (lf 135801968320663) (lf 1126027460996972648) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 9002920942854914785348) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345000124)) (node (node (lf 5704458261) (lf 8043618185729653817398) (lf 5704458261) (lf 5704458261)) (node (lf 4228341815) (lf 1044926379994693652) (lf 4228341815) (lf 4228341815)) (lf 16980353181) (lf 3506473)) (node (node (lf 17044242358287) (lf 1098966829294845966) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729259987013) (lf 7453367393773962166294) (lf 57729259987013) (lf 57729259987013)) (lf 614443) (lf 3309929)) (node (node (lf 102266259726474) (lf 1157560355305472038) (lf 102266259726474) (lf 102266259726474)) (node (lf 7583965257) (lf 8560235097389424853030) (lf 7583965257) (lf 7583965257)) (lf 69826975031351) (lf 6420178589958019465240))) (node (node (node (lf 11476787339) (lf 7527109338470707314718) (lf 11476787339) (lf 11476787339)) (node (lf 12416639145) (lf 7453160223793056235534) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 9076861042636729712710) (lf 16711885015) (lf 16711885015)) (lf 2105599)) (node (node (lf 118207768879251) (lf 8043699252721969889338) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 108856349179924) (lf 516157) (lf 516157)) (lf 14966972575) (lf 3326259)) (node (node (lf 8191075032088930599054) (lf 115459526115348) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1486237360290627659) (lf 8707610884998695272474) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 138554371571884) (lf 3424633)) (node (node (lf 25841409253391) (lf 1157562554597195818) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953375891) (lf 1107978974740758570) (lf 120410953375891) (lf 120410953375891)) (lf 1144050111280234678) (lf 6715326497336932417564))) (node (node (node (lf 112161730035850) (lf 8855419026968287068190) (lf 112161730035850) (lf 112161730035850)) (node (lf 32439015923739) (lf 7453367389375915655182) (lf 32439015923739) (lf 32439015923739)) (lf 138003542139091) (lf 3375377)) (node (node (lf 972878685320454294) (lf 9372026963314640552008) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105533) (lf 1044946171204288532) (lf 2105533) (lf 2105533)) (lf 1810649) (lf 3293509)) (node (node (lf 1474732) (lf 909815645481811990) (lf 1474732) (lf 1474732)) (node (lf 14832738507) (lf 7231889380094826070054) (lf 14832738507) (lf 14832738507)) (lf 16175177961) (lf 3408255)) (node (node (lf 7583703081) (lf 1062957275004371012) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530437) (lf 7748542331546732412970) (lf 119311307530437) (lf 119311307530437)) (lf 2056315) (lf 9297933718055750565916)))) (node (node (node (node (lf 1368199) (lf 9371783744745506291740) (lf 1368199) (lf 1368199)) (node (lf 134153036562613) (lf 1107996569813041226) (lf 134153036562613) (lf 134153036562613)) (node (lf 103367511432038939215151126) (lf 1107993268392067122) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727732084829)) (node (node (lf 10035389090458612408334) (lf 9371765740242601426990) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4094009373) (lf 747682203089190932) (lf 4094009373) (lf 4094009373)) (lf 8389369941) (lf 3440925)) (node (node (lf 8043618172539944263826) (lf 9372081028500401651824) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 116561924366530) (lf 7453232285785140805654) (lf 116561924366530) (lf 116561924366530)) (lf 132506789159081) (lf 3424599)) (node (node (lf 15637881001) (lf 91270270042150) (lf 15637881001) (lf 15637881001)) (node (lf 113813078204559) (lf 7453376409769309945894) (lf 113813078204559) (lf 113813078204559)) (lf 139104933028021) (lf 8043483056850111528976))) (node (node (node (lf 13490266257) (lf 6862963501421172195358) (lf 13490266257) (lf 13490266257)) (node (lf 1107986675685179542) (lf 1108015261510713452) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076770979996205891734) (lf 9076743947946906239044) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093889002893577470014)) (node (node (lf 5704687637) (lf 9371846809433940754486) (lf 5704687637) (lf 5704687637)) (node (lf 4228309023) (lf 1125991174495322132) (lf 4228309023) (lf 4228309023)) (lf 6376087583) (lf 3326251)) (node (node (lf 52228882915343) (lf 1157562552718147598) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912455614661) (lf 9076707893861119770646) (lf 114912455614661) (lf 114912455614661)) (lf 8389500973) (lf 3457393)) (node (node (lf 1351139265865949226) (lf 882798996258062378) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14027448521) (lf 9224317884044176670758) (lf 14027448521) (lf 14027448521)) (lf 140204444672243) (lf 6862999526919656341528))) (node (node (node (lf 13624500363) (lf 8043618172535514284062) (lf 13624500363) (lf 13624500363)) (node (lf 12416622745) (lf 7305658328797149446158) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 8707809069770579001418) (lf 16711885001) (lf 16711885001)) (lf 3219847)) (node (node (lf 118209782145171) (lf 8043735281518988918842) (lf 118209782145171) (lf 118209782145171)) (node (lf 499769) (lf 129749620244500) (lf 499769) (lf 499769)) (lf 778321) (lf 3522871)) (node (node (lf 1318945) (lf 141303082745876) (lf 1318945) (lf 1318945)) (node (lf 981897982156300482) (lf 7453250302382673575962) (lf 981897982156300482) (lf 981897982156300482)) (lf 16174932143) (lf 3539321)) (node (node (lf 11745452199) (lf 141300532297778) (lf 11745452199) (lf 11745452199)) (node (lf 8929206032956583854226) (lf 7748515309948968140842) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 66528440393785) (lf 7600770212876601507868))) (node (node (node (lf 43432789811215) (lf 9372026940224896368670) (lf 43432789811215) (lf 43432789811215)) (node (lf 94905178124558541550600218) (lf 9224263827654508593166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 138003676356819) (lf 3490065)) (node (node (lf 50031738724379) (lf 9372026965513663807564) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105521) (lf 1126010965704917012) (lf 2105521) (lf 2105521)) (lf 1777825) (lf 3260743)) (node (node (lf 161631833489447) (lf 1157554856673509398) (lf 161631833489447) (lf 161631833489447)) (node (lf 15906513101) (lf 8560054953404329705510) (lf 15906513101) (lf 15906513101)) (lf 16443662547) (lf 3539327)) (node (node (lf 16174686383) (lf 1157560357318737988) (lf 16174686383) (lf 16174686383)) (node (lf 134705007206597) (lf 9076707904856236048426) (lf 134705007206597) (lf 134705007206597)) (lf 8389615707) (lf 6862999529118679597084)))) (node (node (node (node (lf 13355835527) (lf 8043708243428550230044) (lf 13355835527) (lf 13355835527)) (node (lf 30239992635415) (lf 1157554860700041298) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 1062960569982206002) (lf 122609976631495) (lf 122609976631495)) (lf 68727329366077)) (node (node (lf 10403111059) (lf 9372080992216517935150) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 1098962979258581012) (lf 12685107373) (lf 12685107373)) (lf 14832853205) (lf 3490079)) (node (node (lf 1286173) (lf 134151224172660) (lf 1286173) (lf 1286173)) (node (lf 179226167328839) (lf 9224119716864478986262) (lf 179226167328839) (lf 179226167328839)) (lf 131957033337000) (lf 3408225)) (node (node (lf 3959791659) (lf 1157533967026012198) (lf 3959791659) (lf 3959791659)) (node (lf 14966972615) (lf 9076689888258703278118) (lf 14966972615) (lf 14966972615)) (lf 1135043461982863540) (lf 8043618164838932889616))) (node (node (node (lf 109962438246534) (lf 6862999530218191224862) (lf 109962438246534) (lf 109962438246534)) (node (lf 8120639543) (lf 1157560360539963508) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 9076861041537218084932) (lf 5973401625) (lf 5973401625)) (lf 17114816703)) (node (node (lf 47832447000599) (lf 9371909859828724056118) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341855) (lf 909820588183601172) (lf 8523341855) (lf 8523341855)) (lf 6375989279) (lf 3522861)) (node (node (lf 52231030431767) (lf 93469293232148) (lf 52231030431767) (lf 52231030431767)) (node (lf 14564270279) (lf 9224434968838395494422) (lf 14564270279) (lf 14564270279)) (lf 68726792233005) (lf 3178869)) (node (node (lf 15906218155) (lf 945849391041364010) (lf 15906218155) (lf 15906218155)) (node (lf 1728595) (lf 9224480013630762303526) (lf 1728595) (lf 1728595)) (lf 136905775308983) (lf 8043618169236979400728))) (node (node (node (lf 13758734475) (lf 9371783745845017919518) (lf 13758734475) (lf 13758734475)) (node (lf 16711622809) (lf 9224119712466432475150) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978075) (lf 8707908148962381332554) (lf 67626206978075) (lf 67626206978075)) (lf 3350935)) (node (node (lf 7896026205551489900690) (lf 9150566947541339553850) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 96718788214909369626001440) (lf 909834881834975252) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1056857) (lf 3375425)) (node (node (lf 270353) (lf 141303753916436) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 7453376403172240179226) (lf 1679437) (lf 1679437)) (lf 16107815086) (lf 3391869)) (node (node (lf 12819226767) (lf 141303082745906) (lf 12819226767) (lf 12819226767)) (node (lf 51132995625029) (lf 9076680883258471776298) (lf 51132995625029) (lf 51132995625029)) (lf 113643749955257345633878072) (lf 8855148809891132719132))) (node (node (node (lf 96216999387271) (lf 9371846801737359360040) (lf 96216999387271) (lf 96216999387271)) (node (lf 855787295844155546) (lf 9002920913168100835342) (lf 855787295844155546) (lf 855787295844155546)) (lf 138003407855771) (lf 3277079)) (node (node (lf 1270064576834273307) (lf 9372081009808703979598) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1630403) (lf 1099005860212703252) (lf 1630403) (lf 1630403)) (lf 1990851) (lf 3457353)) (node (node (lf 95668787273862) (lf 1125988427595989014) (lf 95668787273862) (lf 95668787273862)) (node (lf 8707854109071898132676) (lf 9224137740059081523238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1126035163149394130) (lf 878304192522305566)) (node (node (lf 16174686353) (lf 1157552660871446598) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070630109380) (lf 9224317886243199926314) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8523833403) (lf 6863008536317934354460))))) (node (node (node (node (node (lf 1204363) (lf 7600896313666168111132) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 1126008769299300422) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 9076897056040585953322) (lf 52232641470487) (lf 52232641470487)) (lf 1144052860663513306)) (node (node (lf 7600842271574581174410) (lf 9371765739143089799212) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1126004372998013082) (lf 765694402843820052) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 9224371956933029609626) (lf 3473689)) (node (node (lf 102814874558611) (lf 9372026971011221946454) (lf 102814874558611) (lf 102814874558611)) (node (lf 5704851525) (lf 1108019656671526932) (lf 5704851525) (lf 5704851525)) (lf 62129453998121) (lf 3490125)) (node (node (lf 1333122668064800809) (lf 891801247240732698) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 114912858300615) (lf 7453367402570055188518) (lf 114912858300615) (lf 114912858300615)) (lf 68727329169461) (lf 981891933633462330))) (node (node (node (lf 11342585991) (lf 9150566931048665137180) (lf 11342585991) (lf 11342585991)) (node (lf 93696104730989123407757334) (lf 1157554862176436328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 7748542345840383574084) (lf 135804653068487) (lf 135804653068487)) (lf 114852675792886373586534460)) (node (node (lf 29139004497941) (lf 9372026952319524274228) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992669) (lf 891803990382395412) (lf 12684992669) (lf 12684992669)) (lf 14832803997) (lf 3326247)) (node (node (lf 14832345243) (lf 882794047180668942) (lf 14832345243) (lf 14832345243)) (node (lf 963883583311200390) (lf 9076563778673043652630) (lf 963883583311200390) (lf 963883583311200390)) (lf 892971) (lf 3539297)) (node (node (lf 102266259734699) (lf 1157554857747251238) (lf 102266259734699) (lf 102266259734699)) (node (lf 5436465169) (lf 9002920926362240368678) (lf 5436465169) (lf 5436465169)) (lf 69827109511255) (lf 6862891440528599253016))) (node (node (node (lf 1400971) (lf 8043600158137004769310) (lf 1400971) (lf 1400971)) (node (lf 8120639529) (lf 78068681179150) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 9076707920249398837318) (lf 8120901657) (lf 8120901657)) (lf 1056893)) (node (node (lf 1252047979033116695) (lf 9372062982216054931510) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819292335) (lf 1107978974740693012) (lf 12819292335) (lf 12819292335)) (lf 14967038159) (lf 3227955)) (node (node (lf 105014031999119) (lf 108862456250388) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638012101) (lf 7305658335394219212826) (lf 15638012101) (lf 15638012101)) (lf 138554573168844) (lf 3309943)) (node (node (lf 15906349229) (lf 1157559256062263338) (lf 15906349229) (lf 15906349229)) (node (lf 118211795902611) (lf 1044928579018047530) (lf 118211795902611) (lf 118211795902611)) (lf 1144050661371822262) (lf 6346391615862070296604))) (node (node (node (lf 94568470151306) (lf 7896161313535881281566) (lf 94568470151306) (lf 94568470151306)) (node (lf 67624193450035) (lf 9224137726864941989902) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626072694811) (lf 9224471026222716846154) (lf 67626072694811) (lf 67626072694811)) (lf 3547567)) (node (node (lf 10330573028833030774806) (lf 9372062984415078187066) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105535) (lf 1107994367903711252) (lf 2105535) (lf 2105535)) (lf 1827025) (lf 3522881)) (node (node (lf 12148121769) (lf 141297310908438) (lf 12148121769) (lf 12148121769)) (node (lf 130305886871749) (lf 9076707896060143026202) (lf 130305886871749) (lf 130305886871749)) (lf 13577380161132188794928) (lf 3539325)) (node (node (lf 3288702993) (lf 891820489163980868) (lf 3288702993) (lf 3288702993)) (node (lf 51132995510293) (lf 9002902914162754109482) (lf 51132995510293) (lf 51132995510293)) (lf 9445854497302812229816) (lf 8043537106642709839900)))) (node (node (node (node (lf 565269) (lf 8855274910680699322396) (lf 565269) (lf 565269)) (node (lf 11363716799950966136852) (lf 1062960573539254346) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65427317907527) (lf 1044942872669356082) (lf 65427317907527) (lf 65427317907527)) (lf 1144052310303523002)) (node (node (lf 1225005489071464462) (lf 9150548925446248644652) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 8389107771) (lf 1062931982679457812) (lf 8389107771) (lf 8389107771)) (lf 6241869901) (lf 3293467)) (node (node (lf 102815008776331) (lf 9372026973210245202010) (lf 102815008776331) (lf 102815008776331)) (node (lf 954875284611965122) (lf 6272640665065582018582) (lf 954875284611965122) (lf 954875284611965122)) (lf 1621361843598065704) (lf 3277139)) (node (node (lf 15637749927) (lf 1062938033081122842) (lf 15637749927) (lf 15637749927)) (node (lf 14027448463) (lf 9002893904764476096550) (lf 14027448463) (lf 14027448463)) (lf 139104664576181) (lf 1144052856904466556))) (node (node (node (lf 13490266247) (lf 9372080982320913285148) (lf 13490266247) (lf 13490266247)) (node (lf 855785096552431766) (lf 1157562558757945448) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9076798002144061571270) (lf 9076707919149887209540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513899808129212)) (node (node (lf 46732801155093) (lf 9150422830154240180278) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 1062940778772611092) (lf 4228341807) (lf 4228341807)) (lf 6376087639) (lf 3522857)) (node (node (lf 34636696870935) (lf 1157559254183215118) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729796874311) (lf 7748515298953851863062) (lf 57729796874311) (lf 57729796874311)) (lf 1941613) (lf 3285391)) (node (node (lf 1417261) (lf 1157562554328760358) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 8707809049979369701414) (lf 5436416017) (lf 5436416017)) (lf 1684415537923154006) (lf 6862900447727854010392))) (node (node (node (lf 13624270987) (lf 7600896314765679738910) (lf 13624270987) (lf 13624270987)) (node (lf 12416639129) (lf 9224047654872394416142) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 9076897071433748742214) (lf 14564368585) (lf 14564368585)) (lf 2105597)) (node (node (lf 118209782161559) (lf 9371864826031473524794) (lf 118209782161559) (lf 118209782161559)) (node (lf 516153) (lf 111055640870932) (lf 516153) (lf 516153)) (lf 17114587295) (lf 3391797)) (node (node (lf 8191210140627843104918) (lf 141301337702420) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410416455883) (lf 9224119719063502241818) (lf 120410416455883) (lf 120410416455883)) (lf 1135039063399170220) (lf 3449251)) (node (node (lf 11142112670088899641358) (lf 107762944606258) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8929206034056162730178) (lf 1125993373518676010) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2039929) (lf 6862900449926877265948))) (node (node (node (lf 112161730035856) (lf 9150566932148176764958) (lf 112161730035856) (lf 112161730035856)) (node (lf 67623924949035) (lf 7748515294555805351950) (lf 67623924949035) (lf 67623924949035)) (lf 138003542139083) (lf 3408145)) (node (node (lf 1269787) (lf 9372081006510169096264) (lf 1269787) (lf 1269787)) (node (lf 1515681) (lf 1062960569982205972) (lf 1515681) (lf 1515681)) (lf 2105565) (lf 3162439)) (node (node (lf 1368103) (lf 1157540563022135318) (lf 1368103) (lf 1368103)) (node (lf 15906480331) (lf 7305676356389798494246) (lf 15906480331) (lf 15906480331)) (lf 9445818463007429755056) (lf 3441023)) (node (node (lf 7583703057) (lf 1157554859760517188) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785989) (lf 8560199070791429079082) (lf 121510330785989) (lf 121510330785989)) (lf 8523849851) (lf 6715398554930970476572)))) (node (node (node (node (lf 1630343) (lf 8043681221830785957916) (lf 1630343) (lf 1630343)) (node (lf 1499191) (lf 1157560357721391178) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1126007667169984562) (lf 119311441748167) (lf 119311441748167)) (lf 68727732084797)) (node (node (lf 1225023082331373585) (lf 8043618181331607306286) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 8389107757) (lf 765696601867108372) (lf 8389107757) (lf 8389107757)) (lf 6241820701) (lf 3473693)) (node (node (lf 8043618172539944263818) (lf 9372081032898448162936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630279) (lf 7748380190965030502422) (lf 1630279) (lf 1630279)) (lf 136904835670185) (lf 3539287)) (node (node (lf 1908905) (lf 141298384650278) (lf 1908905) (lf 1908905)) (node (lf 14966972619) (lf 7748524314949199642662) (lf 14966972619) (lf 14966972619)) (lf 136905641074869) (lf 6862900443329807499280))) (node (node (node (lf 13490266265) (lf 8043555122140730982430) (lf 13490266265) (lf 13490266265)) (node (lf 9076653869361651826838) (lf 1157560360003092588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 9224317900536851087428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 115457138711704186634616894)) (node (node (lf 1237015) (lf 9371864823832450269238) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 93461844148244) (lf 8523341879) (lf 8523341879)) (lf 8523604055) (lf 3391789)) (node (node (lf 52231030431771) (lf 88520752545812) (lf 52231030431771) (lf 52231030431771)) (node (lf 119310502125765) (lf 9224281846451064619030) (lf 119310502125765) (lf 119310502125765)) (lf 68727060930637) (lf 3482023)) (node (node (lf 1351139265865973805) (lf 1157533967294447658) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 16174948559) (lf 9076861025044543668262) (lf 16174948559) (lf 16174948559)) (lf 136905775538359) (lf 7822230218754297856024))) (node (node (node (lf 11611021451) (lf 8855274911780210950174) (lf 11611021451) (lf 11611021451)) (node (lf 16711622837) (lf 7453232281387094294542) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 9002956974950468698186) (lf 14564270233) (lf 14564270233)) (lf 3252619)) (node (node (lf 118209782145159) (lf 8043744288718243676218) (lf 118209782145159) (lf 118209782145159)) (node (lf 499761) (lf 134148203626516) (lf 499761) (lf 499761)) (lf 761945) (lf 3440955)) (node (node (lf 270367) (lf 134151224066068) (lf 270367) (lf 270367)) (node (lf 927853687049044106) (lf 909811792090644506) (lf 927853687049044106) (lf 927853687049044106)) (lf 17114456239) (lf 3187075)) (node (node (lf 12819226795) (lf 141300800766002) (lf 12819226795) (lf 12819226795)) (node (lf 8929206034056095482002) (lf 8560172049193664806954) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 113643749955258445950943288) (lf 7822131141761518780444))) (node (node (node (lf 43433863553039) (lf 9372080983420424912926) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001394393243) (lf 7748542316153569624078) (lf 138001394393243) (lf 138001394393243)) (lf 138003676356811) (lf 3522833)) (node (node (lf 50031738740763) (lf 9372062994310682837068) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105505) (lf 1062964968028782612) (lf 2105505) (lf 2105505)) (lf 2105553) (lf 3293511)) (node (node (lf 161631833538599) (lf 1098966829831716886) (lf 161631833538599) (lf 161631833538599)) (node (lf 14832738501) (lf 8707628905994274553894) (lf 14832738501) (lf 14832738501)) (lf 16846348531) (lf 878288799225069596)) (node (node (lf 11879686313) (lf 909835987185123398) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 9224281857446180896810) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8389615675) (lf 7822230220953321111580)))) (node (node (node (node (lf 11208417415) (lf 7896161312436369653788) (lf 11208417415) (lf 11208417415)) (node (lf 65424633258023) (lf 1098993768604794962) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068499) (lf 1107996566926999602) (lf 135804653068499) (lf 135804653068499)) (lf 114852675792889672658419804)) (node (node (lf 14161207443) (lf 9371765743541136310324) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 1125984577425457172) (lf 16980091067) (lf 16980091067)) (lf 14832853197) (lf 3162407)) (node (node (lf 33537051025429) (lf 137449759055994) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393167559) (lf 765694403380854806) (lf 118211393167559) (lf 118211393167559)) (lf 136355079848104) (lf 3440993)) (node (node (lf 3959808043) (lf 1157536166049300518) (lf 3959808043) (lf 3959808043)) (node (lf 13893165199) (lf 9224263840848648126502) (lf 13893165199) (lf 13893165199)) (lf 1117027414004367540) (lf 9371864802941729341456))) (node (node (node (lf 109962438312070) (lf 7822230222052832739358) (lf 109962438312070) (lf 109962438312070)) (node (lf 3825639465) (lf 1157562559563251828) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 9224434994127162933316) (lf 8120901717) (lf 8120901717)) (lf 17114783935)) (node (node (lf 47832447049751) (lf 9150566945342316298294) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 945849385739436052) (lf 12819325111) (lf 12819325111)) (lf 8523603999) (lf 3359023)) (node (node (lf 86441664369572614550798358) (lf 141298653020180) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15638012103) (lf 9224470997635414523926) (lf 15638012103) (lf 15638012103)) (lf 139104396091597) (lf 3309941)) (node (node (lf 15906218155) (lf 1157540564364312618) (lf 15906218155) (lf 15906218155)) (node (lf 185823237144659) (lf 882798990016790570) (lf 185823237144659) (lf 185823237144659)) (lf 140204310421719) (lf 9371864807339775852568))) (node (node (node (lf 11611119761) (lf 8043681222930297585694) (lf 11611119761) (lf 11611119761)) (node (lf 1531963) (lf 7231889366900686536718) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 9003074068540780544074) (lf 52232909840411) (lf 52232909840411)) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 9298140900131284402234) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 1062957271447273492) (lf 1564861) (lf 1564861)) (lf 1056849) (lf 3408193)) (node (node (lf 1319071) (lf 137449758998548) (lf 1319071) (lf 1319071)) (node (lf 12249124504285802504266) (lf 7748542322750639390746) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 139654084542638) (lf 3416479)) (node (node (lf 7010555477762724118670) (lf 141303619682354) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135158341) (lf 9224254835848416624682) (lf 64327135158341) (lf 64327135158341)) (lf 136905775554793) (lf 9150296715071022415900))) (node (node (node (lf 113809185431687) (lf 9371864816135868874792) (lf 113809185431687) (lf 113809185431687)) (node (lf 1126004373065261226) (lf 9076707889463073259534) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 138003407790235) (lf 3326231)) (node (node (lf 1270064576834289691) (lf 8855401042256591503444) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1663171) (lf 1108013059601661972) (lf 1663171) (lf 1663171)) (lf 1982658) (lf 3490121)) (node (node (lf 100066833784966) (lf 1157562553255018518) (lf 100066833784966) (lf 100066833784966)) (node (lf 1695823) (lf 882796790993535014) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 981891931754414110)) (node (node (lf 32439284441139) (lf 1157554859894734918) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269653364932) (lf 8707908131370195288106) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69827243499579) (lf 8043600157037493141532))))))
set_option maxRecDepth 524288 in
private def p23124 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193432888c711921e1417682e70d4e13fc2bd8167113e160c64e8a3f19f528860b3889e8d4f15d4680404b8c9a194446386531186193c28288791442012c2ba8d010a91012e3268651118e193c46486531186141443c854902ce227c2c18a210a0622d40178c9d031226a402586a7147e22c2510c6530c9e33f42a4854706f2193432988c30ca2231c282887902ce288267fc6670d1528863268651118e193c464889f0b06288427984ef07ee27cc45c83e112b133f6329864f0a9233fc67e4d018ca2193c0b3859c99fb13cc27783f90c9a194446386531186141443c864f19f933fe329864f0a8e152432688c30ca2231c28188b50a0a21e41868cfd82ce168a4aec95d0ba2254267dc27f116128fe51f89c704de277a67cc8c10e95225627982f705e2004c076404b8c9a1e144d48cf700960284006404b9352193417a82e700a2012c4e3892f03be073444a4cf785da0b9c05882808d4f15ec3534cf584de2352353c64f0c9a181c23e80b0834b1a9c0d2831a99e7087407e401985ea0b9c00f801903bd33c6211832699df00841934ced8142012c006410f8586043c0a84ceb8a2617aa3f6cceb051e0a2c3f64ceb8fd20a5c4094ce98c9210ec25784e0864f0bf41934ce78c9a156a672c2e709d20542085c10b020e0032671c04500d533860b0812899bf138431b8cc30e3533761518161021204a208bc1610942045a667c57309fd045e26184fa822b045c0038114869f0bec1da84c319b6333c27d834f089e0c522b7c6530add336e24e849f0629336636f82dc99af07340b94ccf876a333c27d4cd582ce019a669c2fb0625331666282dc99a3049c27d4ccf866e0e8a666c2fd06420032665c04500cd325e33387268cf3325c33c4cc98cc21d32663c75f0d6d1c8e332872309c11c1e3928706998b1b74661c76b0ed133061a78482996b1d6433c4cab8ebe1b3a386c0ff0e1a1a363a1868c992b0ef40514c938a2e17aa34ac125041e1a54368c74f0da126ce2bb84fe936326cc4d882f88a6714cc33c4c8f8a5a322e2928ac2927f24f449f82f88297057c161814a947b0bec27f4a2b880e1bca47fc40b11fe0c6a203c7430cd50d6e17f835a880b101c20284e093eb18ec2e649d98c8e126c16e81250dbe23063af86928e23192c2b486c985ba1cd439b86e28d8f011c0dd80668d6b000400483268b170f04388858b0cb61cfa33ec72f0cf918062338cb28beb193c32685f50bee17f430089108bf715e464a45f58c9e19342fd88e10bea23a22fdc5fb0bdf17bc46f435386a60c6232ec7190ded196632e86b48cab197435344fd8d4e0c740d2c65d0df102c60b786530ca2193c32684ef09d202c42bb86070c1232542ac85c50b8e116c12f848306fe100c10b8393034a081464d86c513f61954378831c834b27644e889d48163194c32680b10ab103f66478176816306940b782e705e208c4329864f0c9a0bb41bf80b10c16181c12f827d09fa15cc2bd855b0396068c2a480fd0cb2281451b83930a4a285a32cc21f1916320a07ec6570cb2087c6418c9701f9196627984ef1456196418c8329065a324c4fa46598dee196c3528cab02e5195e32986510a32146c1948183063205cc1a9c6f70e321a92058c37f034a05bc17382f10462194c328845b11820bfc23c835307260d3c05886571446196432a86f106320ca4363851914551b1e194832d062227d232cc6510c9e1c2c1e083d9062a27d41ef8a3d0ae6166a32bc6530c9e193410f80fd0caa1b14102820104be18242b9855b039605dc352865b0dee0c742048a210412253a07ec6530ca21a843788175063a0c640c184090652141c2908a1a816327ec5028989043e02c4327864d04be09b430489b70ae606b450181cb0d9205dc32c86a28163320c36386cb0cae196c346871101fa0f040588948918313bc2748cbb0905141e32986510a0e142446041a58c9e193427784e913c206942b98607197232d42418cbf860213fa65ac37f08b611e41c98cb513b132f6446831c834b06944ec8cbb860232de2bd84fe834b2784327864d197232dc30384fd034932de1de84ef09d2116c65b84829973194c3268558996f0dfc1c98cb593aa32ce20489d1863a23fe1e1888d8de214ce3ac870a834b194c327864d05da0b9c305827d0ab6068c0d2854913ba14cc446852513ad22361b483588a67277c32686530ab20ef44f084f309de13a41fb89d107be14944eb839313aa10bc20488ff0a662232658c3fb117132be17f8369062932b617882ed04293276329864f193932ae0c181689953087c2048c9a994f004c0064ca58b061604651c203194332641e04c9f8e321c42387c72f0e1d32760de854899270fec18946c98ca2193c364870f0402324c1e04c9b8786081464cc7110e321b2a64bc7590d893256328864d05e20b9c2e285c7084a08ba649c5851923161c4624c8f8d4219543628204991b02bc4ac4c8b82ee31cc3624c8984021b1432a86a102e9321e0b986a10caa1b141014c85843a25ea641c21f0409320639786c8810b02640088043010931fe0218c7e8e071c643814c7f803a0032375c7570dd531f6328864d084217120b8c18302e131ee0218c798022003263bc7590de11ace3a186b298eb108c1eb4c738eb21a82638c6530c9a07542ad4c6f875a07b4283856898db13dc279831f0691) (q (ReplayFast.packedGroup 6 0x194c47a8643003223ac1d685030272222c0b388a50622160c51f813d8ca2193c27984ef0b3a168c2ba83f8827307a429c84da8033193432788f90ca623d401a879f02ba07bc1d880970cde197c35b8019114a059c44585390279006632680370f7e00d43cf865111ee193c47c8583003104160ac86948207011409440198ca2193447b82430c9e23e4149865311ea07bc0ae808d0f16190c27782f705e20bb417384470272029c40d8129008a01ac0dd86df0cbe1b3c3ae820b00320b7437086610e9a17642d2802f02160034467809d03fe08cc02540198c9a193c47c86430032218c0818105119e23cc13384910c450066326878b05e20b9c15882b9056a233c44c804b021605ec00c822e8dbf194432688f70486193c47c82930ca623d40f7815d0f16190c36f82dd005e042c00688cf02020ac443141398ca2193447b84470486193c47c82930ca623d41d881ef02ba190c27482f705ce083c367865f0cde1a0c36f809301ca0b7403880b70272054c43148b58ca6194428d489f88761772443c575143619343c589510b220c5447883e113d521e6329864f0a8d2006349875f0d051fee33187348f73194c328851b006e14623cdc6530ca228fa3c2c1970a411cce2ee83330ea21cdc37e4731839215222b2c0af01521fea182c0270019016e18283328097193432988c300b622d41d68651118e140c32788c90096221c29c864303d2136e2b587310cbe1adc09ec297036d012e326865311861944463805b116a140c025864f119215942c1889f027a22dc29b8a270ca6194443c43058606100209ec64d0ca2231c18287b90492056c02d88b50886194c46183ad00ca018c400879b03de136c33786710ce6197c33086630d261a143718721027a039a2b2c64d060a15943dc43058c9a194c461864f11921ccc0258cfd146614dc45b88bd060a1e1427984ef05ee0bc41fd80ed112a017604f805c917b193432988c30ca2231c02d88b50a06012c32788c9110e14e451388b9832e05a2399c6530ca2016c28c873290f3059c29045658c9a194c4618651118e016c45a850308860eb432182490bba1d34330856502b619c4400805f0f3607bc04b45658c9a194c4618651118e016c45a85030886193c464864319f6159429b879b00c622da399c57f0c9a194c4618651118e016c45a85030886012c32788c9144e14e429b8887116e018c032879b100221e42b243058c9a016c3c283130c9a22e402d88b10096193432788c90ca6230c02d88b5060a22dc32888c70a06289c29c888700c601943cd88010e6621e61238243144221e2458c6530ca21462182c537060a27ba424c30d08011596327864d11920a6424d865311860ec40f7815d0ca2231c32182f70ac91cce327864d11920a6424d865311860ec40f7815d0ca2231c32182f70b0210fc2b2c5dd0e961d3432f86610d2619c438f812301261384077813500e23394424405b8c9a194c4618651118e159428288790c9e23243218d0d006e00d43dc879b02b60ec402d88b70a6e025c33a86650e72159a02dc64d0ca6230c32888c70aca141443c80350f3600dc3dc802f1a22343402d410780a6003202dc64d0ca6230c1d88651118e111c0ad804b0c9e23243c2864309de0bdc17680970cde19c4339865f0cc2198c34986b70eba1a14371872101ce04f4400806500b604a4443800d0142041c29c8297036632c44ee88b104de188209ec0b70c9e1934464864309d20bdc173849b0532138409182dd027a03bc0a788488acb012c3268651118e194c461864f11921e1427b84f309de0bdc17885650a7214dc44388b71a1e1ccc685837d0092018c032879b100205740f7849b0532136c337865f0d26048c68483f90876111c45e87b9078e329c0764d0f8c9a194468888c680bb017400647338c9a194446388b9087e193c46485810c8617743a686610ce2194c46185650a6e22dc29c88871a1a136e031879b02ba136a2b2c64d0ca2231c32988c30c9e23243218d0d0aca1ccc330874d1a22343c45c8581087e1772687c64d0ca2231c6888653118634342b287330cc21aac68784470f7200dc0c388789a23091c1248879006e1ee2687c04b144e0d1c3268653118634342b287330cc21d3432888c70c8613cc27785dd0afe10022b2c64d0ca6230c32185649a1b07b40f78879006a1e6a685c04b0c9a194c461864f11920c3445b8537068e289a684c0ef0c9a194446386531186193c464864309e613bc17b82ed080204a42bf88010bba33ec3a685390a6e198444388b70ce2018c3cd8d0783de136e1d880968097193432888c70ca6193c27984ef0a8e136c025843f088622e445a830d07f134160f783b10ad5340e14986268097136c329864f0a8e15243268cb100960194400404b809614bc3268651118e194c461864f1192190c24d82990c4e33ec3ae82d9048e092432f88790f721cc42b58037075a22d2658c64d0ca2231c32788c909e613bc2bf8581196133ee14c849b0bba189c3a586a78ebe1d7226dccfd0c9a194c46186a710f207b432888c7048e012c297864319f6177426d856b1a031ccc33086ab030d33f6327864d0ca2231c46482f105da15fc2c18215113d33ee3268653118607b432785470a92012c29786430e9a1984399856b0762018c3cd46ed8e321bb251fc51914511a9e329864f0a92) (ReplayFast.packedGroup 6 0x40411980d10019040603f807d0c9a194c3c6800d0c9a194c17384e905ee015c00c822d029e03bc2d28651122603243e08249088e056c32789150c860184050882d019e126c14c857f024633e42ec40578c9a194c06487c10ca2015c2e385710af2033e327864d0ca62454328891309e613bc17882ed042a0fec0c24057809601fc03e864d0ca61e3402b800c812320b424d80a7110e2004072408f8dc20b7202bc64d0ca2194c48984f309d20bdc17380570b56241c06984330142053a03fc2f700861b7a02bc64d0ca603243e084f309d2015c04e80a112f610cc0d8405789d20bdc1738057029d018627782f705da04040944057816e00640b7864d0ca2194c48980c90f820924223864f122a190c27782f705da0b9c04781290afe20b42ec849b05321d243a586690cbe1b4c3ae82270c460ab42f6828111c5006603e86530c9a1e34328891300c20064006809d00ae21d406880d30096241c2e585ab132626b44f080b119ee290413888e280af1934329806101921f0405b865112260924223815b00ae197c34180e680af193c3268653122a0bb4030807d0f1a0064006809d09de0bdc094882d0532126c06487c1011e15fc04f815b0c8613a4349875d0246188c07985ed090a243a00cc6530c9e193417b82f505ce011c02180450122077c672889b10ea01cc3d0805900ae00642a784db138601fc4d3408f8c9e193432989150ca2244c27984ef05ee0bc4176809f013a08541fd8129114e24042b2858312b1018603e864d0ca603243e0878d05e20bb4030808f012200340da82150ca61944327864d09e613a417882e7019e08bc2cd804b017a241c1e3878b086506d632986510c9e193445381b50c9e193432989150ca2244c2c181e8836b1674067c6530c9a13cc27482f105ce15c42ba82370866033a0d8c0bd120d06164808267114d0246327864d0ca6245427784e905da0b9c0238043008a012449280b10506121c49a88e30bf2243a047c0610c9a194c06487c109d20bdc17882e700e2054c333887480c3018404786530c9a194448980c90f820924223815b01ce1a0c32f86b70336194c326864f122a06ec44882970a6a06d2047c96312ca01fc490864d0ca60e7c2ac407f8ca6193417a82e700e207340ef889a80c3258c329864d05ea0b9c03f892100c2077c348896480c319343288653122603243e08249088e056c32789150c860bc417680e70d1219943a980610a0222dc2ee40618c9a1944329891301921f04124844702b6039c34286610e3e1a0c32f86b70d2613a417382f700fe054c43a892112d6258c4b8819b0c9a1944329891301921f04223815b0c9e245432181bb11220a5c0d881b503ce061426d87a11102006401a806111da20b4197849b024604d4270407f92c625ac03f81cb00e201f432686510ca6244c06487c10492111c0ad809901ce1e8401c803b0d0a060c194866102e619c435280910cb60e9c37b831880ff1934329889b00e219343288653122603243e08249088e056c04c80e70f421a140f186610ce2023a03ec64d0ca603243e0843b0a1201f403f855e8a1319343288653122613a417b82f105ce004c00a8029004e054c284852110ea199c4b84691839a226a21dc6530c9a005417a82e700221e8421d802f11da0ebc36a81df0d211b56326865301921f040ad864f122a066c0dd8891052e079c0d880970d6e1d7c33746918ca6339a21dc64d0ca61e8444081eb01921f0432889130492111c0ad84e905ee0bc417380110026005c00a804102a621d421d80970ce2198434280e70ccf02e4117804a88771934329865109ee13cc27483ab074e006447d83a306d2146c1a4423d82b603a404b81038d0a1d3c33840cf920e02f402540c9912a226406780b70ca6193432789150ca2244c32180c9114a0334065809f013a21d441689070096172c21d85ab047a0ad44c98a2313c203cc0788ca511c6176467b8755044e199c36a40cf913202dc329864d0f1a0bdc17682e7001a011c02180450092040c672882d10ea22f4467804b019e241c25c88c30c9e193432989150532126c0ac864305da0b9c09186910d3219a4332869b0eca04fc31182b10bda0a0c47148cf8c9e193432989150532126c0ac864309de13a415a88cf02461a4434c86690cca1a6c3b2813f0c4612d42f68487121d233e326865305da0b9c46148c78ed61b4a461c0f104fa238a45ec64d0ca6193c48a865112260bc417688b78afe160c10a88a6914b13bc17b82ed11320274094410389de0bdc176810291330bdc17884f301d9224e12485d901d21d4c445c7250d11221e14c81248d2b160c68141e993be26a417882e712f208bc0f445098ca6193434a85030a111a56329864d0d2a23b2431c8630e3521fe270887d8d0a1d3c38f46638cc619ca431c76b0d35206e074880102491efe36287418eb21d023cfc3bf193208023c5c6510c9a171a36fc04519c91b3e02b800c8a7727fc50e8409146d136e329864f0c9a136c29d89148a13142444046958a0a21f229dc53b1125136e329864d09b514f64f08c851359136e29b853d1121099e2c18c8c84170d1c18841e9843a012a0bdc6670ced04e609689288033006432886530a36194432688f70ca623d400c887f0a0a05ec09c88870f1613fa0bdccad027305ac00cc64d0f16194447b864f11f2))) (q (ReplayFast.packedGroup 6 0x22643e188b1145224a44b8813b05b10096019864f0c9a194448b80190c860bdc27984e905ce00a447783ad0a06110c00b801302a621dc0168a29125227f44b8813b05b21f0c012802b0f46220c0f782470ad21cd439b8751036a176a16cc1570c9e193432889170886006428183ad0066190c27984ef09d2092405d890b086e16942ed874d0ea21d4c3a787370e4a1c7c37e868909c20ccc07483e9060608de2008902836b1694209813e805b22c4014c23706420064326864f00521e8c1d881ef02ba194448b864305ee13cc27482e7002600bc016815311061f0c43b8505048e111c2b487350e6e1d4434385db01ce16940da42378c9e193447e8019074a193432780290f4607bc0ae8651122e190c17b84e905ce004c0178153110621dc28280750ad2025439c813d8e4a19d2049c1ef0762024a09cc153027621da019c139027a1404327864d0032190c11b87c300661e8c0ae81ef0762025c33a87250e7215a211bc1390a0215fc327864d0ca2245c00c864302b6092422385dd0e9a1d3c33882371a0e1e8a11bc651027204f432980350a3506d605d813f886e242a03fc64d0c9e1f0c3c782f709e613bc17681b1025220bc054890307f2027c211800d00fe036a09ec6510272194c28c4139827a0bb427782f7027204a402280ef0afe193c3268651122e1e3c00c864309e613a4178800d021602840308109013a23a443b891101da136c1588157096a1f0c2d285710492111c2ec859b0e920fe43b583030d36159409f88ef01760cec2e0413d85ee193c3268651122e006427482f105ce22543e18015002600440a98877027a23bc2818971017208bc464413d8026005c327864d0ca2245c00c84f709e613a41a4802f036a220c21885050a1104e6327864d0ca2245c09c88950f8609240018001105e15fc00c864305ee13a41738017002600440a98877027a23bc281856512a225c44948303015202ec09684111206242c4c683c5022504f627b84f3080a0d2209cc2d90c9a193c09e88a9105e05642bf8651122e1e3c00c864305e20b9c2908249088e04e4281850511de220c01a87a303de0ec404b866d0cea19cc3b587250e6e1afc3a986870bb2039c2d280b70a6a003403f8877017602e448588c918da08dc0bc88fd02de227403a82b9039d14d60038cd48273193c3268651122e1484223824905b220bc0ac857f0f1e190c17b84e905ce254420885dd01521d4c48187250d12039c05b8139001a02841e4814f131a244407988768273193c326807f008a010c43b81391319148616c864f0c9a20bc0ac857f0ca2245c00c864305ee13dc27982f10f8603b42908349006600dc3d1888303de0ec42828247012e104433a84230e4a242c3a9889e8a43193432782d90ca2245c00c88ef0a06254400789ea8823193c32684f309de0fe4290890285b31934327882f02b215fc32889170032190c181841111de0eb428184430aca0ccc16c824704921bec44187c30e9e00c433880970f451046326864f105e1016327864d0ca2245c20282470492220c01b87c2880b0cec0da857f0c9e193432889170032190c27984e90b561f0c22384050a0a220c01a87a303de0ec42a785d90b4a10bc485841111f20c3448180a9129e14d44a4441182b2126404b86770ce61ba439b87270d0e138420880e68a9f00641d881ef02b2153a202c64f0c9a194448b85ab0f86111c19d81b502b215fc00c864309e613a44a88a1b0bba02a43a6875312061d3c392830d0e3e1a2447c80e70752126405b84050b8310c448545ab867606d40ac857f0c9e193432889170032190c01980370f46220c0f783b10a0a286c4fe85350bae153e3a6874f0ce2025a29ac64f0c9a13cc27485a5081210bc485413d8c9e1934417857f0ca2245c00c8643040e090c09e83030a6a1f0c2b2854f11dd15961d6850308861cca2a7c03702d514d6328864f040e16742b9813d0b46193448b8019014e25444b0850311de0c3443c852312a914864a889eb07c2286a284c9fd143625c4205890a89b7193c3268651122e13cc27482f105ce10cc119890b009616ac05f897a852f126c44382970c4d10ee21180da865f0bf419d8310852f1d94141c7250d31089e2b884fe80fb01f4415881501ee1f8a067c0d3001901f603e885d01e62382064c2fd013e15d463a40918d9215aa03ec0f501e221ca02bc011009a003200cc64f0c9a194c48a8651122603243e0815b088e092400c88a7019e0244067864d0ca6015c43a807d01921f040ad878d09de0bdc176812901de01140858227001a238c3ad8109056219a4487869b096a04fa113c64f0c9a194c48a8651122600644538583052601f43c68643008a042c00688e30212243c24885f90c45033e327864d0ca6245432889130032229c2c1805710ea01f406487c10492111c3c6864305e20b9c05b80bb0172241c02582330b4a17042ec874b0cbe1a4c133882d044e011400680a10b3a033a133c15b0936029c443422789de0bdc176812880bf25744ac401980321934329807d0ca2244c06487c10492111c32789150f1a00e4656816900be20b424d829903d202a4480859109fd07a60ad881a8033062400c41b58ca2193c1f885750b3506c604e8185808a003206ac0d50019040616e80e70dc203463a7868480af01fc03e86530c9a1e3417882e700ae) (q (ReplayFast.packedGroup 6 0x268c4d480d50aee0a044d7848507950356328864d05e20b9c2e385c5045e035c06a43e78ca2193c27784e9016233dc2428657141227544c48a0313f60f2e138846711ba329446f42f780320bdc32686530ab6076467284f70ab213a41d1805505fe072c1bf8c710ca213cc17882e704620f2c492899d1302146419483190de61d0c335807b025a258c009800d013e10bc3dc80e08797006432686530ab6072c2ac837f0cae02c41f3401989ee1934329855909d2156c0ec83a300aa31c4328864f079617ec2a78997134600642bb85c70b8a181c30482170806175e22d85c184be326a00cc5fb132e268c4c089a505fe194432784f709e613bc27482ed05ce0a044d7848504e2119c1ac801911ba237c2818ca5119626a41a4830d0ae2166a2d5c21708060e921e5c4f70c9a194c2ac84e90ab607641d1837f18e2194432784f305e20b9c118854f133a26b44d2858d079615ec2b9842f134610444d48cb30ba2116c48288bb1212182c0d18549111e14e41c243cb9302265c328864f0c9a0bb41738281135e09c430089a30aea26a42e888e7115e23942d685f111b20f2c46e458d85fe13fa1f3ca05141227541f389888a9f1934329855b09ee156427481d9074601542a7456998e2148c64e83848acb05cc35287190dee15942b48a090a4627fa2b4c413063915964ba852312fd153e67b853d837606aa29ac0170019148600a800c8a37148c51b45098ba216c227ec64f0c9a11e430344db863a16c437a872f0e89110e29189a6887f11fc058440f881e2722208c9ad133a10244d1440f937e10244db40258c26009200cc6530c9e006448685f311b50fa622d83c286a70d4c0bb43e7843e09c407e43e587ca0fa450243e587ce0f92202c1cb01f90fa64fd840d12d50f9e204841312dd0ea61d489630a7a08844cb43e59446102c4bd43c787860dfc65e43ad8bee17f401243a98a7a087c1118966874b13f40bb4385934e28dc10f89dc866317fc2fc8024864301d403b883a85b31914340876b0ed218e2123c15901520914074423783ce08f20f6c58d09fd06961dc849f09f50506325856882531664252862c8217193c12b85950bcd042614c862480c31384431814280bf056414a81248057092422384e110fa0392012c025008601c4327864d0f1e006417b84ef05da004404c800d0f4600ac0ae81ef07620254417866d0252042c03081090ed603bc474887712221a6c15884b5028100ce2bb8608805700ac019864f0c9a13cc27782f105da1004481805f016607b202fc64f0c9a00cc279802b09de10044818651122e0bc4176824712b100de0d28174805700ac1a388b10057009403880330c9e1934328891700320bc4176805f120610fc11b85030a0a23bc4418035006e00ac3d187c302ba0ec404a82490ce61cdc34380e9015e07b211bc64d0c9e017c4818651122e00cc11b8a2880bf017c16c802500e200cc327864d0ca2245c3c7801909e613bc281850511de220c186802f006a00ac47c800d0f460ea40ae80950cee1ba439383fb078e0f244858911091e33a216cc043004904e60e981ac80bf00cc514864f0c9a0bc41768951042a276c10488a88053011c0064025805200cc327864d0ca2245c3c7801905e20bb401287a300be23bc281879b05b20c44031807f842a05b202fc0330c9e1934328891700320cec19f803505b2220c2828a28804b00641d881ef02ba00a418b864f0c9a194448b80970cee19cc37487370e4e1c04343802511de140c2218330804b00a401280330c9e193432889170032190c17b84f309de13a4173833b067e1004481843f00be0b644978a2913e614141f3888309c200dc3e1807f049204e407342d98c9e19343288917006613cc2778401120608de17882ed048d017e4ac894500be0f7c11b894e848f16140f642378af231f20f6c215115106d61b4813b809201a2014c0250c9e193432889170f1e006417b84f709e613bc27482ed05ce00a428085030a0a23bc441802b069200dc01a87c30f46056c12484470762025c11e86730e6e1a1c07380b702a621dc05d890b086204ec094813f8142061209dc64f0c9a20bc05480a7120622a4186816700dd00a6014864d0c9e04ec0cb88828277060c45a402d8152125c0f44029805200ac00c864f0c9a190c27b84f309d20d240168569074a0ea447e88f906d20e8a016c0290056193c3268651122e1cd439d87370dd21abc01687c3006e220c018c247030d00b63438751123627f4327864d0ca2245c32184f309d2092422385db01ce169420980b7027d00ae00c864f0c9a07b40f78883006a1e8a014c0330c9e193432889170032190c47783ad088600a43e188b11452254401583330dfe1c9439c856918de07bc44180310f4500ae019864f0c9a13cc277830307d608da014c6510ca61e14327864d0ca2245c321824911de110c01480b702b6039c34487250ea6176c2d28019075a1a2c374870106621c9c3c782f709ee13a41738929005613840168385081e21dc47e890b01a605441d18053194d00b6494864f0c9a13dc27984e9097a12e425a813511fa242c488898d074611ec217402b8032193c32688ef075a194448b8443016e056c12480e70d161ba438083330606190c34487250ea6177401984f309de0f9411b40298c9e1934477803305ee13a4173815310ee) (ReplayFast.packedGroup 6 0x2841ea474f865214723a6c00f1509035606a82008e97062c380817f02d6092c16382328e8b1a9c66c4743843e05d239ec40307b20f4a39bc221040904fe180813e8e6b0c046764733854207c417c472f801e2aaa395c21f04011ca61dd856e8e4f0f7c558472588a603b2390c20702d51c7e10f86e182ea060c370471d832e05aa370c6e102d51c6e0cb851e8e332d140078a948e2b294c0078a428e0b102418d46af832e0cfc3574701831605f237fccc50c691bf60ca86fb842205aa37bc2fd00191b361c686cc853f183c303829f0ad11a460c7803e85c3094428d4239879e100c348423584720b8411a46f184da320a374c3f119a51b9e1f786928333066428d446d88da11d427d46e587e20c52371c57b07ad06360c6822902fd1b8610382008dbf044c0b08cd08dbb0f8c1df46db868e334a36ac33b19a51b4e12483e48d9b0cd419146c9839a1b0611181768caf195c16e40b5816a1d1a35fccd30622112425184fa8d7b113428d46b986520f6466946b7865a0c6a357c09900791aae0b280668b1317442c446a186361a7644683be84f306240b4427784ee09e234dc5730c1e183431e862b05f11a66104820084f309e417c46038c0613fa34ac5890bea1b0a349c37706291a46669832906351a3e0ed817c8d170f8c104879e8d130bec667468585fa333a341c3df077d1a0639187728cff005c1914297844215cc102825f052d18ce10b85b08ac7142c31985630ab119e62e883e30b1119de10381af02d902d664f83be815b02d405682010cf2031233ac33b002e00ea0d8c02105fa06c2339c6330b5d19ae23283c287030e0418e46698ace1fec2f442978b660f0c319845b0c1d08de1d782368057056c015415982b20a5a082c2910209199e32488928ccb05644ec402d888200b2207c019081d091e22082468213191c08446618c921a5232fc65119d518e63288c928bbb19242ee45db8c92176a091c159024504960ac81248c6f191431b46358c8a18e2310c6450c69176632485d882bb191c310409782ba025a2b5c64b0ad503a60ad80e881cb056c07240e782b6039a311c6470c45189e32386268c3f191c30f46258c8e18922b3c64b0acd196e37486bc8caf1c9434e46438db61b32320c6db0cfd18c638c868e8c5f1cdc360462d8e6e1ae2300c74f0e2917f63a786fa8bf71d7c38245f78eb21caa2fac7570e7917ae3ab872889c31c9c27045e98e4213822f3c71f09c1179638e84e08b971c6c27042dd8dca0b722d6c6e305b902560ae80948287055c0a141298c9e04a2049c15d0125168e3258d048b0f0084678457d85f6336a087c15f021d0c4617d831086af0bfc1ab415382be054a0a7c15f029d0c5617d831487a70c041e943d186020f421e7c301079d0c3e17d830e864b0bf4192432385fa0c8a1eac30107a90f5e18083d686ab0bfc1aa40ed82c603b21acc2ff06b115a632786308acb19442f5454f8ca217a228dc6510bcd141e32885e4829b057c0a6415182be054227bc64d0c8113be327862e8887193c316412b808e04aa105c2fb041510fe2508cdc886300644db441185ba1b841f3c74f0d550f9616e84e1192e1b9a1e5c6dd05b90eb616e86e90dcd0ea61cf801d064d0e96021809900d50d4e294852b0663148c5f842f78aea13fa0d1c76b0d7d04e60268138825706fc0d5411b816209ec019c64f0c9a00ca08cc04d0115009600981b0803331c401285fb0031035e327864d08fe15dc30340d598ee1b1200cc01918e2009406a809d09ee1934329855909d2156c0ec82f681ab194432684f309d20bc4173822f0862172a012c01909ee1934329855909d2156c0ec83a300aa0bfc1bf8c710ca20094492899d01aa0464050847b0a3213fc19483190de61d0c335811b0af6035c4d7411b8396068c08d812b00f504666388025133a1934329855b03b2006427b855909d20e8c17f837f0c9e268c208831d0de21d64362870b07860efc22d83d9023209ec3054119932e194432789af0662080c10385a30afa13fa06ac64d0ca6156c0ec8c71004a006427b855909d20e8c1bf864f134a265c06a847b023226bc2bd86068233035c0d185f481af194c3278549088503564d6899d0c9e193427984e9085e268c208831d0de21d64362870b07860efc22d80d50406097c198860b135d03561ec86510c9e081c2d189a90ba201962c38908804b006427b864d0ca61564274855b03b20e8c0e5837f074a009432b8064804b13dc32686530ab213a42ad81d9074600641d281cb004a01965028a0913aa087c0bb86a10eb21b141d68c82804b009427b864d0ca61564274855b03b20e8c02a82ff0032035423d83590142068c0328118804b13dc32686530ab213a42ad81d90746015417f8019074a035423d80a109fe15d463882e705e208c40e5837f0c9e152401289e5148228bc10f83530a0e0ea2012c6530c9e152463880d70a360b9c17882310ca2193c012804b0b4e22fc2f888c48753329c2b24025870a087c2d6802513bd0e96327864d04f610fc30540d5803231c432686530ab20dfc2ad81cb01aa027427481d909ee0bde1d1805505fe329a06bc64d0ca6156c0e5855906fe15a41d240d587520f941d2401989ee1934329855909d2156c0ec83a300aa0bfc0e5837f18e2194432784ef05da0b9c00c82f70bf6089c1f389971302)))) (q (q (ReplayFast.packedGroup 6 0x154446884bd074e1c8a2f7c4f105d617b4277815f02c201f446188c109e20bac2f684ef0bdd231627c82f30a2615ba32bc0950cc616b20a1c0b90476195c0a148c382be05842ff85f3105d23060af81610be2206640c885a8dbb102436e48bf999e13da45ec4cb029d22de12b85970ac90fce1f983f500c922d61b3835891630c941da8326915f15dc30747a38ae618a43064129839202241bc854b02521532371c33b0f45112e24f8cd30772112a326c1d903590bd61d9857b05ea15ec371864d07a922a627d84c306b12276177815f05ca058c01080d9113a036a453c63b0ab1229606c80dd004210ba44fc15f02c6007c04e822d01b121e619481830a3d21de0b2815f003a0e540414845865200ea21dc15f02c6027c21d459d8bbe167241bc253049605fa150c2a1054a1532044c1c902d9021e0438001011119fe19f867e887307bc1d881408207092422380e70206025221ac43909ca10d20e3c4670781071622784490649070e0e381c3009507060e081c50095205615180668d1f013c1ca83568037006c34747e388160efa3dcc36f039201aa3b4c189002a1c0400cc16b04f205fc163824b00311d660dd864e8627115422883128e7f182c30785730ad1112e2608065089611241894733862a0d64188844f098612741da80648e630c8c1938229898208a22aec1bd0a990afe0dd8875057e15740b6472d8f1e188a328c0010c9f06ac0d4816902da133c14d864e8abb0a6c2ae464f858215760f9804a899f064c0b444cd87821cfc2c442bf837621d4129816c853b062414e41db8036076c0c0429d82d20a840b541f78b8e1734226856483a719442874139809a074c00d81f7027109360ea81a88453112c0d241538046054a0bec55d0eb1054e0be8153035907de0be815383520afc12681f6821f0754266829d0586043c0a981a9003e06040be822903ed0a760ea84cd0c9e06b4164829c899b13342678560853b01440a841f783ee0a7402546df82ca058c00a818900711afe0b2815f03a6020234dc40b13a104a6152853f02520c52328c65d0e59193e0ea81ad00020602320c0c7063a190437c432f802e0cec1978cd3064a0c8c1bb83b30c9b112426380648c7318ec2e243a588f20d62153c04301320e9403482a719c116de170855d8b6e13fa29dc44d0a9d096e12d86388247126c35388c1198e18940918273036513f612185830bb113ee1b3835689e70aa42a284ee89d31164076446d89de10c66678568881f0084216832681c3163c27f40dd81ba000c07043c788f215ec1ac800707a90d3e1bc831085f315b42ae42f5893e128c1ea401980321cca178c0190d350bb600c86be850f006436f4285803211b213bc01904ed069600c81a4822f00641a740b18032045a032c01909f5012e00c82f880670a1416f828680331f8c65c837f09d2012c27e84f3003200cc3dc842f05da20542b987310c9e193405889ff13ba14ec519831d13a21bd422d876900c902c600c852701610bb63f18019009613f405887310a4e2872173c12d04422112058c2e7016210c2173c04b0fc60f1c22d82ed05ce193c326860b04fa014c1ad837f04be20542b989c705e20bd44d884fd137e20dc4e484f309d20c5c204842f00ca1bd418e40658ca2193c640870f04060efc2c28064878f1f8c02584fd137e20dc058840f08620f1c65c4837809600cc3f1c7e30a4600643f187310a56270a41ac35d06fe0d5a417c89b10e120660798812902b1634025473f993e1cfa400c64304051f8e3988a3b0032149c4e640b18f72012a00cc04b0f720062025c04b0a4a02c23e3c4bf057a337a345c21708061a2a3e0ccc30c69194e40c886101e223322f4c7c7106e03d441a45a78bd20e16331809681631cc44008a3b102a02c443b8a1c81631cc44008a3b102a02c43428a3281631cc43f18a3700960e142068975105e169c40a8403064a1cc44008a3b134e02c404e87c10ca50e1639889dd0fc621e41c2868b12a921e6398882f00951f8e40087311476046c40a478d801e24fa2d3c0171029012e3988a11009631c443c411b8aee206a025c731142221e44cf86510c9e193417882e700320bf44eb87e3143213fc058811b0ae615ec13d878d142e08c45098a0b0c16072c10f845b02ee012c35286a3193e32041e183c10402169c648489d885a08c23e0c0510f81226e46f80f11051226621183d6912b11941e048939992179a448c04906b102f64298843017a1eba42ec5f110b9223e02a81aa910f0124006488380920da41ab48818c3a0f9240ac7311106220400c881491071494440c01913761cc42938a1090fb060c0b548798a4e26ea43bc57b103520be63888148ca7194c326882f0ab121d60dd816890c70af431a482f8ca6193417a82e7073e077c2ad482d8b4a18da415c5770865206e17e84fe902b14b44e148018a521f8e398852314211f0e2bc84fe8e43060c39047c1999a32e2398c6530c9e1cc23b5c76b0acd035e34e831c80670bb4173803301ae09f22d7c5d10b5d13f62bd84fc8f73194c32683930ab11e8e00b83248f4306fc02381a88f370bf402285348f1f1a9c2f2478d80a209ec0d6478b842a05aa1a8c35100191e1665082008ed71fec3b8476984be182a3aec1890eb91d7e024836f06ad1d7600a817c8eb309442a747578046060223ec57b08fa) (q (ReplayFast.packedGroup 6 0x246432b44958f6609140b2815f01e21e640f5828d02aa191415983ad05ba1dd409e809709aa18d20bcc15f044a03c40b287990efe1ecc05f815502c20bac278849502f20b3c11d82490482211c4378841118a21b41d884bb00fa0b842d285bd10d612dc31b87730e46233c298c5950ad10b860af80f102ca1e6414684f505de042c2a782e1119e21c4280857f0c461d8c3fd8438897713d427582e50b7622fc1704179844a03c40af877f017e058425d82af055a0acc41d884700fa05e42a9886d0a2a21c429882ef05ca08c2298c63b0a6228e228ac2eb09e211b225dc22501e212540b2815f0f3202fc0aa816105d613c428a81e303de20ec43684fd0aaa154c42f886500fa1cfc1d784bb09de18d446786808a2b0894078849502ca057c3cc828d017e13d40aa83ad05ba1d9c09e84b910be14e4420851510de096c2bf8595119e14de31188708a2b0894078815f0a7221043d981650f32055424a828d011e034416e813d0972217c27e886d075a1d9c17584f10a2a15a42cc853710d114e60aa822501e21254146808f01a21ecc05380e88a6f02a40744515844a0a3407880bf02be058446788710212188c2c185391082059c2f444fd89f20bcc28a856e89730ebc04b449582be192c324886d118a21ba112c4f105d60584112882909de15a40b0877b199d105627582e5044e22fa112c15f02c21f6c15881650f2a1ecc308828f044a209c1248447082a182c24a85010972078c0f787f30aa6209225cc4470492191c0b082ef02aa0bac1d687550bba15fc2c182150ff112561248447082a191c0b081650f2a055427c82f30ade20940f783b1075a0b7409e87110ece184405f849502ba174451a85770c1912560b082f309f215bc4128503102e05943ca83b1088e191c0af87db02aa14dc329849509c204d4049449589ea058427c84f1092a2084186837d069201241c9835a882b191c0b081650f2a057c3ed80bf09d6055427c82f305ca28e420a84f700fa12fc25c85010ade20940f786fe8973057c0b087db097e191c0b2879502aa12e441281ef07620eb41f287550c36177225cc15f02c21f6c25f864702ca1e540aa86350ede1dcc3ba8cc9075a17740f1861b0fe61c8c2aa83a710391056323816102ca1e5405f815f02aa169420a85010bb61d243aa8cc3075a078c0f787f3104a154c310807c882b169405f8a390c8e05840b2879502aa13e4179856f145a20940f785050a720eb43f387eb0eaa13f40b387f8844b0a3c323861102be05843ed82b102ca1e543d980bf09ea0bbc0aa84f905e60894305807d082a15bc2a78565104a16942bf81ef0c421db43ba86a7075a188c12084950ff211862cb8820882b02fc0b0815f0fb605940b1841508c2145c01c446182ca058c01d44158022004c499812d12f9089630884f509d60bbc172822509ee146c2b9860c844b057c0b087db0f6602fc0b185bb0b721ffc06e80b90c7625f205fc4eb02c20b942f685ef09ee08942da85bb0b72105405f846101e21dec27f446182be1dfc27f40bf82be058c06e84f105d617b4277816502aa058427c82f310aa1e7446f880d0f7a235c456864709360a6405f843d097208ec15a89730c2625dc2ef856f11b607bc1d883e4882b17b427582e509ee169427882eb09de057c0aa816308ba119c23082d30c322064323861701e61e9c05e8853087a179c30084148c2f057c0b087cf0ffa202c05c823b087a105438b8cff01cd0b4e0af81610c2d08962f784f105d617b4277815f02c20894169861781ee03d42fc87e085a717b427582e509ee16940b2816111920b4c30b87a701e61e4c1d883a7101e154440346178c32111c12484f105d617b427788190c8e118422e816502aa058427c82f311261c8c28087530ade176430b83e50fde03cc3c981ef101d1fbe0b2815f0f2e07bc42b42d389e20bac2f684ef1032186427582e509ee16943f782d29193057c0b0885901e6204240cc15f02c220623f7c16502c21e9c07982b90f261fc41d88553101d1e9e0b2815f0f2e0ec41d388570aa2213a30cc15f02c2058c3d380f30f5d0b4e16882cf05a6118422e815f02aa058427c82f3088e224c39185010ea61ce42b785d90c26159c42b80f3101d08962f684eb05ca17bc27b85a509e20bac277816502be055427c82f302c608942b788c70fde21543ce88df0f7a237446d86470532092422381ef076218640bd83ad0266024a3f7c16502be0554131826b0f6603c443788710f321fbc43648c782ca05540b08163101a20a441387950f562094131826b0fdf191c124844703de0ec41d686198eaa1cec2ec86130acd08962f684eb05ca17bc27b85a509e20bac277815f02c21404464827104c609ac30c82250ea3209c078886e844b1ecc2d2816502aa05843248249088e176c3a487510eaa231c3fd83ad11b2224c47080f1097a12e40988795103a208c11281e30aae170c3f748e182ca057c3cc843903c621b42a9883a91b305940af88d901e21e6421c83a710da154443248d982ca05843ca8439074e20942a8881c8c3313c417585ed09de057c0b088cf0ef620a430a8619044e28c2467c0f1093621c23d9c15f02c2058c3d980f10f55224e3248249088e224c2ed48c982ca057c0aa816102c621543ce88df101a1ef446e86470936092422385db0ea21d4c3fd843911b6) (ReplayFast.packedGroup 6 0x39405f816502be05540b082eb09e21864030877d0f9e1e5c15b82251192092403b84d507620e9c42b884f0aa21554236807d1072206415d81e305321bfa03bc0e50c3208944648447056e057c0b080610f9e124c0b28797017e055403b807d09661c8c27087730c6a0b441494077856e039430c82251192111c0af816100c21f3c2498155026613840bd81650f2e1054427831f0aa620e40f1807701290c7e0af8061056e039430c82251192111c0b087cf0926055409984e102ca0c7c3cb4415856e039430c82251192111c0af816100c21f3c2498155026613840b287970aa20c7e3f7829382f6025a099c0e5044a23240af80610efa13ac17284af08be12c4429884f0aa2215c099831f052613dc2df84fe852718ec149431f82be0c7c1c9884b0a062832149c4f509d60bac278842f086e15ec04f860d056a0f52099c06102be0394258884f0aa2140403087ef02be215c0b2879708721ce409e8132844b0adc0af80610efa03940b084b90526089425784b310a6141403e42b782be01843be816105d613c4322864700fa216c20a85688527057c03081610f9e1df4072861909ea0bbc220843d088a2144429884b0a0a01f421887ef0b72153c2b288b70b7a164c41e884310320a4c0538241056e19922dcc4310fde057c42b84b902ca1e5c2808097027a1ce40a0443189f20bcc21844b982be05943cb84f905e60ec41d78857109610c6288856e844b03940af816100c21f3c24981650f2e055427c82f309c205ec11288570ade23142888831109607ac25c422582be01840b2879703de04ce0af8165012e1e5a030c16502c203940798793044a203c1d881ef02be018403e8645026612d430c80bf09ea0bbc0aa82eb09e218d43b887730ff60504280849509de20642488723088e23242188564892b0bac278873e886315fc3b686a70ee605540b084910c461c8c14984410fea165c404422582be0584030807d0c8a04cc0b280e501e61de425a8619017e13e417981630ade140428a86351032182c3b787730eea124451c8cc9044a232446282b98a220102112c16502c21e4c0aa8249088e1774391861d074e0eb440381e30aaa1fc2030c13302ca058407280f30f261de425a80bf09ea0bbc0af815500c2203c2a985510a2a1fc44038087057220640f18073074e24ac49986470c76333c498851b125a23242e985d5110101860b080e501e61de430c80bf09ea13ac177815f05ca058c0308225119212ec28287fd01ba02e44be863b092908960b2816101e61e4c3f88073076207bc32584b50c32055422382b902f1018609980e502ca058407987930762192c3bc84b50c3205542ab880700ea0ae411288c9097614143fe880b017210f40304225888e089215cc1610ef20bac2788491091a204c40482b583da15a2112c16502c21e4c1d881ef0c9605540bcc4e102f60252099c16502c2039407987930ef218640af82d1057a04cc09782b9056a01f43f887fd0aa612ec40788c90762040a072c15f02c205e442a80e511b608941f3c2bd057201f42a98896844b05840bc880d02be21543c380e511b6145444d82990936058c3de822511ba111c12483e702ca1e7405f8155086201f425f86350ee61dd439183ad074e078c298c8d10aaa225a218c1650f3a057c42a81550aa6154444b88d103c612f41d383e4826f12fc43140e582c605e43de822511ba111c12483e702c220340b2879d02be21540aa82eb09e207bc1d8825b113615a40728093023e08f2072c78702be21540b082bd082a01f2049c137076207bc1f282dd024204f44458093025a039209bc1ef026d096e0f782490532096c09bc137026a0b7409e809284b70a6424d83b103de111c12483e509c204cc0bd8092844b0f9c0bc878702c61ef40b0880d02ca1e740af8855017e13d4177815505d613c42988225048a08ec120887b115a228c46284bb11b601f41d884bf086215a428d825b11361694465849b088a1f1a218c1630f7a0584406815f10aa05542bf85970b2a235444d849708821cb21f3c1790f0e057c42a80bf02c20bac2788647123e10c444d422582f2184c298822502c61ef40b0880d02be215405f84f505de055416e8cd9011e222c35383e70c0221ec12388d50b72159428081868c0305e43098531044a05943ce80bf118a18041d888da8c271e1c0af885502c20af415a807d097622b2298c16102f220340af885505d613c41488299114614c444d460182c61ef40b0880d02ca1e740af885509ea055416e8cd911161a9c2f788cb04b616e446a8497088202a41f2813101c917be09e84b88b7315fc2c9889b0936188a112c1650f3a07ac0f7887b118a236a0bcc0bf02ca057c0aa81610f660894078828d0efe1e640bc84d309ba135c220843d088a111c434886b10be21bc156850500fa14dc29c83ad03d607bc41984fd10d914e627a815f048a090441988410b2e096a29bc4f505de057c3ba87670c6e169428d857f0b2614da282c4f509d60bbc17285b9092b22fc28d42ad82be1dfc0b082ad0566211c25d807c82f3057c11280f102ca1e643bf828d0f6602fc0aa816102f220cc0f58245092a01f429c886d0c960ec42f782ad108e12ec4378505012e19c41f380308bdf09140f585db85ba16ee09e80968a7305940af879902aa15442a98865010e20ec1d38321055e))) (q (ReplayFast.packedGroup 6 0x45402f80f10f320a34030852f02c20eac1d8865308da14fc2a18437024617a202fc11500c20bbc0b2815f02aa058417281630f0e21543de879d023e038404884150c92111c09287a300ee01f415e84bf0126236c02f88d10aaa225c11381e300e616b40a1862f0282073c0b7823080bf055408a815f10aa05943ce81630f7a024420a8649088e038408f816100c204943c387a300ee01f415e809311b612fc02f852f074e01d432b81e71112150421b849b0e461d94313412582c61ef40488415088e1924070811f02ca1e740af88550f0e04540aa816105d613c409288db04b6024c46f82bd08860566301807c824b057c42a811502c20f9c04884150c92038402f811f02ca0184297815502c204941d682670ece01bc29f84370936189a092c1630f7a024420a84470c92017c08f81650f3a057c42a811500c214bc0aa816103ce078c4448897024a150c2a98437119a01f424d8627075612fc3c7409181c2017c08f81650f3a058c08a80610a5e13d417781550c26056448e85650a02024446d865f0571056608a861301c2017c08f81650f3a058c3de815f10aa1e1c030852f02aa05843d1807700fa19140ac88db03de024c1d684d708821d9c46a86270b26237a0acc78708bd038602f811f02c61ef4030852f05b609241208415114603842ca8597086e2354054815881c3058c3de8249082a08ec0a0878709ea16da02fc1630f7a1e1c27a857f00be08ec12481410b6e105202fc57f02c61ef407081650f3a14c444481e7023e058c3de811502aa08dc26e84d7088e017c20a82830c260b7211bc2eb09e215fc28a88df088605943ce85311112058c3de8787022a13d40af8161046e232c2b48499092e194c46a830d196e0fda2b4c1630f7a047c0f445158a2a10542c088d50ad205943ce85311112079c2bf811f00c214bc27a84f108020c340db88cb0bde1aea28ac57f02ca1e74298888903ce145446d8647023e058c3de811509ea0bbc0aa85650c26197c288887b119609142f782dc8ad30594298816100dd14c62bf81650f3a13d41778125086e099c0f581ef10f6236c32f84150b06059c4514267824a10dc0b2879d02be2154030851511b6150c46683ab04ce198c04a807300ea14c2133c125086e058c3de82ef05d61a5c13382151145145632381650f3a058c3de815f10aa0454030852f09ea0bbc0aa825b076210542b28501056f168c148c5bb0e71049608f81630f7a01842a0854511b6233424c82910d2e0494070c0e1014e228a148c1650f3a0ec40f780610a5e0ada08fc11500c20b5416b82950522047c14c88891146237c2a088db02ca1e741d881630f7a018429784f5012e08f409e8441088e1ce446a84150ad6140445b44fd8c4e0eac3c7409183de0ec404844ef8a7e230225cc3ab0bca17ec1af44af82be045403087a3092a02bc07986190b26214405484b8815f045424a861900c21e8c2bf852f02be05843bc807700fa12bc2c9859510121fd405784b992be11a4112894a895f057c0b087cf057a12d440c88c1092212bc30f449580c21e8c2bf81150a5e057c0b080f501ee1ddc03b807d0bfe12cc15984950fc20a3c0ae84af8f821d6a24ac15f02c605843d285930b2a1f5c3e580af12bd08360af8161022a01843d1877b00ee01f43ed82b10f6615fc0aa8263118609c42c9859510421fe412080af19b232ac106446d82be058441280f110d9117e113843989ea0bbc2a7856d00c101de27582e500ed105608a841511b910de08a815f02c220ba218c4f505de0bac27880a9014e08541fd88a0882b057c0b08750828304540af8161115a210c07987fc822b057c0b0811500c205040b2816106f207240374333809a19320d3c1bd034d0c7e0f78566856f1fec2b342b583de0ec43344293888e1b4a112c04906de0d620a0c985001e24e2030c15f02c20454030898f01ca149c4c1413382ca0584024806681cb05940b086c681c30bbc1758214817f02fc2fc85f310e502fe42e885480ef089c27b406189ea0bbc0b2815f02aa058417584f102c602fc072806101ee03d43d2879100ee1f7432581ef07620384099807d092a0acc27786350fc21db43b88cc309220a3c35387fb0b96188c0a084470afe14042b287de8267039403080f701ea03840b0815f00ee1f740b0815f0eee0bac2788133092212343f082b50fad04ce099816102ca057c3c883b103de192c0aa85a6826705840af877702c61e9421e84470fb214143ef40e182c2039403080f501ee057c3bb82eb09e204cc14782890fc21f2c07085688267018407280f701ea057c0b084b300fa12c43ea85570f920abc0b187a50eee12bc3ec85050fbe09240b2879100ee1f741d881ef0c9605542ed407781ca018407a80f702be058403b84b3096201f42a887d480ef039403080f701ea04cc03b815f02c21ddc27c82f30ade14543f0828f0922191c280816502c602fc0aa87230bce1d9435685fd0c4608943e8833306060a4c3ef88c500810a4e2bf815f02c213d4278858108021f5a112c15f02c213e4179856f0a0205943c8843109fa1f7c3e281eb006104ce0af816302c21e9422284470fa210c43ef407780c2057c07280f701ea05843bb85150fc20a3c32381650f22058c3d280bf02aa13541d383af0faa1f442a88555086201f43e487df0566078c12486fe80c3) (q (ReplayFast.packedGroup 6 0x5943cb81eb10b2018429784f505de1594047809702be05943cb82ef09ea1594047850102c61ebc0f584f10ce204f406885fd0e72091c2b5885110ae1444425844500b5023e1d883af10ae1444425407580be0454030808f015e01d405f861902ca05843c987e503d6091417784f50aca1404297856d0172203a05fc2ef09ea017c05785650a020454030815f02c203dc3e280bf0ada1f7205fc15f02c6058408a805f01ee1e940b2879103d60914030852f017334042d14075822a017c04782ef09ea02bc2b2850100c214bc03a80bf02ca05843c980b9101d02fe17784f500be02bc2b28501022a0184297816502be058407b87910fba02e60f7809387620ada047c15f02c2232407b87de80eb017c27a82ef02c201d440880af0cbd01d602f811509ea0bbc0af816101ee1f7c24a865e80e7089c2a7405f80c2017c03a8072810f04b409a887f01cd01d60b081650f2a079c0e487ea80e7057c0b0805f0fb6058c3d581650f2a203408a8087017204b403980750fe620742ab808f05aa0a243fc8093082a111c073816100be02e40af87db02ca1e5403987f300ea20742ab880d022a01f4070813505620b62047c15f02c2045402f808701721f6c0b2879500e61fcc03a881d0aae01f432280e1026a04b440682b102c61eac27a82ef02aa02fc20a811f0796023c66180d10c6e039c2d284410a36164c41040e182c2017c0af87db017204540968087101a0ac40b187ab0ef6055417584f10bda098c221807700fa19141068415017f111c12481008177034407340b9810e03840b0805f101a04540af87db0562058c3d581650f2a1dec0aa82eb09e202e42f68263088601dc03e8645041a02fa05cc08701c2058402f880d02be1f6c15881650f2a018427a82ef02aa025409e80bb0172105428d811f02161e8c3fc891f05120b7205cc16102ca017c3ca80e102be1f6c0b187ab05de0b9408180b7017208cc3ff40bb82c2059402f879501c202543368cc3027a20340af87db0562058c3d581150b4a048420a8103017202ec09887ff104618dc2e1807c8243021c0b0805f101a057c3ed82b10ef6055408f812305ba0a243fc81210125048e0b0805f0ef604540af864502b2247a08fc16302c2017c3d5877b047609043ff87f90976024a043c0e102c2017c406811502be1f6c15881650f2a047c2688087024601f409280950cda04dc661882c826f047c043816100be203421b828f0c8e057c3ed82b102c61eac030852f09ea0bbc0aa866f027a1a9c16e815d049215fc28d8414824b017c0b0815f0fb605943ca8075103a01cc3f98115024601f408f808701c22034030852f0aaa04dc3b5846c824705840af805f0fb605943ca8125103a048c03985570fe5048e02f8161086e047c0af84d1101a0a3c32380e10fb60ac40b187ab02ca1e543bd8155024504960b0805f086e047c0af84d1101a0a3c32380e10fb60ac40b187ab02ca1e543bd815500ea048e0a187ff097602fe20a82490cad021e21b815f02c2017c3ed81650f2a20343bd811509d60b942f682730be6185405f807d103a13dc03a8227125a27140ec8086823f058402f880d086e0a3c32380e102be1f6c15881630f5605943ca877b022a055408f85f300fa02fc40e8075097a050c14987ff0976105205fc5ed09d60b940af8161022a10dc02f880d0be601f427b85a50ef602fc46381218b6a13fa08fc16100be2034147864701c2057c3ed82b102c61eac3bd811500c214bc27a82ef02aa18943ad87650ece330c1d6823b049209043ff84150ff212ec03e84bf0c6e1c8c2d2844108c2146a070c16100be20340af87db0562058c3d581650f2a1dec08a80610a5e13d40aa84df09b20eac1d883a70ca611b440e85430a7e10dc3f680bf0c4a1d9c1d68245047609243f387ff082a144c0be40bf822a057c0b085f30123154403e405f822a0184297815f00be1ecc07880bf01c20244167826b055a1054223811f086e233c084876101a20294074411f822a017c3d980f1017e038404882ad082a111c0af8161056601f4157883b04d205943cc828d00c214bc0aa855308da0ec408f85e90a8a218424c81210e7204f43838723012a0d7c1c1855710c904860b2815f0f320ec418f411f876206cc2dd86ba81c305940af811500be03c403081610c96191c23688710a7e150403740bf82ca057c08a805f01e21e640f181ef107611b42a9816502be045402f80f10f3207bc236806102c2079c2f48541086e182c05f812b139609b44f1409182be045402f80f10efe0a343d9815502c20bac278809109a6135c21e8441088e11144358869082a217c282853900fa0eb429b85ed1186164c221409182be045402f80f10efe1ecc030852f02c2024411d82490482211c20a8841097601f40498437119e230c08487650eb6330c07084b710d616f421c82e108d903860b2815f022a017c078879902aa1c8c1d8863708da169421c409389ea0bac278810b0b2a22bc2214091822a017c14687b302aa16b41d68cd905ba18b43fd87671116024404980e107ca048407440e1822a017c078815f02ca1e6414680610a5e13442b3846d01c210dc31280bf0aa2154c190886481c3057c08a805f01e20a34030852f02c215040db85e88127055402f828d19b202442d6866302ca057c08a80f1012a1e62048c16502be) (ReplayFast.packedGroup 6 0x632047c3df010f1c1403ec4090d3901de006803b013a01d612c80ec80e70ed418840618916138c244405f88260c6a02dc255042900b60e481688057057c0b080610a5e045402f802b01ea03dc039807d00ea00b426884d509621f5402d87e1051e18943b187fb02c205940af87910aa20c7c3ee405b82be058408a807300fa017c01580f701ea1ddc30182eb09e2016a03ac15f02c203d407b877705d613c42f682d300b701dc221402d82be058408a807300fa016c02f802b01ea058c07b87a5088e05943c8864900c214bc0aa8075059a0abc3e48087005a1f8431287650e460ec42a987dc805b018402d8649022a017c01580f501ee057c0b181610f4a111c03a82cd00e601f4043802d0cb609a416881650f2214bc0aa81b3011e17a2043c15f02c21ddc17584f1092212343f087d70c0607b4221407582be058408a805b00be00ac07a816301ee1e9422381650f221924030852f00ea1cec04385e90516079c01684d90922123c3f087d30a7e159c3ee402d8ece14bc0af815502c21384312802d0fc1021e0b0816502be1e440aa808709c20eac1d887d30a861f72043c15f02c2024203ac05b022a017c01580f502be058c0b080f70f4a09240b287910c9201840aa80870bd201d4048c491091e1f842a287d280eb04540b0815f00be00ac07b815500b6192407a81650f22058c3d28249010e17a422380610a5e01d43f0808f8a820ad43ee40878516079c1d6407580b6045402f802b01ea057c0b1816101ee1e94124844702ca1e4432480610a5e05541478625075a1d940f781e70e461f742f483ab0a861f4a039c05b022a017c01580f502be058c0b080f70f4a092422381650f221924030852f02aa17fc25982b300e61f84248828f0c4a1d943b38723075a0eac1d881e70fa61f742a185e880e700ac159805f096617fc02d811501ea057c0b1816101ee1e9412481650f221924030815500e6123c3e9853f0a8a1f742f481ef05161bfa039c061022a017c01580f501ee00b415984b30bfe016c0af816302c21e9412484470c920bbc0aa82e50b9613846618cff0c6e16942d487cd01ce02dc119402d82c205940af879107560ec43e9853f0fb900ae02f815f02c20454030802b0f4601cc079877d00ee01f425981650f2e124c02d8619088e19242978155005a12e4234846505ee2892016c05f022a01cc079815f02c2018401587a30efa01dc03e84b30926016c30c8249088e192442680750a8617a414a81e9014e20f401684ff0b22214203ac15f02ca1e5c0aa88570fde0ec42d3407382be058408a806100561e8c3bc807700fa017c3e784b502ca1e4c2bf805b0c32092422386490a5e055403a808f101e01cc16b81e70fd2150c2a0880509fa2062039c16102aa18640b2879302be1f3c25a808f101e0af404383ab00e613bc402408f83de0ec4043407582c20454030802b0f46017c30c8491091a117440c88090b321fd4055895e8057018408a805f011e00ac0798161091e2014246880902ca1e4c03a880f076207bc02d86190492111c2978091025a039c1c28686812305940b08793076207bc27a84f1012a04f439c85a30a0610041868802811f05940b0805f022a00ac079879300ea203c1d881ef096a016c30c8249088e19240aa808680eb058402f8115005603cc25a805b0c32111c324806102aa024c04787e500ea1384391817b0eca025c04887e8812f024c0b0852f0a82206433081670fe902460b281610f26079c04b407580be045401580f302c205943c9805b0c320924324806102be0eac1d38805100e150c3f4855103ce01f415e807500e5023e030811500be03cc049816502c21e4c25a805b0c320924223864902be055404783ab074e2014403853f103202bc2f88090815f03cc0b081650f26055430c84b50126023c1d588050a7e20642a187ed03d614bc0398625025e02ec3b0409382c2124424788190a7e2012047c1eb010f021c0bc407382ca05843c9852f02aa13641d588050a8614fc3f68819075a1d9c312402b82be05943cb811500c2058403987ef03ce078c2f488390a8621341d58553005501ce02f815f02c21f3c24981650f2e016c08a861904921924030852f02aa01cc03e807500560eac1d883a7109a215c42785430a7e15542f4881910720a5431282bb0e8900ae08a805f02be058403e807509661f3c249805b0c32111c32480610a5e13d427582ef02aa0bac27882e502c61c8c3b281091032110c457860f0af610c401580b7046610cc05e407585d613c42f68443118101ce02f815f02c21f3c249805b022a1864223864900e6057c0b2879702aa1e9c2d3407382be017c030852f09aa12c4427855110ae057c0b2879705220c7a02dc05f022a018429784f505de05940af807501e603d43cb885900b601cc2b2865f0a02215c3f7809280e7017c08a807501e6057c07a88590efa124c030852f02c215fc3d18077095e01f440c84b311820a64313875b198601cc168863480e715fc03a811500be03d4079815f10b212bc40c82990926018429786270eca016c0af877d02ca1e5c27a82ef0bde212c28b807280b7017c08a807501e6057c07a88590efa058c3d7849300c214bc0b0883100b615fc3d18077095e01f440c88c10532189c3b080d1048e21442cb883d014e257a02dc11500be01d407a815f01e6))))) (q (q (q (ReplayFast.packedGroup 6 0x6940018419000e10fc04d852b0a52118455e409b800e049c0e4809a846711b40018007160a254c295852903da08ca0d2c419034a059407a4127800e257c03282910392049a0d2c003000e0a2c191832706b60d5c21381a485170e1c1c8806506d611c41ac423388da2af415f8aee82bb24ec25d40b1830600b2036c46d0016001c007806d0706072401680890972133c139822709760f9c058815d042a00d440a40b18a562cea036c28b081e002c27f85770ae2003c058806d07260c0c0aa80ef00c211b4077827108ce08cc007852b0a520b7655e82bf929612ea119c00f000e254c16e875908c501b600584ff0ae215dc236800312be2c2458284bb07be10640448ac900da081c1198af4851702c400782bf01de002c00180070516003c003852b0a5225b43ac8abc857f002c27f85710aee11b4001895f167e2cf425d83df01121064594820700da08cc59b40b1801e002c27f85770ae211b4181800305761064058809d02aa2a7c0368061057d02c623682bb096e01b6003875f0392026c112836f016201b225ec00302fe2ac2231c03311a90afe04e8a9912720afc23184bb07be00cc67a8a968977001c0de864e8973002c4d944b7896e003c294835e896f003c549413785ca13c41758281026d12d61048134896714ac59b44b1961e08845bd44af957e028454b44ab813a2a7a250ca150eb22fd224dc9ab0eb22dea24cc70b0e2631cc32181750e421caa24bc9230eb112562008494816b0f7c05a44958006001c49d81ec892710341348736892305fc554448f89161236001817f8dbe05fa245c00f155104860ea812088db11b41ff800f0a4e10ca244c94103d910ce0018007127a07b205cc39303da0c9c27f82e505e613ac27a80b903be10cc2df8560890b177c2cf428b872607b419384ff051613ac27a882a824f049c036446d801e001c224839488c3252c3ac445f837605b222ec5df0b8902560cb833f012a0a1a22bc19710e90b1e20183a883e319dc1014095812a147a0bfc29d0eba062413c817f02d607c4163883700950066380818b0031112e43e817488931d640dd827281a7084c0b6408b81a6022a1bac5a10b36095c29d4171839605c40b541d98d8617d42c440d38006034a08cc1ad04be0812069c39f03b20ea40698118821b003c557408b821a022a148c375052111161f58abe888311fc11242d985b2081203bc077007910fe213839d064d10f60078aee887711fc1ac4439843a2e62218c52717850e5629284308667000c0038394821b000c19981d9073e043408c4437873e0212202c1a904be1012218c527157902d62068221016a142220cc419067a0c9220ac2c703bd0fde096870d07810e56347839501720fda200c003000e1b7c0f643ff8006001c07281ec87fb09b416a42c3839a03f2045c003000e0e7c19983a903b2022c16188bc87ef1cc41ad43e984a215921f3ca87013e2afa1f2ca85013e2aaa1e5ca87013a2a5a1d7c0ef01450eb655580a115290af607782bc839f031c07b82048347068c0e743ab95d6027c54543a795d6028454c4385865a0a621c1caf7013e2a3a1b1caf701422a6a1afca99013a2a2a190c3df11290c7e0078a988627003c57842f7801e2a5a14fc365053d0bd61ef87e285e30a6444687e285c3102c1ef869d0531050610e86a50d96050216dc3e105b50b761f083df160107e60fc856e8283001c0a042db87be2b1216cc0ff0c621b2a12cc20904b10abe00382af06b50b5e0078ac485ab073467942d3801e2b42166c47f06b50ade15b812d059907a6003836d03d22242168c26d10010b3e22d8ca280cf026403342cd945601e2165c1830e850afe548809d15390af605b8c9483671be438981b285772a6c04e8a8e857331dc382407580ea00f2076c0ed00710abe001800701320abc2628082855f000c00382ae856f102c18e42b587be0f8457242b1881632f43f142af81320ab60428083029f0b2c0a7429988160c6a14ac1d5030103b6076845700790a4e22483f880d7019c03584ab19c10a461bd8064851f108c192428d880605ea145c35b06ae130424f8484850f000c19f803e82a7054c54082838a56298a139c1610d5509ae261848483d3128403641e783ce14940f4426999320efa133c43f00d9026e1ba809b00d5098e3df850882730d8c09c425b802a1a4212cc26d0405093e31d8606849300540bf424794c214ac53a4245898a053211bc24f01d908ce232826d1945083629980c483db0e4c1ad873106ad07ae24e84a306b107a62968a6483cf29ec2938a62836f01241c4836306ad06ce18e837f07d20d6a047c32d011d063623c83a505ea0d6a0bec5cf017905ee00b833f064905e665a80c482bb10b40acc021064905561ff84ed07f905060a0820482a714a42968a668287050c294852314f5050e5408525150505060bb825f039606b209ec27108ce326a09cc36d00c904de242802a826b09c42338ca282630e4c33f412f808a0a1a092c2fb0895048e16082be8243054c3ab411f8e660d5a08ac02b05e1043e0ad866680e70ecc039410b86ce22a2084c0170d5d040e0de86508203027c44c40f580921ee2073c13903b5038602686be81a3057c08740bf8aee27d205ec5770c7102ee010843a8173013c43b40af8dbe1da204bc2fb0625025612e84e8812712a42794091803e) (q (ReplayFast.packedGroup 6 0x68207ecc7718e60c6407e8172834b0d6c302855882830f7c35040b5834a02d455d81410a5a2b820a0c1a5000607540d280b5157605042938ae28283069405a8abb05022b9c37886cb193e05040bcc4af078105060d280cd00160f7c6678ae4816b069420040b1834a001c00780b5159a02c4567828115b212ac29685250d4a2adc0bc8aa3049a2b52058c00f034a02d4566800705022b6425586a502822adc0588ad3065a23fc22d835b0736291c364848d154502c600780b5034a2b341408141156e149c25586a5016e033415f839115460f7c1588ad506fe02c20a0c00f016a05020bcc22302ea060c43a4141800e25043ac40b5801e03340a081ff08160a0425586a50d961d1c13a846302f22b1c1c280b50dea1c3c1214275800614b40cf849082f305e4296819f15da02bc55441ff8282003c06681a515c212e457382210a4a2b8c1f381c904f22a9a0a0c00f019a07fc205828102820cb41c282e111fe12ac37a845b0d961d1c3878463044a090c293843d1601090e56382971589050614081ff001e02dc25586a50d9605040bc8527033e12241108201040e090c0448afa848707fc05b800f050212ac35286cb028205e40cf84890442080410382bf097d067e10e8177033e08120bcc0b71582046415f8aa0828307fc05b82bd001e0a0425587470d96102c06685ed0336050424482210e6e16cc2d8820105660a2412182750db21b5c44586d1041e0bd42e9870b01d303a40bc41ff801e069400381ff0a4e099c57143918016333c56b42999902195408c40f797c214945f240c78816088418384ab11fe0a6436586f50e6e19f407b80c685f320d4185428189720332134c5a10b36081c2e782010f7e16c20f4c99b0eb1056e0168c4c819b07a40668269001e0ffa0abc157077e1c2c3898c730c86056c3954269819a09ac00780cd04d212ac35286cb0232123455a4269834a12dc066c00f019a14ac29184ba819b033429581e9001e148c14040cd8a5603320eac17f154d033600781a5000607fc06684ab0d4a1b2c1c88119843a1b82066c1a5001e07fc00180070a4612ac0a080cd0d96075408c829483ff001c2248aba82b7081c0ff844a82af10241348c828233085c08c40c182ae056c06040b18162072c17c40b1816205ca244c489156512fe38e8aac85030a0415d44bb956e0b5e16b8ad489130afc57f42d7928212ea140c3cb050212ec04e893684d7003c56d41e989120b5c07783bd001e14b42938af5160a08940e4875f03d209aa247c409091d12de0078ae8895f116c112448985ae12240078ac889130b5c00784888957197464f8299060e1f8a244c00712be1d6216bc52b05ae03bc291800f156e0a0456a42d7891a14ac16b8523001e03360668aa085af14ac244846704e232a416b80ef0a46003c00584ab044e2b1a255c00b044e0a0458142d78a56118c16b83df026a081c104816d0a46072456144898912003c0d2852b157512662b885df0b3512260078489034a148c571443988722cca244c52f001e069424444958a56148c5f24281800e12ec0de82808913251c25d8ae2886f065c016440f881e31242968bea881f14ac2948be08803001c4a3875886c714a44fb80e714e106961de836300da0a1c0d243af801e2af2133c22506de07241338088874f003c55b43838a5a14a45944363801e01b455b8003000e14b42448ace866701b40d2c46d001e2b52090c56d0a3901b6007806c81fb060c3a740b983b21a62036c333016e0ebc236812100da06941b1406d80da0e0c1998221066602dc0b78121074e05bc05b812108da002c0018007017203f45fc83e7811200b41d5c2070306322207ec26d0a5a03f40e581cd086e29da1d3c00b0006001c257852d01720e9a1c1c333016e0484001840f070605fc5d043838242000c296817f16e501b6090806d15f10cce236812107060a1c09083e708020ccc1d5440182420f9420083ab8a5a0eaa247c2690de111c6110840d0f3d10f60058cce87ff12ac54942c384da0b0a16ec6290b41048616e83ff024110ce581895b0975103e0058003000e100405c42dd801e0b740908433066705bc00584ff066614ac20742c3843e0b0a207c003000e07b41c982e505e6257c1ad81df0c0a158216ec00f092a048616e812100da11b420782870879103e247800f15e60e1c1ef800b157a2bc42958ccf15e90b76090806d000e1124296852905ba003c0058ac715920e1c66782da85bb14b4294800f016e002c5508ac715920afc6678ac1016a2b12090c00f024201b4236840f15e62bbc16e821f06be11b457786f10d8a31cc0588174881f0484036840f08c7001c2244461850e0aea207c52d0a52002c1e58ac71592087c6678ac509320c82090c00f024106063218659000609b41028203042e081c0c0816d039606bc0d041218006124423681210a5a0a1c001839182fe2a82090caaf15de323c003895302410e1e20683bf06d7087424c4287800e12ec0de827282bb09c40e38c99190503360ae8aae812b02540bd8197019a0a1a15fc0030e950a2e241802a85030b941758281035501b6007806c849b06f4126407f897606f417582ef00fd08ce1198bed0a522ff2119c52b0a5a316a0d2c94d097503fe09680fe824f026c1a98c04813714ac2968c6280db002c27f857700da02dc00180a30466) (ReplayFast.packedGroup 6 0x3a6024801b01ce03bc05b83bd027a03a41fe815b086a08d45f4840d05ce0534122839706b5056e09880b081d32984074852714e504f617f8c788163039c17f801b0162013c63c40b181622dbc2958b9e8163091c1fe80b117d5039e00d80e705fe0154290413583a2012a073c05501ce07a2074c07f14a9039e10e80ae818b087455440c18c52181a057c1bb015d02c6291807f17c902be02a8405111d01fe10e83e6806302bc018807f08ae1404030819702d6081c06080b7096202c4100407f80621404007806108ae01fc554852d1541030613680c080ff0bfc113807e8183080c058c4ab0d9501fe17f84570a0200c40308197136605ac103807f07be2de42958bba80ff1f8c09a871305a22df2030c00f0816087425586a50d9605dc0ba820504020784130823f030e1ab4354888b1956083c17a82e10e160cac0744031815e00c2019c18f049100c603f80b7046a00c400780b102e200cc2068221027a018417e8ccf15690186110840d027a0bf40308ccf0212062c335406185fa333c110840d027a003c030826d15910186110801b034a124a019c00f016e08d455982fd001e08740608ac704da333c07783bd00660184456846708ca31a2060c21d001e006c0d280e681630ef405b8435046a2b9c20682210f0604f46678ae8806301fc28080b107be056c00781ad03b610341108493077e0994130826d0e161c4c65a8c730e82190c06280c1040209040188aa083b70f7c0ed822f0e26190c121821d175214b45bd4243840a09b4563422f87be0a341df41db9566039e10e8ac704da08143658c9f01cd06b61ef81d5035a103411083bf0e26190c100820708bd00c62d985b10d8205d432281e1082200c20d6c19b035a0c84389864308be081c100821d008e126a0d6c19b0359075602a8448835b011c250415b81620f7c03f817102b6124c136838716dd056e5f481970a4e056a0b8c047089102c603f801b016206040d681d503b605c45d341db844210341b5866b17e60f9c2938c5e83ab31942968c06835b003c05b8235160e2ac4110801b070e0696184830705fa19fc19f801706a222ca0c0c2fd016b005c01440b180fe313c5cd822107ce065c62588750a4e2f9a03fc0af030201fc00780b50d0a02c410e8aa68163119405886290a4a2b8a058c49901620f641038784816b060408d80b482e314b45bc40b580fe02d42928197005a2e6205ac21d030201fc05a852506421c2c3898c730c860804102820704be09b40b8808917c905c64d9800902e206b20c0c181034a071e011817e834b060403f800f0a5206940c58ab4834b0a34335418b843a1c2c3898c730c861b820c0c07f001e14a457440b5832e21d42968be680ff02d408d80b5026201fc0cb8179805a05062938c4280ff26cc004807e82630bfc4d940d18c22162a05ac0b501a204260078af481a30bfc113813101a1039e1c983c1077e116c20186b506b5034662883df01a202bc5cf40d181a2097c1368beb00aa14f2068c21d140e081436581b700921bb464f83c108b60d641ad835d06da0e5c18580650652178c38d40b582f202d42b8881b0ae203bc1de806108ce27dc084840f09fe039c0688363025a1dfa084c5df0ae209c405b8b95043a04f410284030d9617242e28c9f0c7e071c11783d90496121205ac181021205040118271038e02d43898643040a085c0ed82950505042608483df174e0874146813c821309c40e380b50e26190c102821d0212295a0c0cc4507be04d41048ae082f30bfc1138131015e09c421b8179056a071a0bcc0b70e26190c1028523087105061f083df15e102d6138846707ed02c62b8859c8037003c05a801b01620d7c296852508c20f2a07ec6290a9902d600780b4819b15b428c40b58162006c23183cb01c2149c15d401b801e02d400d80070892149c55b40b5801e033405a801b0a5a2b3a070c00704cd0336007801b000e099c56a40b580360e9c00d800f05ad0246469881f01e2219a00dc00f003501fe2248be0803702d40a0840902f201fc048866b0e1631dc1c080cd001614b45508a450036333c0c581a4812305e40a08091030202d203fc179016a0504204809103021494335870b18ee0e04066800b00fe333c00380e107be03f4556824d15f501fe066843d00fe02bc5574181819a002c554818115da03f41ef8ccf15e10606001894b003103860018ab1149203840734179816a07540a0c091019a060400581410a5a05e20c0c091019a002c0a08525136610ca0a0c00b13662bca048c0cd0016333c04840fd865a021a048c243016a03f42048463012206940c0832d028212f20c0cafd155a0f7c1df81810e2506962048ac515820f7c19686a08123090c05a80fd08121694231800304ea149c0d282bf0032062c04882eb0f15069600584ff019a001c5588aaf07be15b40d2827986fe035a13ac003154224f400c4243816a03f40eac463019a002c0ea815707be333c56241ff8dea1be464081f18caa1c7a0abc40902ad075624786f1060e0ae436240fd819a10f40668463001603f4293817993662b1a07ec0cd016a118c07e800b000e26cc5838aff16060f7c19681790e161c2463b86eb05f20c6207ec00b000626cc56380fd1566256c00c40fd84da002c4d980070a4e2c0c27f856d034a0dfc1cd8a4b039a03f435886c503e2))) (q (ReplayFast.packedGroup 6 0x74402481b5139e02ce0d682728153001405d89d3013e1b7c059899480ab0bac172805300aa09f2002c2ef000a027c0b1815f033e0b9400980db084a1b7c11840a78af628f200fc3670621002e0b2816119950016002801f143e13d4177816502c20bac27883fb042a2534104800b0d8e02a2005c005014e037400589a1013a02ce0b2815f02c6004c0cf80db0072085c20181ec8017227c0788136800b002c002800301ba26cc07281e080170374059800b013a0442059c0dd02be058c06c822d042e036c20180f30166029c0f4893a81e7057c0b18113013a04bc10c801301e504be09789b301b903ce06d80d90806085c079412f803e0bec4f8800f12ad044e00f80dd026e255c097800f13e103c60bf89b281bb029c18b86df01b9007e053831709ea13ac0af816301e2027400f8113000a089a089c0f10ae2027408981e1043216340eb411381e20274107815f02c6027406c80db0806085c08980f2825f0bec4d94111936604da078c137014e0c5c27a84eb02be058c21e80f1003f007c45240f1826e04c407281d081bb13d427582ef02be0b940b1842f04620372053c0f1022202740538685026d03c6088809d040a006c05380f113cd04460af8163033e044417f812f014e08140af8163042e004c06d840301e6333c09b401f89ea13ac177815f05ca058c2178231003e036a088c1b1042e04420d8c15f02c6067a088c111025e08140af81630362100c00980da836327dc27584f101e6261c24184650b8200aa097c11109ea13ac0af81630002086406d842f022700244d94111814e008437b8685043103ce0af81610222175c08940f18d1204da053c205014e251c07886df113903c60b28163003619d44a140a7814e03c410481b1140103c604e820509ea13ac0af84f902c603c4500802101b2036c10b840304021b2c64f83c308b604ba078c09d02be05841f180b300020444089825f059d02ce0af816301b21a2c06d40a785d60bbc10a84f109ea0fec102816102c6029c4c8820907c61fdc05287b6814f13c427a83fb040a05940af816105d60b940b180f30412280410d80a701661ec407886c704fa1eea10dc20909e213d41fd816102c6086c05587a8843713c427a83fb07c21b544f840f385d60bbc10a84f109ea0fec0b2816301e60f841f189f10cea2802079c15f02c21fdc41f80f301e2328a102c20513f102a64c5816105d60b940b189bd04fa09b43da88a101521fd210cc13700a20782102c20502c6059433a41e1826e057c0b082eb05ca078413f8053022104de2758136841f004c0af8163033e036c10b822d080610b44d089f903d305940b181e9007108164a6800f13d107b60b2816303d3060c422803683cb027408941e383ca078c29381c9141d079629681e39372072429289c083b7027c0ed41e189d60bac27882e504fe120401541d189d60bac27882e503a1076e27582eb09e20b9404e81d0835f06bc27584f10af6120c0d241af89d613c424381ae83af13ac0af816109e2044c088827b0901074613e828a82ff007c27a84eb02be058c17e800b060205fc06d822d085d073e0dd81ac837f13e427881bf06f906e62bb824e835b07240dc800f035906e617782eb05e60b943c641af80560bac172827e835b149c4a941a589ea13ac0af82eb09f20b94015812f04f9068e229823683430c541a4414d8592037c0a6419f80260362083c2ff020d062e0dc8187832205a20a7c2a3029d022e1f184b4809b0134045800c826b075c09a417f803e03620adc15b17122e3c1f18aa482b7056c3938aaa82b70fac1f08bb0829f129c670405f84021b1463b805e829715b42a585470552129422141258aea0fc41e94119893a0f14149410f99a60c5411483d4820b0da418840f987be1112057c14b015e0414007852701f102be10e80af0296003c55d84ab0d4a1b2c08c410589561a94365819e81f301fc57140c785fe32da062c1250629026e293809a816b014c21d40b180a60b32018c03100f700540bf403180f602c4205800f00620cb41c288ff09561bd423286cb0cfa03140e7407b80f60bfc00d8015110d01ee058840b00620cb41c2800f05e223fc17086ef0de61bd41ee83db018e116c2f5868d0d6619f464081cf0432087410d807b04da080c103810502d603e40c1812d02da143428781af0bb206843a481e5034501ee1c286f50cfa1bcc20386ef0bd60f6c007832d00360184000835b06fe01ec05a801114a102d60008011092d01ee205812d056e01ec06181e3021e08f41d8850a80c30bfc4434031816200c4030800f155902c605a81c7016102d605a852d029e056c245417985fa31fa05ac15b016a05de0078aa082b702d405882fd003601fc0a7815b07fa31ec0f3415b80fe02d40078c8b016a0ebc0a7c0b102970bf400d80490a69021600b809900860ea41cf8083010a132c0a74141809207b205ac0b105fa006c05a40f7843a03a60de80e782da0eac0b440b18162039c0748141031200b429680f682832f840c4817881d3039c074801b008e1482073c0b101ce05045ca852d16dd050605880e700fe04f607b852d028103a6004844881cf011c0dd853d0352097c0e58cf303d102c6024801b01620bfc29040b181ce0bfc07780b700360ef405880e916de09b463d8a55026210d411a8b9d081a0884173814b1155) (q (ReplayFast.packedGroup 6 0x87c10e8b67084a2c32116cc7718e60c6c43c817484372d7c0bdc575197d006618f8b5b0dc60c7c5ad801916c22d7c2018423084205ec5868b6716ca2d5c110802282f7108420e841707e208b410d8064819315d404f8021035e0322011c20f153100665ab817b1692008c00c417b96be05ec586821d103615ec5b4852b16aa148c0748b6282f7108c0bd42418a4e2d5211fc423075108f617e846d0a6908de06681610b9e19ca117c22f08aa1e220a8c34502a1033e31d80bd08a208ba041c083019e0ab203ac075007508c610f821d166907e660f8bf503f231a20a2c145010504e62598b2281b704e406d422f8b8a0fa42e641e986aa0e240f441ad87de067c0328359035a001c1eb4055817601520fec49f09460f42035c72903fa01aa116c57506ea12a4372417f87e21b94373817f19a508a61b9831083cb0fbc0f2421b866a334a0dec2570d7905461a1806481b306f41f780d902a20c420dec365037908660fc8bd2835b13042638354809f013c0d6420f84c61a62102c1c7172508061008c6b0a562fe2100c5230a4e2ff20cfc473033d07e613782d48223005c088406b8e5207e4174806a83f71d042fb85d10ac616ba0d2c1a519de10a40bf4071809e0d9c03788b5062a15f403883fa82cb059422680de83ef10241c040a58e8202920facc770d6d07ce02980a1022d06ce20481b283df114c1e483f883d7001c6578105110607ac227839900c907b619b8417064907a61cb806483cb0ddc18741e38a5614b461841e184da03fa0efc6c50401071610e81c4833f11ac032416d8aee067a0b3c57f02cd018e0b6806283b70f8c01e404d803a01320ecc44f1091043e23b810e83af0bfc11340e185fe03820e8c57108b901a600b806883870e7c0e141cf802e1062078c0f1050e00320e2c221172106fe2968baa836f0edc2b041698c7607da095c083074204aa0b3c1bf07c60fac60641418282059c5ce840b1765059e2068413172d058e1a183710621053e16081a904f904ae1c7806481fb08841344009836e00240b3802c8013333c31485730b3606dc12b81690602002407e86290a9215cc0fd81630426012c31e8609018202cc13e812b05821582095c49f0986330207ac34519a6114c01d40d988f20d52037c367003e113c18a402f82562c5401780470a5a2c3a031c34f06f202240e4802d06860d140d08035029e01ba017c74d162203640e7800d01ea2c641a7802f0059010610586db068e22e438e819700c6010412a872481eb03d4095c74d03622c4206cc0d9038903d62928b1481b303640b88b0e81b3001c29680d916290386024802d01c20c1407a40dd825603743d041cf85f607163a68b1083870074191412f867204ba0e0c3010f85049e0038126826f04dc5488b3107c22ce209bc137151a0fac597413787c60f7c54440f981f204dc5fd41bf95a22b5c1ef8aca837b0d8403241b78ae60b72060c573018101c6038804f02160e2c27d41b5809e045a0d6c38b06ad04be1928323025e06b20d8c04901b104ee1ce813a81ab102426d831d01ae161406a418f914e15840fa841480bf088402f413380de153467181328067063c01941af87a60c9c45884c3093a071403241ad898e032a0d5c049022d016618682a6807b08240ec872a8067005417d83470db6082c019803d00b214820b6c379041503460b6854d040e03420d4c2df05d2077a039c2250ebe130c1b7801f00e60c54227857d00c9002e02881bd0016058e0d581a902da133c0f98162834b008419141a388360cf40ac419f88fe02d431d829e831b18ec2ad417f877201920b2c45904ba146a0b1c29b0582012a0b0c56d0ab1057e27d88b50152007a06cc36901b105461da8064829b131c264856082832c4c58d8409162d04ee1c68064827305340a840f981f22f541f18ab8826f0b6c5ed4135995e220c1ec8278826712b41558ce0825f0ecc1a08310824f15d41f88004812b005c17e88b9032e0254367833f002e00f204dc09b06a6049c2928bf6800b00141e9410f836e11bc0324005800a043a091c0050269047e00282908033001400c4117800a0632089c005027104460028140821700141f94103800a0702079c005038503c60028102818b001406240e5800a0cba06ec00502450366002811e8197001417640bb800a0a12059c00504ed02a6002811680cb0014032404b800a012a052c4030a1100ce019825b0196068a038c04f021501a619d828e80ab15ec1e7400582ca05843638005036a078c1398007199606bc51e402b8a1a143c1d881ef088e08f2002c02b000a073c099402b800a01540238045000e06bc0e7802b09fd001603480b3017609cc0028043124e250c038816502be058417982e502c61b1c36f89b503be26640e687c9014a1eb2002c00502ca05846658273130a010c05440bb837e078a059c16502c21b1c034836f13da149c4da4069816605940b0806f00d2011c0f140b382ca058409d40a9825a249a015c00904e500160b281610d8e05940b08005005601240f1806f12da24dc007896906f214944b9402b800a05940b080b304e600ac4b4405582ca058436380b2805706d40f1400b837a05a2002c0e50016076c00281a480170014015815f02c20bac172827d00aa0792002c005013a02a40f1800a815311ec23f81e0800b00140b281610152) (ReplayFast.packedGroup 6 0x24c00e40cb80da05e2049c00d009a016e296852517f1007617e801d00b6024c065808901a226cc06e81bc81a3081c04a852d0a52034407483df06421c242fa81230b1203745e3412381ba2f32074c0dd17950346342826a8197007417e80cb0a5226cc60b40cb803a305417e809300b602546078465001a14a460b8ccf0112304c10381670999024e02d801d01260bf400b801b0a5a14940148bc8812700742928c1080b700740068c0d001a0b4a00ec017025e007421f82fd044e073c018c11f00b5007609780e90112050c0e3852d02b6007406e81c900620034036846501de039c10f8c07164e0f7c065809301a10076044881b040e119434282110426163c0f2818b0246157402581a706ba0b1412f856104060dfc00e86ca82b714b41038465012a056c06e8b7916f62dd41ef84cc82b714a4296868501ba2df2074c1c7028604bc07482fd136603740f540e982b614b429480e90d0a07ac0f78c4081d302540748bdd050e0602074c21f01d22f5c5ed81db157107c632181f083df087c074415b88ca025400682fd17162e442948b93199e02245c7820702b504be09781ef001a01b400b82fd023608620f7c2fd136607ba097c143038e07e40fe8017001a01b417e8525025e0866014809a825f14b4342812f02e2300a097c1710a5a02545ff852d025e076c64741fd8a4a14b40b88b7683f307bc04a868503da149461c8c3d1876076c56f41ed8a4a2e320a1c14303da0034296800f01ba2afa0f6c00d00da005c17e852d0a4a00a45fc4143838e00345c4800d05fa050c61a89b30a5230da0a1c00d14de0b0c10f814317a9056e0ad84cc803b1c0c1a6400d801a08fc00e41bf8a5606fa0f1c11103c506de56781a3801e302a09dc52d03450076006801d0e6a021205cc3a7177d00ce0078bdc801b0444019800d017229fc2bc881a817305c4019800d0276293405c8152827704ec019800d14d208840e3814314ad04ee0198cbb02a500ce0728032808f2af41048bf2806705c4006813b1976011c2bc80330271011e65d8047001a2fd40d1c52b18d104ee00681ed05fa011c09d87c3016e307c1188142827732ec02381ed001a0bf43e181f880d30e54577404782e2003465d8069008e026c09c809f0846161c0d1813b03fa016e04481b70059011e2bf805b008e14ac591420f986214ac5e94069997607b40068069041e308429180dd1839083e111814280d300340f68cbb013601fc0348c20841b302c10c8c3083db003403d8b87001a122a034c52b1785011e0888b3700b6319a017c64304b1003665d800c804314942968bd8801b0bf43e182fd005e008404f800d00d207b402381ea83db0bf4010809f001a011c0f2c00f037714b42948ac881ef14b45df402f805e03dc2948a4e81ef039401781c701ee1c52017c1bb005e0794595800f03da14b458f402f8376071c017820d0a522d02106c21f02860e0a102c21f01cd06ee0dd81e50a52305c00781bd03db011c06e823d15a906ee0dd834b00fe08740a1809a837703940dd8205001e071c55a41bb8376071c5c8800f156506ee00b83bd05fa08840dd813f038e2d1400783ad005214ac5a141e5802e0cec0f6832303ca04ea0ddc12d04e211a416c41438376039a07bc34b0a52054c0a180f714d507be2928529187d07ae296852917bd07a62948c0883bf14b42948b7c83b314b45e441bd8a5a14a45e741b784a60a8410a40d987da03620d6c3ed0359063e31d818e81971394065405f8036017a067c577019d06be24e81ee834b128c0ec40ad881a02ae056879f077e02ac106419987b20ac2026c2fd0099065625c8c2e81db0264076418d82f2311a0c4c179183105f60bc8bc082d705e45f1415985f631e2097c525180104961f8847c820b0bec65341018c7606dc0c640fd8bbe07442d585c681d70f8455e40a98152041206dc39b01b5037e0be850e81b70bfc1578c7a8197005c20d80eb01b5013e1b4804f03d503260098060818b0fbc0f4403d841e1cf401e40b98af600ca049c37b02760692031c1210332033202fc06d16b1016e21180c8806700842118101013e06ba011c3e3041202e2002c07b018a0bec002802316c6148c4d98b688047001406280630676005c19286cd084e032a002c0c5169200145b38b5700322d7436a83d900460e1c5864023818a00145a48b6716ae00645ae833b0046100c0ac4023818a00145a48b6716ae00645ae86d507b2087c3cf83bf040e1c2c0b58c73059500660ff81570d721c1200ac021025d001606281bd16ae001400c8b5d16be2d9c0628093006600540c4829d16c205ac103805b161a0884209805f00460ca43748b6480b7027c092821500b6092c06f4093818a2d5c5b3801916ba00145af8b49043e0654586841301ce01045b0802316ca15d41f886e90dca03f41a2834300aa024a0cac019018a2d7c180809f00260034031804704822d8a062ca99001e2d6a002c07b08062d7c180819516c2077c5ab800516ca008c3e18b66800b0c7c5ad8b4916ae00645ae8b5f0aea0fc406280050472027c37a86f905322c320efc243169106565a4831f16b62d5c0ca81bd96be15e451e419596be06545b18cbb0a462da20cac01916ba086c1218403037a05ac0c18195006e1af419480cc837b00645ae821b0486100c10381bd045a077a121cb5f16ae)))) (q (q (ReplayFast.packedGroup 6 0x9c55e800b0215009e0058005004e010407c803d15722afc2948ac9002e2aec02c802d02ae060c0cb8ac7006e2b0201ec00f007a02240168253042a0a940e48549000a002c01380ed0ada039c102821701b22f72020c027000a010402c81c90382081456340418016003c65d80ec807b002c01040278016001405c4015801e2efa005c035000a002c5e1804717e62af401e8bed07c603f400c811b17ea076c23880cb002a2c8a005c00b006a009c00c803d814e0092013c03500dd0096094809a800b05bc296803d0082022401681c9040e060c129821500a206a40db819700fe009c00b815500b607340b986a31902080c136819d000a22143c08025026d016e0a98a6d14e229e401b805a804f01440e48089005a060c1298215054606dc1038027000a09b410186c518e614ac65d8cd715010146044802d04a6085415181c900cd010601e80590043003c010403d807a00d601681c906f200d41a7403d802e01bc01e801985f6026c00c813c807b01bc17d852d0082017404d805903ce149c2bd89b318be317402882c3007a0284002405d85f631ec02e809a80cf010c0334027827e009c665405d813e028400180070af61b9c04c82a701ea01d409580bb034a054426583ce80830c0402088b90416004c02e40ad832e02b2085c00f17a504260078bd0820f14ac2938b0482030ca404340fd86622fda025c04b01e6061a05dc6e708ea02ec0a8822881ef012c0818186803326cc00c409d802602740834031837218ec24e811900620fe2078c52b0a5a2bd2057cabf015e2a1a076c1eb041d025604a838301c204e2075c0e1012503a6215811f0a99037e5ee8527187900de2bb803681b315dc0b44037865a18ec01b8217017e171c20185cf03a61ada01bc175006e1a7c20185eb01bd033e5e885271849032e5f7852517fd02060ee8147010102ae2b9816f0c76177c05581d10b8e072c0a6818f02020e8a05ac1f10365016e53b8a7f14fa055c53b83df14d9006605a805b00320142062c1b100dd02d605a852500b6006460140b597da00645fa40ad802203b2034c06d02d901666478068809f013c02c400b8696002a035c3bb00d502ae2b9863b0bbe03f42e3837f031d02a6067822e803f006c064400d801a007a042c367010900f610f803c814b04ec0f48bf4812b025429585271679025659485231649007e0b1801e8127024c2958527187d024e5ec852317bd022e024810f06b20d6c1cb811280b7016c5f6852718a900860108bd30a4e30aa037c06f0a4a0762037c4311839007e00f806f06ce06840cf80c480a7014c0af408582960c5203ec07d179e148c5e440839812148c601407d8a56149c61140018002000c08b406180b2018201ac035026501b61b380b480bf082433c4059800e220c1b480a906b1015e18a83f500b10146296852718c100be0178712809b013c0da403188a21712014c3670af60f1c0d684e701b1008e2048367003e0c5419483d900fa0c6a00ec10b0d25005e00680230016306c00b800b00a1005e00d80e51815002e0728023003a005c296800d0052006c199805f00162f12014c171177d005e29682fd002e061417e8017004600740148b508047039400e8023000a0034018804d00ae01b404e8c2715ba2cb410e808314da0b1c0554083843a0034613819b041a046c0568c2e80af008c028c01d0f360012026c095001a1e6c0368c2718522f4c56e800b1856148c6188195087a076c6164031803a008c002801705fa0614006806d0105008e072852d0046013400e8023002e003403682fd00520bda011c52d0062008c0b882fd004a2c8403f852517b100c600e81710a5a2d4a011c0230062013600b82fd001a01b40c24031803a071c38c4023838e00745a280230a5a2db2011c2fd00a203c40f6401d81ca008c00e81b6804700c4011801705fa003402b4023809a007417e8023136630c427f8571185a022c56e4023810a00c400e804d004630c429180dd1855008e04a8c29185e087c3428c2d00462b72042c031003a005c00682fd0106015e03680288063007400b8085014a015c049857f0196073c08d809b087e00c2065c00d00da0134293826d003a0c5c0658c61031a29fc04481cd005a081c0c18c8681970b0c37886c50d9631cc64f868308061d0c1d48183005a079a049c0570a56007404986850211024e00e831280af013400e805701962fcc049811b157a022c5fb40cb85fa1a145fb822717ea03ac0ae40a585fa2f4c0f189b30d0a02546178c2d1852087c16186f114da1b1405283a8810b013400e82fd0106021413684ff01960f7c0e381bf0aee02545d48ba30ba203441048aa881a31a5410140cb85fa021427f81c7037e15cc5d34093809a00745fa821f00462af2042c1c716e1020e0e38b8680af02545f7404d81ca003400e8c1b002e0bf4613806d038e2e8404a8c530052003417e8bed046609b434289b318ae31641618c8314ee1b140e1839f07520ca420181fa803b039400e8057009a020c07b801b062e14b40be4083803a015c07783a9073e005c00682fd062e06240038085013210a40414057803a003402b839f03860ea402683290806032c335870b012a0bf429681eb17ae1a144d98bdb03f62f7202bc01d001a0bf418b809300ae0344036852d02d50346006852d17a9015e14380568127) (q (ReplayFast.packedGroup 5 0xca401f8197155900765da84b902810006000817716d900060008b710a4a00d45bb4001803a2dcc0108b770a462df4026800100c100861b3820b001900760728b6f003a2df40ef852316e201cc5bb401d8d122de400e8b710a4a2ddc51e857716d6007c5ba8b7b00421b74550402196f61c242fa805f1541007e36d8347019a1144031401d8092022c1b4804f110604141a2830f06fe066458740198412034200ac009174d004606b870b06520dfc3a08236800b004408880050022075402480e105fe006400e8015003e008405a8495199e2faa010cccf0401007e1138ccf01050066002801105fe006466780e1001e041a00ecccf00f90066002801103aa0bfc6678036802b05ec002400b8016007a008c011003a005400280dd003203c455e401d802a03740088005003206ea00ac17100b2004600b80150392004410280dd000a00640528011002a072400280e7042e00740448211042603dc2b8863f0b8e17342f0859501d10076002801d003300d400c401d81ba01fc04a4011802a00d40084015802a0072008c0110345005600281710d12026a008c005004a15cc0b88a3d0a5a04240028025002214b42b98a3d19761bf400a8171004e02ac0078bd514be2f740ff81f6803315cc3148009011200b40e48cbb0a9a128c109821103220fe407b84e50c7a030430480b30905004600a80250a5a004400c80050ae605c400e8629001207240188205006500760b88020803332ec0124011804a00540088171006a0062008c005001605bc01a85730dca0fc43738127024a0dcc669806b068a054405d8055098e132420f83750c5603dc171800b02e200442af814f0229005600e81710a5a005200ec171006a0312008c011013203d4021801d0dca0fc4373817f06e60154265812a804b05c4012852d0a52003c5ef40279172040c02180ad01320044040401d808602640ac801101ea00f4008809901ea010c17d802700ee0d0c00e8150807b028c01e8057062100f6021837306ee01940a4812a804f011404c80110742051200fc0f301a6012a005c1930df500160b880050222002c0138005156e06c455c803d157e007c057403d81c22b0c06385231591009e0078005004e00f40d8800b018e03e417f8bd517a226cc0ab8bdc807b003c0028037836203aa013c005001606c400a400b800a0384002800b004e149c0888ae2804f0014013804900160bfc293810713662c0c05a80c715ed009e005852715a9002e0078005001606c408880ce801700dc0058005004e06c402482ff1366149c06f80b5186500de00280c7004f00140d880928017003c00585271821002e0d88005800a) (ReplayFast.packedGroup 4 0xbfc667806d016202745c7837f16fe2c444d981c501aa2e42007c527171a2d343448069001e2eda006c527021a006c088852b0ebe0894064837f08b600342208b470d362c2a006cb9f0d362c72001c00100060384293810c8007000c0008527001a2e34293852b1772003c0988bb6801f149c0888b99081204d2006c00302220bfc000852b001a333c0eb8b93173e008c5de400d800600040398b8f02222e142958b9305fe26cc5c88b7f154a00bc36e40038002149c2958003001e00640bd800d177600a45c7400d801a00660638bb8801b15fc0638b93010a0032007c5270a562e245da8baf147a1a241b3857717620c541058b8317660f645d6826d0ba20064555400380061cbc00081ab0a56149c003c0e11771000e08880010a4e14ac003800317322e7c5cb836f0749000e0008003001e03bc05b80da8007149c295800314ba296c52c801d88f20892001c003001f003c1f24003822214ac05b800f0006104c00e81c11565000e007812d0006001c010835b06fe190418e86ef0de61bd42f584070cfa01e4061808d01c608ec01c803b0306065c194802b1559008609680b7060603bc22d8245004a19ec33e868d0dea03fc07d831b0042097c08e8aab060e06bc1e68090804b04b406180e300421bcc34681e11545008600186b70636))) (q (q (ReplayFast.packedGroup 3 0x2e9c0068ba300222e1c0728b81172a004c36e8aa880272ea45d087090bea017c5544011974e023c007c017172900360068ba717522e8400b801f172a2e1c34183df00361c2c3a081010026033403185cf0c660592006cba717522e8458a800d002e007c5ca8b8705ea0b841ef8010801b2e8458a8ba717522e8c2e88017170208d45ca84350442023c45d8b87012e141a003ccbb037d000e00085270a56000c0068007001e2ebc0f98b4c801f110400e8b4a801b000c00085270a560ef4006800f17262ee45a7807100a5003e00085270222000c006800f17322e140368b46801f0004001800d001e00640398b448033) (ReplayFast.packedGroup 2 0x9e45ca400d87b20f7c00a400b8a5a149c5d281bf080602fc00b8b9508162c5411580bd04a2002c5d180f31171002e2bb89b30c7602fc1158017172a02f451e8b870a020cb400580a880132e845d480090812003a004cba917420034344868500122e1c5ca83d9010e0ca41968ba3032e0482006cba91742)) (q (ReplayFast.packedGroup 1 0x149c5d28577147a2e1c006800b001e14b40df8527174a15dc51e8b87001a002c1df80170e1607d45ca400f974215dc51e8b87001a18ec5d1801702c2) (ReplayFast.packedGroup 0 0x171000a01ec000852d0a4e000c0df8ba5000e00242968ba1037e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23124 : (runProg 6 (evenMask 217) (s23124,get4 s23124 0) p23124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h53 h57 h68 h70 h74 h82 h89 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s23124 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5137,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6590,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2188 u74 74),Z7679,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u53 Z3125 53)⟩,⟨⟨Z347,Z5414,Z347,Z347⟩,⟨(R Z1515 u89 89),Z7151,(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2342,Z3432⟩,⟨⟨Z645,Z5849,Z645,Z645⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7284 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2628,Z3660⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z6300,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1990,(R Z7580 u89 89),Z1990,Z1990⟩,Z2958,Z4316⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5173,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,Z6644,Z1376,Z1376⟩,⟨Z2229,(R Z7711 u89 89),Z2229,Z2229⟩,Z3180⟩,⟨⟨(R u65 Z450 65),Z5601,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1556 96),(R Z7215 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2378 112),Z3500⟩,⟨⟨Z678,Z6108,Z678,Z678⟩,⟨Z1798,Z7333,Z1798,Z1798⟩,(R Z2680 u114 114),Z3761⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6422,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u119 Z2023 119),Z7605,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z2997 u114 114),Z4900⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5242,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1425 32),Z6712,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z7768,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3260⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5702,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),(R Z7232 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2428 112),Z3540⟩,⟨⟨Z748,(R (R Z6190 u74 74) u89 89),Z748,Z748⟩,⟨Z1856,Z7397,Z1856,Z1856⟩,Z2775,Z3852⟩,⟨⟨(R u82 (R u70 Z1133 70) 82),Z6474,(R u82 (R u70 Z1133 70) 82),(R u82 (R u70 Z1133 70) 82)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7634 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3041,Z5053⟩⟩,⟨⟨⟨(R u70 Z288 70),Z5280,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1472,Z7109,Z1472,Z1472⟩,⟨Z2311,Z7810,Z2311,Z2311⟩,Z3333⟩,⟨⟨Z563,Z5746,Z563,Z563⟩,⟨(R u96 Z1644 96),(R Z7257 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2471 48),Z3616⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6232 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1951,Z7462,Z1951,Z1951⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z3876⟩,⟨⟨(R u32 Z1206 32),(R Z6528 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2145,Z7652,Z2145,Z2145⟩,Z3081,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5141,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1317,Z6600,Z1317,Z1317⟩,⟨Z2203,Z7687,Z2203,Z2203⟩,(R Z3153 u117 117)⟩,⟨⟨Z351,Z5459,Z351,Z351⟩,⟨(R u32 Z1520 32),(R Z7178 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2346,Z3437⟩,⟨⟨Z651,Z5860,Z651,Z651⟩,⟨(R u2 Z1730 2),(R Z7291 u74 74),(R u2 Z1730 2),(R u2 Z1730 2)⟩,Z2648,Z3697⟩,⟨⟨(R u82 (R u68 Z1018 68) 82),Z6316,(R u82 (R u68 Z1018 68) 82),(R u82 (R u68 Z1018 68) 82)⟩,⟨(R u119 Z2006 119),Z7590,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R (R Z2970 u50 50) u57 57),Z4564⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5185,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1394,Z6664,Z1394,Z1394⟩,⟨Z2233,Z7742,Z2233,Z2233⟩,Z3189⟩,⟨⟨Z472,Z5652,Z472,Z472⟩,⟨(R u96 Z1560 96),(R Z7219 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2388 112),Z3509⟩,⟨⟨(R Z720 u74 74),Z6148,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1818,Z7342,Z1818,Z1818⟩,(R u53 (R u49 Z2698 49) 53),Z3793⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6440,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u48 Z2044 48),Z7610,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3006,Z4914⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5257,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1432 32),(R Z7050 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z7775,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z539,Z5707,Z539,Z539⟩,⟨(R u96 Z1604 96),(R Z7237 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2433 112),Z3559⟩,⟨⟨Z768,(R Z6200 u74 74),Z768,Z768⟩,⟨Z1865,Z7415,Z1865,Z1865⟩,(R (R Z2782 u114 114) u117 117),Z3858⟩,⟨⟨(R u82 (R u70 Z1140 70) 82),Z6488,(R u82 (R u70 Z1140 70) 82),(R u82 (R u70 Z1140 70) 82)⟩,⟨Z2116,(R Z7638 u89 89),Z2116,Z2116⟩,(R Z3049 u115 115),Z5059⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z5293,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1480,(R Z7120 u89 89),Z1480,Z1480⟩,⟨Z2315,Z7817,Z2315,Z2315⟩,Z3341⟩,⟨⟨(R Z591 u4 4),Z5752,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1649 96),(R Z7264 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2475 112),Z3620⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z6254,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u70 Z1957 70),Z7467,(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R Z2865 u55 55),Z3880⟩,⟨⟨(R u32 Z1216 32),Z6542,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2155,Z7658,Z2155,Z2155⟩,Z3103,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5145,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u82 Z1348 82),Z6612,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2208,(R Z7692 u89 89),Z2208,Z2208⟩,Z3158⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z5505,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R u32 Z1531 32),(R Z7185 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2351 48),Z3451⟩,⟨⟨Z665,Z5868,Z665,Z665⟩,⟨(R (R Z1761 u66 66) u114 114),Z7322,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z2671,Z3704⟩,⟨⟨(R u82 (R u68 Z1027 68) 82),Z6338,(R u82 (R u68 Z1027 68) 82),(R u82 (R u68 Z1027 68) 82)⟩,⟨Z2014,Z7595,Z2014,Z2014⟩,Z2982,Z4751⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5197,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1408 u89 89),Z6678,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2237,Z7747,Z2237,Z2237⟩,Z3210⟩,⟨⟨(R u2 Z477 2),Z5662,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1575 32),(R Z7224 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2403 48),Z3519⟩,⟨⟨Z737,Z6162,Z737,Z737⟩,⟨(R Z1843 u4 4),Z7359,(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R u53 Z2736 53),Z3827⟩,⟨⟨(R (R Z1116 u6 6) u18 18),(R Z6450 u89 89),(R (R Z1116 u6 6) u18 18),(R (R Z1116 u6 6) u18 18)⟩,⟨(R u48 Z2050 48),Z7615,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3023 u51 51) u57 57),Z4930⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5261,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1446 96),Z7095,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),Z7795,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z550,Z5727,Z550,Z550⟩,⟨(R u32 Z1629 32),(R (R Z7241 u74 74) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2456 48),Z3566⟩,⟨⟨Z774,(R Z6212 u74 74),Z774,Z774⟩,⟨Z1901,(R Z7423 u89 89),Z1901,Z1901⟩,(R u119 Z2821 119),Z3862⟩,⟨⟨(R u119 Z1178 119),(R Z6496 u89 89),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2131,Z7643,Z2131,Z2131⟩,Z3054,Z5063⟩⟩,⟨⟨⟨Z300,Z5305,Z300,Z300⟩,⟨Z1485,Z7137,Z1485,Z1485⟩,Z2330,Z3394⟩,⟨⟨Z621,Z5801,Z621,Z621⟩,⟨(R u96 Z1654 96),(R Z7269 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2480 112),Z3644⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6272,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1962,Z7570,Z1962,Z1962⟩,(R u113 Z2921 113),Z3884⟩,⟨⟨(R u96 Z1229 96),Z6558,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2170,Z7662,Z2170,Z2170⟩,Z3108,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5160,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1363,Z6628,Z1363,Z1363⟩,⟨Z2223,(R Z7698 u89 89),Z2223,Z2223⟩,Z3166⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z5558,(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R u32 Z1535 32),(R Z7194 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2363 48),Z3456⟩,⟨⟨Z669,Z5883,Z669,Z669⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7327,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2675 u114 114) u115 115),Z3756⟩,⟨⟨(R u68 Z1035 68),Z6410,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2018,Z7600,Z2018,Z2018⟩,Z2991,Z4779⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z5224,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R Z1412 u89 89),Z6686,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2241,Z7754,Z2241,Z2241⟩,(R Z3235 u55 55)⟩,⟨⟨Z518,Z5692,Z518,Z518⟩,⟨(R u32 Z1580 32),(R Z7228 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2408 48),Z3531⟩,⟨⟨Z741,(R Z6174 u74 74),Z741,Z741⟩,⟨Z1847,Z7380,Z1847,Z1847⟩,Z2749,Z3831⟩,⟨⟨(R u82 Z1122 82),Z6462,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R u112 Z2067 112),Z7626,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3031,Z5001⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5265,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u96 Z1456 96),Z7100,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),Z7801,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3324⟩,⟨⟨Z559,Z5740,Z559,Z559⟩,⟨(R u32 Z1636 32),(R (R Z7246 u74 74) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2462 48),Z3595⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6224 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1922 u117 117),(R Z7437 u89 89),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z3868⟩,⟨⟨(R u119 Z1190 119),(R Z6508 u89 89),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2136,Z7647,Z2136,Z2136⟩,Z3075,Z5067⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5362,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1508,Z7146,Z1508,Z1508⟩,Z2338,Z3424⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5816,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1658 96),(R Z7276 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2485 112),Z3651⟩,⟨⟨Z967,Z6284,Z967,Z967⟩,⟨(R u70 Z1969 70),Z7575,(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u113 Z2933 113),Z4148⟩,⟨⟨(R u96 Z1242 96),Z6574,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2184 u74 74),Z7668,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3115,Z5122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5138,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6592,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,Z7680,Z2189,Z2189⟩,Z3132⟩,⟨⟨Z348,Z5417,Z348,Z348⟩,⟨Z1516,Z7166,Z1516,Z1516⟩,Z2343,Z3433⟩,⟨⟨Z647,Z5852,Z647,Z647⟩,⟨Z1712,(R Z7285 u74 74),Z1712,Z1712⟩,Z2645,Z3668⟩,⟨⟨Z989,Z6302,Z989,Z989⟩,⟨Z1992,(R Z7581 u89 89),Z1992,Z1992⟩,Z2959,Z4492⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5178,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,Z6648,Z1380,Z1380⟩,⟨Z2230,(R Z7726 u89 89),Z2230,Z2230⟩,Z3181⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5603,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1557 96),(R (R Z7216 u74 74) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2385 112),Z3503⟩,⟨⟨(R Z695 u6 6),Z6118,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1814 u115 115),Z7335,(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u53 (R u49 Z2686 49) 53),Z3762⟩,⟨⟨Z1070,Z6424,Z1070,Z1070⟩,⟨Z2025,Z7606,Z2025,Z2025⟩,(R Z2998 u114 114),Z4903⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5247,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1426 32),(R Z7040 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z7771,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3264⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5704,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R Z7233 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2429 112),Z3553⟩,⟨⟨Z749,(R Z6194 u74 74),Z749,Z749⟩,⟨(R u68 Z1857 68),Z7411,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2776,Z3854⟩,⟨⟨(R u82 Z1134 82),Z6476,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7635 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3044,Z5056⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5284,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1476,Z7110,Z1476,Z1476⟩,⟨Z2312,Z7811,Z2312,Z2312⟩,Z3335⟩,⟨⟨Z565,Z5749,Z565,Z565⟩,⟨(R u96 Z1645 96),(R Z7260 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2472 112),Z3617⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6244,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u70 Z1954 70),Z7463,(R u70 Z1954 70),(R u70 Z1954 70)⟩,Z2840,Z3877⟩,⟨⟨(R u32 Z1209 32),(R Z6530 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2146,Z7653,Z2146,Z2146⟩,Z3086,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1329 u18 18),Z6604,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2204,(R Z7689 u89 89),Z2204,Z2204⟩,(R Z3155 u117 117)⟩,⟨⟨Z352,Z5480,Z352,Z352⟩,⟨(R u32 Z1521 32),(R Z7180 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2347,Z3439⟩,⟨⟨Z652,Z5862,Z652,Z652⟩,⟨(R (R Z1733 u33 33) u50 50),Z7294,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z2649 u50 50) u51 51),Z3699⟩,⟨⟨(R u82 Z1019 82),Z6322,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2007,Z7591,Z2007,Z2007⟩,(R (R Z2971 u50 50) u57 57),Z4620⟩⟩,⟨⟨⟨(R u68 Z175 68),Z5186,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1405,Z6668,Z1405,Z1405⟩,⟨Z2234,Z7743,Z2234,Z2234⟩,Z3191⟩,⟨⟨(R u2 Z473 2),Z5657,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1561 96),(R Z7220 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2389 112),Z3510⟩,⟨⟨Z724,Z6150,Z724,Z724⟩,⟨Z1820,(R Z7343 u89 89),Z1820,Z1820⟩,(R u53 (R u49 Z2699 49) 53),Z3794⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6442,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u48 Z2045 48),Z7611,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3009,Z4916⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5258,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1440 96),(R Z7051 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z7788,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z541,Z5712,Z541,Z541⟩,⟨(R u96 Z1606 96),(R (R Z7238 u74 74) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2434 112),Z3560⟩,⟨⟨Z771,(R Z6202 u74 74),Z771,Z771⟩,⟨Z1871,Z7416,Z1871,Z1871⟩,(R (R Z2783 u114 114) u117 117),Z3859⟩,⟨⟨Z1148,Z6490,Z1148,Z1148⟩,⟨Z2121,(R Z7640 u89 89),Z2121,Z2121⟩,(R Z3050 u115 115),Z5060⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z5298,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1482,(R Z7127 u89 89),Z1482,Z1482⟩,⟨Z2326,Z7826,Z2326,Z2326⟩,Z3385⟩,⟨⟨(R u68 Z600 68),Z5760,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1650 96),(R Z7265 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2476 112),Z3632⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z6260,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1958,(R Z7567 u89 89),Z1958,Z1958⟩,Z2866,Z3881⟩,⟨⟨(R u32 Z1218 32),Z6548,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2156,Z7659,Z2156,Z2156⟩,Z3104,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5146,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u82 Z1351 82),Z6620,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2209,(R Z7694 u89 89),Z2209,Z2209⟩,Z3163⟩,⟨⟨(R Z377 u6 6),Z5508,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1532 32),(R Z7187 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2352 48),Z3452⟩,⟨⟨Z666,Z5870,Z666,Z666⟩,⟨(R (R Z1762 u66 66) u114 114),Z7323,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2672,Z3706⟩,⟨⟨(R u82 (R u68 Z1029 68) 82),Z6344,(R u82 (R u68 Z1029 68) 82),(R u82 (R u68 Z1029 68) 82)⟩,⟨(R u119 Z2015 119),Z7596,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2984,Z4757⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5203,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1409 u89 89),Z6680,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2238,Z7749,Z2238,Z2238⟩,Z3211⟩,⟨⟨Z478,Z5663,Z478,Z478⟩,⟨(R u32 Z1576 32),(R Z7225 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2404 48),Z3521⟩,⟨⟨Z738,Z6166,Z738,Z738⟩,⟨(R Z1844 u4 4),Z7365,(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u53 Z2738 53),Z3828⟩,⟨⟨(R Z1119 u6 6),(R Z6452 u89 89),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u112 Z2058 112),Z7616,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3025 u51 51) u57 57),Z4932⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5262,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1450 96),Z7097,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),Z7797,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z551,Z5732,Z551,Z551⟩,⟨(R u32 Z1631 32),(R (R Z7242 u74 74) u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u48 Z2457 48),Z3572⟩,⟨⟨Z775,(R Z6214 u74 74),Z775,Z775⟩,⟨Z1912,Z7424,Z1912,Z1912⟩,(R u119 Z2822 119),Z3863⟩,⟨⟨Z1186,(R Z6498 u89 89),Z1186,Z1186⟩,⟨Z2133,Z7644,Z2133,Z2133⟩,Z3055,Z5064⟩⟩,⟨⟨⟨Z308,Z5306,Z308,Z308⟩,⟨Z1486,Z7140,Z1486,Z1486⟩,Z2332,Z3395⟩,⟨⟨Z622,Z5810,Z622,Z622⟩,⟨(R u96 Z1655 96),(R Z7270 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2482 112),Z3645⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6274,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u70 Z1963 70),Z7571,(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R u113 Z2924 113),Z3885⟩,⟨⟨(R u96 Z1232 96),Z6560,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2176,Z7664,Z2176,Z2176⟩,Z3109,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5164,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1372,Z6632,Z1372,Z1372⟩,⟨Z2224,(R Z7705 u89 89),Z2224,Z2224⟩,Z3175⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z5583,(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,⟨(R u96 Z1546 96),(R Z7197 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2364 48),Z3460⟩,⟨⟨Z670,Z5930,Z670,Z670⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7330,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2676 u114 114) u115 115),Z3758⟩,⟨⟨Z1042,Z6414,Z1042,Z1042⟩,⟨(R u119 Z2019 119),Z7602,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z2993 u114 114),Z4848⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z5230,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u32 Z1419 32),Z6688,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),Z7760,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u119 Z3248 119)⟩,⟨⟨Z519,Z5695,Z519,Z519⟩,⟨(R u32 Z1581 32),(R Z7229 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2409 48),Z3533⟩,⟨⟨Z742,(R Z6182 u74 74),Z742,Z742⟩,⟨(R u68 Z1848 68),Z7382,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2750,Z3832⟩,⟨⟨(R u82 (R u70 Z1127 70) 82),Z6464,(R u82 (R u70 Z1127 70) 82),(R u82 (R u70 Z1127 70) 82)⟩,⟨(R u112 Z2070 112),Z7631,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3032,Z5005⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5266,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u96 Z1457 96),Z7102,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,Z7802,Z2295,Z2295⟩,Z3326⟩,⟨⟨Z560,Z5743,Z560,Z560⟩,⟨(R u32 Z1638 32),(R (R Z7247 u74 74) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u48 Z2465 48),Z3613⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6226 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1923 u117 117),Z7445,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z3873⟩,⟨⟨(R u119 Z1193 119),(R Z6512 u89 89),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2138,Z7649,Z2138,Z2138⟩,Z3077,Z5068⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5368,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1512,Z7147,Z1512,Z1512⟩,Z2339,Z3425⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5834,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7278 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2487 112),Z3654⟩,⟨⟨Z968,Z6288,Z968,Z968⟩,⟨(R u70 Z1970 70),Z7576,(R u70 Z1970 70),(R u70 Z1970 70)⟩,(R u113 Z2936 113),Z4172⟩,⟨⟨(R u96 Z1245 96),Z6576,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2185 u74 74),Z7670,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u53 Z3119 53),Z5126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5139,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6596,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2193,Z7681,Z2193,Z2193⟩,Z3143⟩,⟨⟨Z349,Z5424,Z349,Z349⟩,⟨(R Z1517 u89 89),(R Z7175 u74 74),(R Z1517 u89 89),(R Z1517 u89 89)⟩,Z2344,Z3434⟩,⟨⟨Z648,Z5857,Z648,Z648⟩,⟨Z1723,(R Z7286 u74 74),Z1723,Z1723⟩,Z2646,Z3672⟩,⟨⟨Z996,Z6310,Z996,Z996⟩,⟨Z1995,Z7588,Z1995,Z1995⟩,Z2962,Z4512⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5183,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1383,Z6650,Z1383,Z1383⟩,⟨Z2231,Z7736,Z2231,Z2231⟩,Z3182⟩,⟨⟨(R u2 Z470 2),Z5624,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1558 96),(R Z7217 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2386 112),Z3505⟩,⟨⟨(R Z697 u6 6),Z6120,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1815 u115 115),Z7338,(R Z1815 u115 115),(R Z1815 u115 115)⟩,(R u53 (R u49 Z2687 49) 53),Z3763⟩,⟨⟨Z1082,Z6428,Z1082,Z1082⟩,⟨(R u48 Z2038 48),Z7607,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2999,Z4904⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5252,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1430 32),(R Z7041 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z7773,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5705,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),(R Z7235 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2431 112),Z3555⟩,⟨⟨Z765,(R Z6196 u74 74),Z765,Z765⟩,⟨(R u68 Z1859 68),Z7413,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2780,Z3855⟩,⟨⟨(R u82 (R u70 Z1138 70) 82),Z6482,(R u82 (R u70 Z1138 70) 82),(R u82 (R u70 Z1138 70) 82)⟩,⟨Z2110,(R Z7636 u89 89),Z2110,Z2110⟩,(R Z3046 u115 115),Z5057⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5287,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1478,Z7113,Z1478,Z1478⟩,⟨Z2313,Z7815,Z2313,Z2313⟩,Z3337⟩,⟨⟨Z588,Z5750,Z588,Z588⟩,⟨(R u96 Z1646 96),(R Z7262 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2473 112),Z3618⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6248,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1955,Z7465,Z1955,Z1955⟩,(R Z2862 u55 55),Z3878⟩,⟨⟨(R u32 Z1210 32),(R Z6532 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2153,Z7655,Z2153,Z2153⟩,Z3099,Z5077⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5143,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1330,Z6606,Z1330,Z1330⟩,⟨Z2205,(R Z7690 u89 89),Z2205,Z2205⟩,(R Z3156 u117 117)⟩,⟨⟨Z353,Z5488,Z353,Z353⟩,⟨(R u32 Z1522 32),(R Z7181 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2349 48),Z3445⟩,⟨⟨Z656,Z5864,Z656,Z656⟩,⟨Z1749,Z7299,Z1749,Z1749⟩,(R (R Z2651 u50 50) u51 51),Z3701⟩,⟨⟨Z1024,Z6328,Z1024,Z1024⟩,⟨(R u119 Z2009 119),Z7592,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2978,Z4720⟩⟩,⟨⟨⟨(R u68 Z176 68),Z5189,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1406,Z6670,Z1406,Z1406⟩,⟨Z2235,Z7745,Z2235,Z2235⟩,Z3207⟩,⟨⟨(R u2 Z474 2),Z5658,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1573 32),(R Z7221 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2390 112),Z3514⟩,⟨⟨Z735,Z6158,Z735,Z735⟩,⟨Z1821,Z7354,Z1821,Z1821⟩,(R u53 (R u49 Z2700 49) 53),Z3799⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6444,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u48 Z2047 48),Z7612,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3018,Z4923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5259,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1444 96),Z7060,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z7789,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z542,Z5720,Z542,Z542⟩,⟨(R u32 Z1627 32),(R (R Z7239 u74 74) u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2436 112),Z3561⟩,⟨⟨Z772,(R Z6206 u74 74),Z772,Z772⟩,⟨(R (R Z1893 u5 5) u33 33),Z7418,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R (R Z2785 u114 114) u117 117),Z3860⟩,⟨⟨Z1160,Z6492,Z1160,Z1160⟩,⟨Z2122,(R Z7641 u89 89),Z2122,Z2122⟩,(R Z3051 u115 115),Z5061⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z5303,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1483,Z7129,Z1483,Z1483⟩,Z2327,Z3392⟩,⟨⟨(R Z614 u74 74),Z5785,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1651 96),(R Z7266 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2477 112),Z3639⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z6262,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u70 Z1959 70),Z7568,(R u70 Z1959 70),(R u70 Z1959 70)⟩,(R u119 Z2867 119),Z3882⟩,⟨⟨(R u32 Z1219 32),Z6550,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2164,Z7660,Z2164,Z2164⟩,Z3105,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5147,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6622,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2212,(R Z7695 u89 89),Z2212,Z2212⟩,Z3164⟩,⟨⟨(R Z378 u4 4),Z5531,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1533 32),(R Z7189 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2360 48),Z3454⟩,⟨⟨Z667,Z5871,Z667,Z667⟩,⟨(R (R Z1763 u66 66) u114 114),Z7324,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2673,Z3719⟩,⟨⟨(R u82 Z1030 82),(R Z6406 u89 89),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2016,Z7597,Z2016,Z2016⟩,Z2985,Z4763⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5211,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1410 u89 89),Z6682,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2239,Z7752,Z2239,Z2239⟩,(R Z3233 u55 55)⟩,⟨⟨(R u2 Z479 2),Z5671,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1578 32),(R Z7226 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2405 48),Z3525⟩,⟨⟨Z739,Z6168,Z739,Z739⟩,⟨Z1845,Z7375,Z1845,Z1845⟩,(R u53 Z2743 53),Z3829⟩,⟨⟨(R (R Z1120 u6 6) u18 18),Z6454,(R (R Z1120 u6 6) u18 18),(R (R Z1120 u6 6) u18 18)⟩,⟨(R u112 Z2061 112),Z7617,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3026,Z4980⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5263,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1451 96),Z7098,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),Z7798,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3320⟩,⟨⟨Z554,Z5733,Z554,Z554⟩,⟨(R u32 Z1632 32),(R (R Z7243 u74 74) u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u48 Z2458 48),Z3579⟩,⟨⟨Z777,(R Z6216 u74 74),Z777,Z777⟩,⟨(R Z1918 u117 117),Z7426,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u119 Z2823 119),Z3864⟩,⟨⟨(R u119 Z1187 119),(R Z6500 u89 89),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2134,Z7645,Z2134,Z2134⟩,Z3056,Z5065⟩⟩,⟨⟨⟨Z309,Z5309,Z309,Z309⟩,⟨Z1490,Z7144,Z1490,Z1490⟩,Z2333,Z3397⟩,⟨⟨Z628,Z5813,Z628,Z628⟩,⟨(R u96 Z1656 96),(R Z7271 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2483 112),Z3647⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6276,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u70 Z1966 70),Z7572,(R u70 Z1966 70),(R u70 Z1966 70)⟩,(R u113 Z2927 113),Z3886⟩,⟨⟨(R u96 Z1236 96),Z6564,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2179,Z7665,Z2179,Z2179⟩,(R u53 Z3113 53),Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5167,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1374,Z6636,Z1374,Z1374⟩,⟨Z2226,(R Z7707 u89 89),Z2226,Z2226⟩,Z3176⟩,⟨⟨(R u65 Z443 65),Z5586,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1547 96),(R Z7199 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2375 112),Z3465⟩,⟨⟨Z671,Z5943,Z671,Z671⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7331,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2677 u114 114) u115 115),Z3759⟩,⟨⟨(R u53 Z1051 53),Z6416,(R u53 Z1051 53),(R u53 Z1051 53)⟩,⟨(R u119 Z2020 119),Z7603,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z2994 u114 114),Z4854⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z5236,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u32 Z1420 32),Z6704,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),Z7761,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u119 Z3252 119)⟩,⟨⟨Z522,Z5697,Z522,Z522⟩,⟨(R u32 Z1582 32),(R Z7230 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2410 48),Z3534⟩,⟨⟨Z743,(R Z6186 u74 74),Z743,Z743⟩,⟨(R u68 Z1853 68),Z7391,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2754,Z3842⟩,⟨⟨(R u82 Z1128 82),Z6466,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2083,Z7632,Z2083,Z2083⟩,Z3035,Z5007⟩⟩,⟨⟨⟨(R u70 Z283 70),Z5267,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u96 Z1458 96),Z7106,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2305,Z7803,Z2305,Z2305⟩,Z3328⟩,⟨⟨Z561,Z5744,Z561,Z561⟩,⟨(R u32 Z1642 32),(R Z7249 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2466 48),Z3614⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6228 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,Z7453,Z1924,Z1924⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z3874⟩,⟨⟨(R u119 Z1194 119),(R Z6516 u89 89),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2141,Z7650,Z2141,Z2141⟩,Z3078,Z5069⟩⟩,⟨⟨⟨Z332,Z5381,Z332,Z332⟩,⟨(R Z1513 u89 89),Z7149,(R Z1513 u89 89),(R Z1513 u89 89)⟩,Z2340,Z3427⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5837,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7280 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2518 113),Z3656⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6290,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1971,Z7577,Z1971,Z1971⟩,(R Z2942 u89 89),Z4212⟩,⟨⟨(R u96 Z1247 96),Z6580,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2186 u74 74),Z7672,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u53 Z3120 53),Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5140,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z6598,Z1307,Z1307⟩,⟨Z2202,Z7685,Z2202,Z2202⟩,(R Z3152 u117 117)⟩,⟨⟨Z350,Z5453,Z350,Z350⟩,⟨(R Z1518 u89 89),(R Z7176 u74 74),(R Z1518 u89 89),(R Z1518 u89 89)⟩,Z2345,Z3436⟩,⟨⟨Z650,Z5859,Z650,Z650⟩,⟨(R u2 Z1727 2),(R Z7290 u74 74),(R u2 Z1727 2),(R u2 Z1727 2)⟩,Z2647,Z3677⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z6314,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z2004,Z7589,Z2004,Z2004⟩,Z2965,Z4536⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5184,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1385,Z6656,Z1385,Z1385⟩,⟨Z2232,Z7741,Z2232,Z2232⟩,Z3184⟩,⟨⟨Z471,Z5649,Z471,Z471⟩,⟨(R u96 Z1559 96),(R Z7218 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2387 112),Z3506⟩,⟨⟨(R u70 Z706 70),Z6130,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1817 u115 115),Z7341,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u53 (R u49 Z2688 49) 53),Z3764⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6432,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u48 Z2039 48),Z7609,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3005,Z4910⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5253,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u32 Z1431 32),(R (R Z7042 u74 74) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z7774,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5706,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),(R Z7236 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2432 112),Z3557⟩,⟨⟨Z767,(R Z6198 u74 74),Z767,Z767⟩,⟨(R u68 Z1860 68),Z7414,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z2781 u114 114) u117 117),Z3856⟩,⟨⟨(R u82 Z1139 82),Z6484,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2113,(R Z7637 u89 89),Z2113,Z2113⟩,(R Z3047 u115 115),Z5058⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z5292,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1479,Z7117,Z1479,Z1479⟩,⟨Z2314,Z7816,Z2314,Z2314⟩,Z3339⟩,⟨⟨(R Z590 u4 4),Z5751,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1647 96),(R Z7263 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2474 112),Z3619⟩,⟨⟨(R u82 Z920 82),(R Z6252 u89 89),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1956,Z7466,Z1956,Z1956⟩,(R Z2864 u55 55),Z3879⟩,⟨⟨(R u32 Z1215 32),Z6534,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2154,Z7657,Z2154,Z2154⟩,Z3101,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5144,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1333 u18 18),Z6610,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2206,(R Z7691 u89 89),Z2206,Z2206⟩,(R Z3157 u117 117)⟩,⟨⟨(R (R Z374 u4 4) u6 6),Z5496,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u32 Z1523 32),(R Z7183 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2350 48),Z3447⟩,⟨⟨Z658,Z5865,Z658,Z658⟩,⟨(R Z1759 u114 114),Z7320,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R (R Z2652 u50 50) u51 51),Z3703⟩,⟨⟨(R u68 Z1025 68),Z6330,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u119 Z2013 119),Z7594,(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z2979,Z4732⟩⟩,⟨⟨⟨(R u68 Z177 68),Z5192,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R Z1407 u89 89),Z6672,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2236,Z7746,Z2236,Z2236⟩,Z3208⟩,⟨⟨Z475,Z5660,Z475,Z475⟩,⟨(R u32 Z1574 32),(R Z7222 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2402 48),Z3515⟩,⟨⟨Z736,Z6160,Z736,Z736⟩,⟨Z1824,Z7355,Z1824,Z1824⟩,Z2734,Z3823⟩,⟨⟨Z1095,Z6448,Z1095,Z1095⟩,⟨(R u48 Z2048 48),Z7613,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3020 u51 51) u57 57),Z4926⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5260,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1445 96),Z7067,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),Z7794,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z548,Z5724,Z548,Z548⟩,⟨(R u32 Z1628 32),(R (R Z7240 u74 74) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2437 112),Z3564⟩,⟨⟨Z773,(R Z6208 u74 74),Z773,Z773⟩,⟨Z1899,Z7422,Z1899,Z1899⟩,(R Z2786 u114 114),Z3861⟩,⟨⟨(R Z1173 u55 55),(R Z6494 u89 89),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2130,(R Z7642 u89 89),Z2130,Z2130⟩,Z3052,Z5062⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z5304,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1484,Z7130,Z1484,Z1484⟩,Z2329,Z3393⟩,⟨⟨Z618,Z5788,Z618,Z618⟩,⟨(R u96 Z1653 96),(R Z7267 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2479 112),Z3642⟩,⟨⟨Z936,Z6268,Z936,Z936⟩,⟨(R u70 Z1960 70),Z7569,(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z2892,Z3883⟩,⟨⟨(R u32 Z1221 32),Z6552,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2167,Z7661,Z2167,Z2167⟩,(R u53 Z3107 53),Z5103⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5152,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1360,Z6624,Z1360,Z1360⟩,⟨Z2217,(R Z7696 u89 89),Z2217,Z2217⟩,Z3165⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z5537,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u32 Z1534 32),(R Z7190 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2361 48),Z3455⟩,⟨⟨Z668,Z5872,Z668,Z668⟩,⟨Z1765,Z7325,Z1765,Z1765⟩,Z2674,Z3724⟩,⟨⟨(R u82 (R u68 Z1031 68) 82),(R Z6408 u89 89),(R u82 (R u68 Z1031 68) 82),(R u82 (R u68 Z1031 68) 82)⟩,⟨(R u119 Z2017 119),Z7598,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2988,Z4773⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5217,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1411,Z6684,Z1411,Z1411⟩,⟨Z2240,Z7753,Z2240,Z2240⟩,Z3234⟩,⟨⟨Z512,Z5679,Z512,Z512⟩,⟨(R u32 Z1579 32),(R (R Z7227 u74 74) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2407 48),Z3528⟩,⟨⟨Z740,(R Z6170 u74 74),Z740,Z740⟩,⟨Z1846,Z7376,Z1846,Z1846⟩,Z2748,Z3830⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z6460,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R u112 Z2064 112),Z7625,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3029,Z4984⟩⟩,⟨⟨⟨(R u70 Z276 70),Z5264,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u96 Z1452 96),Z7099,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),Z7800,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3322⟩,⟨⟨Z558,Z5738,Z558,Z558⟩,⟨(R u32 Z1633 32),(R (R Z7245 u74 74) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u48 Z2461 48),Z3593⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6222 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1920 u117 117),(R Z7436 u89 89),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u119 Z2833 119),Z3866⟩,⟨⟨(R u119 Z1189 119),(R Z6504 u89 89),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2135,Z7646,Z2135,Z2135⟩,Z3074,Z5066⟩⟩,⟨⟨⟨Z310,Z5312,Z310,Z310⟩,⟨Z1502,Z7145,Z1502,Z1502⟩,Z2335,Z3399⟩,⟨⟨Z634,Z5815,Z634,Z634⟩,⟨(R u96 Z1657 96),(R Z7273 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2484 112),Z3649⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6282,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u70 Z1968 70),Z7573,(R u70 Z1968 70),(R u70 Z1968 70)⟩,(R u113 Z2930 113),Z4124⟩,⟨⟨(R u96 Z1238 96),Z6570,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2183,Z7666,Z2183,Z2183⟩,(R u53 Z3114 53),Z5120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z5172,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1375,Z6642,Z1375,Z1375⟩,⟨Z2227,(R Z7710 u89 89),Z2227,Z2227⟩,Z3179⟩,⟨⟨(R u65 Z447 65),Z5597,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1549 96),(R Z7201 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2376 112),Z3498⟩,⟨⟨Z677,Z5951,Z677,Z677⟩,⟨Z1796,(R Z7332 u89 89),Z1796,Z1796⟩,(R (R Z2678 u114 114) u115 115),Z3760⟩,⟨⟨(R u53 Z1057 53),Z6420,(R u53 Z1057 53),(R u53 Z1057 53)⟩,⟨(R u119 Z2022 119),Z7604,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z2996 u114 114),Z4875⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z5240,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u32 Z1424 32),Z6708,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),Z7762,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u119 Z3255 119)⟩,⟨⟨Z531,Z5699,Z531,Z531⟩,⟨(R u96 Z1599 96),(R Z7231 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2411 48),Z3536⟩,⟨⟨Z747,(R Z6188 u74 74),Z747,Z747⟩,⟨(R u68 Z1854 68),Z7396,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2774,Z3848⟩,⟨⟨(R u70 Z1131 70),Z6468,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7633 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3037,Z5028⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5272,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1466,Z7108,Z1466,Z1466⟩,⟨Z2310,Z7809,Z2310,Z2310⟩,Z3331⟩,⟨⟨Z562,Z5745,Z562,Z562⟩,⟨(R u96 Z1643 96),(R Z7252 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2468 48),Z3615⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6230 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1948 u6 6),Z7461,(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R u119 (R Z2838 u115 115) 119),Z3875⟩,⟨⟨Z1195,(R Z6524 u89 89),Z1195,Z1195⟩,⟨Z2144,Z7651,Z2144,Z2144⟩,Z3080,Z5070⟩⟩,⟨⟨⟨Z333,Z5389,Z333,Z333⟩,⟨(R Z1514 u89 89),Z7150,(R Z1514 u89 89),(R Z1514 u89 89)⟩,Z2341,Z3430⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5839,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7281 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z3658⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z6292,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1977,(R Z7578 u89 89),Z1977,Z1977⟩,Z2946,Z4236⟩,⟨⟨Z1255,Z6584,Z1255,Z1255⟩,⟨(R Z2187 u74 74),Z7673,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3121,Z5133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23124 ok23124)
