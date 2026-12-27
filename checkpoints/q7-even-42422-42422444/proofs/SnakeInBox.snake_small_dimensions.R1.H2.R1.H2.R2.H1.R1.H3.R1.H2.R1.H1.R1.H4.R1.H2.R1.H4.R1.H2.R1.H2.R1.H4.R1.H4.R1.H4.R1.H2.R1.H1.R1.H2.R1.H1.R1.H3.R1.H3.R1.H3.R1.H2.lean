import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s21113 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 7822347327737772490804) (lf 2113542) (lf 2113542)) (node (lf 12416639145) (lf 882783597793673230) (lf 12416639145) (lf 12416639145)) (lf 14967070935) (lf 3506473)) (node (node (lf 79724190736521) (lf 10805100566) (lf 79724190736521) (lf 79724190736521)) (node (lf 466993) (lf 1107996566926999574) (lf 466993) (lf 466993)) (lf 1126029664986939562) (lf 3375473)) (node (node (lf 1319065) (lf 135250735710318) (lf 1319065) (lf 1319065)) (node (lf 8707854109071898132676) (lf 1062939679261245476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298276040563618513076) (lf 7896134284241535614992)) (node (node (lf 8707709976289488486540) (lf 1107960283043577864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14899937495) (lf 107759522070596) (lf 14899937495) (lf 14899937495)) (lf 140204578889951) (lf 8043744272225569259548))) (node (node (node (lf 40133852274697) (lf 9298140900131284402234) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685107371) (lf 1098956382189502478) (lf 12685107371) (lf 12685107371)) (lf 1827037) (lf 3506497)) (node (node (lf 47832447000599) (lf 134151224066074) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111747322053) (lf 882796790993436698) (lf 117111747322053) (lf 117111747322053)) (lf 139104396091565) (lf 3187075)) (node (node (lf 12215189671) (lf 74774172844040) (lf 12215189671) (lf 12215189671)) (node (lf 122059751022794) (lf 882796791127900198) (lf 122059751022794) (lf 122059751022794)) (lf 1144050661371822294) (lf 8043618169236979400728)) (node (node (lf 855780697969049742) (lf 747674508655378444) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564368537) (lf 1107993268392411204) (lf 14564368537) (lf 14564368537)) (lf 3227907) (lf 9371729702649489375262))) (node (node (node (lf 1207006484530069517) (lf 134151224172660) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8389107757) (lf 1098968476816801814) (lf 8389107757) (lf 8389107757)) (lf 2007269) (lf 3342667)) (node (node (lf 1270046982769180699) (lf 141298385141798) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 40136939708425) (lf 111055641034778) (lf 40136939708425) (lf 40136939708425)) (lf 8523735087) (lf 5756068777307456864272)) (node (node (lf 6789194545579406164104) (lf 738665111182671880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448465) (lf 9224281855247157641254) (lf 14027448465) (lf 14027448465)) (lf 1702429936701104218) (lf 9150296715071022415900)) (node (node (lf 16308953269) (lf 9002920912068589207564) (lf 16308953269) (lf 16308953269)) (node (lf 1126021967399051466) (lf 1108015258624950342) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3244303) (lf 8043681222930297585694))) (node (node (node (lf 9961593097067841052678) (lf 909815644810723340) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8523341855) (lf 1062957271447273494) (lf 8523341855) (lf 8523341855)) (lf 16711983273) (lf 3318163)) (node (node (lf 52228882915351) (lf 7382548513) (lf 52228882915351) (lf 52228882915351)) (node (lf 128656686547147) (lf 135247849963546) (lf 128656686547147) (lf 128656686547147)) (lf 2056435) (lf 9371657637358869921808)) (node (node (lf 24741897609229) (lf 909801896486158344) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704738771141) (lf 909820588183830570) (lf 134704738771141) (lf 134704738771141)) (lf 114852675792889672658419772) (lf 8043600157037493141532)) (node (node (lf 1499191) (lf 1098956382188781582) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 1108015258624950354) (lf 14832853197) (lf 14832853197)) (lf 3244315) (lf 7600842277067709333544)))) (node (node (node (node (lf 4764803079) (lf 7822257256844736544822) (lf 4764803079) (lf 4764803079)) (node (lf 12416622745) (lf 909805195021041678) (lf 12416622745) (lf 12416622745)) (lf 17114587343) (lf 3309867)) (node (node (lf 3557007385) (lf 134151224066070) (lf 3557007385) (lf 3557007385)) (node (lf 1564857) (lf 137447141425174) (lf 1564857) (lf 1564857)) (lf 68726792233005) (lf 3506545)) (node (node (lf 1315079681447624741) (lf 630578719320277000) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1695823) (lf 1125990074983956516) (lf 1695823) (lf 1695823)) (lf 8523817079) (lf 8855419019271705673744)) (node (node (lf 25841409253391) (lf 738667307118805004) (lf 25841409253391) (lf 25841409253391)) (node (lf 16510599383) (lf 909834882371895364) (lf 16510599383) (lf 16510599383)) (lf 1153061708849987774) (lf 9371927859933582409756))) (node (node (node (lf 9740205143287027277830) (lf 9371927886321861476428) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16845889723) (lf 4697833494) (lf 16845889723) (lf 16845889723)) (lf 1810649) (lf 3227973)) (node (node (lf 10256777044238889312262) (lf 909817295487451172) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 125358554284229) (lf 91266847391770) (lf 125358554284229) (lf 125358554284229)) (lf 130307497500845) (lf 3342715)) (node (node (lf 10920724719606218145800) (lf 738665108095582216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 122059751022734) (lf 9076680881059448520742) (lf 122059751022734) (lf 122059751022734)) (lf 2039929) (lf 6346391615862070296604)) (node (node (lf 3288670225) (lf 765688907164893196) (lf 3288670225) (lf 3288670225)) (node (lf 51133398278171) (lf 1062960569982206022) (lf 51133398278171) (lf 51133398278171)) (lf 3318163) (lf 6863008537417445982238))) (node (node (node (lf 94568470151309) (lf 765700456466169864) (lf 94568470151309) (lf 94568470151309)) (node (lf 16980091067) (lf 1062940778772611094) (lf 16980091067) (lf 16980091067)) (lf 15906676933) (lf 3457359)) (node (node (lf 1286173) (lf 909820594022334506) (lf 1286173) (lf 1286173)) (node (lf 14564270277) (lf 134148203790362) (lf 14564270277) (lf 14564270277)) (lf 1974385) (lf 6641530507245635469328)) (node (node (lf 163830319906859) (lf 747672312316477448) (lf 163830319906859) (lf 163830319906859)) (node (lf 1522266157846528083) (lf 1125991174495682598) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204713140459) (lf 8043537106642709839900)) (node (node (lf 16308986039) (lf 1098955282677645324) (lf 16308986039) (lf 16308986039)) (node (lf 137453719216330) (lf 137447141654598) (lf 137453719216330) (lf 137453719216330)) (lf 3457297) (lf 8855364983772758523934))) (node (node (node (lf 95668115996815) (lf 1125988426924900364) (lf 95668115996815) (lf 95668115996815)) (node (lf 17114325179) (lf 1126007667169984534) (lf 17114325179) (lf 17114325179)) (lf 16174882985) (lf 3473761)) (node (node (lf 86441664369572614550798350) (lf 135250735710278) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 44535388921925) (lf 7231871364596804927524) (lf 44535388921925) (lf 44535388921925)) (lf 1675405039931916340) (lf 9297933711458680799248)) (node (node (lf 90673421238059478307651596) (lf 1098953083654291464) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134154915848388) (lf 1098971775351963690) (lf 134154915848388) (lf 134154915848388)) (lf 139105067245805) (lf 7822257242551085383708)) (node (node (lf 135802102669479) (lf 78070023405582) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353237) (lf 137447141654610) (lf 16980353237) (lf 16980353237)) (lf 3391773) (lf 8043618180232095678508)))) (node (node (node (node (lf 2617434119) (lf 8043681238323460374586) (lf 2617434119) (lf 2617434119)) (node (lf 1531963) (lf 1098956382189174798) (lf 1531963) (lf 1531963)) (lf 778329) (lf 3359031)) (node (node (lf 151736094523416) (lf 93469293232154) (lf 151736094523416) (lf 151736094523416)) (node (lf 1548449) (lf 134148204118038) (lf 1548449) (lf 1548449)) (lf 132507057873101) (lf 3309941)) (node (node (lf 99517413531813) (lf 738665108095549448) (lf 99517413531813) (lf 99517413531813)) (node (lf 61029271330891) (lf 90167336124452) (lf 61029271330891) (lf 61029271330891)) (lf 140204444672243) (lf 5829873772398985314328)) (node (node (lf 97318524510375) (lf 909804095509020684) (lf 97318524510375) (lf 97318524510375)) (node (lf 5973385241) (lf 9224281871739832057924) (lf 5973385241) (lf 5973385241)) (lf 1056881) (lf 6862963501421172195358))) (node (node (node (lf 109962438246537) (lf 8855419057754612645974) (lf 109962438246537) (lf 109962438246537)) (node (lf 4094124085) (lf 7382188054) (lf 4094124085) (lf 4094124085)) (lf 1777825) (lf 3162439)) (node (node (lf 5972893705) (lf 765703206922960934) (lf 5972893705) (lf 5972893705)) (node (lf 5839069255) (lf 93463186325530) (lf 5839069255) (lf 5839069255)) (lf 9298240007368015970476) (lf 3441021)) (node (node (lf 92919941079177) (lf 909801896485797896) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448841) (lf 1062940778772873254) (lf 5436448841) (lf 5436448841)) (lf 16712130805) (lf 6862900449926877265948)) (node (node (lf 11879702697) (lf 882782500161093644) (lf 11879702697) (lf 11879702697)) (node (lf 52232909840411) (lf 1126010965704917062) (lf 52232909840411) (lf 52232909840411)) (lf 3482023) (lf 7600896314765679738910))) (node (node (node (lf 918828892453732493) (lf 88519813513224) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12684992669) (lf 882798990016725014) (lf 12684992669) (lf 12684992669)) (lf 15369543845) (lf 3277139)) (node (node (lf 33537051025421) (lf 107762944622660) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663051) (lf 111058056986650) (lf 1663051) (lf 1663051)) (lf 13577380161132323012656) (lf 7895909104260166680592)) (node (node (lf 129204361732267) (lf 882780298453483528) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 1107976775717994534) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026) (lf 8043555121041219354652)) (node (node (lf 1482805) (lf 9224470992137856385036) (lf 1482805) (lf 1482805)) (node (lf 8389369947) (lf 1062960569982271562) (lf 8389369947) (lf 8389369947)) (lf 3277077) (lf 8043744273325080887326))) (node (node (node (lf 113261375897743) (lf 765700456868823054) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819226783) (lf 7382548502) (lf 12819226783) (lf 12819226783)) (lf 131956697792680) (lf 3178861)) (node (node (lf 999903581619609742) (lf 111061479833674) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 59928551661581) (lf 765702101304426532) (lf 59928551661581) (lf 59928551661581)) (lf 134706483601589) (lf 7527109330774125920272)) (node (node (lf 103915460059277) (lf 8707773004689676255240) (lf 103915460059277) (lf 103915460059277)) (node (lf 65426915254355) (lf 93465871007786) (lf 65426915254355) (lf 65426915254355)) (lf 9445872513899808129212) (lf 9150422815860589019164)) (node (node (lf 135802505322663) (lf 738668409717555214) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 1126035154961088622) (lf 1826911) (lf 1826911)) (lf 3473695) (lf 9298122878036193493036)))) (node (node (node (node (lf 13745036271623) (lf 7896161328929044070458) (lf 13745036271623) (lf 13745036271623)) (node (lf 67624193450011) (lf 78072708218894) (lf 67624193450011) (lf 67624193450011)) (lf 1056857) (lf 3375425)) (node (node (lf 17044108140551) (lf 10805198874) (lf 17044108140551) (lf 17044108140551)) (node (lf 1613893) (lf 882795691481792538) (lf 1613893) (lf 1613893)) (lf 130307900154029) (lf 3449251)) (node (node (lf 1368103) (lf 74771488489480) (lf 1368103) (lf 1368103)) (node (lf 61029271330831) (lf 1107975676206366756) (lf 61029271330831) (lf 61029271330831)) (lf 140204444672183) (lf 8043492068447412797464)) (node (node (lf 105015105872015) (lf 76971317084172) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384981) (lf 1126007667170099268) (lf 14564384981) (lf 14564384981)) (lf 2105585) (lf 6862972508620426952734))) (node (node (node (lf 24740957921293) (lf 9372081028500401651824) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094074925) (lf 90164651393046) (lf 4094074925) (lf 4094074925)) (lf 1990885) (lf 3162443)) (node (node (lf 32437673631771) (lf 141298384814118) (lf 32437673631771) (lf 32437673631771)) (node (lf 5839052807) (lf 107757643005978) (lf 5839052807) (lf 5839052807)) (lf 69826572574799) (lf 3359103)) (node (node (lf 11342766217) (lf 1107960283042889736) (lf 11342766217) (lf 11342766217)) (node (lf 7583965201) (lf 1125991174495584294) (lf 7583965201) (lf 7583965201)) (lf 69827377979483) (lf 7822131141761518780444)) (node (node (lf 11879653521) (lf 76973196492812) (lf 11879653521) (lf 11879653521)) (node (lf 67626072694811) (lf 135247849734214) (lf 67626072694811) (lf 67626072694811)) (lf 3244301) (lf 8855274911780210950174))) (node (node (node (lf 43432789811215) (lf 1125988426656464904) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341791) (lf 93465870680086) (lf 4228341791) (lf 4228341791)) (lf 974919) (lf 3359067)) (node (node (lf 120957017759884) (lf 1126007669787672644) (lf 120957017759884) (lf 120957017759884)) (node (lf 120410416455883) (lf 134148203888666) (lf 120410416455883) (lf 120410416455883)) (lf 16846332147) (lf 9371648630159615164432)) (node (node (lf 128654538801323) (lf 882780301137838088) (lf 128654538801323) (lf 128654538801323)) (node (lf 64327135158341) (lf 882798990956462122) (lf 64327135158341) (lf 64327135158341)) (lf 68727732084845) (lf 8043564128240474112028)) (node (node (lf 12685058213) (lf 78070023372814) (lf 12685058213) (lf 12685058213)) (node (lf 8389369933) (lf 1107996566927294538) (lf 8389369933) (lf 8389369933)) (lf 3277079) (lf 9371927861033094037534))) (node (node (node (lf 82208726765350394861289480) (lf 88520216395790) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 516153) (lf 111056177938454) (lf 516153) (lf 516153)) (lf 15906726059) (lf 3342701)) (node (node (lf 270361) (lf 134151224066130) (lf 270361) (lf 270361)) (node (lf 112713566560397) (lf 882795694300626980) (lf 112713566560397) (lf 112713566560397)) (lf 136905641074869) (lf 9371783738148436525072)) (node (node (lf 130303739076749) (lf 1062924286098554888) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 1125993373519167530) (lf 47834326425623) (lf 47834326425623)) (lf 69826975227999) (lf 8043699236229295472668)) (node (node (lf 3825541145) (lf 747675610851360782) (lf 3825541145) (lf 3825541145)) (lf 6376087583) (lf 3260709) (lf 8043708253324154880046))))) (node (node (node (node (node (lf 1006706695) (lf 7896161325630509187124) (lf 1006706695) (lf 1006706695)) (node (lf 12416639129) (lf 8707745986390446866446) (lf 12416639129) (lf 12416639129)) (lf 14967070927) (lf 3522857)) (node (node (lf 6493974569610265067656) (lf 10805198870) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1056817) (lf 129749620506646) (lf 1056817) (lf 1056817)) (lf 1941613) (lf 3408241)) (node (node (lf 1319057) (lf 141303753916526) (lf 1319057) (lf 1319057)) (node (lf 8117504253868195217548) (lf 90167336026148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9150688575524852891828) (lf 8043708236831480463376)) (node (node (lf 8707709974640019669132) (lf 1125974681821495304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135254830153943) (lf 1098986069003124804) (lf 135254830153943) (lf 135254830153943)) (lf 1153061709118619838) (lf 8855419025868775440412))) (node (node (node (lf 40134926016521) (lf 9371927876426256826426) (lf 40134926016521) (lf 40134926016521)) (node (lf 16845873339) (lf 1107963581578461198) (lf 16845873339) (lf 16845873339)) (lf 1827033) (lf 3522881)) (node (node (lf 47830836371463) (lf 135250735710234) (lf 47830836371463) (lf 47830836371463)) (node (lf 125907840344261) (lf 91264163037210) (lf 125907840344261) (lf 125907840344261)) (lf 132507057627309) (lf 3219847)) (node (node (lf 12215238823) (lf 1098953083653898248) (lf 12215238823) (lf 12215238823)) (node (lf 999913480378728590) (lf 8707745999584586399782) (lf 999913480378728590) (lf 999913480378728590)) (lf 1144050661371822262) (lf 8043744270026546003992)) (node (node (lf 855780147877691534) (lf 747674509460684812) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564270233) (lf 1126007667170328644) (lf 14564270233) (lf 14564270233)) (lf 3252619) (lf 6862999530218191224862))) (node (node (node (lf 1207006484530167821) (lf 137449759055994) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8389107741) (lf 882796790993436694) (lf 8389107741) (lf 8389107741)) (lf 1876165) (lf 3457357)) (node (node (lf 1270064574955225115) (lf 1107976778603741222) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12101460473106039095304) (lf 5503500314) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 7449731119) (lf 6862873421732043227152)) (node (node (lf 1400875) (lf 738665113061720072) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 91266847752230) (lf 14027432137) (lf 14027432137)) (lf 1702428837122097210) (lf 9297870667660967264284)) (node (node (lf 1532085) (lf 9224281840953506480140) (lf 1532085) (lf 1532085)) (node (lf 122060556427466) (lf 1126029657402867782) (lf 122060556427466) (lf 122060556427466)) (lf 3375377) (lf 8043699237328807100446))) (node (node (node (lf 9961593105863934074886) (lf 88520081948684) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12819325111) (lf 107759522054166) (lf 12819325111) (lf 12819325111)) (lf 15369576617) (lf 3375457)) (node (node (lf 34636696870927) (lf 10805428294) (lf 34636696870927) (lf 34636696870927)) (node (lf 128657491853515) (lf 137447141654554) (lf 128657491853515) (lf 128657491853515)) (lf 2007157) (lf 6862963493724590800912)) (node (node (lf 59926403964965) (lf 74772294189064) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206597) (lf 93463991861290) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792889672658288700) (lf 7379535384781250838556)) (node (node (lf 11437512784544570728470) (lf 1107963581577740302) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16980353243) (lf 1126029657402867794) (lf 16980353243) (lf 16980353243)) (lf 3277083) (lf 8043618178033072422952)))) (node (node (node (node (lf 1543626759) (lf 8043618185729653817398) (lf 1543626759) (lf 1543626759)) (node (lf 16711622837) (lf 78070829072398) (lf 16711622837) (lf 16711622837)) (lf 14966972575) (lf 3326251)) (node (node (lf 5704491033) (lf 137449758998550) (lf 5704491033) (lf 5704491033)) (node (lf 1564849) (lf 129749754937366) (lf 1564849) (lf 1564849)) (lf 1639378441600868428) (lf 3539313)) (node (node (lf 160531650773029) (lf 630578720125583368) (lf 160531650773029) (lf 160531650773029)) (node (lf 61028331806795) (lf 909817290185850916) (lf 61028331806795) (lf 61028331806795)) (lf 69827109511223) (lf 9298140877041540218896)) (node (node (lf 61026049810471) (lf 747674506507763724) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777753) (lf 8707773037675025088580) (lf 1777753) (lf 1777753)) (lf 1056895) (lf 9372080982320913285148))) (node (node (node (lf 9740205152083657170950) (lf 9372081008709192351820) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 138001528610987) (lf 111055640674326) (lf 138001528610987) (lf 138001528610987)) (lf 1810641) (lf 3260741)) (node (node (lf 1253401) (lf 90170758676516) (lf 1253401) (lf 1253401)) (node (lf 125358554316997) (lf 1107976775717404698) (lf 125358554316997) (lf 125358554316997)) (lf 139104127393965) (lf 3375485)) (node (node (lf 10920724719606218129416) (lf 747672307484540936) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 122059683872910) (lf 9224254833649393369126) (lf 122059683872910) (lf 122059683872910)) (lf 113643749955258445950812216) (lf 6420178592157042720796)) (node (node (lf 7583703081) (lf 765688907970199564) (lf 7583703081) (lf 7583703081)) (node (lf 51133398212635) (lf 111058056986694) (lf 51133398212635) (lf 51133398212635)) (lf 3326211) (lf 8043600158137004769310))) (node (node (node (lf 112160656195725) (lf 882794046778015752) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685058221) (lf 91266847391766) (lf 12685058221) (lf 12685058221)) (lf 15906676901) (lf 3162451)) (node (node (lf 1946378253) (lf 93469293559850) (lf 1946378253) (lf 1946378253)) (node (lf 119310502109321) (lf 135247849635866) (lf 119310502109321) (lf 119310502109321)) (lf 62129856946257) (lf 6715317483540607893520)) (node (node (lf 163831125213227) (lf 7231889363602151653384) (lf 163831125213227) (lf 163831125213227)) (node (lf 185823237144659) (lf 9076861025044543668262) (lf 185823237144659) (lf 185823237144659)) (lf 139105067163835) (lf 6862963500321660567580)) (node (node (lf 1990839) (lf 1062926485256241164) (lf 1990839) (lf 1990839)) (node (lf 137453853434058) (lf 1108019656671526982) (lf 137453853434058) (lf 137453853434058)) (lf 3490065) (lf 9298086841542593069086))) (node (node (node (lf 113260302041231) (lf 88520215707662) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819292335) (lf 111055641034774) (lf 12819292335) (lf 12819292335)) (lf 16711753897) (lf 3490145)) (node (node (lf 86441664369572614550765582) (lf 141303753916486) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 59928551710789) (lf 747687702794911780) (lf 59928551710789) (lf 59928551710789)) (lf 1675407238955171892) (lf 9371720687753653223440)) (node (node (lf 103915460059301) (lf 1107960283043250184) (lf 103915460059301) (lf 103915460059301)) (node (lf 134155184283844) (lf 1107978974740922410) (lf 134155184283844) (lf 134155184283844)) (lf 139105067245757) (lf 7896044218846057807900)) (node (node (lf 12819292327) (lf 7231862345302922264590) (lf 12819292327) (lf 12819292327)) (node (lf 14832803997) (lf 1126035154961088594) (lf 14832803997) (lf 14832803997)) (lf 3473693) (lf 7822338316140471222316)))) (node (node (node (node (lf 4764917767) (lf 8043699252721969889338) (lf 4764917767) (lf 4764917767)) (node (lf 33539064422427) (lf 1107963581578133518) (lf 33539064422427) (lf 33539064422427)) (lf 778321) (lf 3359035)) (node (node (lf 151738242007064) (lf 107762944606234) (lf 151738242007064) (lf 151738242007064)) (node (lf 1515681) (lf 135247849963542) (lf 1515681) (lf 1515681)) (lf 132507057873069) (lf 3252619)) (node (node (lf 125355869667493) (lf 747672307484508168) (lf 125355869667493) (lf 125355869667493)) (node (lf 52232104534031) (lf 1098968476817178660) (lf 52232104534031) (lf 52232104534031)) (lf 136905775538391) (lf 6862891440528599253016)) (node (node (lf 97318524477583) (lf 76971317051404) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120901705) (lf 1062957271447388228) (lf 8120901705) (lf 8120901705)) (lf 2105599) (lf 8043555122140730982430))) (node (node (node (lf 109962438312073) (lf 9371927891819419615318) (lf 109962438312073) (lf 109962438312073)) (node (lf 4094124077) (lf 134148203429910) (lf 4094124077) (lf 4094124077)) (lf 1712289) (lf 3424585)) (node (node (lf 84628054252200188107210760) (lf 1157518573862993958) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4899528711) (lf 93465870680090) (lf 4899528711) (lf 4899528711)) (lf 9298240007367613317292) (lf 3473789)) (node (node (lf 11342766245) (lf 74772293828616) (lf 11342766245) (lf 11342766245)) (node (lf 5436448785) (lf 91266847653926) (lf 5436448785) (lf 5436448785)) (lf 16712130777) (lf 7379409283991684235292)) (node (node (lf 11879686313) (lf 909804095509413900) (lf 11879686313) (lf 11879686313)) (node (lf 67626341195803) (lf 129749620506694) (lf 67626341195803) (lf 67626341195803)) (lf 3514795) (lf 7822257243650597011486))) (node (node (node (lf 1171471) (lf 88519813742600) (lf 1171471) (lf 1171471)) (node (lf 16980091053) (lf 93463186325526) (lf 16980091053) (lf 16980091053)) (lf 974959) (lf 3293523)) (node (node (lf 51129237069837) (lf 909834887673495620) (lf 51129237069837) (lf 51129237069837)) (node (lf 181424653697099) (lf 1098989367538040858) (lf 181424653697099) (lf 181424653697099)) (lf 13577380161132188794928) (lf 8043483056850111528976)) (node (node (lf 129205167038635) (lf 7453367386077380771848) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972369477) (lf 1125991174495911974) (lf 48933972369477) (lf 48933972369477)) (lf 9298289549712696230074) (lf 9297933718055750565916)) (node (node (lf 7852171301) (lf 738668406630432782) (lf 7852171301) (lf 7852171301)) (node (lf 6241869853) (lf 111058057052234) (lf 6241869853) (lf 6241869853)) (lf 3293461) (lf 8855419026968287068190))) (node (node (node (lf 1187857) (lf 88520216068110) (lf 1187857) (lf 1187857)) (node (lf 17114325167) (lf 134148203790358) (lf 17114325167) (lf 17114325167)) (lf 136354744303784) (lf 3244397)) (node (node (lf 1318945) (lf 1107996569813041226) (lf 1318945) (lf 1318945)) (node (lf 100344827939109294114947084) (lf 882795691616272420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104933028069) (lf 7822257235954015617040)) (node (node (lf 130303739125901) (lf 9002920909869565952008) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106587159) (lf 1098971775352061994) (lf 48934106587159) (lf 48934106587159)) (lf 9445872510601273245884) (lf 9297996768450533867548)) (node (node (lf 3825655833) (lf 8707601871202370748430) (lf 3825655833) (lf 3825655833)) (lf 6376087639) (lf 3490079) (lf 9298140892434703007788)))) (node (node (node (node (lf 22541666164743) (lf 8043735281518988918842) (lf 22541666164743) (lf 22541666164743)) (node (lf 67623924883483) (lf 1098956382189273102) (lf 67623924883483) (lf 67623924883483)) (lf 729121) (lf 3408193)) (node (node (lf 30238650343447) (lf 17247649818) (lf 30238650343447) (lf 30238650343447)) (node (lf 178125984563269) (lf 90164651393050) (lf 178125984563269) (lf 178125984563269)) (lf 139104396091621) (lf 3473785)) (node (node (lf 3154436103) (lf 909801896485765128) (lf 3154436103) (lf 3154436103)) (node (lf 100949364644900102929432590) (lf 7231889380094826070054) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905775308983) (lf 6862963498122637312024)) (node (node (lf 855780697969082534) (lf 76973196132364) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14564384969) (lf 1062957271581818948) (lf 14564384969) (lf 14564384969)) (lf 3162371) (lf 8043564129339985739806))) (node (node (node (lf 42333143965709) (lf 88519813898248) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094074909) (lf 909817289648668694) (lf 4094074909) (lf 4094074909)) (lf 1990891) (lf 3244363)) (node (node (lf 50029859676187) (lf 909818394999078950) (lf 50029859676187) (lf 50029859676187)) (node (lf 12027664488512367419398) (lf 107759522054170) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 69826572574767) (lf 3383707)) (node (node (lf 11879653541) (lf 7231862342004387381256) (lf 11879653541) (lf 11879653541)) (node (lf 14027448525) (lf 909818389697478694) (lf 14027448525) (lf 14027448525)) (lf 69827377979451) (lf 7895918118056491204636)) (node (node (lf 16174686377) (lf 1098955282677547020) (lf 16174686377) (lf 16174686377)) (node (lf 67626072629275) (lf 137447141425222) (lf 67626072629275) (lf 67626072629275)) (lf 3293453) (lf 9150422816960100646942))) (node (node (node (lf 43433863553039) (lf 88520081489932) (lf 43433863553039) (lf 43433863553039)) (node (lf 8523341883) (lf 107756837699606) (lf 8523341883) (lf 8523341883)) (lf 974887) (lf 3391835)) (node (node (lf 120958896832669) (lf 111061479538758) (lf 120958896832669) (lf 120958896832669)) (node (lf 129206509478091) (lf 135247849734170) (lf 129206509478091) (lf 129206509478091)) (lf 2007283) (lf 6862900443329807499280)) (node (node (lf 128655344107691) (lf 9002893888271801679880) (lf 128655344107691) (lf 128655344107691)) (node (lf 5704933445) (lf 882798992835510314) (lf 5704933445) (lf 5704933445)) (lf 68727329366109) (lf 6862999529118679597084)) (node (node (lf 16443220149) (lf 909805195020648462) (lf 16443220149) (lf 16443220149)) (node (lf 6241755165) (lf 1126010965705211978) (lf 6241755165) (lf 6241755165)) (lf 3408153) (lf 9298239963929923944478))) (node (node (node (lf 82209907429036952849072140) (lf 1107974028549603342) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516145) (lf 1062960569982205974) (lf 516145) (lf 516145)) (lf 16846250187) (lf 3285391)) (node (node (lf 270353) (lf 135250735710290) (lf 270353) (lf 270353)) (node (lf 130305886871693) (lf 9002893903664964468772) (lf 130305886871693) (lf 130305886871693)) (lf 139104664461525) (lf 8043681215233716191248)) (node (node (lf 6936768500368374268044) (lf 74774173335560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65426781003799) (lf 909834881834991684) (lf 65426781003799) (lf 65426781003799)) (lf 115457138711704186634616894) (lf 9298077833243826683932)) (node (node (lf 8120639529) (lf 765690006676520974) (lf 8120639529) (lf 8120639529)) (lf 6376054863) (lf 3309861) (lf 7822239241346715402292))))) (node (node (node (node (node (lf 1543577607) (lf 9298113875234985246772) (lf 1543577607) (lf 1543577607)) (node (lf 16711622839) (lf 882783599672721422) (lf 16711622839) (lf 16711622839)) (lf 17114587351) (lf 3162411)) (node (node (lf 7674638256168252850312) (lf 129753177489430) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 96718788214909369626001440) (lf 7382646806) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930637) (lf 3457393)) (node (node (lf 1351717) (lf 137449758998638) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 1098968476817080356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298262528114529304756) (lf 8043744265628499492880)) (node (node (lf 8707709976289488437388) (lf 639588117598289932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16510550231) (lf 1107993268392083524) (lf 16510550231) (lf 16510550231)) (lf 9445881521099733975230) (lf 9150566931048665137180))) (node (node (node (lf 40134926082057) (lf 9298239979323086733370) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001394393259) (lf 90162369609750) (lf 138001394393259) (lf 138001394393259)) (lf 1827025) (lf 3547567)) (node (node (lf 47832447049751) (lf 137449758998554) (lf 47832447049751) (lf 47832447049751)) (node (lf 116561924391109) (lf 909818389160312858) (lf 116561924391109) (lf 116561924391109)) (lf 139104127590605) (lf 3244411)) (node (node (lf 1384489) (lf 1107960283042856968) (lf 1384489) (lf 1384489)) (node (lf 114363102478478) (lf 882796793812254758) (lf 114363102478478) (lf 114363102478478)) (lf 1117028513516011702) (lf 9372080980121890029592)) (node (node (lf 3288719377) (lf 747674511339733004) (lf 3288719377) (lf 3288719377)) (node (lf 1794139) (lf 9076897070334237114436) (lf 1794139) (lf 1794139)) (lf 3260675) (lf 7822230222052832739358))) (node (node (node (lf 112711552868493) (lf 725157614459142152) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685107381) (lf 91264163037206) (lf 12685107381) (lf 12685107381)) (lf 1876133) (lf 3490125)) (node (node (lf 1270064576834273307) (lf 882798996258062378) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12101460473106039078920) (lf 129749620408346) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 69826438094895) (lf 5829873768000938803216)) (node (node (lf 32438747504683) (lf 9002749773083725561864) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948557) (lf 1098969576328806438) (lf 16174948557) (lf 16174948557)) (lf 1702429936633724986) (lf 9371657643955939688476)) (node (node (lf 1990837) (lf 1062926485121810444) (lf 1990837) (lf 1990837)) (node (lf 137453853442267) (lf 134148204118086) (lf 137453853442267) (lf 137453853442267)) (lf 3408145) (lf 7896134291938117009438))) (node (node (node (lf 9961593105864873598982) (lf 141296640081932) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12819325103) (lf 1098986069003108374) (lf 12819325103) (lf 12819325103)) (lf 16712081609) (lf 3408225)) (node (node (lf 52228882915343) (lf 8657944646) (lf 52228882915343) (lf 52228882915343)) (node (lf 128657491869899) (lf 1126034055449444378) (lf 128657491869899) (lf 128657491869899)) (lf 68727597867061) (lf 7527046280379342618640)) (node (node (lf 59926403964941) (lf 1062924286098456584) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960776315076) (lf 1062942977796128810) (lf 120960776315076) (lf 120960776315076)) (lf 114852675792889672121417788) (lf 7527109337371195686940)) (node (node (lf 12416639143) (lf 738668406630465550) (lf 12416639143) (lf 12416639143)) (node (lf 14832853149) (lf 134148204118098) (lf 14832853149) (lf 14832853149)) (lf 3293467) (lf 7822230229749414133804)))) (node (node (node (node (lf 2617368583) (lf 7896161326730020814902) (lf 2617368583) (lf 2617368583)) (node (lf 12416524441) (lf 1062927584633339918) (lf 12416524441) (lf 12416524441)) (lf 17114587295) (lf 3391789)) (node (node (lf 5704687641) (lf 90170758299674) (lf 5704687641) (lf 5704687641)) (node (lf 1564833) (lf 1099008059235991574) (lf 1564833) (lf 1564833)) (lf 1639371844329504812) (lf 3178869)) (node (node (lf 160532187643941) (lf 7231763262812585050120) (lf 160532187643941) (lf 160532187643941)) (node (lf 61028197556295) (lf 909817292064899108) (lf 61028197556295) (lf 61028197556295)) (lf 8523800631) (lf 9371927853336512643088)) (node (node (lf 61026049810447) (lf 882782497342144524) (lf 61026049810447) (lf 61026049810447)) (node (lf 5973401673) (lf 909834884250943556) (lf 5973401673) (lf 5973401673)) (lf 1056893) (lf 6862945487022662680606))) (node (node (node (lf 92369178460297) (lf 8043744303011894837332) (lf 92369178460297) (lf 92369178460297)) (node (lf 16845856939) (lf 5503139862) (lf 16845856939) (lf 16845856939)) (lf 1810593) (lf 3293509)) (node (node (lf 1677910025) (lf 90170758905892) (lf 1677910025) (lf 1677910025)) (node (lf 47834058006599) (lf 1125991174495322138) (lf 47834058006599) (lf 47834058006599)) (lf 9298240007368016167116) (lf 3391869)) (node (node (lf 97318121824421) (lf 882780298318921736) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465225) (lf 909818389160575014) (lf 5436465225) (lf 5436465225)) (lf 13872528070710259286072) (lf 6641539521041959993372)) (node (node (lf 7583703057) (lf 882782497476739084) (lf 7583703057) (lf 7583703057)) (node (lf 67626206978075) (lf 1098989367538040902) (lf 67626206978075) (lf 67626206978075)) (lf 3350935) (lf 7379535385880762466334))) (node (node (node (lf 112161729937549) (lf 88519813414920) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685058205) (lf 1107976775717404694) (lf 12685058205) (lf 12685058205)) (lf 16443547845) (lf 3195219)) (node (node (lf 4093878299) (lf 93469293789226) (lf 4093878299) (lf 4093878299)) (node (lf 13490495625) (lf 137447141326874) (lf 13490495625) (lf 13490495625)) (lf 62129856946225) (lf 6862891436130552741904)) (node (node (lf 163831125229611) (lf 765686708141637640) (lf 163831125229611) (lf 163831125229611)) (node (lf 185823505580115) (lf 9224434977634488516646) (lf 185823505580115) (lf 185823505580115)) (lf 140204578791611) (lf 7527046286976412385308)) (node (node (lf 1990843) (lf 1107962482066833420) (lf 1990843) (lf 1990843)) (node (lf 6241869909) (lf 1126034055449444422) (lf 6241869909) (lf 6241869909)) (lf 3522833) (lf 7896161313535881281566))) (node (node (node (lf 113261375783055) (lf 738678859104550926) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819292319) (lf 5503500310) (lf 12819292319) (lf 12819292319)) (lf 136355549839560) (lf 3514795)) (node (node (lf 104464343359630) (lf 137449758998598) (lf 104464343359630) (lf 104464343359630)) (node (lf 42336231399437) (lf 747687705479266340) (lf 42336231399437) (lf 42336231399437)) (lf 139104664576213) (lf 8043564121643404345360)) (node (node (lf 95119232770189) (lf 1125974681821167624) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269854716100) (lf 1125993373518839850) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9445872513900345131196) (lf 8043618171436002656284)) (node (node (lf 16577454263) (lf 738668408912248846) (lf 16577454263) (lf 16577454263)) (node (lf 16980353229) (lf 1108015258624966764) (lf 16980353229) (lf 16980353229)) (lf 3359007) (lf 8043699245025388494892)))) (node (node (node (node (lf 4765048839) (lf 9298077849736501100602) (lf 4765048839) (lf 4765048839)) (node (lf 67624059232283) (lf 1125977980356050958) (lf 67624059232283) (lf 67624059232283)) (lf 761945) (lf 3522875)) (node (node (lf 151738242203672) (lf 10805100570) (lf 151738242203672) (lf 151738242203672)) (node (lf 1450145) (lf 137447141654550) (lf 1450145) (lf 1450145)) (lf 139104127639757) (lf 3408249)) (node (node (lf 125356406538405) (lf 765686706262425608) (lf 125356406538405) (lf 125356406538405)) (node (lf 61028197556239) (lf 1062939679395774500) (lf 61028197556239) (lf 61028197556239)) (lf 136905775538359) (lf 8043483061248158040088)) (node (node (lf 105015105904807) (lf 1062926485121318924) (lf 105015105904807) (lf 105015105904807)) (node (lf 5973286937) (lf 107759522168900) (lf 5973286937) (lf 5973286937)) (lf 2105597) (lf 9297933719155262193694))) (node (node (node (lf 900812294652559497) (lf 9298239996915272777818) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094124061) (lf 135247849275414) (lf 4094124061) (lf 4094124061)) (lf 9445732885817342951584) (lf 3457353)) (node (node (lf 101165808427144) (lf 882796797234806822) (lf 101165808427144) (lf 101165808427144)) (node (lf 5839118407) (lf 107756837699610) (lf 5839118407) (lf 5839118407)) (lf 8523751535) (lf 3506557)) (node (node (lf 11879653543) (lf 1062924286098096136) (lf 11879653543) (lf 11879653543)) (node (lf 7583965257) (lf 1098969576328708134) (lf 7583965257) (lf 7583965257)) (lf 9445854497302812229816) (lf 7526983236581629083676)) (node (node (lf 11879686289) (lf 76971317444620) (lf 11879686289) (lf 11879686289)) (node (lf 67626072694859) (lf 7382646854) (lf 67626072694859) (lf 67626072694859)) (lf 3547567) (lf 7896044219945569435678))) (node (node (node (lf 17043571204103) (lf 1098966828892192776) (lf 17043571204103) (lf 17043571204103)) (node (lf 4228341815) (lf 93463991631894) (lf 4228341815) (lf 4228341815)) (lf 909383) (lf 3342675)) (node (node (lf 85837127663781805736280076) (lf 107762944720964) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 181425459003467) (lf 129749620506650) (lf 181425459003467) (lf 181425459003467)) (lf 1153054011597390000) (lf 8855139796094808195088)) (node (node (lf 129205167055019) (lf 882780299258789896) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610195) (lf 882798990151155754) (lf 64327403610195) (lf 64327403610195)) (lf 9372076526007534436538) (lf 9371720694350722990108)) (node (node (lf 12416622757) (lf 747675606019391502) (lf 12416622757) (lf 12416622757)) (node (lf 8389369941) (lf 1098989367538106442) (lf 8389369941) (lf 8389369941)) (lf 3326229) (lf 9150566932148176764958))) (node (node (node (lf 9346855575561) (lf 909815644944941070) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325151) (lf 135247849635862) (lf 17114325151) (lf 17114325151)) (lf 16846266603) (lf 3260781)) (node (node (lf 270367) (lf 1126010968322555978) (lf 270367) (lf 270367)) (node (lf 114912724082829) (lf 7453367401470543560740) (lf 114912724082829) (lf 114912724082829)) (lf 139104933028053) (lf 8043618164838932889616)) (node (node (lf 97318390243469) (lf 9076707886164538376200) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 1125993373518938154) (lf 52232641470535) (lf 52232641470535)) (lf 2089087) (lf 9371783744745506291740)) (node (node (lf 3825639449) (lf 738668411596603406) (lf 3825639449) (lf 3825639449)) (lf 6376087631) (lf 3178789) (lf 9372080991117006307372)))) (node (node (node (node (lf 40133852209159) (lf 8855419042361449857082) (lf 40133852209159) (lf 40133852209159)) (node (lf 11585104751533025091626) (lf 1062927584767868942) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1056849) (lf 3440961)) (node (node (lf 47830836387863) (lf 129753177489434) (lf 47830836387863) (lf 47830836387863)) (node (lf 178126521434181) (lf 90165456699418) (lf 178126521434181) (lf 178126521434181)) (lf 132507057823917) (lf 3506553)) (node (node (lf 100617059377319) (lf 74772293795848) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 765703200816054310) (lf 114912858300559) (lf 114912858300559)) (lf 140204310421719) (lf 7527046284777389129752)) (node (node (lf 792729753094504590) (lf 7231862344203410636812) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16711885015) (lf 9003074065242245660740) (lf 16711885015) (lf 16711885015)) (lf 3187075) (lf 8855220868584682405918))) (node (node (node (lf 42334217707533) (lf 88520082333708) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107765) (lf 90165456699414) (lf 8389107765) (lf 8389107765)) (lf 16242262244) (lf 3260747)) (node (node (lf 50031738724379) (lf 91270270304294) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 1098986069003108378) (lf 1646665) (lf 1646665)) (lf 62129856700463) (lf 3506559)) (node (node (lf 101716168319113) (lf 738665110377365512) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448521) (lf 909818391576526886) (lf 14027448521) (lf 14027448521)) (lf 68727731871803) (lf 8043492070646436053020)) (node (node (lf 12550856885) (lf 1107962482066505740) (lf 12550856885) (lf 12550856885)) (node (lf 104576584825608357357895706) (lf 129749754937414) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326221) (lf 9297996769550045495326))) (node (node (node (lf 43433863667727) (lf 765700456734605324) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228309023) (lf 909834881834975254) (lf 4228309023) (lf 4228309023)) (lf 581671) (lf 3440987)) (node (node (lf 17044242358287) (lf 10805198918) (lf 17044242358287) (lf 17044242358287)) (node (lf 129207314784459) (lf 129749754937370) (lf 129207314784459) (lf 129207314784459)) (lf 16846348531) (lf 8043492064049366286352)) (node (node (lf 128655344124075) (lf 9076680864566774104072) (lf 128655344124075) (lf 128655344124075)) (node (lf 7852433491) (lf 9002893906963499352106) (lf 7852433491) (lf 7852433491)) (lf 68727329366077) (lf 8043591149838238384156)) (node (node (lf 16443154597) (lf 78070828679182) (lf 16443154597) (lf 16443154597)) (node (lf 8389369885) (lf 129749754937426) (lf 8389369885) (lf 8389369885)) (lf 3424537) (lf 9372026940224896368670))) (node (node (node (lf 82209907429036952849072136) (lf 1125988427059118094) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 499769) (lf 111058056986646) (lf 499769) (lf 499769)) (lf 16846250155) (lf 3309935)) (node (node (lf 1319071) (lf 137449758998610) (lf 1319071) (lf 1319071)) (node (lf 130306960629957) (lf 909817289648947236) (lf 130306960629957) (lf 130306960629957)) (lf 139104664461493) (lf 8043699229632225706000)) (node (node (lf 8707709976289488486564) (lf 1098953083654389768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426780905495) (lf 107757643022404) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186097745982) (lf 8043708243428550230044)) (node (node (lf 8120639513) (lf 882783596988366862) (lf 8120639513) (lf 8120639513)) (lf 8523604055) (lf 3326245) (lf 7822257255745224917044))))) (node (node (node (node (node (lf 2617319431) (lf 8043744285419708792884) (lf 2617319431) (lf 2617319431)) (node (lf 12416622761) (lf 9002893891570336563214) (lf 12416622761) (lf 12416622761)) (lf 14967038111) (lf 3244331)) (node (node (lf 7674638256168252833928) (lf 10805428246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564861) (lf 134148203888662) (lf 1564861) (lf 1564861)) (lf 68727060930605) (lf 3482023)) (node (node (lf 29140078370853) (lf 1126035157578367094) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898083468) (lf 1107975676206039076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023543) (lf 9298122862643030704144)) (node (node (lf 1433647) (lf 639588118403596300) (lf 1433647) (lf 1433647)) (node (lf 135254830153943) (lf 1126007667170000964) (lf 135254830153943) (lf 135254830153943)) (lf 1153061709118423230) (lf 9298140883638609985564))) (node (node (node (lf 9740061028098951421958) (lf 9298140910026889052236) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12819325099) (lf 107756703137814) (lf 12819325099) (lf 12819325099)) (lf 1826977) (lf 3178821)) (node (node (lf 10256632915856673923078) (lf 765702107411333156) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125358017413317) (lf 91264968343578) (lf 125358017413317) (lf 125358017413317)) (lf 139104127590573) (lf 3309947)) (node (node (lf 22542605918217) (lf 1125974681820774408) (lf 22542605918217) (lf 22542605918217)) (node (lf 999913480378728590) (lf 9002893904764476096550) (lf 999913480378728590) (lf 999913480378728590)) (lf 1144050111280234678) (lf 6198817663272125448220)) (node (node (lf 3288702993) (lf 9224119711366920847372) (lf 3288702993) (lf 3288702993)) (node (lf 51133398278219) (lf 111056177938502) (lf 51133398278219) (lf 51133398278219)) (lf 3293443) (lf 8043591150937750011934))) (node (node (node (lf 112711552966797) (lf 88519813054472) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107373) (lf 91264968343574) (lf 12685107373) (lf 12685107373)) (lf 16443613413) (lf 3539277)) (node (node (lf 1270064576834289691) (lf 93469293461546) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 14027399365) (lf 7382548506) (lf 14027399365) (lf 14027399365)) (lf 13503584177088541343790) (lf 6346382602065745772560)) (node (node (lf 1342104577880981547) (lf 747672309632122888) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 50033618231379) (lf 1107976775717765158) (lf 50033618231379) (lf 50033618231379)) (lf 140204713140467) (lf 6862945485923151052828)) (node (node (lf 1532087) (lf 76973196591116) (lf 1532087) (lf 1532087)) (node (lf 1126021967399051466) (lf 135247849963590) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3440913) (lf 8043708244528061857822))) (node (node (node (lf 113811198713999) (lf 1107974028415385612) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325087) (lf 1107993268392067094) (lf 12819325087) (lf 12819325087)) (lf 16712081577) (lf 3440993)) (node (node (lf 52231030431771) (lf 17247879238) (lf 52231030431771) (lf 52231030431771)) (node (lf 1679437) (lf 1126035154961088538) (lf 1679437) (lf 1679437)) (lf 1675407239156768852) (lf 8043555114444149587984)) (node (node (lf 59926403915789) (lf 74774173237256) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184308437) (lf 93465870909482) (lf 134155184308437) (lf 134155184308437)) (lf 114852675792886373586534460) (lf 7600896313666168111132)) (node (node (lf 16577405111) (lf 882783596853805070) (lf 16577405111) (lf 16577405111)) (node (lf 14832804045) (lf 135247849963602) (lf 14832804045) (lf 14832804045)) (lf 3375389) (lf 7527109346167288709164)))) (node (node (node (node (lf 4764852231) (lf 8043744286519220420662) (lf 4764852231) (lf 4764852231)) (node (lf 16711622825) (lf 78072708120590) (lf 16711622825) (lf 16711622825)) (lf 778333) (lf 3522861)) (node (node (lf 5704687645) (lf 91270269943834) (lf 5704687645) (lf 5704687645)) (node (lf 1548465) (lf 1108015258624950294) (lf 1548465) (lf 1548465)) (lf 1639378441399271468) (lf 3277173)) (node (node (lf 160532187676709) (lf 74768535699464) (lf 160532187676709) (lf 160532187676709)) (node (lf 43435743043599) (lf 9002920925262728740900) (lf 43435743043599) (lf 43435743043599)) (lf 7986667575) (lf 9372080975723843518480)) (node (node (lf 61026049777679) (lf 76970511745036) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401625) (lf 9002920942854914785348) (lf 5973401625) (lf 5973401625)) (lf 1056889) (lf 8043537107742221467678))) (node (node (node (lf 109961364504713) (lf 9371909876321398472788) (lf 109961364504713) (lf 109961364504713)) (node (lf 1126004373065261226) (lf 129749620047894) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1777873) (lf 3342661)) (node (node (lf 3825410071) (lf 1098968479837356068) (lf 3825410071) (lf 3825410071)) (node (lf 5302198343) (lf 882798990016725018) (lf 5302198343) (lf 5302198343)) (lf 8855504637150434525356) (lf 3416479)) (node (node (lf 101716168335525) (lf 74771488522248) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436465169) (lf 91264968605734) (lf 5436465169) (lf 5436465169)) (lf 13872528070710125068344) (lf 6715326497336932417564)) (node (node (lf 11879702701) (lf 882782498282045452) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905995) (lf 1107996566926999622) (lf 52232909905995) (lf 52232909905995)) (lf 3449251) (lf 7527109338470707314718))) (node (node (node (lf 112161730035853) (lf 909815644542287880) (lf 112161730035853) (lf 112161730035853)) (node (lf 16980091061) (lf 1125991174495322134) (lf 16980091061) (lf 16980091061)) (lf 16443547813) (lf 3227987)) (node (node (lf 6241361947) (lf 1107978977626996778) (lf 6241361947) (lf 6241361947)) (node (lf 972891882211803272) (lf 111056177938458) (lf 972891882211803272) (lf 972891882211803272)) (lf 111225898279995991998988336) (lf 7526974222785304559632)) (node (node (lf 102816082665643) (lf 765686708946944008) (lf 102816082665643) (lf 102816082665643)) (node (lf 185823505596499) (lf 1098969576329035814) (lf 185823505596499) (lf 185823505596499)) (lf 9372081034555501002938) (lf 7822194192156302082076)) (node (node (lf 133053390700724) (lf 1125976880844750860) (lf 133053390700724) (lf 133053390700724)) (node (lf 6241869901) (lf 1126035154961088582) (lf 6241869901) (lf 6241869901)) (lf 3178773) (lf 8043735266125826129950))) (node (node (node (lf 927837191354318991) (lf 747686058359308302) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325175) (lf 129749620408342) (lf 17114325175) (lf 17114325175)) (lf 136355549839528) (lf 3539297)) (node (node (lf 122058542678175) (lf 111061479604298) (lf 122058542678175) (lf 122058542678175)) (node (lf 59928551710733) (lf 7231889378995314442276) (lf 59928551710733) (lf 59928551710733)) (lf 139104664576181) (lf 6862999522521609830416)) (node (node (lf 130303739125925) (lf 909801897023062024) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 909820588720734250) (lf 1761367) (lf 1761367)) (lf 9445872513900345000124) (lf 8855274910680699322396)) (node (node (lf 16577388711) (lf 7453223274187839537166) (lf 16577388711) (lf 16577388711)) (node (lf 14832738461) (lf 1126034055449444462) (lf 14832738461) (lf 14832738461)) (lf 3408159) (lf 9298077842039919706156)))) (node (node (node (node (lf 1122313) (lf 9371864826031473524794) (lf 1122313) (lf 1122313)) (node (lf 34638576050203) (lf 9002920913168100835342) (lf 34638576050203) (lf 34638576050203)) (lf 761937) (lf 3350935)) (node (node (lf 151738242203676) (lf 111061479538714) (lf 151738242203676) (lf 151738242203676)) (node (lf 9445588753034933305504) (lf 747687700647411738) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139104127639725) (lf 3424633)) (node (node (lf 125356406571173) (lf 882780298318888968) (lf 125356406571173) (lf 125356406571173)) (node (lf 61028197523471) (lf 9003074047650059616292) (lf 61028197523471) (lf 61028197523471)) (lf 140204444672215) (lf 6862900447727854010392)) (node (node (lf 96218744414351) (lf 76970511777804) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901657) (lf 1098986069003223108) (lf 8120901657) (lf 8120901657)) (lf 2105593) (lf 9371720695450234617886))) (node (node (node (lf 1155085) (lf 9372081016405773746266) (lf 1155085) (lf 1155085)) (node (lf 8389107771) (lf 882795691481792534) (lf 8389107771) (lf 8389107771)) (lf 1925349) (lf 3490121)) (node (node (lf 118759605141657) (lf 91270270205990) (lf 118759605141657) (lf 118759605141657)) (node (lf 47834057990151) (lf 909834881834975258) (lf 47834057990151) (lf 47834057990151)) (lf 7584211023) (lf 3539325)) (node (node (lf 12416524455) (lf 74774172876808) (lf 12416524455) (lf 12416524455)) (node (lf 5436416017) (lf 1107976775717666854) (lf 5436416017) (lf 5436416017)) (lf 2056315) (lf 7600770212876601507868)) (node (node (lf 16174686381) (lf 1062926485121712140) (lf 16174686381) (lf 16174686381)) (node (lf 50033349713947) (lf 134148203888710) (lf 50033349713947) (lf 50033349713947)) (lf 3211529) (lf 8043618172535514284062))) (node (node (node (lf 25840603766799) (lf 1107974028146950152) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341807) (lf 1062942977795899414) (lf 4228341807) (lf 4228341807)) (lf 909351) (lf 3473751)) (node (node (lf 103364831715468) (lf 107762944950340) (lf 103364831715468) (lf 103364831715468)) (node (lf 181425459019851) (lf 7382646810) (lf 181425459019851) (lf 181425459019851)) (lf 16577896691) (lf 9297861653864642740240)) (node (node (lf 102266259734699) (lf 8707745983091911983112) (lf 102266259734699) (lf 102266259734699)) (node (lf 51132995625029) (lf 7453367404769078444074) (lf 51132995625029) (lf 51132995625029)) (lf 2072701) (lf 6862972507520915324956)) (node (node (lf 16443187381) (lf 882783596853772302) (lf 16443187381) (lf 16443187381)) (node (lf 6241820701) (lf 1098989367538335818) (lf 6241820701) (lf 6241820701)) (lf 3211543) (lf 9298140884738121613342))) (node (node (node (lf 44531361898509) (lf 88520216166414) (lf 44531361898509) (lf 44531361898509)) (node (lf 516157) (lf 137447141326870) (lf 516157) (lf 516157)) (lf 15906726091) (lf 3309933)) (node (node (lf 270365) (lf 10805428306) (lf 270365) (lf 270365)) (node (lf 130305886871749) (lf 882795692421578788) (lf 130305886871749) (lf 130305886871749)) (lf 139104933028021) (lf 9297996761853464100880)) (node (node (lf 103915460010125) (lf 9224281838754483224584) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426781003847) (lf 1107978974741250090) (lf 65426781003847) (lf 65426781003847)) (lf 69827243729007) (lf 8043681221830785957916)) (node (node (lf 8120639541) (lf 747675608167006222) (lf 8120639541) (lf 8120639541)) (lf 8523604059) (lf 3227941) (lf 7896134300734210031662)))) (node (node (node (node (lf 22541666230281) (lf 9150566947541339553850) (lf 22541666230281) (lf 22541666230281)) (node (lf 11585104751533025091610) (lf 9003074035555431710734) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 106390194915959185433296928) (lf 3473729)) (node (node (lf 47830433718279) (lf 10805428250) (lf 47830433718279) (lf 47830433718279)) (node (lf 178126521466949) (lf 90167335747610) (lf 178126521466949) (lf 178126521466949)) (lf 139104396091597) (lf 3539321)) (node (node (lf 11678318759) (lf 1062924286098063368) (lf 11678318759) (lf 11678318759)) (node (lf 122609439694991) (lf 765703203500408870) (lf 122609439694991) (lf 122609439694991)) (lf 140204310192311) (lf 8043555118842196099096)) (node (node (lf 855780697969082510) (lf 738667309400621068) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14564368585) (lf 1098986069003452484) (lf 14564368585) (lf 14564368585)) (lf 3195139) (lf 9297942726354516951070))) (node (node (node (lf 42334217805837) (lf 10805583898) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009373) (lf 90167335747606) (lf 4094009373) (lf 4094009373)) (lf 1941733) (lf 3293515)) (node (node (lf 50031738740763) (lf 91270270533670) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453701) (lf 1126007667169984538) (lf 44535120453701) (lf 44535120453701)) (lf 8523735119) (lf 3539327)) (node (node (lf 11342749833) (lf 7453223270889304653832) (lf 11342749833) (lf 11342749833)) (node (lf 16174948559) (lf 9076707902657212792870) (lf 16174948559) (lf 16174948559)) (lf 69827243499579) (lf 8855148809891132719132)) (node (node (lf 1499317) (lf 1125976880844423180) (lf 1499317) (lf 1499317)) (node (lf 138003542139083) (lf 1099008059235991622) (lf 138003542139083) (lf 138003542139083)) (lf 3211535) (lf 9371783745845017919518))) (node (node (node (lf 9961448981879765196806) (lf 88520081850380) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4228243487) (lf 107757643005974) (lf 4228243487) (lf 4228243487)) (lf 16711983305) (lf 3539291)) (node (node (lf 34636696870935) (lf 129753177489478) (lf 34636696870935) (lf 34636696870935)) (node (lf 119860593524939) (lf 134148204118042) (lf 119860593524939) (lf 119860593524939)) (lf 2023667) (lf 9297870661063897497616)) (node (node (lf 1417261) (lf 9224254817156718952456) (lf 1417261) (lf 1417261)) (node (lf 7852433477) (lf 9076680883258471776298) (lf 7852433477) (lf 7852433477)) (lf 114852675792889672658419804) (lf 6863008536317934354460)) (node (node (lf 1098981675520925860) (lf 1062927584632946702) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853205) (lf 1099008059235991634) (lf 14832853205) (lf 14832853205)) (lf 3473689) (lf 9372080983420424912926))) (node (node (node (lf 82209907429036952849055752) (lf 107762944606230) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 499761) (lf 1098989367538040854) (lf 499761) (lf 499761)) (lf 15772246187) (lf 3342703)) (node (node (lf 1319069) (lf 1126029660020228204) (lf 1319069) (lf 1319069)) (node (lf 130305886822541) (lf 90165456977956) (lf 130305886822541) (lf 130305886822541)) (lf 139104664330421) (lf 9298077826646756917264)) (node (node (lf 8707655931444491223180) (lf 1125974681821265928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215052822) (lf 1062957271447289924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 115457138711701987074490430) (lf 8043735265026314502172)) (node (node (lf 12416639157) (lf 7453367389375915655182) (lf 12416639157) (lf 12416639157)) (lf 8523603999) (lf 3424553) (lf 8043618184630142189620))))))
set_option maxRecDepth 524288 in
private def p21113 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x230660985fa917307842d1c1230242061c09285a28eeb061c0a446bb830e048a2d1c5a3029119ce1ad86728d5f000c03a85a10b720102351c5a70d4317ec30486928d33058c17582d30d2b18e432085f50b5a1a4e08581490d1f04940c3811e8d1b13643ba468786b20d2a33dc451055519ce1a58c17053d19be26c8c268cdb0edc1a74661980a0b5a31bc6850cc518962c686948afb163464d423d8b1e08f2297c58f0a5d14b62c7852c81ab03dc06a457b8b1615ea07dc58b0af901e607d80788a57163c29545618b1a158203fc0fb00fd01ee07d807a89a7164426940b381f202ca2b1c58d0ac5159e2c685668abf16342af45658b1a1592267c591099d185631286148c1f189430746178cda18da2f9c66d0be5167e30b859e8bab185c2ea45bd8c2e16f22f2c6610bc9174e33085d28b7719842dd46438d0e190a319c6990c65196e357865a8cb31aec32c46698cf61a3a2f1c67b0bc5174633d85d08ccf1a4c33945b98d2616e22dbc6a30b6d1996350868c883f19bc20f46638cd2107a310c667083d187e332841e8b57198c20f42858c420a122cdc61f050900062cd80008b3f16ac00040f58b3e0002074c0f501d101f607d807c81d703d407545958b2a32822ccc0fb1921165e2c88c7686870e7c1a14593840e31a2043c103010d020e0818082810b040c04240d981fe036206bc0ff01ad03be07e80ee89ab166426a41ab8b2206aa05bc101016d15ce2ca85728b13164c2c445358b2e14d2078c0fd01e1161e2c985868b0b164c2c245838b26160a2b8c5950ae115be2ca856e8adb16542b6469787ca1a5a2ffc6990bfd188e142841f18b6188a30cc61905090cae14286250c450c96040804c83470cac2128324833b067414581a28d4f230464088b91182320435348eb81ba1f1a460c8c111d522e64738457117123ae473845311d5230622a845912051a9e5f98455118118fe2a286a70c7d302623c817302b516962d280008caf065c09141c9832e10f40e4812280c701d403146498c921a1c32b47f387760b5a376c54518560d3a305c60b0a8a185c35445c18fd214ec3f9405d8b821b7402e86ec8b83016402d879a80cb03740058065000230242e04ca389da13ec21e44d18b221342650c4ff07d215ba64fc595041613dc29a4c9d836a060264dc2430ac931d62218c74993311241534c9788920aaa60fc001183e030264ac19702b907ee0fd812a99270be402545cb8cda172a648c1ad067201ea647c4d7191b110421e4071832e01c2411c4d708791e2626d843c8eeb113421e47558eaa1e243ba80bf0e891d563aa87bf0176208a645c2a1060d30b661684d28eab02f405c87d88dd7086c0a5403f8eaa1b6401f86ea8eab00ec01e8754991311441544c818b2e164c0f78c808c3b0a14059861d0bbb1a642ee4c878c3a0a120e2c1c5022d32162ee86990b8d184635d86108bd317a406a423d89ca08f22e4c41f0bba1a6433345b18b6217222f6c6bb0bd9320e227811498eb0b341534829853e31d408645cd832e047a2dac5b50b99205e14d8c7502151a162d886848967205c29e8828896312cc21b84b08c6b1a6c34386349903137c2914c7d98fa0b1263fc10503bd31f614c836c8c0716d43014c7b827e044a63cc11103bd31de0d6833909a508f611e85668d2b090c1ee852f0ace1a54356c6af0d5931d62fd862d8cc218b2639c053033d11be088846e98e30d3c328c0010ca219ec2d24c6f97ea193a636c1d3021d31ae1da834c98d306cc088814098cb319411b82330ea531963a582410ee50d0e1a18c648b5f107c2d7866698cf107c2bd86b90cc51a5e12680db81fe036a2d7c5af0d2e14b20d0c11d0341319615082ce98c70e7c1b34c5f867a100c1f08c5f086a0b64630c39f05550f861ef83e10555186e30d828498bf0cf41914c5d89ba148262dc5b50cdd19ae2d786968bd3107c2f486af0cc91836357860c8b6716cc335841e8c8b19b432246b98d761ae22ebc6a30bad31661a68c57818e315632785e18d261782629c4430551314611484e103d6073a627c475095d313626e843c989711d4624c43f087902d608080b481db03f407648b388ea10f2458c8b111660a5a16dc2db0879311e1698c07980e052a622c4490879310e07e826701d931061a68c3f85aa30f6303864e8d4f19843534c3b88fa10f261cc47f087930de34985c09867061c6194c3588fe0b92619c47d1865184e35d8612986708b40ae4c318a6214922bfc58b0afd30be35785e8985b0a1434286870c3d30ae32786a58d261a92614c16d0091309e227843c984b137c21e465389be14922d4c34d0ca613ac2d486908ce31a84338459d829218142ce8671091d308e2ce86710915176633d85d89843302c16b45a18b42000260fcc090bc116b62d6860a8c7718242d3c0010b52169a2dfc6a30b7d181e349863a8b47181c08585a30bed17f62d685fc983b138421e4c1b85f20aaa60cc5f50c09305e313864a97f300045fc810e8b9f1a842e74c1581960312609c6610ca5304633d8650981f032c04b45f58d4217d2606c2d51817000431d8c098d261682603c609180b198431f4c038c72189e3508626980302040364bff85420c025fec10d17f700045fcc5f50d42166a5fbc16705de032c0214bf58d26181a5f9c45d08ae239a19ac18b029906ae19a81ab09a1) (ReplayFast.packedGroup 6 0x10041c0436186c20d8c21a4db185ee0b8a687c4d71a1d0aee26e84750aa9081e10382ba98af060c1dc8c568ad311d426c85690aa536be0018315184136b632082d69b5718ac6088da69b530be416f4da786b60d326d2c161181e043c615c5d10bf1150e1a68c2b0a85368e67c840305c5079e0f381d7039d3686219842d0602366a6cfc19b00d1367608180fd08ba115445f8d4f1199366e08180ff0095347e1bd8d1e99070774641478988821e22461c45d08b2230a6ccc35b1aa1365e2ac85a89b2b10cc2168caf087a10fc1834d93820603f40354d918ab20d7c0e984ea9b1f22dc22e8455117d2346468845511ad22de4718457116d362e08180fd01fe362a6c6c8950582211a6c5c04b05b201aa6c4c42708660c826c3c5310a01361646382c11091360e46e845511ed343644a8c8588b2228a45ac2430ac518c645a845d11a1081e686863083ff081c0ff8120803b174c31685a7012a007414e434f82f2045a0c1c3b9069d05fe0bf828f0305305e0d6833909a10e260fe83970166321403e43858712108c1c2452b83fa14aa0e2c3b9069905de21c81c482eb05d40bb82968b2b0d2c60b829c849f093c2ca4d8186f20d2a6bfc35f053a02546bec5d50c5d35ee20183289af3114408a40f184ea10340784d3f832a0a5a1f6c3ed1a7d35de0b6816f060d35d623f826b04c605726b9c2731ac935c62a7855509b215ca69fcd3f0ae20926124815a8cf7114433d82e3054e0e7c20183df067a10d26b7c3b518d135b668185629ad7061c0ac424582b6056408981171ad6091413281b1052d35ae08b8207022504f609e81149ad3044c1258114881310242c34d6785820a6a6b2c4090b1100ae056802a9ac30ed46b04d5d9aba32526b1c139023d358616b8c3d069d357e23c843c844b08940ad4201823e08040ae4d5d823e08060ac82630402091a6adc15d048e05626acc47f02b5091e0d98247052d15161dd85449aaf0d7c14e4d558baa1952098c103020204c40164d53820603f46a74d519a960a7a6a7c19700d13536173829e9a97305c1a64d49820603f40344d4785d60b4a6a2c1dd039d350e04083250096094406d4d4188f60b8a677c2050a2a312a20dc4150832106c29d825b19dd30be1ee86ad185e18342b280d5043605a20fbc1f709ca14aa67cc2f719f134fe12984ab0ae1118e231843c8d2b1a542b94d3d85fe0a9a62fc13703d20482353c6a718bd10d63538434852f1a9c14b4cad995a0a7269dc1630b4534e669287d69a6f02ec3b94d3598261a42699c8c1069911be237817c9a6305940a44c6787fe09846334d2f897212ec2a8479389ba30ea3c8c7790f8602e440947298e521e4c05e87909a5b016402b85509a57020401745eb81aa16642d885ea9a531a945fa814b0912150a693c21b0299349641080b90f0d348e1db834c980f301c16a4d218cce123268fc5770dd934762fa810e81431ed43d480a10e2d346e29c87be9a330be41704d17805a118c0174d1589120522689c5070af504360e9810c9a2318a45fa81469a1f111c21e45518aa20b4a686c6270539342e31d814c99ab304466a4d09824a057c085460b8c160532683c15f0291312623c8c489a0b11e40b981589a071ab430f46618cc21822680c2e706a219ea67fc3b5069d332e665864e99fb11dc17d82e099f70de43394cf988ee0b8267bc1ad067233d634484d2833b06740cf81b1024133ce0038011123133c61bd80a88b7b16f432045d988a61762677c5630d5a186a676c63b029533ae099812099d3032c02185b90b4117660d5845908b61762473c445087921962d285e30185218e4328863052d226e44d8899052d176622288e311ce2ccc0998cd30226045409081af049607fc2ec4ce78c760522672c35909d5338e0008627199d33861d080b6836f06dc26a4cdf8cd614ba66ec55d07a2188a66dc0070b3d336630382d499af32b46404cd586de0d2a669c133023d334617382aa8aa3154432041ab88a606aa629c2cd18a531de0048c76999f0bac14f4ccd879a0a7a102c2050a6906ae0d584591769332e5fa814a99930b9c16a4cc7809606bc128817c998b32b414f4cc3826e047a660ccad053532fe00285a498ef000c4f641ab88a606aa634c2d706af30f41a641ab8356116458141ab88a632dc1ab81ab08b22e04472c2eb0ce504d609a811e91c30d741a5469589b232321d7c3b718d10d1e61e82d683570ddc0b18b8111ca23840d5869502920d1c0c3862f0bfa31da1abc3af06ae316c65ec459158d0ebe65b835705ce110c0b182ab06a20eba613c65106950ebe613834a86af0ddc1bd8a7086a70aac1a8834c83570bac30486050c5a30142fa8671053e0a6c16982d5021612341a98357065a06ac1d78636997716f43174cb788b632da2a8c5ad0291153e2a8843b0a9d32e6093810a922700244894cb788b232d225ec2d3097a123265ac453166517ce2f98284996713846574cb198320522657c443087932b63138000831306240a44cab810200c2654c125024117661358296815302b400280a90bb21692653c0030b4d32962ab848e9943114408b4c9b8a8e10f2648c2eb053531de63b811e99030bac1ad829e98ef0494085434785d60a7c1a382d498d30b5c61e866c98b70edc61f866c984f193c3258bf50bea1a4a5f9c0050b4d240e1ae8c6d0696)) (q (ReplayFast.packedGroup 6 0x15ca071c10301fe033405d86cd0e2603f413d826101c6037c12f825d0eaa1d5c3af8dc90a321dbc6e083390712007c6e98746819b06dc2198295019a135440e40cd820206dc39081fb103e0e5c0fe841901fe1db408186f501fa1edc0798291085a0f5c69285710ae6039c06680ce81cf03f43db80ff04c2078c3aa40cf81ce0ce40d680cf0c45039e0d680e687af06b40fe824307ae039e07380e5050a172c6df43d784860f7419c81ad072e07f4311841f01c616d46df41fb883206dc080872101fe1db408186f501fa1edc2bf8431052603cc148842d0f3607ec0fc81f303ea1f8c40587ff08ce146440e875506720ffc1eb85730a6a11ac692850710220f741ca8c6687af040439080ff0eda03f43db80f309c613e427b881b1a4a0f5c1c88d6c883306dc07e87b70afe03fc148842d0b16163442187551a4a152434a41fb836e37343cd81fb02021c8407f876d02061bd407e87b70afe03cc148842d052a0a1430d8c870b961f5435685ff102231fc3f1801f0116206c20c85731a4a11941ee857d025620740828339090e01fc3f48037030931fe0db8dcd0f3607ec63f4dcd81fa1edc07f826104ba1d5428c880a8f3703fc0db876d01fa1edc148842d0476090c3ff879b1a4931fe080872101fe1db408186f501e60a143ea846b10211f562e58dd08833138c27a8d2507ba158a0fdc1030dea06a40d687e308ce20720dbc57f020603f407980ff0b8206dc05c82350dba07ec2088419082a0e441c78395072e1f3c3e887c10faa0874237875509ca145c19581a9035a1e3c23487d28a2f03f40fc846b0f1d1396218829301fa1afc35b857b0a0e14d427184f509c911be213828d0a2e162210ec0fd01fe095412d87ab0a321d520fdc0fd036e02e408186dd046a170414980f301fe0a4410e878f003e06a40fc846f0eaa37243e9859106721af412a87ab0a321f54065807f0112171c3d3866b0bfe14bc0fd84e318fd1af60fc81a9003e0a142e58dce88df17040fc810301fa02e436e81a9003e08d40798433052a162c12d82850196172c03f833908dd087607e81b70172040c36e85c10afe03cc07f8291085a373410e827903e607f40fa87ab0faa1e9c23387d3067214643aa85790a0e146c3e883fd0af61af42d985f30f3713dc2b9457981fa03fc05c85190eaa040c36e8339046a10c40798c9f040a17cc3eb854f09c6241c2b186b30d6a1a142d98579182d1466213828d0a32162210ec1b7017203f407f821d04ae095412d879b0f561d546e9c11d1bae109c14a828d1ba5375e148842d0ae237560f185729ba716242c3819b09ba184e23e8552843b06dc05c810301fa1b742198295043a06b4237421d836e02e46e6810301fa1b7411a85c101e60a142e58dd10f82087423587d489cb158c3eb421d836e02e407e84e50f4e170408186dd01e6373411a82850b9637443e084690fa61864309832b0d6e0a44216821d0ae613fc04587ce89cb06dc04485c0843b06dc11a80b90afe03f407f8291052a17cc3eb857d0ac6139424387a70e5204440be81430439374601083371b9f032c03f4dcd81fa16442c787d308ce1f52237c4d50fa506de2e080ff052210b40db87870ae611bc6e5c4f709ea1e163ae808d0efd11be07f81b70f0e17043c281fd072e11ba6e2c5090af511be07f87850b1e10b414885710ae6136427180fd0e7a096408186d301e610cc14a84410a5e135434f8783035a0cac11982310ea21d740f1855508fa11ba0f1c427051a15246478588836f03f407f873d04b2040c36985c1086608dc0f1878503fa0e5c6e281b70aae153c1cb81fd0b1a109c079828d06561a7c29685070b11371607f80fd0afe109c14688ff1b8a16143aa80fd01fe1cf41ff858d02061b4c0798dc90f0606b419c832b0c461a7c2ad852e9b9310cc14a84d49b8b163407f81030da603cc21985070a5a1a7c19581b7834e06b43a881b70f05078e2ab85c103c6153c6e24dc789f21dfa6e2c57f01fe040c369861110b2008400f877708d61d22308c10302021844235802c8c23040c080802e83c7109c1468589046e163407e80ff0e7a096408186d30b8203cc21982950a0e14643b0809b03e613543c181ad0c3218440f1457f884e0a3429b85870afd370e08180fd0db606b43dc4dc181fa03fc3dd80bb0ee134de07e80ff1a6d1c4e07e80ff02021c4c05d87169b7f032c2cc47198f0a02e43ea45f381720f743eb45c181fa03fc080871901721c522d7c58f03fa0e5c2d7457f885a0a4429b8571020603f407f84330eaa36f46dd86f50be615fc0d381ad0b8206dc40e457f81fe1db421682910a6e15c441083dd048603f43db83ff04c2040439081030dea162c0798dbf06561afc2bf8dc1103a142440f846510220cdc1ca86229b8303cc195868b0206305c37a4dbf81fa1edc1ff81010e42040c37a858b01e607e40fe87e3103e119c40e833908d613444088689072a16ca2f9c0fd01fe1d5421682910a6e15c46de8dbb08660a5426a84b5103903ae04d81f30be603aa6dec0fd01fe14fc29d8d389b7703f407f85391a6f34dc3de4db9820603fc1488295009606126dbc89710b60bbc44e4db5811e0a7a136c35d06b62bea133c40b01de0a1c144826d04ce077c0e74b1798d22c5c66b8afa98d30edc4a2c35d18d125064a088e1128936ce0b0810a8803) (q (ReplayFast.packedGroup 6 0x16e0c3810301fa0c2402d40fb819a03f41488433085a0a5407d8571114a13543dc87d30a7a1f6a07dc0fd019a227414680fb03f615d412a81871b921f246b2889f03ee13742ab84c70aa619f433f847b08fa30142d6889711223454169425583f603ec07e8427020610cc14a828d09aa16243e484dd03ee155c2a9847b00d20c9a0fdc0fb019a0a442168d710a9e11ec2ab8897113a040c07f81fb05ce08160258db683f70b4c611863881f7033407e8291086610b414a828d061203ec0fb8d7109aa227c23e87dd098a1e746c9819e83ef10cc14a84d501fa0a442168dd50fb5016e037805a81f70c240668427051a155c2a7889f0b1213742a9847b03ee225a071c0fd01fe10cc14a80e309aa1cfa071c0fd01fe1cf439880cd113a109c146889f01c61d0c29e8485090e22942a7858909ba154c23d847d112e224407d830903ef0c546c9886a81f7109c08180fd01fe10cc39b8551064e039e0c3806881c703f407f80cd113e0a4421685710ae6078c25a874480b7016c43540cd81ce03fc06680e3017e040c07e80bd0d8a372439f8339035a164408087110afe10c41498291086610b407d85730e860f4411b81f70eaa153c12d88ff120a121425c87350e6e07ec1c8838f072a0e5c39c873b0e661d04150853508be144c16d830083f703f408080ff0e2210c407985ab0c461ae40f981fd0af61cbc3a08507040907de07f80cd01c602fc07e80bd03ee1cb421682910ae61d0c11b83d101ce040c3628dc90e7e0ce40d6859102021c442bf842701e610cc14a828d0b12161c12f84dd0aa6187c331847b08fa1ab42d88565090a121c39a8729060a05f401b811100fe007c39341f781c603f406680bf017a03fc21682910ae61d0c11b83d101ce040c3628dc90e7e0ce40d6859102021c4421380f3051a07d40fd85890a0e097c31086230cd609540fb872f0a321d0212fc0ff01fa0404388838f072e1cec237874083f7033407180bf01fa03fc05e842d052215cc6e4873f0afe1d542a784b5120903ee07380ff019a038c05f810301fa02f43628dc90e7e0ce40d6859102021c442bf80f309c603ec3a183d1046e158c35a85b307220e3c1cb87390e761d0427c846f0e5a1d540fa841a81f7138c07380ff019a038c05f810301fa02f43628dc90e7e0ce42c881010e2203cc07d84f709fe1d0439c81fd072e0f3466f862081f710b4148857101ce03fc06680e3017e040c07e80bd0d8a372439f81ad0b220404388857f01e610cc14a828d0e5a08c40fa81fb0eaa35c412d847b08fa0a1419585cb0d7e03ec25d872b033e014c2cc8037060a060439a803d0e5107ee07f80fd085a0a442b884d902061b1419c81010e22109c079828d0b121524283843d194613cc39c8741079a16ba073c0cd01c602fc07f80fd017a04043888427052210b414683f307ee0fd439d87550e6e16242c3851d1b1211ec21e85530ae613ec27e808d8e72023439640e3820603f4219829501c61b6c073833909aa1ee2073c433052a1354066871301ce37041cb80f301fa03fc071873107a6097c0fd875507ee16cc34481030db61ee425a8c1683f7033438980e71b8203f407f80e30e620f4c21380f3051a07ec2c485070b5d10662da8dce83f7033407e80e30e260fcc1fa87b50f6203f407f8731084e0a44216828d0b12161c28e8d8908f6154c21e857309fa097208ccc8f0ae6154a073c25f01fa038c06680ff03f6046407383f307ee1ed4237875484bf03f4071857f01fe0a44216858b0b1a210c3aa8dd50f79046607e80e301fe0334389857f07220e3c1ca87b30f6a1eb4237875504be11946e180fd0f7211bc0fd81030db6109c1488433085a0a54146810108d61e3400f81f900fe171c2e585ff0d1204a42688119097612e43cc87b103360c8423f8d71005a216212fc0fd02061b6c07f8731086610b401b803b19161eba0fdc0fd02061b6c0c2c339066e1ee423287ac81cf033407e80ff01c61cc41e981030db61c4c07985b3083e1ad42da80e70f72119c232878d0f5a06a46e840e7819a03f407f80e30e620f4c08186db0e2615fc148842d099206b407384e30ae634dc2be8485090e1ebc39481fb0f66061412ec0890f45061607e81030db60a4c1488185006e01fc00f81df02221e320c2c291086610b414a8185060e111408882a108e107ee07e80ff01161cc2073c0fd01fe1cc4148842d116a1ef42b984f501161eca071c0cd0e2603fc148842d0176038c2b980e71b8206de27a84f70ed202343ad40e781fe033405d8dc907f203f407387550b1610b414880e30ae6138c2b88d7108f61c4c0fe8397086e14a408180ff0d9a1dbc19c80f3086610b4236852f0d3a16cc1e783cd0eca2ffc3b440e3820603fc06680bb0d9a37243b78339035a03f407387550b16038c1fc87130afe03cc69b854f07a223fc0db8dc103fa0e5c31185b30aba1a7429741b7820603fc366861110b2008400f876308d61d1a073c0ff019a02ec219829501ce13543b740e781c6033405d842701fe0a342c485870a0e06dc6e081fb07a21dcc2a480e683f70334389810301fe02ec366833907f203cc2d741b7884e0a342c4810301fe02ec3668339035a16441fc871301e60a44216851908de1d7c3b5809b03e622141c785310ae6222466e8d3681cf03fc148842d07a20f343b987691946) (ReplayFast.packedGroup 6 0x3fc148842d046e08c436b86c903ba15ca073c0e901c60fe40718259007e033407f80231122227441f8427020603cc2198295051a039c2f684d5113e1b542438d2f0996133407586d90b561b2c2c4838f0a3e1b42073c0cd0046224407380e281d3038c12c83f9016200dc066802311220f4c11a80d50bce17b4073c0e701d101060588037007e033407f80231122038c08180510dc61b9c36382e704b20fe402083d3046a035429b80fb8bce17b432c80e9077a039e243889e816300fc0668023112222740818291086610b414a885b0302059405883051b6e1b92058c0ff019a00fc01182950522060444e889110b6059408186e30dce010429b86c7046a0f4c07183f904b20b4403bc3bd0cbe185410f404182060a442168571114a14f4374403f819a008c0208077112e0b9c148842d051a0b8c16f847b0ae222942048d9b1122227408180ff05220a5442d81810076059401f87510a721d4a03bc2e7020603fc1688204808303fc066889d00462244081804102be0594024885a8083033407e80231122038c0818041112e34b425d404181fe033444e80231122038c0818291052a01040c080371926224c0a8884701ce0fe407d82d100a602c444a8d670c522fd43338147091e123403b85990b6a197a073c0cd01fe0544423889d0206008c14a8291008206046498893006e224407184310866039c44a8d8d059e359c3bb86290cce123c24683dd0bd608d4408415180460a54148804102fa016e0818101027e00b2020c041019a008c44880e3086610b40a2830702a2016c0a586090202078c38d41519122054405881490c12040438f81e3834a211c00c85a6834b040c08082cd005d054607d8890828b040c07f804881f721ac073c05700aa339a02dc0e307f2096416880cd113a008c448805b10d603a42f7865b00ee1674058c10301fa039a03bc3d10a7a0ef202dc0cd0046224442d80e307f20b4444e805700ee05243048605182619c4247853d00b611ec452405b914a20fc14980f305220a54146855707a2154c1de84d909ba1964450889b114616ac1aa83710695010606680ff00462244071889d05220a540808d9b03021d3438e87ed0fce0f4c1fc82590082225c6a08291085a15c4452853d0fdd010641f80f31a5a03a42f885ed0b620104197805b0b560524058860500fa19c40d6848c80830b4c2a886390c820694338859f091a006419c807c8047008c0a880ff019a078c07d8103052210b40af805110b6051401c87790eca010429b853d0ae21dea0a2c0cd02a2040c0f180fb0de21bf40208103052210b429b853d0ae21bfa020c0ff019a0544081889d02be014442d8167111a0514148842d03ed008e0a280ff019a22740f1889701f6038c0818023111a30a442d8485114a184c2ab848f0cee16ec60282d300820c2408180fd00b201ac4354485819a05440f180fb084e0a44216828d0a6e15c42598587090a209c29f882a896714dc213828d102a161c24241f7914a11f4309866f0ae5008e0a280cd113a078c07d8291085a07dc0828151028a03340f180fb0046184c4528db90fda1fbc29e87e6890b12cc29c853b1025117e213828d0b0d0b6e220853108d9008e0a880ff019a22740f180fb02060a4421681010aae15c424786770cf218b42fe82db11260a6c085810f057a049401a8847004636d436742db88fa1a320a8c42d03c610cc18082db089a03fc1828103009203340a2843d02a2227c22984571146223c20dc1ef02450b6e07f8433085a078c18281030092057c066889d185222340a280fb052207de2b988a10c2622942ac848f0cf217f46364145819a078c44b889f028a227c219829509aa22742138293052210b414684dd09ae15c445285871142226c2ac83b5106a12d441b41e381c6033444e8291086610b414a828d186a11fc6ac82e302be0b9c26a889f03c615cc45081f705b6141c26e88a50812156424786750cd2106c25a88250a7e20d220dc55901e603fc080878b107220dc39283d309960fe42d7808b09cd0b6e0668d0c83ef033444e8553114a156424786790bfa10f42228c6d1119078e44f847f191a135c0a2c4531145038e216829101c615cc16d81e303ed03ee08180ff05ce36dc0288c291b71038e071841b046a0b6c0fb80fb01fa033444e842702060a3444f858909ba154c23d847d112e22440a2845f090a121c25dc86b1b260c240738550890f0c540c6855088bf109c08180fd052210cc14a87d70dbe1e541e98181006e17ac0298315064e1f2a0a2c235020603f414a828d090e05140b287d70dbe1e7c1e98c730bd5106e07180fd0f6e0f4c08186db05b607dc07d80cd113a109c219842d051a227c2c4811908f611f42a4889711221ef41218485090e1ebc6238305062a00dc2f5411989ba0a44216811885b707dc07d80cd01fa0a442168d71113e11ec23e82db0f7e12ec20d879885b703f406680fb03ee227c148842d1ae211f40718103052a0a3411a82db07a6117c37084c5033e014c2f58037007206043cb44c5912203f414882950f42062c0a2888f0f2e334c0be445f896a227a20dc295051a067c1facd891b250b6e44f80fd096a1f620fbc0cd01fa109c14688a503ee09562c381fb83f614f429d87d883f7346c3db41f781fa0334452842d052215c4213828d0fae1ef429f85870fbd)))) (q (q (ReplayFast.packedGroup 6 0x85c08186dd046a008c241842701e610cc11f82050672090c39484ab0f8600ec1ed82550d12172c32285b300f60bcc189805305a20c9c3e34255820603f436e833909a5090e19c803902d2183434184d2847f03f408186dd084e03fc146849f093612843e180510b0e162401d879310b908ee08180fd0162033c05c86dd004603fc2c8858d040a1f5c24f84a10f86014401d883c81a3040c07e80b1019e02e436e8023084e03fc14681a7035a1ca41028493094203442c3858901f713742a940d1820603f405880cf01721b740d68205004603fc0d3872909461f0c01d84a103ee127424985c105260a442a781fb10d205e4044843d0f4e136c0ef402581fa02c406780b9046a170407980ff052210b40128411082a0e3c1c88397072a1f443e781190f8211bc28b87550656139429b8dbd09ea15ba012c0fd0162033c05c85c10046120c07f80d103e607f40fa87ab02321e9c28c875501a607dc2f9854f1b7a15f435a86ab0d7203ec1fe87d10a3600942bc820481f7040c07e80b1019e02e436e80f30b660ce42bd82050a0e0092069c02308620a442168c9f09ee0aec2b740d1820603f405880cf01721b7411a85c10046120c07980ff0b36186c14286850faa034435e80d301f6188c2f983db0f22127c204820481f702c406780b901fa1e3c3e08023090603ec2678469040903ee02980fd0162033c05c842708660c6419487c681a703cc06782350c36034419586b70b3616c408180fd016202e436e80230906109c07f828d01a601ec207803900761ca43c884ab03ee159429b825481a3040c07e80b1019e02e436e82350046120c07f833306721e44102849f094607dc3948039185d033e0588023020603f407980ff02021edc39086f501a2090c07d823b0232163c1cb823f0ad2117c3aa8261019e0b7c40e40d38b36188c2d880d300f50c162c380e90b110b7e2c784830c4a14bc410869f09420cac0d387e8847703ec12180d102061bd408087210162008c24180f31b9a08ec4208409103a119c23287e3006a007c42a423b8162373407d824301a2040c37a81010e4203f43db8023090603cc07f856908be1d542c5823b103a06b4067832b082a0e4435b881b0ace13d4410423b81fa03fc05880230ad2117c16f875481f7040439081fd03ea04643ff80fb09f2022c40d40fb82021c840fe811903e603ec0fc87e30502008c2188291085a119c677881d0ade08ec0fb424389c608fe0808721086210b40458367103508ee1ee858d01a2040c37a81010e4203f43db80b10046120c07980ff07ae0ce408c8dcd0b2e1a2434586850b960cac18281f30fc603ec235851910221d541ca83ff0cc5034605881030dea04043908023052210b413f823f01a208ec12187e91042128424b881d091e007c010848d0fc62044271856f09c2118a247c1030dea0ce4011848300fe172c67a448d8fd2008c24b87ff02061bd40808721003e008400c87e31022169c08885fb0212118c27788ae890b159c1998d02881306b419c8c2c86e303fc08186d30eda02c401181a7035a1d44250820486ab040407f871509da13bc3c2421f893e36ea0dbc3390c6e165a046c0b1011a1c4c011856909c6120c07e80ff08be1d540db80fd01fe1cc413083f902061b3438981011a6e36ec1e8855f0d561acc35c86850af6141c2cb876f08ce119410f8746811b008c2b484e30162120c08180fd01fe040405e80bf0d8a1c4422f87550a7e0fdc12d808d0e8608dc2b086ab0d661ae4342857b0a0e165c39f846708ca087c393408d81fa040407f871109ea13dc046430781fa03fc05880230ad2117c3aa85c11b9636f2102c0fd01fe1e0c05c87d2804b03f407f80b1084e0a342c287550b82040c080846708ca00d41838205003e009437d430781fa03fc3a480b90f1d0b7e29882de860b007c0fc807f01a20caa16fc1030dea0404390846708ca1f8c10fc035003e081642c88570aee214a08cc0b10232207a0fbc0b101fa03fc69c41e384b615ea0a8cc0f028f173c000411981fa03fc38c40fb816203f407f880b0f5202ec3af40e989ba312a073c4e11895038e01184750aa6155406ac475094a326a066c5530a9e13746b240b1913e115444a4077820603f43e3870300ae1fe2020c00b184100fe23b82fb05c5008e07f80b10206008c0af8048804702c401182e71b35008e0118291052a01040be803f019a040c21680770ae2229406a845f01c614f429c86f881c71bdc29f870e81ab0334452842d052215c401f889d02061bd4385853b0ab21c3445084db089e07746a285190a0101de03b80d501c6109c146847b02321622071c07700460334448889705aa19042d68149113e061c08180fd090e01a443540d5807e0334011889102060a44219842d052a35c438684d5113e11ec071870880ef01040118291052a05f401f807701a9038e697889681ab040c07f86cd02021b0c218842d0112022c37786f303ba0d9a03bc0e307f214dc0588037007e033407f80231122040c080825900ee1b041e9823501f6035203bc0e307f214dc02080b100460a4414a817d006e00fc066842d01ce225c23d8d7100ee0f4c11a80d5077a19642f3407784b20fe429b814700ee040c07f8291085a0f446ea86d681cf008c1488295008205f401f80cd05260a34074814701ce0e9c44d41478206) (ReplayFast.packedGroup 6 0xdb43b440558526005c046807b0a0e02c408180fd01fe0a4408080bf0d8a1c44067872703f206a400f80550e7e119401a873310a621540688601025604140e981df0e59034607f810301fa1b1419b81010e220e5421384330b96185c03e82c300a60c5c194873680ab03f408080ff0162005c05f871102061b1400f81a903f2008c24180f30b220ce42cb86810d121a2c35c85cb0c0601f403f812b025200342d285a10ba216e402a825f0eaa14fc0f140558b660f3c1e68c0f020e010a012c0b1002e02740118483004a11ac068810301fa03cc07f87130d9a1cc43b7876307f216440d683390b2e0e5401086890b96185c2d9807d058a0f3c1e680551989034600b80b10046120c08180fd01e603fc08080bf0d8a1c4439f87330b2206b419c8597072a008434486850b96185c03e82c3058a003c2cf862f019e198c1e78ccc819f005c05880fd01fe0fdc1f9875508de1cea04ec0fd01fe370405f874080f7005c2188293011a14d2012c0ff004a119c3b84025802e02c407e80ff017e119c3a040178162040c07f80250eda1b4c00b81a9035a1d2410280cf0046009400b80b101fe1db408186d3035a081404e837103ee069c3a884a30ef20f64199849d09260a0414180fd0e7a040438a848301e60e5c03d80b3013603843b085b30d6a08f43ae81c1087901ee012801706e207dc07f81030da6069c3a8802301621db40d6820509461de41ec827f0906176c356807b0ac902e606e80e50b9202ca04ec0ff02061b4c0d4874902021c5401084690eed005e07e80ff004a1cf4080871502061b4c3b680b100460a4c14880d1002e014c06e80590efa068404e827d046608c43a8875d092e034c08c8397017202cc00f80210e921ddc08881df06aa118a05cc02301fe0094068876d013a02c411987510942081405c84830bbe1a14269409d81fa03fc0588023004a034400b80530e7a040c36980590efa06843aa858b013a039406e876d04b2040438a8431052603cc07581f50232038c30c8c870d7217742bd80b30a0e0e4429a84f50efd07d61cb81fd0c3906862138433051a161c19380d508ea0b8a075c09d01fe009407e873d02061b4c00b80570eb202c4072805301a21db412c81010e2a008c079801f00421d243bb846b0232163c0fe8619190e1ae433581a108ea03ac10c875481d703fc14a828d0af6142c075409d81fe009407e873d016203443b6825902021c540798291085a027200bc0d101fe00943b680b101fa1cf412c81010e2a03cc148842d002e027629b82150ade138c22f87550b160c1c08c839703fa337c643401781a203fc012876d0162040438a81030da6008c04e8017003e00643a485a70bf607d4119821304621d44085875d092e164c088886d192a229a0fac10101fe009438a80d102061b4c04e801f0e9200843bb846b023207f42c7876d01fa1cf412c802301e6321c33581a108ea07d410cc54708c507d601181f388ea13842aa41a1820203fc01287150e921ddc235811903fa0e5c148842d0ade138c297409d81a202e407f80250eda03f439e825902061b4c0118431052603cc03e85cb0342027408c853501c6327c2b4875d108608c4142409d81fe040c01286d3017203f439e81010e2a10c42138389013a0e0c3c041a181fe040c01286d3017201f42e186b90b961db407e873d04b2040438a80b10a0e068408c83890136027407087610f0215ec28f87548343034407f80250eda03f439e8259004603cc07181a1050a08cc11887510eba125c25380d30a2210f20d0c0ff004a1db4058802301fa16442c58843040a1d5423a8547093610f2071c10101fe009438a81f303ea1d843ae851901a5034605c80ff004a1db405880fd0e7a096408186d303ee034420783d907aa1e443bf807b01c61d542a781a1046a01f42e182190d72344a11ac10101fe1c5408186d3004200643bb8cc1043b0a8446c421980f603fc012876d03ee08dc2c680fd0e7a096408087150046120c218829301e617142e586ad050a15840fe84e30a6a04620d0c0fd01fe009439e81030da6109c219805300b20ca43be40eb83421d82071c0ff01fa02c40fb80d107b21e440128427051a03ac3be8d650b0e137407140eb81fe00940fb80d107aa1dfc07e80b107b21e44207876d046e163405c873d04b2040438a81030da603cc02c80eb0ec2146408c81fd0b3616c403e801700420d0c3bb40d183ee034403dc537084e0a3407e80ff016207dc012807b0ed9034607f80250eda08dc2c680b901fa1cf412c81010e2a02c4011848308620a4c07985650d561ad435b86b9065607cc0fe81f50ec204643ae85190eaa0ffc2bd85b30a0e0e446e38534817303fc012876d01fa1cf412c81010e2a040c36980b10046120c079841d082e0ccc19c8791040a128c24f81f718ca02e42b286b7065607e40fe8749019f119c08c40b98162109c07e80ff051a14dc03dc53b00f3161c3aa40258162008c241810301fa033c2e080b90dba034411d802504f2086412b821d02320e5c03d81f70be615f435886b30d6e17742d88235083202cc065832f00ca01e211ac0b1019e02e407e81030dba1704068823b004a008c241821900f617cc0fb857d0d6a1f543e086b30d0a007c3c784690b2e081203dc0b1019e170405c80d10476009410e8119072e03f407f825b0eaa)) (q (ReplayFast.packedGroup 6 0x2f408186c502021c440fe80550e5200843aa8023084e0a3401c8743092e129c64d858680ab08cc0d3832a807300940588017003202f407e810101fe02fc38881fd072e040c362858f0046120c07982370aca0cac35a81ad034e16cc39f87290666128c39a4021804a02c400b8019017a03f408080ff017e1c440fe839702061b142c78023090603cc29f83f704b600843a183d1046e159435a86b70b660cac1998339034e1cd439f84a30e51008600c825b002e009405880bd01fa040407f80bf0e2207f408186c50b1e008c24180f300420f3c39a849f09561cfc39482330811008601180b1002e006405e80bf003e096c1fb853f004a03f408080ff0e220e5c2c780f30b561ae46e2401f81fe040c07e86c506660ce439a849f0e7d0066012858f002e02c40118483020603f407980ff0e260e5c01c84e30ad2006405d83d30db6117c3aa83f7003e008419b80a100aa16cc13f81a70d6a159c39484a11a6d007e00b80fd01fe02c401180390ad2006405d845f0eaa0fdc08186db07a6138c0128713072e163c079801f066616cc34e8078803f005c0588019017603f407f80230072111c2b4845f0eaa0fdc1e980250e260e5c2c784830f5e007c02a849101121e8c045843d09e21eca02ac0fd02061b6c07987b91b860ce404e401f81fa1eb408186db072e163c00f807b0f19006601180390ad202c400b8713020603fc3668055004200643b18059079e0f341d68765198208743b44059802e02c407e80ff0e62040c3668713004600e42b4845f0eaa09841fc84e3004a07f41cb858f01e6016403e869d0d3e16cc195833306721d943b784a3093e319203ec39700f31424295405981fe040c36680b1002e1c4c02a80210ec6007c3a381ad08d21dba02ac0fd01fe02c401180390ad2117c3aa80170e620fe408186cd09c6009438981fd072e163c24180f300b201e43b7805504fe069c3a584a309421d942428d3680ab03fc079871302061b3407e873107f201e43b78261011a0ccc02a821f0ec901e60d683390119016607e80ff0e6202c401180390ad2117c3aa8261002e040c3668713004a163c07983d1079e0f341d583ad019e34dc3b2876911ea1dbc25584ff05ee06b43a5875b11b208e414f81f50c5e02642cf403981fe005c058803901761c4c03f83cf079a0ea43b480b9004602c400b807f07a234dc01c80bb01fe040c36680790ede0ce40d680250e2607f41cb848301fa01f402980dd00b202cc3b385df03421a143aa84b5099d02e607f876502061b3401080190ec6330415088d480fb040c07f86cd067206b403e85cb19ed01fe08180ff002e02c401c80bb0d9a01e43b783f9004a1c4c1cb858f0046120c07981b680f303fc00b80b1007202ec1fc80250e260e5c2c78023084e03f4079828d019e02e43a380d3083e16cc2da86b501a21d2c03f8765093e037c03c8d3681a3033c07f848305260a442508d37047a31e43ad407f820603fc36681a7007a01fc01080d081bf033c24180ff0946127c63285651a6d034e00b80b1007202ec07f80b90e8e040c366833701a311a43b140b9804602c400b80bb019e040c07f86cd07f2009438981fd072e163c21380fd01e60a3405c83330eca127c69b80d100f314dc29c807881a302ec07f81030d9a03cc38983f9019e02e41998765093e34dc2518c65003e06a424180550aca037c35885dd0165033e07f83d1079e34dc24f87648173007c0d4808d8172107c2da807c80ab040c07f86cd090603cc20b83330eca128c24f8c651a6e0cac35b8564807302c400b8713004610c408180fd01fe10b436d873100aa1d5406880cf06660ce43d787b90946127c394854f007221a404582ff06da1eca02ac0fd00aa1e3408186db004a005c0588023084e0a34046833306721ebc3dc85890b0e124424f80fa811b1c4c07e81030db6007c0d480ff0e620f4c1cb858f090603cc148842d08321adc20f83b30afa34dc2b785471895015607e81030db602c401180ff011a370c0d3872909461ebc199805501a1023600b80fd01fe1cc41e981030db600940588713072e163c011848301e602343aa83f7014201ec3d640d18162005c07e80ff0eaa033c1fb873107a6009438983970b1e008c24180f3052210b42d986b50afa34dc0f9856e819f0a4421685370ade36ea03dc0fd02061b6c079846900f502860108337013b106420f408d80aa008a03dc1b70f710156213828d0609009600b80b10046120c08180fd0202009405d80bd0db61c5c3dd805508d6119c3d687b91b86165c3ea868880ab005c0588025017603f405e87bb02021c5c3c6805501161ecc27c825c80ab02c400b8025017a040407e80bb0e2e040c36d801f03521eec011848308620a4c07f8535030a015403f8037007200ec39487af095612646ca8d370a22145428984dd03f60284445405581fa040c36d8431030a040438b801f035210b42e385cb0c661a2404584d30f661ee423287ad072a31f2012c0170162008c241810301fe0274046802500aa1c4c36680cf00f60ce419b876f08ca1d8a03dc10301fe1b343a3801f035201ec03e40cf820603fc36680fd0e62014c02c8767084e10cc194407b820603fc3668747003e06a407e873107f210c4079842d0202171c2e585b50c661a24269876f08ca00d43b1883b072a0b1420f8299079a) (q (ReplayFast.packedGroup 6 0x74c12f82170c960d2c6d383a505c60b9c14f88290c5e17542fe8097012a31b4064809f0036057c02480811231085e0e9835b0b9e085c0d080950f4a0264537425f86b6097621b86511b4e0e9417182e71989044608880da84b7057c19241118222096a0f2c0150012004c48b8a43010204e4016812103ca02d212dc44308aa2e7c05b8a6284b307bc10a411188aa10fc1ad82570572004c339834b15162a44088864a84af0d6c12ac59f03c508de6a98236834f069c6c040db81b6093657f824b88aa2c42121c0811802090c03540db8882036a121c27101dd036e06d8b0506ba2c0c51c843908ae114c5758b0703de048409c8461127a149466a8cbe847710dc07140db8886036c22a8af881b7110c13680da846f065c03e40db88aa28fc6c0864b0c4e115422e829d057a0b045768943027232aa01bc03701b6110c50040db888200dc11d80db087e110c50389ff13fa279c4eb8a03046e074c1ae8013076e16a42448128847f33643144051876e08fa01bc0370882014211dc0db13e227b44f789d313ca08ec1db801306f20d6c11fc651069108f60f785a281b7110406d423b888627aa06dc437006e014406d82399a320be401c8d7b05c508de4fe8a071402275c1bc890281b727f45038a0113ae02de1ae80e0808f036c02383e505c502d605a80b7074600c211ac39906c908ce2108429070106de024804d07de036a072c33b0601014602880e5036d08c60b18bf8843f07bc69d410f8026169a072c0e5087e02140e88437043e27b45088a09141a333c317862b0bfa19a408784eb02be058c2ac89fb142a0896116815a843f021410f8a1b142e287c10e89e0843f021410f81f303a208944ef81f913b5089622a8d81014a192c2fd86910c4e043c275829f0912287210fc9f113de27cc4e9821d85d633ea042c1ff03be06fc147824d04960484027804902720bd4042403d80fa065401e421986de149210bc1d1086e17d4313810f053e057c17382e30d2e013a028c0e500a1085609c812081cb0d6c072421384c60994091419183a6284201ec03d052e064409a420d84e6161a102c341065101f621b807d02b2047c09181371aea091a100c87b08b221ca028c05103f7282c0f9c455143107061db82d4817f18ac6088d80815f10dc17382e3074a0d342d4864b09123472052c62d18260702028c1b703e60a6408c80af040a074c21f843900a2282450689d905d619cc052820080a3074c0f185fd18da057c0fd81e30baa025c064809508b219cc1a582e707b6192c02886270cca0a7427482af066202fc40083f106820c8a057c1b703e60a6408c80af040b284422a8a20815f10e40e980af040207ec4ec80a583de073c3fd8c43014a1e92100c20113b20dec509420188b20de44f141fb83c60ae42cf40af83a610fc16884370ce60d2c40182e70c960e1417185cf0c4e199408885070802025c04a829d09d228344ef838b07b602bc15f852d05e6190c34d41f985d6335c15c867283ef04e401941f583de14920f9c9ed08aa27d20f3c0d5053d078e32a862f03830d2c158829c836f06b422e8457141d06b64fc845513ed06a61ef83e705c5069e32581a18c4e044414f41858b3e19543364169876e369a095c15f1ad504a61db8c0c82330dac21483688223074c2fa8665020f31b42448ce481f708440c3815c807b05c401e40f3885a0f1400b40eb9a6a13a2072c35f1435038e17082e505ce0e946a840d5874a0352070c01301bf0de461340d585ce0b8a069c09718da034606480cf82be013a066c651069902fe07c85ae8177080409140b98cf60b8201cc33b007102ce17b8da2803f0e5c00f40a188ee36c204ec4db03cd023623f82e28043112c010408b88960d3a03fc4491a7901f623f815c80f7114415340798242048c097812d1a7d016610680b680ab094c1f48570807b11f41124039885610bc19e82a7054a11341b34025879610841e4402387c615ba010c1790225007e0fe852c8033014c1944017884e03f407f828d004602c40108755002e161c2c4847501f5005e07e80ff016200843aa8017003202fc05e80230072007c1d88413081e0094080871103fa040c362858f090603cc22f84750a8e035421e8735094e1ca4028803d10c20bcc6ac864710ba085c02a40398a6e117a00fc0fd01fe02c40108755004a005c00c80bd020202fc388839702061b142c780230906109c079828d007209dc03d801f0e86159435a85b306660ce419787350e7e1cdc24880cd0b0d007e01180250b1e02c400b8019017a02fc07e810101fe1c441cb803904ee00843aa807b00f2183c10b827b02061b1424180f3003e198c34280590e6a01f439484a10b2e1cfa03ec03d02d1016624180fd01fe127c02c873e80f703f407f8291085a0f441e783cd0e861cd439c849501aa328c2b7405981fe040c07e85970d8900e607e80ff016200843aa8025002e006405e8101017e1c441cb858f0046109c146803900b21ca4119807907a20f3c3a1873501aa161a03cc6b7090603f407980ff083e159400f874280b303fc08180fd0d8a03cc02c841f06660ce439a84a30e7d016607e80ff00b100e601280b1002e006405e80fd020203fc05f871103fa040c362858f004603cc02a8729007201661e883cf0e8612ac39a4039816203fc07e8017003202fc07980250b1e) (ReplayFast.packedGroup 6 0x2c4c5ef81630312042c0a4868f16890b9617281870612019217ac4370256037418485a117f20b942f0815f074a056c10880c685bf115455d407d80fa0064138407d888a01f400c824a80fb0414220801900ce01f400780850b4a17ec2e8835f057e331203ecbe511f22b64543831700ca061c0c7807d16890b2e22a8ad6857f0b9c069426388aa2f7210cc45d15d904ae21b812a842f0054131412b97f204ac032420782c61a82102c6090311038605e8096810b003c2d3404d888210fc5ce403784320d2a00cc437006e114417c8d1905c6100c01c8019003500de222801b040a00f401b820508aa0384103403d88aa298a01bc01b00a6081421b845508b2013412888d7174210fc220808518be2e6c08c8b9f007a0d740e9821717460fb401b40e188ba003c10280e116362ba42208163164e074c5fc40e188b2003c1028bfb057e1104165826d01c10b2e0b18c6d047a2e9215fcaef16be0afc0f78ca902190afe2208b5c854311045cf428580e6018213bc00f0b3d0816222843704ee0b8c17084030036014c102804684ef006c173800f06b63312133c1e9024509966a98437032e357432b42638026291a128c45d08aa2c92103c43f1735013622a844315f100be017802d057a049440b4047809a012c128804683cb115450241b79606115c575401d83a60d7400e4147859610d201bc5591009006e01b80670882006a072c951125e259406dc3b705d608fc640401b81ca036c221801a820f2304086401d812a30ac086401b828e06dc08381e500362ad45648a29015a098c21f82eb1589006e1db820714b629cc1ad81d3051e369c00e864b0bf6173c086801b0129081e002828f1706335c21f8bbe83cb25444b4892f05ea0edc6d3864b0b9e17d43138d4d01a506de57e826d14722a6c49e80050199051e57f8a6d12c62edc5be80ad000a074c1af81470129041e4b08a6b175a2dec05681d306ba098c04a85d10ba610fc2fc8691020e2ea2072c0db01ca0792033c03701b6019c0f281b7088209ec1038a87123a000431381f904ed081e125820704f6099c132830d08862e542cf862f087e0afa133c20704f60a14186897a840f2f54150896e83f30b046ab41b7806e036c03381e5088207e416f81b705be099c2218009040e00240008627051e2994160835b0539099e491890f06ba0edc1a6864f0c96181c2e785f51992034a0dbc1b7088602fc133801306f2061455e41b7888606da182c01306f206120dbc43f036d0bd61ad835d12b50b7e16f891b14fe0d7417a844314b90bd600482c119590b7e16f8267017e0bce2218b8e817f0b041ad80bf05390b7e009897305630d7406f41f98562002416f81f914820a3c51241f983f20c3454f83790012110c136805083f30de400481f9088609b40288a9885bf28ec05b8b0e856324441bc89410caa0a8e009859e83cb090c21084250846350c02c82a3087e0c0202cc08100b1019e22080670612036c21b80e504f6092c14282b104ca2a1c51685a7000216842fd86270c0e31b43f9815f1512089421f82bf03c90996221843f015a099456a8ad915720bac1314265886e167c5f986410c5e17ec3f982bf172e079413282c598da057c11242bf85820a7464882bb86be2f7a158cbd5054329e40e980ad0542110c5c442a1858235fa142c43712fa25bc499859f0b4e169432085fb0ba21fcc636897f02be08944a7816305a625e4173844901a60d7c4aa40e581b610fc0724067887e019a103c257144d019e22080670612036c0728443040d03361db80cc840f06dc0048207050a29945138a5d051f0edc1ae80cc850b002412b42078012081c1428267815a099a142cb8f157a0a061db8c2084cf0d740e98d811aaa0252103c37903f30024160835b040d06de0db891f122e07e448d41b786f2004c0db895312b624b41ae8050836f0de40db893511ca24c20dbc01306f20d6c0288973034e25c2033c44100ce0c2406d844315ea2bec6348a9881cb0204072803905020c846a184230546016669580590061019e21f80db0872099c033829904da0c240db828f050906de0408069036e0cec1408300836f0204663832480cf0a64136830900ce0a3c150406782e63024682822100ce06da150c30901ca0a12147c0090582081c22a8379147d0a16488893f1252004c58b40e5850203946a14281884210ac190427988822eda131c1d306be025411bcd7d053d036e22080da822302d401640db84c604445da823716c6036c13c8bb705320d7c08c828102c60a0e21f8bb28503074c5368c6d047617ec59785d30b4e08f42d18095070a06fc04f8802846f098c0888237176909e62218b7c846f115c11b8b2e84c7036c088826304f1079622181e5172608c45ac4279888209e213fcd210c5109f610d8cec84f70024009891c84f310fc22a8a8517ca2f7413c8b708463074c118427982c631b40098bfa84ef110c52f427188aa2e52132c4431731098e088823708aa11745a1426188aa2fa2088c4410221097e0f78656847700440c58ce6804f009c0af80730099085e1ae82e3074a0d3432585cf0bea034e0e980d28223110c08880db042e2e04221843f16fe114c22b8b85164208dc0f78d3b16a9085e06d8443023210fc088843906b608ec1338217177e2f14229845717962cd411b81ef1a762da210bc35b086e))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc02385fb0c12069c0b1810b024a061422b812b0eea047a102c5a7040906460af8c6c81f7111407d827f09c60d6c00c80c70036064413281b703a608dc4d08457137106464f68191046e261213fc35b003210dc54d804704ee17ec1628acc82d309fc14f40fb86b6006422081851592031c22b8168818f10dc00580dd0b4a33142f182e705c60b841d28309018e03ec032421d86b6087213bc35b008e1a446c8426d82c6002c0c68ce684bb0894116861302be329212bc5e3018d092e2208ac88463114c583421d80160972023c62d1826011a0fcc4411759078e2208b0482d30064095826502d1069e2208b6881bf058c06f418588822f120b4c441142104ae2208b3481bf002c35140678016167a00fc1670d5d00662228019003e10fc1834019803e037c00c843f1505006621f801f01be019c1aa801914f628bc147800f002a006c19d832e80cf10fc00f80df06b6006453d8a2f02560a7c17682af132a019c147412b8c5630440b440df887e007c06f812b08862e4a095c0df0026007c172843f06be2b540a885a5000233144e285d10bea0afa06fc01f057202dc026401f8032007c0958a3d147628941db818505ae0b5418782eb05de006c06f41858c7218f43138c1119020ce40a3c35d069904ae00f81850256004c0a3844306e22bda0c2c443025606141bc801f11ca0edc220826d0692193c1d78607061e0b5400d82ef13390616095801f153a0de422188e5153104ae00f80191616004c158829a803f110c00f40a58b7a0b5203ec30f04ee36b200fc0190256007c52e8a2700fa297c147800f014a006c19d407d82560cf400fc185003e0bac03e82a503a60d7c11b8cc51326019e007806680fb28b41ac82b303f1007e0c28019003e29e41ac81d3046e26440f1827700cd007e567835903a60684325845900fa078c1a6834b0d2217541ba8d9109d613a404a855b003e0ef20c2c185050a036c1d141858032110453f412b802604ac0d3821d030a08c41c741858256069c10e80190496004c1bc818504622aba125c0b7171108760d3838306f208740d38013030a0e4210ec333034f004c0d3837105d6004c10e834306d5069e09580130032092c0d3823116dd092e179824a8257004c12b82a106da02dc1cc8ab90716074c033830f02550dc6175835f19890a86150836d86da095a1a1c59f0b4219042dc82d3061e2fdc00d834286db004c0fc42f386f200641ad86731b020bc432a827705e5092e00c824a85e7006c22089c084af004c00c845504ae2f4c5c681a786b2069a12bc01905e6095c125436985ce0c921aac355089a1124546435594c2111c532401f803e1972150c45505410136221804c869f11545c6411181020442199c01905e71104179429b888a0a6a15bc2b70cd90c1e22a8306803f19ac00f42e5887e0db2157c43f08822a32152c3b7187e0d64691423785e208dc607429b88822c3a125c44117a9085e1ac82b283f3167c317864105d60b4c157829a8087059402140c382ca052a01ec0dd0b4a307c2f18211018605741d282e48033111400c803d0495051e22084451625006610b8019007a07e44c98161069e10dc516833303a6032c2fd83551b4a16ec2f2835106be010c17382e305c20e9460a821b0806220c52f827b15120a9401c83bf028d0d9665d8042869f00f41d181f9842e00f400c8013069e07e41cc89af089208c44e241f9869e004c10b803d003207e40e9835483f3167c2d385a50c5e17ec2e8835f03f2074c0868095053a242c09280ab06e10d3e009803d00320d3c1cc838886ab05845fc40a5814a2942142c4411465085e142803d06aa085c52a435586ca00f4142835506d2169c2fd8a5f08920c4c541435586ca00f41aa8398842f003c4ee8265042d0e8e2208a8686cb0a1401e801913250a1601e801306ca0a141ccc443070610fc5c9839583a60e521cbc40b01dd0e560b38bf88723110455e428586ca0a121c7c44316b10e2e22189ae8713272422689ae870711042218b9686e30af40194355807a00641aa834286db11045ef436b88822b621b2c013069e0d941b4c03d0b4e17ec21f836906be05421b4c31315a90d9600c803d13320d3c00989ab03a60bd44c3826508ba268a1a7c34f002600f41aac44115b2032c21f85a117be16e4178816700850d3e01e8019068711044e4433b88862634513833b067b1104532433b83a60d746d24339867211442268a40867328dc2278a6481bf2624228898c807b037c19584430079029600780150149037e00984450882110c19c826d01bd0ce622180130656006422a833906760d740a88aba8677110c1504339888626c219bc35d02a103663a787eb07de0362199c16118d90cc60e98da4865f295c4ef8265149105460e9815086570d6c18cc1e30566167a189c16718d90ae6009835b01bd0ace15c82b30b290c1e2228b14850b006422184551361079e1ae8d80814b290c13289d680fb0d6405240618c5e011e0f38da68033110c222801900c201f45ac8a5f00262ae407a85bf08822e5c21b801b15ee03740e98bf902c62e4c17d804719f9034e10d8d2880c3111400d844500c1011e02383090509018600c844100fa0c1c00780f50b7e00042e785a70bf610dc1af8cc505ce0b840698047061228f454e807301ba0182183cb73010a17ec3048445087e) (ReplayFast.packedGroup 6 0x16dc2fa8627053e034c22b80270666167a013c2e7007a2c745b281ef02420bc40ff8139024a26a4578894d02160014056802681a72d9c0698bbc81e7294c53b8a7114de115c079824b148a0dbc53981ef186109fe0e582b506b60ee40e282830c9e192c32a821b0b3e2fd4313854302960ccc14f84891779072e53a845314e1028e1ad80790532137c0e584db039a0e1408c827f01460ad65e784531791028e1dc81c50caa0a0c10d859f01462062141cb6b08a62d9a13fca7514a629dc10d88090a1e206203cc35b063201e2076c45517b501e6076827f08f201e45608acd05062b1203cc27f08f20d6c03c80ed056a0b146d3865500ce0b9412f8335044a03340088b30866b2eac22b8b2c85cb0d6c504822514190b161dc83b717610ad61ad8a6b044a29ba13fc03d184a01e2076c2c500f301e423c847f01da0d6c19e827f056611540668bd884ff2ebc1128bc081db01e423f847906b611642298bbd158e08945d54079866a0e1401e829900f209fc172835b067a10f40e584db0cae048c08c833b030e065400580dd00ca03b419c82b50f990b9653a8a81146a2a4c186818484ff01e401e8335087a072c32b82e50676002c1ad827e867b2b8422a8aca8677284c19bc45514450b9653a8455152501e601e8385053201e4012845908a610f45388ac717560d6c26d837b076e046441640e387722ec203cc33700f21164514407988b20cdc071835b066a00f453b81c50c9617d4313829f05ce023420182e500f228e219bc33506f611641ad86730696192c07182e7011a100c2fa8655007a019c21e82e500f2072c32b89ec866b0d6c19a847908fe0cdc22d833b150228d41128a8e866f0d6c65b8aab167e08945a5433586b60cd419b845b067629d45408a35002a033219dc35b0022117419ccacb019a2eba19bc33506b632dc5558a4d166e2cfc00980cc866b0cd419b845d08ae2f1a19bc45b066b0cd459b845516a10cd6071803d087a07340ae8d730532136c08c81cb06b60e1419a845914890cd61bd880d0a1a20ba199c21b077203cc051c0a318b10cc62bb860a865f077404543258016169a189c3a51829038e1ad80e2848b11e41224289876e0d5c0e0428785da0584603412b807a0a64095427382f20c92122c16f0489084e26e88b283bf0edc5a0419d824606741438289042609cc0e785230a62077a183c1d31b2d0bd65f9820682eb05d422b845b17b105d60ba8b3c85e7115c5e942e5807a30e40e581cd024234246ac42c5807a0a82161c16304f90afe23581208563115c5f742af88ae2f5a12bc00b01ba095c2d242a5887614c462e85490a010a8626f8c3881e7086c1dc81830dda193c5fa84c1029901e60d08c3900f20734079429b99a60a3e1468295033d0a16005837b18e10a0e64083b51b5509e626b827884ff167c662865505ce369c1d2808c84f314c4281427782da045a135c4d70a62148212ec3bb05a907fe0998121037e045203cc079187106be298811700ab140c02a8500834311ec60e417789c230ea0bac453167d04ae099812a80570014015412b822a044c6b48121023e07fc0d7818104d636840ba4079839605dc0b58078815f0c540474047866a004431d403d807a0064514803d0032011c21f8a6e808f00f400c8a6d06b610dc1128a6b088a110451c8a7304ee074c0d0804714ee192c2fd86771b4e31b405783a502c604ac529424b8772156410d8542847f115c5da4225876e0bac0d3421d88ae29c2102c00d040903661b78182807b00f406c8019088a2bfa0f1c52d0c6a0b0a06fcbf51a0d031e0568225197d00f606c803d018e041400c801b141626d40f180df03a60d7c0088da5165e09945b141e381b2006413c40c780322b0a01ec00b01b2006456180670c8200f45d380c701bf00042e785a70bf600641af8151198a0afc4da40c78032078c175821c807b002c00c80d91586169c304803d16c6031c0b180df03122cba11bcd471806333a063c0190505023e0c68064807b002c21b82f5018e023c01e42258ba2025210ec2d303f30c545da41e3976e111c5d940d9887e03620d3c23f053d036622280d8830b0edc1a38da681b3061406c801906b6069c00d821d03c50616005818501b200641ad80cd158906162228184832301cc064804a830b06140c880d90032089400d81f9087e08765808b65158a0cc44db418581b2006410e81848323064406c843f034f006c00c8a0d16022b144db82651662004419b81a6844b0d640fcc0d9087e078e00c81a788822efa0c8c0d90032061406c835b087e00640638ac4830b10fc5d440fb887e2c0206cc44501b20bac64086290c0e07043338bf506b6061407d8ce300222a5c0b18149097a2aa20c2c0d905d632043148607038218bc2fe8bf5003203ec0c28a9a81f703641758c810c52181c0e080fb00322ac20c2c1630d2504ae21c843704b903ee06c82eb190218a4317862b0c0e17f460881c11b4e0ed400c8437159a1114125822503222a6a06cc0d902560d6c22280191582006c57e89b302ce03ea095c44500320364005835b19ae2bf400081a103f1036622280d881f70bc40658365053d036607d835b09060a6400c812b09c6046410e801b02fe061454d8af1133e032c178816501b106161ad8019086e011c2fd8c6d0626058c4d4412b81f60d6c00c81e30032)) (q (ReplayFast.packedGroup 6 0x19040c382d7061201ba14fc00b01ba21920b9c173002d01862cf806080bb109c21683b507820172031c0630b410a6e23a8c448533111c26d8d5e8527220422a8886840b08140a1c1431b390a3e08180fd1a9e230a102c10301fa353c45b41ff912a032c42f418f88a6238a0c0c2f7193105f60938bfc82f711d4687414183de33aa098c44503fd00be1fa802e80d70de41be88fa80af109c2198323020603f414a828d033e01ac3e2870100ae1fda017c02f0536363a03bc2e7180d01ae03b88db00d6238a03bc30f062e23c2017c291052a05ec0178d9a80bb040c07e805d00ed01ae186831510e501a6330814880b7109c21683c7028100be0178295052205f40bd82ff00d2016c42540698206040431881390059016e017815f05ce0a4414a817d02f60bfc43f88d3118a00142cf85a70c821824160402f85ce10cc216829900b635dc0af802f00d2009c42888ab117a220c65c8bf30bf501a6013815f020603f407f81011a9e214445588771106226400280ad00ce03743178bf91b6a1c42017c027005e22aa02dc299052210cc216829500d2060418184a900b60b6400b8291051a04c202dc05b05220a54034815f05ce0a4c08180fd051a009c035885110ee1abc4314173884e10b41e24131834208ba02dc069052a0a4402d817a80d301a40af81308283005c148828d045d04c60988027117a21dc10288ca8263040c07e8295051a367a085c8bd119623dc023888280d30a6408581791b42057c173810301fa04c40a080691b16009c0c380170422237446588511a22359a0a0c28f19a6042e08582e705220a540be82fb0952128c14f410b8532057c1738433085a0b44180830302f205cc0a0810b07ea063a085c02f05a2109c2198295051a0c846c9819f023e049408588170bf617dc6c28c0517ea0b0616a814b03130e941088016828310b4219829905a20c0c180817302f20b9c08180fd052a0a340cd806902be0a4c14a818f058205040c4418f914e22b4243886c8313109c21982d1064e0a54146819b05260a440c488cd109222c44388315031e049c3f04189859e121c42988bf197230640c442cf90f22114437818b196232e2160c15f005d0a7e0af88a9005e22a44278299086210cc16788db05820a7c40b402f82060404017434784d208ba1a1c3e706cd0ce62218472834f0bb40d3433583de0cce09081b10245021e0dc80868657111463d40e386362b040718ba686370c645dd83bb15850c661db83b515990c46156831a8617114408942f187d60d9a08ac445022907260e48227844e0edc1dc8b90844f2e641dd8b8883932afc55c83b5156d065623f8c9504ca07220aec47f044e06540ae41df83be2d2455383bb1675077e0ef83b9076a2a920efc1df1559056623f815885cb137c0f7852682d705ac0ec815b086e045a036c069072e01b215cc45516390a961da854085070be415342678772095a031cc3700c501861ac806080b3110402c403788ba00da122c44b048902ce23b80b284b3110415240938ba2024a112c1971aa6099c112424788aa2fc2120c45517b108de1dc8c7081b711f406d422b86b6033208ac13f022908962e681970332356a0b4c4571755018632a806080b3135c6c3402782d201641ad8a2905e228ac0138225007a31345188475061a08dc517422588b228d20b4c2f102d201641ad8225065629aa0b4c35b02d20bc412c845500b229f20b4c059004e00f427088b314dd04ae00689d881ef2ebc2298baa81b7354c0cb8c950b9a05641158137048d016615c805901b603965658453158d036e02c82f115820d6c013803d158e31343c9847515622b1464082eb046e338c14186290c5e19cc25b84c306160c4404f83a717ea199c2ea8373091605a4698809301ee163412085e880b30ae402c40a388aa2cf202cc059004e0b9423e847b08ea028c06d8afd02560cd2051c059004e0b9423e847b08ea028c0b180db175603942298bae81cb08f419a4059804e0b9423a847b05322ea45de805908ae2cc41ad81ef019a0484002813901c90bc601e81a1004d0b96013803d183903e622b8bc481ef03dc07c8092833307c40cc8122858b0ed414142b3868a06ea106c1230a461494202820c853f0494238429d88e606ee0dd84d48507352c667427f874a00fa12dc0131815096615980cc849711545a9424388ae2f220c2c477191d03ce22a8b4e81a7115c5b340bf88a629d2051c35b16c208945b24079996e00dc59b40599782114c5de403788ae116c5e34027806e009c22c845d08aa28c405f833d1552096449b4037804e0d6c5148acd006e2b046b783b50612369c0d3864b0caa3044176862700ce32fc4cb829d13d224bc12182bd0846016201bc027145201e4558835b007a2b1c229845715962a8c26f81ef03fe048421e8a9b024a04e423b892f158a02b40b1801d02162b242fd8531182600da013c32b06b601e401382c51b4e193c3258655182217845fa8627053e0b9c051806701a6167c65f80f317622f2450a896d030a0bb426189bf04b60522079c21b066630540a58a0f12ce096c4dc40d396ce0a0c22b8cbf163a09644a640a3858a369c3278bf514a629ac53b8a711a4e130c0c2402786b601e401e80a3087a11dc13f80f3004e2f245b68bc308ae2ce40ff821f1611009e1ad83b9038a1934327864b0caa) (q (ReplayFast.packedGroup 6 0xf400c8b81007a006422b8b20800300f4222804d15f20134000801a80a70edc0a3401b807a298a000c04d007a2e540268441007a2e7c029801d024a048408f81bf030e000400d4053809a00f455d404d809a00f400c8ab4809b111401e801915e6014c0268441007a01cc0f7805f088204640df843f007a298404b8a51086e022404f815f038e056a04fc35d03a631b402287e50bf6053c2e980e10ff9025e1ae81d302c631b402285fb0bee174c5fa8097017a052a039c03d14bd014e026803d14be0134090805308c20494220803d14ca00f400c8439021a0d742fd8c1306960dbc22985251709014e222803d00322bca026c445007a00645798441007a01340c38123023e358c0f0812500a600740f7895b19e22e92029c04d030e047c0928d63088200f45cb8053021a17ec19280a680a701340c38123037e014c00d404d888210fc01e800100e6048410a8125014e0994026801d015501360268d3b16b9007608685fb18260d7400e834b013e169a055cb591a762e4a053c90d140e02b400e8a0080e700040df801a80bf114c5d2401b888210fc222803d00322e0c4fe801b03a609940bf811916fa05141ae87e4800300f400c800b01ba03d400085bf0bae17d402f8073049e04840f080a7015602b468b8950849f110401e8019024a04345c142218bf6304c470420185ce0a220fbc473056611b20edc19303b607da022c35d008900862288020834b11040d2417988920db20b5c22102d5022e220827880f714942028522804301fc17f81790042022c2348c4f0616325c03d824f08d212c20ddc2a704020b6c298842503760ce2147c45516b50a3622a8ad08467149c2918233044a101c1ce805a84eb00243284249853a11b2081c10304922cdc1bc8b4684930dec1be8b2e83e32aa422a8aa283d30edc6d741db83e207a402b41d783ae076c02b418185ee1124630818081fb1bac10d80fc808b34cc636403598ea314c166832b022a04fc022803504123382122ca45045f1154525402f827e0b34017422d8012169a112c425085e0e02102c0b301320c7467c420386ba0c1a100c2a905b60d1404c41ff863a0b820fbc1990666015a0dec1ef0ca506d618b808e817302e407841a58a62135c13c83e90a0100ee166803b18a500fe17f8c74807300fc67e840305f606042248039192e0e7c1f0805a833f00cc6708c88810706d40414173865a05ca020c3150081066e2b682530491063e107805682e70fec188414582e605145b28167135105ce580899f02ca2bc20a2c16302c226da02eccf90892028402e818082870d040434103948a29341bb8a4682030bfc15540ff82c2339a07ec6090bca0312061c0c306b60aea061cb9306ba2e72060cad315b20ed457240bb803210f205cc0b9081a09d411285888173103413a80b188fa161a04dc21b0c15005e00b82448133005c1b04089802e02ea035c0170171017600b86a680b7005c21a4057802e0a5a01dc21503ee080c670402f8616111403d84a308e1005e1498431084e10b4080805d070e00bc01d83c7002e084402b88e9112a23b407188dd06f6315c63880990e45015e02e8c8500ba0a4c03580570076109c216802f078e017400b821105b20c0c147805a80af00bc213842d00760f1c00b805d08620e1c14980fd01fe040439187d10f02026c40781bd0112201a01dc02f00ba0a7c149810301fe0a441468c930076241c45188e910ce004c2d085e100ae08bc467801704360c4a02bc05d053e03fc0818c930076228c474814300ad00ee22c818e805f0174686805d005e23a422a8900805f1164017803b040a0a7c14988c711ba0dec05881a5060102c646e829f01fe040c649885f0b4e31c430483a5002e028410880c311bd00ee017829f01fe040c649803b08b2030201dc29f01fe040c0178c9300ba015a017c05d0076366c173802f04020a4c02e80670c8202c447988e902170c3c16940b18526002c058845911b604a446e402f840a00bc0a2405790ce0d5443d403b89c20d9402e8431084e0e1c191801704220a4c08180ff1876015c47488dd112a236c42f837b076e316c382803b0f01015e149805d0026015c22c88a311f6233c47983b70581015e02e829300d6015c4358877060a21d202bc05d0862109c1c38056818322540ff80c110e501be26f8cae80bb02c402e8431084e10b403781730786005c108822d033e042a0b9c05d053e137c0b9406f853e137c02e806f02e711ec657406f80ba109c21683c3002e08b410882930862109c03788c911e2011c0cf88ba80df109c2198321002e08b42188427020603f414a828d02e601bc0cd819f8702137c14f82e50a9a32ba0b9c293002e08441db8257052a0a340cf887110f2011c20d886e80bb137c1498427052210cc146836502e608441178c25187205546a4832700ba0b6443b8875060a21ca02ec8a51132225c02e886a86e30c343f9436d85ee11dc256436b876a0b521b2c443053d0c061808292812302b465f85d101210d7e23b843f18490d5e1da8d98853f0a7c468435581960306149800b0b4a178c060434986f2062214fc0271b0506260098c70818303740608189053d0c8e213842d07850c0e43a83bb10f90c06009800510990b6614982d911de0b3c47e42d98526095c13383b711e90b3e1dd82568583040c07e859f1a16) (ReplayFast.packedGroup 6 0x116407e80cb13990afe518829d1335050e07d806302862f245b68bc302c608f418141438002050c02d828308760b3c106c1ef057e08320a1c06308aa2de44e7829d152902ce0e281631995021e0e28c6f0dd501c61308bba80db065c0368143010e02cc038430b80762532183cb8708aa2e8a109c2131701018e0fb80628607114c5e742b7980a304c2d382b70fe50c0616389c6815302a41bc8a8085f7116412042f788aa11645bb42eb88b2299a170c45515090b7e22c8bea85b711545e942d988aa29f214fc455053d0b4e0048013124d0b3e22c8246859311545b842c782c20432160c45316d5052e565814b16d62f3c08689bc846f004c11b42bb819605841dc80fc85672ee4156c4531769018e0318b0284931154124429f88b22a4a14ec013013d092622c8be68463114c5dc421388a62e120dbc42f0a660b2412441b18436347a0acc4e1036103be0fb8aff01de07dc0008a39153607dc57f81b715fa05642298b07042606ec05c893c836f07dc57f80ef04ce05660fb81b700c707dc57f806301df009c579406383ee018c57f80ef15f902860508d6081df00ec49e8a9b000228e405cc0050515018e0fb80b9007607dc49e819500c62bfa05ccaf100762bfc584893d14722a6c00283b9035e093c0c3841b160d02ce21280ee811b11fc11c406383ee27b463b8063074a11fc2d28c11028e2c1422688230461018e0468c3505ce0be4184899f0d5e056403140a1861220cc05c8070804733e4059802301420ca210cc30d050105660c3815f02b107de0fb845515f2009c58842118aee0eec10841f788aa2c4422a81f7161a2a7c1828a3e8423086c10841f583ea079a0fbc1f70432137c0f78443195e068423b81c382aa070c106421988aa116458c41f788aa08620ddc443059a31d40dd81f70a660372149c0fb00b902a64ba80a915010246065809084d70eec10d8c14847f058c37541e38436167c35485770a8906c6000843c808f086c02341af8436342a0bec0a9130102c621d80b082f70e4c0f140f989ae03e2011c2f70045012e0d8804a81f7112407d402b820a00aa07cc445035d01061dd804081332ca42298b2480a3086c167402b88ba08fc0ad845d00560a4c0c98051018200442cf865500a603e2028c02b052600040288a531452116c53a821314e6074c04b828902fa2592028c02714b500ae22e845b043a05ec149801101ea16dc0c78011000204a4173811918ea0aac15e82c706a20264028836f04d600ac4b5426b8b0209aa0bdc45b043a009c14e8b85170205ec0dc8b7e853b009c5aa429780222482069c45d01a505a622e81688377110416681ba852b115c22e8b80852711740c98168851331d41448c528523115c5c6428d85ce0d4a03ec3b700f90a2e066835105560b9c094428986a2080213cc45d047d09a65b8845516c5099e23d8cb2840b115c22d8ba083ff3154062405b85f207fc02d41cd8022296a0c9c0010341039611180568183064c10280e50182110c26f81ef041a04cc0e1c533031307bc090846b01b90396060814f01ca11645738a3515b60de41da81888183064c060818188fa32ca099c4d70a620832060c1330442064c102823b030200ec0f784df041a14c40e1814f000a167c32a864101820734112c3b5028d0736566845515c503060a780c10449070e0e6892e830328a422a8a308267064c1108181040a04cc0f784dd0536099c0f781c28303060454f41c39a76070a133cd3b1589099622c892e846711645644193832608ca12ac00f076a30820c9c027047504d60c98134842f116410b4253876a0102127c37b000a31c211dc2cb158508ce16f8ab4844b2b2456f830d05ad088619e84531979085e22a8ae0842318fc16b4205835207c2097cc53025e31d20bec00702f907d66088cbe839b115449b41c388aa2b720dcc163047506ce3288c6a81d70d6407541a988ba063e22b8ac68303115454d417f8892357a0bcc36f19fd042e175810a82e70bb4662415b800205da0aac53109ae07bc0fa807b044a017c12440b180f602c20a7c28d158102c629182690a9a02c41a3414d871a0fec15681730c920dfa0a5cacb179e0ee45dc41339566115455840ff96aa2e0c5798ab516fe025c5be40d983de137c09181210002061c092895501b2073c10981d10f26255c4a580ab026624ea06cc027125a245c0e381cd0422000407f895f024610f40aa894b01b2256207fc027122e071c0e181cd18a2088c013800102420ccc21e812501fe015c2a5893b041e0074280895a81b30ee468f895d0246061c0a6860b0c1215d460980d905c904be173835105aa30f463540a1867e33e2011c44908ee05e405084af04a6008a096c42108460d9a08cc001054d043606580fc82132f245de8559178903c60788232820f086c13340ab82c632c405540ff825a04bc02b409f97f6027a07dc2f70302028415583e1040a0d9a075c21704a9038626c856b0a0103761548343054d02f60d9818e8157058c08440a786b203ac343407786ba309a02fc39b0701012e145805e80930124025815f00ed027e07f868f1b65022622280fa80870bbc065804280b7000460d82831a3206a41cf831f00b50006221800080e7114c565405f837201b200cc221021900060008018809b115c5ca402b824e00aa01ec107028d006e17781288033)))) (q (q (ReplayFast.packedGroup 6 0x2e45aa80db16fd02e61af808383de137c03ac4430385017600082a080070acc03a82130076110c02e8bc716ce29c44b3837b0016309c1a88c1b000626e202ec1cb00ba114c5b5826d178101d615980a9056a084c23f878900760234011819b070a02e45e38a710212259c4dc8bbd06f601d40b3870701061fc205cc47f033602340ae8583017229d4539898f123229bc2bb807502ce15643fa80830e1d02e6046800b08a62f2c4de8395178102a60c980a916f62e045be8a5b062a002c14080c081531384657803b053611f407680a9176a2e9c07b8a6c815302e453580a9018102e607280f701722ef207bc0af018103b65b1894d16c22d9c0f480c081cb2eac1368ba881c3002c2d380e1040e2f72070c26d015e2f4206dc26d14b503661bc818281ab0c3c12a401f803e03541a440d1800230e2063cbbb004e2e1a04fc655028d000e001809e8187112408040b9840e329c19289188163058c5de40ab83f2282a054c91903d229c2050ca0f08a6284a04dc3bb058d025e1238bce80f7116404d406385f603da02fc0ef1619002600480db0012039c02f826900be01ec5d9824d02c608f45dc806303562e9a03dc05f049a018c03d80970026169c1038262812f29e45418a8514be0c3434c407b80be093400484e1000200ec13d85a708b2081c0508be080c700040d0800880bf0024073800100f6012c00484e100be294c5b3845316d6066419a81ef184a025c09081cf024a075c00e8b6880bf012c03d80a90012009c00084e10156018c0aa805f01fd018e5e08b850076018a055c00114ea028452d40a980f6000400481a108a62eac0d58bbc80f7000400484e11166002403d8027051e138400082f70143055402f407b80f6039c004409783de048c09082230162083c0ed407b801200040d080c109c204d4013804b08b202a404b819903de04840918215024a02840c381d10156017c0618a61018e036202fc1ef000206dc0c480dd037a01ec02f4097804e026c05c803b012e2e9205cc16311721154549837902f902a600081a10182009c0aa809b00da058c00081a1007602a40c381490c123014609822d00e225d2054c03b0002068427081231986047c0f081eb037e015c054856b01c21414235835104020462050c4e1023a04dc07281ce813711545f6404b83ee012a038c00103820edc146406d88aa11645d0406385ea25aa025c0ef1605002600481970cae173466181c703d6012c0ab805702e204e40364009801209a4004824d013601c4060806317762ed45be8ba701c629b410d828708a626d45dc81ef047a048c0af81871a4e06bc3048005180a258c1b4825c80c711545f48bd3150a0eec151810f00260c0432086090b4209742f0806280e30024126800100e202845da84531772309411e847702c62eca050c001049207bc61281230b4611dc0c3816315062b5400981ae80e30024038409b8012026c06080a116ea2d8c5b88b6f14aa096c1b840a18012093404d80c100e202e45da8a6d174e038c16389b501422ecc03f80d11772137c10640d1843608440f18331061200140c38c0112c502e612481ef0246061c6938609180a03441b880b881a3043c53c409b801209a4004824d01f6026c5da8bb30143058c11e82308137002407d824d0136028413181630dd6115430480b9821e2a12050c0090475026e5dd8be302c608f416f407387760974031c2e701a100f60778af88013009c03980250012072404d825f070a00f45c38b7b14b62e040318b84807b026c12f802700e600240e4803c8137009c0398009039202845c38b5516f6296c060809b170a06c45c0409b83de1aec04d40a180e6002401381c9018202840f78123030e02e407683790306193c5fa8d27060a2d5a076c02714a2026c52e40b9869229a2050c027007b0d24175400980e60094004825f070a00f407180c1056a072c07b80b302960514031c37b0aee028201ec0730012030405c83b90692097c14f400980e60024060819501c600f403180b301da07bc09181870616026e693809b0c1215d4609817905c903b6059814b058202cc0d8814480c7018c06080e30002294c163898f01da072a01ec06300e600240718bc908a62f3c0f78121024a00f40998bcc832b01cc0048afd01c62ec40608b61058e26cc5358001175606c45d780ed984a137c0768480801302e40ca83b500e600040608349056e0a2c3048009042e07bc09181871a4e00ec48a421788b200ec492419580e602e40a783b9069201cc16c40ed841a01fa05cc07301da000406080b90515052e01d8966828b00ec4b5414386d20b5205cc03b05a502ce00080b880e706540318027000201cc059814316aa2e0452d8ab504360ee468f8b85184a11dc10f8b7e8287009c22a8abb046e298a059c027060d01ce031800101f6050c10b814500b60be460d828308760d44106807316ce2b1c5de821b016501ce1a880730772071432785e117ea03441604145842e050c07d8063028a052c5b389b905762b1a0a5c0fb00020a741dc814b08a601145b5815516d10a76558814b847a114c0a5421781f6050c000829d00b60be460d828308760d4410682170772071432785e117ea0bdc068c21b0dd60344062429d80c6115414e8a59156608de1bc8236853b0afc14e8163047a0b3a14ec9cb053a2a2a167c3b902c6) (ReplayFast.packedGroup 6 0x5da003c007001a003c01b4007806e05a40038279088a01ec09f802f00a20444016402f80d200ba003c16904f2115c0038445005e01d414581a8805f009c2d28c1108ae2aec0298b9e800f001c14b400f83ba016404581a5001e15ac651854b04b2027411a8057027635e2007c4e1045207b40e7400d801e0774227800d005e05bc08b402f801e077407c8036801f003402e804f005e003a02ec00d088a01b2027c00f001a013c0b6832a809f003c012845d022a038c0ec856d01ae117422b804f158d003e13c845d08ae038c5e2800f12cd013e22e8457137204240658786805f05bc19540238876054c0e7400d81a6003401784db089e0774011832f022e01546418279089e009c07c846b05060812017c023001a09e40178031804e0a52017c2f908a2306c141839f05e2013c0af806b00ba36a46498c63085604b41a88329010200bc22b8bc917de260c0fa8a94805f021c0d44023804600c4011802f04f207742278117004e057c041845d04fa2ad2017c02304f2009c041859f0caa115c5c08a6303ce2e7a011c02f0045005600a801114ed00c622e80c68047008c0188001022e057c03a8064806309e401381d1011211740184089801a0a4c03a845708ba01944dc8165177901d600a8cf280cb09f40d4405d85ba0f841538c63055500360698075001a0a4401382f2801b0034026c02704f100360068075009a07240ee844f022e057c0418065170e01745d14083802a0732032c27d18e22ad41bc8a26801b09e403a806502d20a541ad808301122f341ab81b3058a0b9c0068007177e284413989688113090c1ad8105076a08946b7835703660b14007845b0c9e192c1748457001a004408d808917ea173c31381491aae057c0a6811703a2029c04a81fd02f5020e1ad801501d606cc158406584f201d40b4808306b602340328bcd13a200540b9406586b601940d98015137502361ad80eb08ae02344df8319034d023607580651371020e041808588ba2e0a041c35d08ba2e1c11281b30106193c08d80df0655020e1ae83b50366003c00a8950809b01d4026407b83aa04f203ac45108ba01d45b18b611562294c008828a80eb117413c807503ba32840af807b029e29ac0418bb080f7320c09f81dd1942057c64184db06360214010807a810b3284228805508d60aa4153835105ce310203dc31b19e6114403d808512d901ee03d892f021a242202dc64f0c7a016a03dc00700f501d613c845d00ea02345d6808f006a2582047c0e3001d023601a8cf3004202344b68bcd0632003a046c451076a01ec4b4896506ba15642a1821b125d01d622e827900ea2ec45d68a6b06ba00442cf8655038a2b0203ac02f08ba09e46798075010b114403d824280eb25a403a896c8107004413e407b99b606cc320835119a20daa03ac35d036500be228802e80db0a8401b4031935a2ad452d809112a100be0178030805b04fc19581151ad200b464e8209016900c609f832b059a35a464e803080d300bc0dd406785fa0d8c155406585da0d5a016c1131ad23274016406388f6239a02ec18b061a01a202dc1c11a02348a028c015002204aa020c13f059a067a011c45d0485002602d823880070024001401f81de2bb2007ccdb013d002e1da812e8007012c00f800314321154001801f1415000e0018023003e0b82001c0030046007c00582db01820c3c0078c2107760982001c023003e002c001804100ce19040858455049203a45ee404197a60c5c060808f02b62dba011c01f0016008c5368ba717762ed40208ac28047007c0058ba714da008c5da80c1015e2d8a011c0c1015630cc032400b803e07ec00f800b05c2002c00f8a6c8017007c02e806d00a2002c22a8be915ae09f410d806302c2008c12b406d88b211545f3806d16e10146270805080bb002c00f8193055a01745da8bbb031a06bc561405d80022ee41508b62804709fc4e3401f804e000e001801f04e2007c00181e50046007c001800f01820d3c10c83b70692298a011c00300460174036c4df08fe02ea028c47b0175008e001806d003f007c001802300ea07cc03d82c908aa2f4c5f48a8500a2030203dc0e703e60b8406080e1059101d600f800303e6007c0018075089211dc612824880eb000c00f802304ce0b2c17082c900c7003c0da8bdd05862fa2011c01f0006018c23c802280c7007c001818101060922011c06f0491007e01d801f00ba000c01184590676090403e80c08047007c00180630676110c0d080230886068417b80850c1201ec04b81630dd60882011c4770f12008a00fc01f09be07bc624815b00e9007e001801f00c60cdc0ad82fb01aa025a031c4590005007e0ad847f011a1e240118459067611fc22a807b053e273400f89808007000c4fe80a100c602fc02e406389be0a6c0ad8a0d043e27ea001c06300062ed4229805d1771000e031800300bb07bc26f819c800702a400182b500ba2f1c5d583b5050a29c202ec0a900060172031c003034602a40318bb5174e02ac2298bb909be07bc53680f10182009407188ea80c7000c054806303de085406080b9017e2e045bd825314b502fe0f784df088605fc0e140b997922ec40f4896c80c70ad402e8bc717022eac01d83b512ce093c538405d856a02fc12980628007000c054805d03de0d7c05c8b671a762ef205cc05d06be)) (q (ReplayFast.packedGroup 5 0x1da004c0030016002458f800900160ae2004c00b03e200040108c1d001e0084017802d001600a41d283b903be0b8c527829300120b9c0098b4d134e05946744029804200bc01480350012003c016800b01960d244c540358052003c017802d0016013406580350072015c4c540398016003c0248050806b003c0058a4f0092269a014c00f005e00b40058029052601340218305149d00a6007802f005a002c014804d0086293c5a68049007200d2021c21b00860312014c00f004200bc016800b001200a401ac98b134e086c0ff80d88053003c016800b0692293c02c8a48801f0084017802d001629140148b390772003c026829300120174598402982b20086017802d001601145228035009a003c59c8475166200e42ec89a1166e00a40dd8946801f003c5988021134209ac04d85e10bc6016c575400f807226840148947001e041c0d6403580160114017802d00020a4c23d8b3116720ee401a81c506a2306c02ec9a1019601660b280fc806b086c522864f182217845fa8cbf182a08fc4a389a1006a2baa02bc057001e01f44ea4057800201741454045801608bc016800b008a004c2d28c1101b211ec1254049805a00bc005804d08aa00a4016800b009a00bc1448948808b0c14026402f801600b4013802e808717842f1864f0c7a01c201cc3b700860bbc0524029800a000405680f5025216dc17382a705560af41a8802903220162016c00b0006015c59740038262000a010c021004e2c82010c063167200845758b2f007201341da80c300fe0e7c1a882ff069a01140168aa2808b013c17880cf008900b601c804d076e193c30382d705fe1124033802d009227dc6a18947000a2912016c02d009a08ac0328b20805b2cbc01c8b2108ee018459a81850059019601c844905160132031cb3301d2005202ec0750026244a02cc0ad012632fa02bc455168500b601b802c80a311544d2404f81e62cd2024c04f00922cb2027c317061e2cf2026c0a31659012618a8b328017002c06940479686009c592404188aa2cba017c251164100b600a8b3308b22d4200ac45500f1003e04083bb043600b2005c04d001e00ac005845d170e2ad452d80471701002e005829308ba063c00a821d002209f402380b0802b00ac53b8bc303722f22005c02b08ba00bc020800b14d62ec40238baa80170004145802b00ea002c00a4041800e0302017c02b01c62e9c5368ac317760b1c008859f0b4e16844da86410c121784039402d8092032406280fd0bc6057c31e8142801f001c025400d827e0454166804104160ce2003c007001a11d427088e6800f001c00684e100c5001e0068007088a) (q (ReplayFast.packedGroup 4 0x340018001001e004c22a804705162aa2007c2d1001a000c007802716422ccc06080b3128e06ec00a400f801a001426d80030012000400b816b03ba320c08b800f187210f40ef80250046004402a804d017a07b41378467070a040c1a488311ac220cc25c8b328023001426d80090002000c00b800f1872077413b800d155a269c5a6804d1672004c00d400f82b60022006c00d0062004400284db0012000461c828b02d1003600380c10017001426d80d10011001600280270016021401380050016001c008800900020d7410284df0542312401e80c102ee074c11380cd0b522e2c2ac8b90801700140138003009e026401380031542002400084df0542011c026817718920edc4a2805316562c8c3278559097e1a94152400580160034001804f0006002400080b7001e2cdc150804d05160a240028946801f000c65a400d8022002c000828b001a0044003800b0006002402f802b02ea137c157835d003a049c007815112ee270c01f81ba801f0ee4101845d08ae31245de400d801211fc037803680170034005800f1596079c13a893900761174555400f8012000426f8caf054211e406081bb000e050449581f51545003656f84551591002e119800b06f6000401d82cd18a6003406e83a10066049422d8019003d002e132800506f6) (ReplayFast.packedGroup 2 0xc0058027052a000c22e8009000e002c0018005000229ac144807505150026001800100da0022003c007020a0302005c279000700140018244800f0014001804b000e0912002c003001600145a1800300160014020400b84f20016002800905320034001800b009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21113 : (runProg 6 (evenMask 217) (s21113,get4 s21113 0) p21113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h50 h51 h57 h67 h73 h74 h89 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s21113 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z5625,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1444 96),(R Z7130 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2428 112),Z3514⟩,⟨⟨Z380,(R (R Z6258 u75 75) u99 99),Z380,Z380⟩,⟨(R u32 Z1636 32),(R Z7375 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2731 u119 119),Z3826⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6694 u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1971,(R Z7534 u99 99),Z1971,Z1971⟩,Z2994,Z4877⟩,⟨⟨Z1145,(R Z6879 u119 119),Z1145,Z1145⟩,⟨(R (R (R Z2237 u75 75) u99 99) u105 105),(R (R Z7737 u99 99) u119 119),(R (R (R Z2237 u75 75) u99 99) u105 105),(R (R (R Z2237 u75 75) u99 99) u105 105)⟩,Z3249,Z5178⟩⟩,⟨⟨⟨Z159,Z5745,Z159,Z159⟩,⟨(R u89 Z1497 89),(R Z7167 u119 119),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2472 112),Z3618⟩,⟨⟨Z522,(R Z6338 u77 77),Z522,Z522⟩,⟨Z1749,(R Z7413 u77 77),Z1749,Z1749⟩,Z2775,Z3866⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6775 u75 75) u119 119),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z7588 u99 99),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,(R Z3046 u115 115),Z5007⟩,⟨⟨(R Z1199 u119 119),(R Z6962 u99 99),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2281 112),(R Z7764 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3321,Z5234⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5943,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1534 32),(R Z7317 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 (R u113 Z2550 113) 116),Z3670⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6436 u119 119),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1822,(R (R Z7453 u77 77) u99 99),Z1822,Z1822⟩,(R u51 Z2805 51),Z4733⟩,⟨⟨Z1036,(R Z6799 u105 105),Z1036,Z1036⟩,⟨(R u112 Z2065 112),Z7611,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3126 u53 53) u57 57),Z5070⟩,⟨⟨(R u89 Z1284 89),Z7013,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2342 u105 105),(R Z7789 u99 99),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3385,Z5272⟩⟩,⟨⟨⟨(R Z322 u5 5),Z6070,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1582 32),(R Z7357 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u116 Z2669 116),Z3756⟩,⟨⟨Z737,(R (R Z6585 u99 99) u119 119),Z737,Z737⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7484 u77 77) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 (R u89 Z2937 89) 113),Z4783⟩,⟨⟨Z1101,(R Z6848 u99 99),Z1101,Z1101⟩,⟨Z2176,(R Z7652 u99 99),Z2176,Z2176⟩,Z3180,Z5133⟩,⟨⟨Z1360,(R Z7065 u75 75),Z1360,Z1360⟩,⟨(R u112 Z2376 112),(R Z7825 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3445,Z5332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5656,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1451 96),(R Z7137 u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2435 112),Z3524⟩,⟨⟨(R u10 Z471 10),(R Z6282 u75 75),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1644 96),(R (R Z7382 u75 75) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2754,Z3831⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6722 u99 99),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1977,(R Z7538 u99 99),Z1977,Z1977⟩,(R u51 Z3004 51),Z4894⟩,⟨⟨Z1160,(R Z6918 u75 75),Z1160,Z1160⟩,⟨(R (R (R Z2241 u75 75) u99 99) u105 105),(R Z7741 u105 105),(R (R (R Z2241 u75 75) u99 99) u105 105),(R (R (R Z2241 u75 75) u99 99) u105 105)⟩,(R Z3262 u119 119),Z5186⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5810,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u89 Z1505 89),(R (R (R Z7298 u75 75) u77 77) u99 99),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2477 112),Z3635⟩,⟨⟨(R Z536 u9 9),Z6370,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7419 u77 77) u119 119),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2779,Z3872⟩,⟨⟨(R Z1014 u52 52),(R Z6779 u77 77),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z2028 u99 99) u119 119),Z7595,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z3052,Z5058⟩,⟨⟨(R u32 Z1218 32),(R Z6973 u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2302,(R Z7771 u99 99),Z2302,Z2302⟩,Z3326,Z5247⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5982,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1549 96),(R Z7327 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2554 113),Z3684⟩,⟨⟨Z671,Z6462,Z671,Z671⟩,⟨(R u116 Z1858 116),(R (R Z7458 u77 77) u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2840,Z4755⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6814 u119 119),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7617 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3133,Z5083⟩,⟨⟨(R u89 Z1293 89),(R Z7019 u105 105),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7793 u99 99) u119 119),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3395,Z5288⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6098,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1602 96),(R Z7361 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u116 Z2673 116),Z3761⟩,⟨⟨Z748,(R Z6594 u99 99),Z748,Z748⟩,⟨Z1925,Z7491,Z1925,Z1925⟩,(R (R Z2970 u50 50) u57 57),Z4811⟩,⟨⟨Z1119,(R Z6853 u99 99),Z1119,Z1119⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z7657 u99 99),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3189,Z5141⟩,⟨⟨Z1395,(R (R Z7073 u77 77) u99 99),Z1395,Z1395⟩,⟨(R u112 Z2386 112),(R (R Z7829 u105 105) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3452,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5712,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1466,(R Z7142 u99 99),Z1466,Z1466⟩,(R u48 Z2457 48),Z3572⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R Z6302 u77 77),(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1650 96),(R (R Z7392 u75 75) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2763,Z3848⟩,⟨⟨Z920,(R Z6765 u75 75),Z920,Z920⟩,⟨Z1991,(R (R Z7548 u105 105) u119 119),Z1991,Z1991⟩,Z3026,Z4904⟩,⟨⟨Z1175,(R Z6924 u75 75),Z1175,Z1175⟩,⟨(R u48 Z2255 48),Z7747,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5211⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5853,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1520 32),(R (R (R Z7303 u75 75) u77 77) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2483 112),Z3642⟩,⟨⟨(R u10 Z580 10),Z6402,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u51 Z1773 51),(R (R Z7425 u77 77) u99 99),(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2784,Z3876⟩,⟨⟨Z1018,(R Z6785 u77 77),Z1018,Z1018⟩,⟨(R u48 Z2041 48),(R Z7600 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u116 Z3080 116),Z5062⟩,⟨⟨(R u96 Z1232 96),(R Z6997 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2310,(R Z7775 u99 99),Z2310,Z2310⟩,Z3335,Z5260⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6002 u105 105),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1559 96),(R Z7333 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2558 113),Z3703⟩,⟨⟨Z679,(R Z6534 u99 99),Z679,Z679⟩,⟨Z1871,(R (R Z7464 u77 77) u119 119),Z1871,Z1871⟩,(R Z2865 u52 52),Z4762⟩,⟨⟨Z1072,(R Z6839 u99 99),Z1072,Z1072⟩,⟨Z2136,(R Z7628 u119 119),Z2136,Z2136⟩,Z3155,Z5097⟩,⟨⟨Z1307,Z7035,Z1307,Z1307⟩,⟨(R u48 Z2351 48),(R Z7798 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3417,Z5298⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6122,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1606 96),(R (R (R Z7366 u75 75) u99 99) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u116 (R Z2677 u115 115) 116),Z3810⟩,⟨⟨(R Z774 u77 77),(R Z6614 u119 119),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1943,(R Z7503 u99 99),Z1943,Z1943⟩,Z2982,Z4850⟩,⟨⟨Z1129,Z6858,Z1129,Z1129⟩,⟨Z2192,(R (R Z7669 u105 105) u119 119),Z2192,Z2192⟩,Z3208,Z5145⟩,⟨⟨Z1404,(R Z7088 u105 105),Z1404,Z1404⟩,⟨Z2401,(R Z7851 u119 119),Z2401,Z2401⟩,Z3464,Z5497⟩⟩⟩,⟨⟨⟨⟨Z146,Z5732,Z146,Z146⟩,⟨Z1482,(R (R Z7154 u105 105) u119 119),Z1482,Z1482⟩,(R u48 Z2466 48),Z3614⟩,⟨⟨Z517,(R (R Z6322 u77 77) u105 105),Z517,Z517⟩,⟨Z1712,(R Z7401 u77 77),Z1712,Z1712⟩,Z2770,Z3861⟩,⟨⟨Z936,(R (R Z6770 u75 75) u99 99),Z936,Z936⟩,⟨Z1997,(R Z7562 u119 119),Z1997,Z1997⟩,Z3032,Z4932⟩,⟨⟨Z1191,(R (R Z6939 u77 77) u105 105),Z1191,Z1191⟩,⟨(R u112 Z2269 112),(R Z7753 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5224⟩⟩,⟨⟨⟨Z261,Z5871,Z261,Z261⟩,⟨(R u32 Z1530 32),(R (R Z7311 u75 75) u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2508 113),Z3661⟩,⟨⟨Z621,(R Z6416 u99 99),Z621,Z621⟩,⟨(R u51 Z1785 51),(R (R Z7446 u77 77) u105 105),(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z2795,Z3880⟩,⟨⟨(R u116 Z1025 116),(R Z6791 u77 77),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2050 48),(R Z7604 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3108,Z5066⟩,⟨⟨(R u96 Z1244 96),(R (R Z7005 u99 99) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2314,(R (R Z7780 u99 99) u105 105),Z2314,Z2314⟩,Z3375,Z5264⟩⟩,⟨⟨⟨Z309,Z6026,Z309,Z309⟩,⟨(R u32 Z1575 32),(R (R Z7339 u75 75) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u51 (R u49 Z2589 49) 51),Z3733⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z6566,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1899,(R (R Z7471 u77 77) u105 105),Z1899,Z1899⟩,(R u113 Z2924 113),Z4767⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6844 u119 119),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2144,(R Z7645 u105 105),Z2144,Z2144⟩,Z3163,Z5110⟩,⟨⟨(R u89 Z1338 89),(R (R Z7059 u75 75) u99 99),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2362 48),(R Z7813 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3427,Z5306⟩⟩,⟨⟨⟨Z374,(R Z6154 u119 119),Z374,Z374⟩,⟨(R u32 Z1628 32),(R (R Z7370 u75 75) u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2714 113),Z3817⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6642 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1957,(R Z7527 u119 119),Z1957,Z1957⟩,Z2988,Z4858⟩,⟨⟨Z1140,(R Z6864 u105 105),Z1140,Z1140⟩,⟨Z2204,(R Z7684 u119 119),Z2204,Z2204⟩,Z3228,Z5160⟩,⟨⟨(R u32 Z1430 32),(R Z7103 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2405 48),Z3493,Z5561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1445 96),Z7132,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2429 112),Z3515⟩,⟨⟨Z400,(R (R Z6266 u75 75) u105 105),Z400,Z400⟩,⟨(R u32 Z1640 32),(R (R Z7378 u75 75) u105 105),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2734,Z3827⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6696 u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1972,(R (R Z7535 u99 99) u119 119),Z1972,Z1972⟩,Z2996,Z4878⟩,⟨⟨Z1146,(R Z6880 u119 119),Z1146,Z1146⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7738 u99 99),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,(R Z3259 u119 119),Z5183⟩⟩,⟨⟨⟨Z160,Z5746,Z160,Z160⟩,⟨(R u89 Z1499 89),(R Z7168 u119 119),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2473 112),Z3619⟩,⟨⟨Z530,(R Z6342 u77 77),Z530,Z530⟩,⟨Z1750,(R (R Z7414 u77 77) u99 99),Z1750,Z1750⟩,Z2776,Z3868⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6776 u75 75),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z2025 u99 99),Z7592,(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R Z3047 u115 115),Z5042⟩,⟨⟨(R Z1200 u119 119),(R Z6964 u105 105),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2286 112),(R Z7765 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3322,Z5236⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5951,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1535 32),(R Z7322 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 (R u113 Z2551 113) 116),Z3675⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6442,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1843 u52 52),(R (R (R Z7454 u77 77) u99 99) u105 105),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u51 Z2806 51),Z4740⟩,⟨⟨Z1042,(R Z6802 u119 119),Z1042,Z1042⟩,⟨(R u112 Z2067 112),(R (R Z7614 u105 105) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3130 u53 53) u57 57),Z5071⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),Z7015,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7790 u99 99),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3392,Z5280⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z6074 u105 105),(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1599 96),(R (R Z7358 u75 75) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u116 Z2670 116),Z3758⟩,⟨⟨Z738,(R (R Z6586 u99 99) u119 119),Z738,Z738⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7485 u77 77) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2946,Z4802⟩,⟨⟨Z1102,(R (R Z6849 u99 99) u105 105),Z1102,Z1102⟩,⟨Z2179,(R (R Z7653 u99 99) u105 105),Z2179,Z2179⟩,Z3181,Z5138⟩,⟨⟨(R Z1383 u25 25),(R Z7066 u75 75),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2377 112),(R Z7826 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3446,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5658,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1452 96),(R (R Z7138 u99 99) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2436 112),Z3525⟩,⟨⟨(R u10 Z472 10),(R Z6290 u75 75),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1645 96),(R (R Z7388 u75 75) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2755 u50 50) u53 53),Z3832⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6724 u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1980,(R Z7539 u105 105),Z1980,Z1980⟩,Z3006,Z4896⟩,⟨⟨Z1161,(R Z6919 u75 75),Z1161,Z1161⟩,⟨Z2242,Z7743,Z2242,Z2242⟩,(R u48 (R u32 Z3274 32) 48),Z5192⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5816,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1507,(R (R Z7299 u75 75) u77 77),Z1507,Z1507⟩,(R u112 Z2478 112),Z3637⟩,⟨⟨Z565,(R Z6374 u105 105),Z565,Z565⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7421 u77 77),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2780,Z3873⟩,⟨⟨(R Z1015 u52 52),(R Z6780 u77 77),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z2029 u99 99) u119 119),Z7596,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,Z3075,Z5059⟩,⟨⟨(R u32 Z1219 32),(R Z6975 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2304,(R (R Z7772 u99 99) u119 119),Z2304,Z2304⟩,Z3327,Z5253⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5990,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1556 96),(R (R Z7328 u75 75) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2555 113),Z3697⟩,⟨⟨(R u10 Z676 10),(R Z6466 u105 105),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1859,(R (R Z7459 u77 77) u99 99),Z1859,Z1859⟩,Z2843,Z4756⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6819,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7625,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3140,Z5091⟩,⟨⟨(R u89 (R u73 Z1296 73) 89),(R Z7027 u119 119),(R u89 (R u73 Z1296 73) 89),(R u89 (R u73 Z1296 73) 89)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7794 u99 99),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3397,Z5290⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6110 u77 77),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1603 96),(R (R Z7362 u75 75) u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u116 Z2674 116),Z3762⟩,⟨⟨Z749,(R Z6596 u99 99),Z749,Z749⟩,⟨Z1930,(R Z7492 u99 99),Z1930,Z1930⟩,(R (R Z2971 u50 50) u57 57),Z4812⟩,⟨⟨Z1126,(R Z6854 u99 99),Z1126,Z1126⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7658 u99 99),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3191,Z5142⟩,⟨⟨(R u89 Z1397 89),Z7085,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2387 112),(R Z7832 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3455,Z5474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5720,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1474,(R Z7143 u99 99),Z1474,Z1474⟩,(R u48 Z2458 48),Z3589⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R Z6310 u77 77),(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1653 96),(R (R Z7393 u75 75) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2764,Z3854⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6766 u75 75),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1992,(R Z7549 u105 105),Z1992,Z1992⟩,Z3028,Z4910⟩,⟨⟨Z1180,(R (R Z6925 u75 75) u105 105),Z1180,Z1180⟩,⟨(R u48 Z2259 48),(R Z7749 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5217⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5856,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1521 32),(R (R Z7304 u75 75) u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2485 112),Z3654⟩,⟨⟨Z590,Z6404,Z590,Z590⟩,⟨(R u51 Z1775 51),(R (R Z7430 u77 77) u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z2786,Z3877⟩,⟨⟨(R u116 Z1019 116),(R (R Z6786 u77 77) u105 105),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2045 48),(R (R Z7601 u99 99) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u116 Z3086 116),Z5063⟩,⟨⟨(R u96 Z1238 96),(R Z7001 u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2311,(R (R Z7777 u99 99) u105 105),Z2311,Z2311⟩,Z3337,Z5261⟩⟩,⟨⟨⟨Z300,(R Z6014 u119 119),Z300,Z300⟩,⟨(R u96 Z1560 96),(R (R Z7334 u75 75) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u51 (R u49 Z2586 49) 51),Z3704⟩,⟨⟨Z680,Z6538,Z680,Z680⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7465 u77 77),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2866 u52 52),Z4763⟩,⟨⟨Z1077,Z6840,Z1077,Z1077⟩,⟨Z2138,(R Z7629 u119 119),Z2138,Z2138⟩,Z3156,Z5100⟩,⟨⟨(R u10 Z1327 10),(R Z7054 u75 75),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u48 Z2352 48),(R (R Z7799 u105 105) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3418,Z5303⟩⟩,⟨⟨⟨Z353,(R Z6134 u99 99),Z353,Z353⟩,⟨(R u96 Z1607 96),(R (R Z7367 u75 75) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u116 (R Z2678 u115 115) 116),Z3813⟩,⟨⟨Z777,Z6622,Z777,Z777⟩,⟨Z1948,(R Z7522 u99 99),Z1948,Z1948⟩,Z2983,Z4852⟩,⟨⟨Z1131,Z6860,Z1131,Z1131⟩,⟨Z2193,(R Z7670 u105 105),Z2193,Z2193⟩,Z3210,Z5146⟩,⟨⟨(R u32 Z1419 32),Z7090,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2402 48),Z3465,Z5501⟩⟩⟩,⟨⟨⟨⟨Z149,Z5733,Z149,Z149⟩,⟨Z1486,(R Z7155 u105 105),Z1486,Z1486⟩,(R u48 Z2467 48),Z3615⟩,⟨⟨Z518,(R (R Z6324 u77 77) u105 105),Z518,Z518⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7402 u77 77) u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2771,Z3862⟩,⟨⟨(R u51 Z955 51),(R Z6771 u75 75),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z2002,Z7568,Z2002,Z2002⟩,Z3035,Z4955⟩,⟨⟨(R Z1196 u119 119),(R (R Z6942 u77 77) u119 119),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u112 Z2273 112),(R Z7759 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3317,Z5230⟩⟩,⟨⟨⟨Z262,Z5875,Z262,Z262⟩,⟨(R u32 Z1531 32),(R Z7312 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2515 113),Z3665⟩,⟨⟨Z622,Z6418,Z622,Z622⟩,⟨(R Z1787 u33 33),(R (R Z7449 u77 77) u119 119),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2796,Z3881⟩,⟨⟨(R u116 Z1028 116),Z6796,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u112 Z2058 112),(R Z7605 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3109,Z5067⟩,⟨⟨(R u96 Z1245 96),(R Z7006 u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2315,(R (R Z7781 u99 99) u105 105),Z2315,Z2315⟩,Z3378,Z5265⟩⟩,⟨⟨⟨Z310,(R Z6042 u77 77),Z310,Z310⟩,⟨(R u32 Z1576 32),(R (R Z7353 u75 75) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u51 (R u49 Z2590 49) 51),Z3735⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z6570 u99 99),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1900,(R (R Z7472 u77 77) u105 105),Z1900,Z1900⟩,(R u113 (R u89 Z2928 89) 113),Z4773⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6845,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u10 Z2145 10),(R Z7648 u119 119),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3175,Z5116⟩,⟨⟨(R u89 Z1340 89),(R Z7060 u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2363 48),(R Z7814 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3433,Z5308⟩⟩,⟨⟨⟨Z377,Z6162,Z377,Z377⟩,⟨(R u32 Z1629 32),(R Z7372 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2724 113),Z3823⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6646 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1960,Z7528,Z1960,Z1960⟩,Z2989,Z4863⟩,⟨⟨Z1142,(R (R Z6865 u105 105) u119 119),Z1142,Z1142⟩,⟨Z2205,(R Z7733 u99 99),Z2205,Z2205⟩,Z3234,Z5163⟩,⟨⟨(R u32 Z1431 32),(R Z7109 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2406 48),Z3495,Z5591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5636,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1446 96),(R Z7133 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2433 112),Z3517⟩,⟨⟨Z404,(R Z6274 u75 75),Z404,Z404⟩,⟨(R u32 Z1642 32),(R (R (R Z7379 u75 75) u105 105) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2748,Z3829⟩,⟨⟨Z883,(R Z6698 u119 119),Z883,Z883⟩,⟨Z1974,(R Z7536 u99 99),Z1974,Z1974⟩,Z2997,Z4889⟩,⟨⟨Z1147,(R Z6892 u99 99),Z1147,Z1147⟩,⟨(R (R (R Z2239 u75 75) u99 99) u105 105),(R Z7739 u99 99),(R (R (R Z2239 u75 75) u99 99) u105 105),(R (R (R Z2239 u75 75) u99 99) u105 105)⟩,Z3260,Z5184⟩⟩,⟨⟨⟨Z161,Z5748,Z161,Z161⟩,⟨Z1501,(R (R Z7293 u75 75) u77 77),Z1501,Z1501⟩,(R u112 Z2474 112),Z3620⟩,⟨⟨Z531,(R Z6346 u77 77),Z531,Z531⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7415 u77 77),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2777,Z3869⟩,⟨⟨Z989,(R Z6777 u75 75),Z989,Z989⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z7593 u119 119),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,(R Z3049 u115 115),Z5056⟩,⟨⟨(R u32 Z1209 32),(R Z6967 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2295,Z7766,Z2295,Z2295⟩,Z3323,Z5240⟩⟩,⟨⟨⟨Z289,Z5958,Z289,Z289⟩,⟨(R u96 Z1546 96),(R (R Z7323 u75 75) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u116 (R u113 Z2552 113) 116),Z3677⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6454,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1844 u52 52),(R (R Z7456 u77 77) u99 99),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2807,Z4751⟩,⟨⟨Z1044,Z6803,Z1044,Z1044⟩,⟨(R u112 Z2070 112),(R Z7615 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3131 u53 53) u57 57),Z5072⟩,⟨⟨(R u89 (R u73 Z1290 73) 89),(R Z7017 u105 105),(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7791 u99 99) u119 119),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3393,Z5286⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z6076 u105 105),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1600 96),(R Z7359 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u116 Z2671 116),Z3759⟩,⟨⟨Z739,(R (R Z6587 u99 99) u119 119),Z739,Z739⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7487 u77 77),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2959,Z4804⟩,⟨⟨Z1105,(R Z6851 u99 99),Z1105,Z1105⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7655 u99 99),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3182,Z5139⟩,⟨⟨(R u89 Z1388 89),(R Z7068 u77 77),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2378 112),(R (R Z7827 u105 105) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3447,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5687,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1456 96),(R Z7140 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2437 112),Z3528⟩,⟨⟨(R u10 Z475 10),(R Z6294 u77 77),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1646 96),(R Z7389 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2757 u50 50) u53 53),Z3842⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6738,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1989,(R Z7542 u119 119),Z1989,Z1989⟩,(R u51 Z3017 51),Z4897⟩,⟨⟨Z1164,(R Z6922 u75 75),Z1164,Z1164⟩,⟨(R u48 Z2247 48),(R Z7744 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5197⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5838,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u89 Z1510 89),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2480 112),Z3639⟩,⟨⟨(R u10 Z567 10),(R Z6386 u119 119),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1770,(R Z7422 u77 77),Z1770,Z1770⟩,Z2781,Z3874⟩,⟨⟨Z1016,(R Z6783 u77 77),Z1016,Z1016⟩,⟨(R u48 Z2035 48),(R Z7597 u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3077 u52 52),Z5060⟩,⟨⟨(R u32 Z1221 32),(R Z6992 u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2305,(R Z7773 u99 99),Z2305,Z2305⟩,Z3328,Z5258⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5994 u99 99),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1557 96),(R Z7330 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2556 113),Z3699⟩,⟨⟨(R u10 Z677 10),(R Z6478 u119 119),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u116 Z1860 116),(R (R Z7460 u77 77) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2844,Z4757⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6820 u99 99),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7626,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3146,Z5093⟩,⟨⟨(R u89 (R u73 Z1299 73) 89),(R Z7032 u119 119),(R u89 (R u73 Z1299 73) 89),(R u89 (R u73 Z1299 73) 89)⟩,⟨(R u48 Z2349 48),(R Z7795 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3399,Z5292⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6114,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1604 96),(R (R (R Z7363 u75 75) u99 99) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u116 (R Z2675 u115 115) 116),Z3763⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z6598 u99 99),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1931,(R Z7497 u119 119),Z1931,Z1931⟩,Z2978,Z4821⟩,⟨⟨Z1127,(R Z6855 u99 99),Z1127,Z1127⟩,⟨(R Z2188 u74 74),(R Z7659 u99 99),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3206,Z5143⟩,⟨⟨(R u89 Z1399 89),(R Z7086 u99 99),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2388 112),(R Z7844 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3460,Z5476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5723,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1476,(R Z7144 u99 99),Z1476,Z1476⟩,(R u48 Z2461 48),Z3596⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z6314 u77 77) u99 99),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1655 96),(R (R Z7394 u75 75) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2768,Z3859⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6767 u75 75),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1993,(R Z7557 u119 119),Z1993,Z1993⟩,Z3029,Z4916⟩,⟨⟨Z1185,(R Z6927 u75 75),Z1185,Z1185⟩,⟨(R u48 Z2260 48),(R (R Z7750 u105 105) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5220⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5864,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1522 32),(R (R Z7305 u75 75) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2487 112),Z3656⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z6410,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u51 Z1782 51),(R (R Z7444 u77 77) u99 99),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u51 Z2792 51),Z3878⟩,⟨⟨(R u116 Z1022 116),(R Z6788 u77 77),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2047 48),(R Z7602 u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3101,Z5064⟩,⟨⟨(R u96 Z1241 96),(R (R Z7002 u99 99) u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2312,(R (R (R Z7778 u99 99) u105 105) u119 119),Z2312,Z2312⟩,Z3339,Z5262⟩⟩,⟨⟨⟨Z305,Z6018,Z305,Z305⟩,⟨(R u32 Z1573 32),(R (R Z7336 u75 75) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u51 (R u49 Z2587 49) 51),Z3706⟩,⟨⟨Z695,(R Z6542 u105 105),Z695,Z695⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7469 u77 77) u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2890 u119 119),Z4764⟩,⟨⟨Z1083,(R Z6841 u105 105),Z1083,Z1083⟩,⟨Z2139,(R Z7643 u99 99),Z2139,Z2139⟩,Z3157,Z5101⟩,⟨⟨(R u89 Z1335 89),(R Z7055 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2360 48),(R Z7800 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3420,Z5304⟩⟩,⟨⟨⟨Z354,Z6138,Z354,Z354⟩,⟨(R u96 Z1608 96),(R (R Z7368 u75 75) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2712 113),Z3814⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6626,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1954,Z7523,Z1954,Z1954⟩,Z2984,Z4854⟩,⟨⟨Z1133,Z6861,Z1133,Z1133⟩,⟨Z2200,(R Z7672 u105 105),Z2200,Z2200⟩,Z3211,Z5147⟩,⟨⟨(R u32 Z1425 32),(R Z7091 u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2403 48),Z3488,Z5508⟩⟩⟩,⟨⟨⟨⟨Z150,Z5743,Z150,Z150⟩,⟨(R Z1488 u25 25),(R Z7163 u119 119),(R Z1488 u25 25),(R Z1488 u25 25)⟩,(R u48 Z2468 48),Z3616⟩,⟨⟨Z519,(R Z6330 u77 77),Z519,Z519⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7404 u77 77) u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2773,Z3863⟩,⟨⟨Z967,(R (R Z6772 u75 75) u105 105),Z967,Z967⟩,⟨Z2007,(R Z7569 u99 99),Z2007,Z2007⟩,Z3037,Z4957⟩,⟨⟨(R Z1197 u119 119),Z6949,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u112 Z2274 112),Z7760,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3318,Z5231⟩⟩,⟨⟨⟨Z263,Z5879,Z263,Z263⟩,⟨(R u32 Z1532 32),(R (R Z7313 u75 75) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3666⟩,⟨⟨Z628,(R Z6422 u105 105),Z628,Z628⟩,⟨Z1818,(R Z7450 u77 77),Z1818,Z1818⟩,Z2797,Z3885⟩,⟨⟨Z1029,(R Z6797 u99 99),Z1029,Z1029⟩,⟨(R u112 Z2061 112),(R Z7608 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3115,Z5068⟩,⟨⟨(R u89 Z1281 89),(R Z7007 u99 99),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2319,(R (R Z7787 u99 99) u119 119),Z2319,Z2319⟩,Z3380,Z5266⟩⟩,⟨⟨⟨Z320,Z6054,Z320,Z320⟩,⟨(R u32 Z1578 32),(R Z7354 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u51 (R u49 Z2591 49) 51),Z3737⟩,⟨⟨Z735,(R (R Z6574 u99 99) u105 105),Z735,Z735⟩,⟨Z1905,(R (R Z7479 u77 77) u119 119),Z1905,Z1905⟩,(R u113 Z2930 113),Z4779⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6846,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u10 Z2146 10),Z7649,(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3176,Z5122⟩,⟨⟨(R u89 Z1342 89),(R (R Z7061 u75 75) u105 105),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2364 48),(R (R Z7823 u105 105) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434,Z5309⟩⟩,⟨⟨⟨Z378,Z6166,Z378,Z378⟩,⟨(R u32 Z1632 32),(R (R Z7373 u75 75) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u113 Z2725 113),Z3824⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6650 u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1967,(R Z7531 u99 99),Z1967,Z1967⟩,Z2990,Z4871⟩,⟨⟨Z1143,(R Z6866 u105 105),Z1143,Z1143⟩,⟨Z2209,(R (R Z7734 u99 99) u105 105),Z2209,Z2209⟩,Z3235,Z5167⟩,⟨⟨(R u32 Z1432 32),(R Z7128 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2407 48),Z3496,Z5601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z5638,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1450 96),Z7134,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2434 112),Z3521⟩,⟨⟨Z405,(R (R Z6278 u75 75) u119 119),Z405,Z405⟩,⟨(R u96 Z1643 96),(R (R Z7380 u75 75) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2749,Z3830⟩,⟨⟨Z894,Z6710,Z894,Z894⟩,⟨Z1976,(R Z7537 u99 99),Z1976,Z1976⟩,Z2999,Z4892⟩,⟨⟨Z1148,(R Z6894 u105 105),Z1148,Z1148⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z7740 u99 99),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,(R Z3261 u119 119),Z5185⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5809,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u89 Z1503 89),(R (R Z7297 u75 75) u77 77),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2476 112),Z3632⟩,⟨⟨(R Z533 u9 9),Z6354,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7416 u77 77) u105 105),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2778,Z3871⟩,⟨⟨Z992,(R Z6778 u75 75),Z992,Z992⟩,⟨(R Z2027 u119 119),Z7594,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z3051 u115 115),Z5057⟩,⟨⟨(R u32 Z1215 32),Z6970,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2300,(R (R Z7769 u99 99) u105 105),Z2300,Z2300⟩,Z3325,Z5242⟩⟩,⟨⟨⟨Z293,(R Z5970 u77 77),Z293,Z293⟩,⟨(R u96 Z1547 96),(R (R Z7325 u75 75) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2553 113),Z3679⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6458 u99 99),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u116 Z1856 116),(R (R (R Z7457 u77 77) u99 99) u119 119),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2811 u53 53),Z4753⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6809 u99 99),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2084,(R Z7616 u105 105),Z2084,Z2084⟩,Z3132,Z5077⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R (R Z7018 u105 105) u119 119),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R Z2345 u77 77),(R (R Z7792 u99 99) u119 119),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3394,Z5287⟩⟩,⟨⟨⟨Z336,Z6094,Z336,Z336⟩,⟨(R u96 Z1601 96),(R Z7360 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u116 Z2672 116),Z3760⟩,⟨⟨Z740,(R (R Z6588 u99 99) u119 119),Z740,Z740⟩,⟨Z1924,(R Z7488 u77 77),Z1924,Z1924⟩,(R (R Z2967 u50 50) u57 57),Z4808⟩,⟨⟨Z1114,(R (R Z6852 u99 99) u119 119),Z1114,Z1114⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7656 u99 99) u119 119),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3184,Z5140⟩,⟨⟨(R u89 Z1390 89),(R Z7072 u77 77),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2385 112),(R (R Z7828 u105 105) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3451,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5693,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1457 96),(R (R Z7141 u99 99) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2456 48),Z3534⟩,⟨⟨(R u10 Z478 10),(R Z6298 u77 77),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1649 96),(R Z7390 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2759 u50 50) u53 53),Z3847⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6764 u75 75) u77 77),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1990,Z7543,Z1990,Z1990⟩,(R u51 Z3019 51),Z4903⟩,⟨⟨Z1167,(R (R Z6923 u75 75) u99 99),Z1167,Z1167⟩,⟨(R u48 Z2249 48),Z7745,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5203⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5842,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1516 u77 77),(R (R Z7302 u75 75) u77 77),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u112 Z2481 112),Z3641⟩,⟨⟨(R u10 Z568 10),Z6390,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u51 Z1771 51),(R Z7424 u77 77),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z2783,Z3875⟩,⟨⟨Z1017,(R (R Z6784 u77 77) u99 99),Z1017,Z1017⟩,⟨(R u48 Z2039 48),(R (R Z7598 u99 99) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3078 u52 52),Z5061⟩,⟨⟨(R u96 Z1229 96),(R Z6994 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2306,(R Z7774 u99 99),Z2306,Z2306⟩,Z3333,Z5259⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5998,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1558 96),(R Z7331 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2557 113),Z3701⟩,⟨⟨(R u10 Z678 10),Z6486,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1866 u99 99),(R (R Z7461 u77 77) u105 105),(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2864,Z4759⟩,⟨⟨Z1070,(R Z6822 u105 105),Z1070,Z1070⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7627 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3154,Z5095⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R Z7033 u119 119),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2350 48),(R Z7796 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3412,Z5293⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6118,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1605 96),(R (R Z7365 u75 75) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u116 (R Z2676 u115 115) 116),Z3764⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z6602 u105 105),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1934,Z7502,Z1934,Z1934⟩,Z2979,Z4827⟩,⟨⟨Z1128,(R Z6856 u105 105),Z1128,Z1128⟩,⟨Z2189,(R Z7660 u105 105),Z2189,Z2189⟩,Z3207,Z5144⟩,⟨⟨(R u89 Z1401 89),Z7087,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2389 112),(R Z7850 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3462,Z5479⟩⟩⟩,⟨⟨⟨⟨Z141,Z5724,Z141,Z141⟩,⟨Z1480,Z7149,Z1480,Z1480⟩,(R u48 Z2462 48),Z3613⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R Z6318 u77 77),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1658 96),(R Z7398 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2769,Z3860⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6769 u75 75),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1996,Z7558,Z1996,Z1996⟩,Z3031,Z4926⟩,⟨⟨Z1186,(R (R Z6937 u77 77) u99 99),Z1186,Z1186⟩,⟨(R u48 Z2261 48),(R Z7751 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5221⟩⟩,⟨⟨⟨Z247,Z5868,Z247,Z247⟩,⟨(R u32 Z1523 32),(R Z7310 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2507 113),Z3658⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z6414 u99 99),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1783,(R Z7445 u77 77),Z1783,Z1783⟩,(R u51 Z2793 51),Z3879⟩,⟨⟨(R u116 Z1024 116),(R (R Z6789 u77 77) u119 119),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2048 48),(R Z7603 u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3105,Z5065⟩,⟨⟨(R u96 Z1242 96),(R Z7004 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2313,(R (R Z7779 u99 99) u105 105),Z2313,Z2313⟩,Z3352,Z5263⟩⟩,⟨⟨⟨Z308,Z6022,Z308,Z308⟩,⟨(R u32 Z1574 32),(R Z7338 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u51 (R u49 Z2588 49) 51),Z3721⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R Z6554 u119 119),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7470 u77 77) u105 105) u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u113 Z2921 113),Z4766⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6843,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2141,Z7644,Z2141,Z2141⟩,Z3158,Z5104⟩,⟨⟨(R u89 Z1337 89),(R Z7058 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2361 48),(R Z7812 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3424,Z5305⟩⟩,⟨⟨⟨Z357,(R Z6142 u105 105),Z357,Z357⟩,⟨(R u32 Z1627 32),(R (R Z7369 u75 75) u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2713 113),Z3816⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6638 u105 105) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1956,(R Z7524 u105 105),Z1956,Z1956⟩,Z2985,Z4857⟩,⟨⟨Z1138,Z6862,Z1138,Z1138⟩,⟨Z2203,(R Z7683 u119 119),Z2203,Z2203⟩,Z3222,Z5152⟩,⟨⟨(R u32 Z1426 32),(R Z7098 u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2404 48),Z3491,Z5560⟩⟩⟩,⟨⟨⟨⟨Z158,Z5744,Z158,Z158⟩,⟨(R Z1489 u25 25),Z7164,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u48 Z2471 48),Z3617⟩,⟨⟨Z521,(R (R Z6334 u77 77) u119 119),Z521,Z521⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7407 u77 77) u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2774,Z3864⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6774 u75 75),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2018,(R Z7574 u119 119),Z2018,Z2018⟩,Z3044,Z4961⟩,⟨⟨(R Z1198 u119 119),(R Z6950 u99 99),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2279 112),(R Z7763 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3319,Z5233⟩⟩,⟨⟨⟨Z267,(R Z5895 u77 77),Z267,Z267⟩,⟨(R u32 Z1533 32),(R (R Z7316 u75 75) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R u113 Z2549 113) 116),Z3668⟩,⟨⟨Z634,(R Z6434 u119 119),Z634,Z634⟩,⟨Z1819,(R Z7452 u77 77),Z1819,Z1819⟩,(R u51 Z2804 51),Z3886⟩,⟨⟨(R u116 Z1031 116),Z6798,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2064 112),Z7610,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3121,Z5069⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R Z7008 u99 99),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨Z2329,(R Z7788 u99 99),Z2329,Z2329⟩,Z3384,Z5267⟩⟩,⟨⟨⟨(R Z321 u5 5),(R Z6066 u99 99),(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u32 Z1580 32),(R (R Z7355 u75 75) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u116 Z2668 116),Z3741⟩,⟨⟨Z736,(R Z6582 u99 99),Z736,Z736⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7483 u77 77) u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 (R u89 Z2934 89) 113),Z4782⟩,⟨⟨Z1095,Z6847,Z1095,Z1095⟩,⟨(R u10 Z2156 10),Z7650,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3179,Z5127⟩,⟨⟨(R Z1359 u74 74),(R Z7063 u75 75),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2375 112),(R Z7824 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3436,Z5312⟩⟩,⟨⟨⟨Z379,(R Z6254 u75 75),Z379,Z379⟩,⟨(R u32 Z1633 32),(R Z7374 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u113 Z2726 113),Z3825⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6686,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1969,(R (R Z7532 u99 99) u105 105),Z1969,Z1969⟩,Z2991,Z4874⟩,⟨⟨Z1144,(R Z6868 u105 105),Z1144,Z1144⟩,⟨Z2214,(R Z7736 u99 99),Z2214,Z2214⟩,Z3236,Z5173⟩,⟨⟨(R u96 Z1440 96),Z7129,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2411 48),Z3510,Z5603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21113 ok21113)
