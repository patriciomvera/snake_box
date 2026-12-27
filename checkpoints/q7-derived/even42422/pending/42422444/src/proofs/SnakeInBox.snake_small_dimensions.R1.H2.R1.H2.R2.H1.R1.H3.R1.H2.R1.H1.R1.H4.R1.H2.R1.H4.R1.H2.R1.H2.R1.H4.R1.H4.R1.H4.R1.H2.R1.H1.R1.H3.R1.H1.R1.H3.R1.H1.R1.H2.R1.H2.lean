import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s20219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1044926383820439590) (lf 57349) (lf 57349)) (node (lf 64325524299813) (lf 747680004066017302) (lf 64325524299813) (lf 64325524299813)) (lf 1941739) (lf 756694357259911184)) (node (node (lf 918820095555354756) (lf 8559964864919107715080) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 12685107357) (lf 107756703334426) (lf 12685107357) (lf 12685107357)) (lf 139654621749430) (lf 1134999476013858856)) (node (node (lf 84628054252200188107210772) (lf 8559955861018387841038) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 99135754527527676485877768) (lf 130849669234724) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 3440913) (lf 139648916504662)) (node (node (lf 1044936280432255142) (lf 1044913186661007374) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12618104422856315822102) (lf 1044943972181000242) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3227975) (lf 74769206878216))) (node (node (node (lf 10000343173) (lf 129753177489458) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 9076545764274534137878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1957999) (lf 783715955561054232)) (node (node (lf 113810124972175) (lf 747672308289945608) (lf 113810124972175) (lf 113810124972175)) (node (lf 8523341871) (lf 108859436351514) (lf 8523341871) (lf 8523341871)) (lf 17114833083) (lf 927837191689322542)) (node (node (lf 86440483642843358226989070) (lf 675618017215954958) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 181424519471114) (lf 8781532975879558823974) (lf 181424519471114) (lf 181424519471114)) (lf 3359007) (lf 6420178585559972954128)) (node (node (lf 26941189349391) (lf 81371645296660) (lf 26941189349391) (lf 26941189349391)) (node (lf 8389369933) (lf 130849669234738) (lf 8389369933) (lf 8389369933)) (lf 3359063) (lf 78068681285646))) (node (node (node (lf 22541666230281) (lf 127554154299496) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825541145) (lf 882787998121885718) (lf 3825541145) (lf 3825541145)) (lf 111225898279995991999184944) (lf 900809546141335580)) (node (node (lf 11879456905) (lf 891787497708077064) (lf 11879456905) (lf 11879456905)) (node (lf 1564857) (lf 3355787300) (lf 1564857) (lf 1564857)) (lf 1153061708850118846) (lf 918834390481076278)) (node (node (lf 1319057) (lf 7305658328797149446158) (lf 1319057) (lf 1319057)) (node (lf 131405666967695) (lf 127550328553514) (lf 131405666967695) (lf 131405666967695)) (lf 3424553) (lf 756688306053644312)) (node (node (lf 1071961176664227982) (lf 1071938082556952596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 106390194915959185433296928) (lf 8781695123058330501190) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309935) (lf 88520618754068))) (node (node (node (lf 1812062219) (lf 639585921662042120) (lf 1812062219) (lf 1812062219)) (node (lf 34638576050203) (lf 107756703219738) (lf 34638576050203) (lf 34638576050203)) (lf 958515) (lf 89620801568798)) (node (node (lf 47832447000599) (lf 1044909887320571912) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907840344261) (lf 1044942872669356068) (lf 125907840344261) (lf 125907840344261)) (lf 3318163) (lf 1080973872671359048)) (node (node (lf 100067236438178) (lf 78073110609934) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027448465) (lf 7785234474) (lf 14027448465) (lf 14027448465)) (lf 3506491) (lf 7600842270470639566876)) (node (node (lf 11879686289) (lf 8781541973183208931348) (lf 11879686289) (lf 11879686289)) (node (lf 62129453998121) (lf 8781713156148537688168) (lf 62129453998121) (lf 62129453998121)) (lf 3506553) (lf 91262015537185)))) (node (node (node (node (lf 1138821) (lf 3355787297) (lf 1138821) (lf 1138821)) (node (lf 12349513876) (lf 891795194289356822) (lf 12349513876) (lf 12349513876)) (lf 68727060930605) (lf 819744752043212816)) (node (node (lf 918828892453732484) (lf 74770146344968) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992669) (lf 129749620244506) (lf 12684992669) (lf 12684992669)) (lf 113643749955258445950812216) (lf 900814494413422636)) (node (node (lf 119307280507029) (lf 9076464695083194810382) (lf 119307280507029) (lf 119307280507029)) (node (lf 128107132035271) (lf 882796790993469478) (lf 128107132035271) (lf 128107132035271)) (lf 3277077) (lf 1144050655733727352)) (node (node (lf 32438747504683) (lf 9076861011850404134926) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973401673) (lf 1107994367903711282) (lf 5973401673) (lf 5973401673)) (lf 3457353) (lf 88519813185544))) (node (node (node (lf 13221666949) (lf 141303753916466) (lf 13221666949) (lf 13221666949)) (node (lf 855785096552431766) (lf 1071939182068580374) (lf 855785096552431766) (lf 855785096552431766)) (lf 69826438094895) (lf 900809545872900120)) (node (node (lf 927837190414786698) (lf 8560036922513145774088) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819325087) (lf 127551134302234) (lf 12819325087) (lf 12819325087)) (lf 139654890078394) (lf 1135002774548742190)) (node (node (lf 855771900802154638) (lf 1062927584632979470) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 130306155323589) (lf 891803993469665318) (lf 130306155323589) (lf 130306155323589)) (lf 3178789) (lf 5829873772398985314328)) (node (node (lf 61026049810471) (lf 882786895388770324) (lf 61026049810471) (lf 61026049810471)) (node (lf 8523604055) (lf 891820486144081988) (lf 8523604055) (lf 8523604055)) (lf 3408225) (lf 891790796242821134))) (node (node (node (lf 79790579942186610048679940) (lf 141303753916532) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416639145) (lf 891795197376643094) (lf 12416639145) (lf 12416639145)) (lf 132507192107241) (lf 1116982328255512604)) (node (node (lf 1220629) (lf 1071931485487251464) (lf 1220629) (lf 1220629)) (node (lf 1548465) (lf 127550328487972) (lf 1548465) (lf 1548465)) (lf 1056881) (lf 1116992774085738550)) (node (node (lf 1315075283132653572) (lf 747675611254013966) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 130855844044942) (lf 135247849472042) (lf 130855844044942) (lf 130855844044942)) (lf 3195179) (lf 7600878297068635340824)) (node (node (lf 7583703087) (lf 891794094777843732) (lf 7583703087) (lf 7583703087)) (node (lf 140751985574048) (lf 1071965570750857286) (lf 140751985574048) (lf 140751985574048)) (lf 3441009) (lf 1107967979624341526))) (node (node (node (lf 5033385995) (lf 666607514997129224) (lf 5033385995) (lf 5033385995)) (node (lf 11584834534455803985946) (lf 7784923162) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8389566517) (lf 1144003926154002462)) (node (node (lf 10256777044238889312262) (lf 1044909888126124040) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1468216364308684806) (lf 1044943972181000228) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 3482023) (lf 112161125482572)) (node (node (lf 22542605918217) (lf 8781532962685419290638) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948553) (lf 1108013059601661994) (lf 16174948553) (lf 16174948553)) (lf 3440961) (lf 927828390428917790)) (node (node (lf 16174686353) (lf 1107966880113049620) (lf 16174686353) (lf 16174686353)) (lf 136905372803301) (lf 3391869) (lf 10804936740)))) (node (node (node (node (lf 1089541) (lf 107762944606250) (lf 1089541) (lf 1089541)) (node (lf 65424767508519) (lf 82471157006358) (lf 65424767508519) (lf 65424767508519)) (lf 130307900154029) (lf 89619862044688)) (node (node (lf 43433863553039) (lf 74770146426888) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341815) (lf 891820483057057818) (lf 4228341815) (lf 4228341815)) (lf 136905775456441) (lf 1080958479508570156)) (node (node (lf 7969822190145161560200) (lf 675618012249899022) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 114912455598217) (lf 891803990382493734) (lf 114912455598217) (lf 114912455598217)) (lf 3375385) (lf 6346364587667236257808)) (node (node (lf 1417261) (lf 675621310382129172) (lf 1417261) (lf 1417261)) (node (lf 5973286937) (lf 7785234482) (lf 5973286937) (lf 5973286937)) (lf 3195211) (lf 1044909887320236040))) (node (node (node (lf 4764803079) (lf 1071965573770756166) (lf 4764803079) (lf 4764803079)) (node (lf 1107989974220062870) (lf 891795194289471510) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 140203773255855) (lf 1116982327987077144)) (node (node (lf 10035389090458612408334) (lf 74770146476040) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12819226783) (lf 135247850012698) (lf 12819226783) (lf 12819226783)) (lf 140754468831420) (lf 900818892459933748)) (node (node (lf 1318945) (lf 78068681310222) (lf 1318945) (lf 1318945)) (node (lf 129756332400836) (lf 9076843010646034153510) (lf 129756332400836) (lf 129756332400836)) (lf 3309861) (lf 6641539518842936737816)) (node (node (lf 91277957943850287122137102) (lf 747678905359712276) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8523603999) (lf 1044942873474957380) (lf 8523603999) (lf 8523603999)) (lf 3178857) (lf 1062927584633036814))) (node (node (node (lf 92919001391241) (lf 6124958618387998687240) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416622745) (lf 82471157317654) (lf 12416622745) (lf 12416622745)) (lf 132507057856721) (lf 774708756708950046)) (node (node (lf 1243022086067363844) (lf 882780298721918984) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1450145) (lf 108856349179940) (lf 1450145) (lf 1450145)) (lf 2105585) (lf 927843788759089210)) (node (node (lf 30239724216359) (lf 1071934784022069262) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965263) (lf 107759924707370) (lf 7583965263) (lf 7583965263)) (lf 3326251) (lf 6420178592157042720796)) (node (node (lf 3288670225) (lf 1071938082557018132) (lf 3288670225) (lf 3288670225)) (node (lf 15705342114) (lf 127551134302282) (lf 15705342114) (lf 15705342114)) (lf 3391859) (lf 8657453082))) (node (node (node (lf 11611021451) (lf 8559955857719852957704) (lf 11611021451) (lf 11611021451)) (node (lf 4094124077) (lf 1107976775717404698) (lf 4094124077) (lf 4094124077)) (lf 69827109511223) (lf 819747502097350696)) (node (node (lf 10604445847) (lf 1071931485890396168) (lf 10604445847) (lf 10604445847)) (node (lf 13826064583) (lf 127550328750116) (lf 13826064583) (lf 13826064583)) (lf 3211529) (lf 113260637110350)) (node (node (lf 57727112224777) (lf 8781541969884674048014) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777861) (lf 891820483057057842) (lf 1777861) (lf 1777861)) (lf 3547567) (lf 9150666016837537234984)) (node (node (lf 3959873587) (lf 9076870022348193775636) (lf 3959873587) (lf 3959873587)) (lf 136905372803241) (lf 3408255) (lf 130852689133604)))) (node (node (node (node (lf 2483200005) (lf 130852689133610) (lf 2483200005) (lf 2483200005)) (node (lf 30239992635415) (lf 747680006481952790) (lf 30239992635415) (lf 30239992635415)) (lf 132507057627309) (lf 1144003925214478352)) (node (node (lf 81605370723245044522893318) (lf 1044909887320260616) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4228309039) (lf 107759924707354) (lf 4228309039) (lf 4228309039)) (lf 1153058410315055288) (lf 810743601377476654)) (node (node (lf 85837127663781805736280084) (lf 675618014397382670) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7969930299079227113608) (lf 1071947978161668134) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3277083) (lf 684626313969074192)) (node (node (lf 11068532865974057410602) (lf 7305586274501646270484) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1777817) (lf 127551134302258) (lf 1777817) (lf 1777817)) (lf 3342667) (lf 88520215707662))) (node (node (node (lf 2617434119) (lf 127554154201162) (lf 2617434119) (lf 2617434119)) (node (lf 3825655833) (lf 82471157121046) (lf 3825655833) (lf 3825655833)) (lf 1144046262788145326) (lf 756694358065217564)) (node (node (lf 11879456911) (lf 1044909887320309768) (lf 11879456911) (lf 11879456911)) (node (lf 466977) (lf 1044926379994693668) (lf 466977) (lf 466977)) (lf 115457138711701987074490430) (lf 1116991674574110772)) (node (node (lf 270353) (lf 78073110495246) (lf 270353) (lf 270353)) (node (lf 43435743043599) (lf 1107976775718043686) (lf 43435743043599) (lf 43435743043599)) (lf 3227943) (lf 8855148807692109463576)) (node (node (lf 855780697969049742) (lf 882786895388819476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 761945) (lf 1107993268392460356) (lf 761945) (lf 761945)) (lf 3244397) (lf 1107974028549603342))) (node (node (node (lf 900803498022609028) (lf 639585918843469832) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16711622809) (lf 9076870023447705403414) (lf 16711622809) (lf 16711622809)) (lf 9445818464107209818288) (lf 837759151492251678)) (node (node (lf 810733705035423876) (lf 8707754990291166740488) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1459208065542299652) (lf 130849266090020) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 3252619) (lf 1135009371618508858)) (node (node (lf 1324087980348203014) (lf 78070292037646) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 7583965201) (lf 108859436351530) (lf 7583965201) (lf 7583965201)) (lf 3309875) (lf 8855148809891132719132)) (node (node (lf 11879702697) (lf 8560172037099036901396) (lf 11879702697) (lf 11879702697)) (node (lf 129757943210180) (lf 1108015258624950346) (lf 129757943210180) (lf 129757943210180)) (lf 3408249) (lf 10805133338))) (node (node (node (lf 11611119761) (lf 675614714251886600) (lf 11611119761) (lf 11611119761)) (node (lf 8389107757) (lf 127550328487962) (lf 8389107757) (lf 8389107757)) (lf 7986667575) (lf 927833893154439208)) (node (node (lf 13745439023113) (lf 666610812995141646) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259987013) (lf 127551134302244) (lf 57729259987013) (lf 57729259987013)) (lf 3244303) (lf 1144027565989544014)) (node (node (lf 97318121824393) (lf 1062927584633372686) (lf 97318121824393) (lf 97318121824393)) (node (lf 14497120404) (lf 1071964470836232242) (lf 14497120404) (lf 14497120404)) (lf 3293509) (lf 9298086850338686091310)) (node (node (lf 64325524299827) (lf 1044917583901573142) (lf 64325524299827) (lf 64325524299827)) (lf 1080992018976014504) (lf 3539327) (lf 882796797234806822))))) (node (node (node (node (node (lf 90117) (lf 1062940778772611105) (lf 90117) (lf 90117)) (node (lf 64324987297813) (lf 82466190950422) (lf 64324987297813) (lf 64324987297813)) (lf 1958123) (lf 774708755769425936)) (node (node (lf 918828891648376964) (lf 8781325793804024987656) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 12685058221) (lf 108856349179930) (lf 12685058221) (lf 12685058221)) (lf 16645021878) (lf 1144006675268616232)) (node (node (lf 84628054252200188107210760) (lf 8707529813608332689422) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 119310502125765) (lf 1108016358136594468) (lf 119310502125765) (lf 119310502125765)) (lf 3457297) (lf 1117024659922944112)) (node (node (lf 1044931881915957384) (lf 9076842997451894620174) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12618104419557713690646) (lf 1062958370958917682) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3293511) (lf 88519813136392))) (node (node (node (lf 13221568645) (lf 130852689133618) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669463) (lf 82466727870486) (lf 135802102669463) (lf 135802102669463)) (lf 69826572574799) (lf 810737553325326360)) (node (node (lf 113811198828687) (lf 7231871349203642138632) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341855) (lf 7785234458) (lf 8523341855) (lf 8523341855)) (lf 2072763) (lf 95668451065902)) (node (node (lf 86441664369572614550798358) (lf 9076473702282449567758) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 181424653688842) (lf 882796794214907942) (lf 181424653688842) (lf 181424653688842)) (lf 3440927) (lf 6641539514444890226704)) (node (node (lf 26941189316623) (lf 747678904554389524) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241755165) (lf 1108016358136594482) (lf 6241755165) (lf 6241755165)) (lf 3424599) (lf 88520215904270))) (node (node (node (lf 40133852274697) (lf 1108013059601661985) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639529) (lf 9076680872263355498518) (lf 8120639529) (lf 8120639529)) (lf 111225898279995991998988336) (lf 918823944650850332)) (node (node (lf 14026940553) (lf 74771757154312) (lf 14026940553) (lf 14026940553)) (node (lf 1564849) (lf 107756703268900) (lf 1564849) (lf 1564849)) (lf 1056895) (lf 927841589735833654)) (node (node (lf 1368227) (lf 747675608435441678) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 129749620244522) (lf 131405532684431) (lf 131405532684431)) (lf 3506473) (lf 8855193843688383250456)) (node (node (lf 1450033) (lf 81371645427732) (lf 1450033) (lf 1450033)) (node (lf 1777873) (lf 1044943972986585158) (lf 1777873) (lf 1777873)) (lf 3342703) (lf 88520752775190))) (node (node (node (lf 2885804043) (lf 9076437670186895654920) (lf 2885804043) (lf 2885804043)) (node (lf 32439015923739) (lf 108856349065242) (lf 32439015923739) (lf 32439015923739)) (lf 974899) (lf 1080953531370700830)) (node (node (lf 30238650327047) (lf 1062924286098489352) (lf 30238650327047) (lf 30238650327047)) (node (lf 1026932878649892996) (lf 107759924707364) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 3326211) (lf 1117002669690388552)) (node (node (lf 1384489) (lf 1107963581577969678) (lf 1384489) (lf 1384489)) (node (lf 14027432137) (lf 135247849668650) (lf 14027432137) (lf 14027432137)) (lf 3350935) (lf 6715371534432717832222)) (node (node (lf 16174686381) (lf 891794097865015316) (lf 16174686381) (lf 16174686381)) (node (lf 66527500509225) (lf 1062977063193772136) (lf 66527500509225) (lf 66527500509225)) (lf 3539321) (lf 91270269943844)))) (node (node (node (node (lf 1335429) (lf 10804936746) (lf 1335429) (lf 1335429)) (node (lf 12617949332) (lf 82468338434070) (lf 12617949332) (lf 12617949332)) (lf 62129722466349) (lf 837759150552727568)) (node (node (lf 1171471) (lf 1044909887320178696) (lf 1171471) (lf 1171471)) (node (lf 16980091053) (lf 130849266090010) (lf 16980091053) (lf 16980091053)) (lf 113643749955258445145505848) (lf 918828892922937388)) (node (node (lf 119309428007063) (lf 675618011176157198) (lf 119309428007063) (lf 119309428007063)) (node (lf 128107668906183) (lf 891803990382428198) (lf 128107668906183) (lf 128107668906183)) (lf 3293461) (lf 1144052854756982908)) (node (node (lf 1342097980676988938) (lf 1071934784425279502) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 8120901719) (lf 127550328750130) (lf 8120901719) (lf 8120901719)) (lf 3490121) (lf 88519813251080))) (node (node (node (lf 1006706695) (lf 891820489163980868) (lf 1006706695) (lf 1006706695)) (node (lf 1107989974287311014) (lf 82471157055510) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1648379043718479918) (lf 927831143637172248)) (node (node (lf 927837191354318991) (lf 8781397851398063046664) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819292335) (lf 1071986461069115418) (lf 12819292335) (lf 12819292335)) (lf 14020102025498824900668) (lf 1144009973803499566)) (node (node (lf 87971601760398) (lf 78073110413326) (lf 87971601760398) (lf 87971601760398)) (node (lf 14027432133) (lf 9076689888258703278118) (lf 14027432133) (lf 14027432133)) (lf 3195173) (lf 6198817661073102192664)) (node (node (lf 61027123585067) (lf 891794094777729044) (lf 61027123585067) (lf 61027123585067)) (node (lf 6376054815) (lf 1071964470836281412) (lf 6376054815) (lf 6376054815)) (lf 3440993) (lf 891801246435426318))) (node (node (node (lf 79791760605864921497911300) (lf 5460875831733246869512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416639129) (lf 9076689879462610255894) (lf 12416639129) (lf 12416639129)) (lf 132507192107217) (lf 1134996726765027356)) (node (node (lf 29139004497941) (lf 74774575726600) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548449) (lf 7784972324) (lf 1548449) (lf 1548449)) (lf 2105599) (lf 1135007172595253302)) (node (node (lf 1315079681179164676) (lf 78068681359374) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 130855776862350) (lf 107757106135082) (lf 130855776862350) (lf 130855776862350)) (lf 3244331) (lf 927825091894034456)) (node (node (lf 3288703017) (lf 81368826920980) (lf 3288703017) (lf 3288703017)) (node (lf 1925349) (lf 9076870049835984470086) (lf 1925349) (lf 1925349)) (lf 3457393) (lf 2416189466))) (node (node (node (lf 5033517067) (lf 7231790284410349322248) (lf 5033517067) (lf 5033517067)) (node (lf 12752224443) (lf 135247849357338) (lf 12752224443) (lf 12752224443)) (lf 68727597867061) (lf 774711505823563816)) (node (node (lf 10256777044239291965446) (lf 9076842994153359736840) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1468220762355195910) (lf 1062958370958917668) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 3514795) (lf 1080976071694614604)) (node (node (lf 57727112241189) (lf 882783600075374606) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399313) (lf 129750157590570) (lf 14027399313) (lf 14027399313)) (lf 3473729) (lf 7600842277067709333544)) (node (node (lf 32439284441139) (lf 1044916485195890708) (lf 32439284441139) (lf 32439284441139)) (lf 132506789388457) (lf 3416479) (lf 107762944606244)))) (node (node (node (node (lf 1409359877) (lf 108862456250410) (lf 1409359877) (lf 1409359877)) (node (lf 34638307680295) (lf 1107967979624366102) (lf 34638307680295) (lf 34638307680295)) (lf 139104396091621) (lf 1080953530431176720)) (node (node (lf 43433863667727) (lf 882780298319003656) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341807) (lf 1044942872669356058) (lf 4228341807) (lf 4228341807)) (lf 136905775325369) (lf 1116987276527599660)) (node (node (lf 32437673631771) (lf 675618012786769934) (lf 32437673631771) (lf 32437673631771)) (node (lf 128106595131529) (lf 91264431570982) (lf 128106595131529) (lf 128106595131529)) (lf 3424537) (lf 6420151563962208682000)) (node (node (lf 26941055131685) (lf 675621310784782356) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120901657) (lf 135247849668658) (lf 8120901657) (lf 8120901657)) (lf 3244363) (lf 1044923633363648520))) (node (node (node (lf 1543626759) (lf 108862456627270) (lf 1543626759) (lf 1543626759)) (node (lf 1515577) (lf 82468338548758) (lf 1515577) (lf 1515577)) (lf 1144046262788374734) (lf 1134996726496591896)) (node (node (lf 82209907429036952849072136) (lf 882780298319052808) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325167) (lf 91262820859940) (lf 17114325167) (lf 17114325167)) (lf 14093889002893308969054) (lf 927840490224205876)) (node (node (lf 270367) (lf 882783596853886990) (lf 270367) (lf 270367)) (node (lf 1695823) (lf 1062940779310055462) (lf 1695823) (lf 1695823)) (lf 3326245) (lf 6862900447727854010392)) (node (node (lf 131403519221903) (lf 8560036929110215540756) (lf 131403519221903) (lf 131403519221903)) (node (lf 778333) (lf 1062957271984472132) (lf 778333) (lf 778333)) (lf 3211625) (lf 1071934784021995534))) (node (node (node (lf 110511187435657) (lf 639585917232857096) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622837) (lf 1107967979624677398) (lf 16711622837) (lf 16711622837)) (lf 132507057660081) (lf 783715955963707422)) (node (node (lf 10537345173) (lf 882780301540491272) (lf 10537345173) (lf 10537345173)) (node (lf 9445588753034933305504) (lf 4966465572) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 3162371) (lf 102265520832570)) (node (node (lf 30239724199943) (lf 78073110544398) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436465169) (lf 108856617779242) (lf 5436465169) (lf 5436465169)) (lf 3457325) (lf 7379409283991684235292)) (node (node (lf 7583703081) (lf 81371645493268) (lf 7583703081) (lf 7583703081)) (node (lf 15906709733) (lf 1108013059601662026) (lf 15906709733) (lf 15906709733)) (lf 3473779) (lf 108856349040666))) (node (node (node (lf 13758505099) (lf 666607519426314248) (lf 13758505099) (lf 13758505099)) (node (lf 4094124061) (lf 3355787290) (lf 4094124061) (lf 4094124061)) (lf 66528440148023) (lf 837761900606865448)) (node (node (lf 12215058583) (lf 1107960283043627016) (lf 12215058583) (lf 12215058583)) (node (lf 1638599) (lf 7785234468) (lf 1638599) (lf 1638599)) (lf 3293449) (lf 1080977171206242382)) (node (node (lf 89462576903014139050622984) (lf 891790799330131982) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1777813) (lf 107757106135090) (lf 1777813) (lf 1777813)) (lf 3178821) (lf 9298239969427482083368)) (node (node (lf 1378133375436881971) (lf 1107966880113393684) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 136904835670185) (lf 3441023) (lf 10805477412)))) (node (node (node (node (lf 4630683653) (lf 7784972321) (lf 4630683653) (lf 4630683653)) (node (lf 65424633258023) (lf 8560036930209727168534) (lf 65424633258023) (lf 65424633258023)) (lf 130307497500845) (lf 734173610880778264)) (node (node (lf 96216999387275) (lf 1071931485487136776) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228309023) (lf 1044943972181000218) (lf 4228309023) (lf 4228309023)) (lf 9445854497302006923448) (lf 819750800632234030)) (node (node (lf 103364831715476) (lf 8559964868217642598414) (lf 103364831715476) (lf 103364831715476)) (node (lf 8560226109437932765320) (lf 91267250143270) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3326235) (lf 5829873768000938803216)) (node (node (lf 129754989985965) (lf 675621315750838292) (lf 129754989985965) (lf 129754989985965)) (node (lf 16711885001) (lf 1108013059601662002) (lf 16711885001) (lf 16711885001)) (lf 3359055) (lf 88520215789582))) (node (node (node (lf 4764917767) (lf 130852689133642) (lf 4764917767) (lf 4764917767)) (node (lf 8120639543) (lf 1107967979624480790) (lf 8120639543) (lf 8120639543)) (lf 1144045712696787118) (lf 783715955829489692)) (node (node (lf 14026940559) (lf 1062924286098227208) (lf 14026940559) (lf 14026940559)) (node (lf 401441) (lf 1071947978161569828) (lf 401441) (lf 401441)) (lf 17114783983) (lf 1144013272338382900)) (node (node (lf 1319071) (lf 1107963581577854990) (lf 1319071) (lf 1319071)) (node (lf 61028197556239) (lf 107756703334442) (lf 61028197556239) (lf 61028197556239)) (lf 3309863) (lf 9297870665461944008728)) (node (node (lf 1071961176731410598) (lf 891794094777778196) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 729169) (lf 1044943972181033030) (lf 729169) (lf 729169)) (lf 3211631) (lf 88520618442772))) (node (node (node (lf 900812294115631236) (lf 8559928836122088685576) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1531963) (lf 1107967979625021462) (lf 1531963) (lf 1531963)) (lf 9445818464106941382832) (lf 900809546275553310)) (node (node (lf 1237015) (lf 8781541966586139164680) (lf 1237015) (lf 1237015)) (node (lf 178125716103172) (lf 7785037860) (lf 178125716103172) (lf 178125716103172)) (lf 3260675) (lf 1144016570873266234)) (node (node (lf 100617059377319) (lf 1044913185855258638) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448525) (lf 1107994367903711274) (lf 14027448525) (lf 14027448525)) (lf 3359031) (lf 9150296715071022415900)) (node (node (lf 11879702673) (lf 882786898610257940) (lf 11879702673) (lf 11879702673)) (node (lf 1908841) (lf 130849669234762) (lf 1908841) (lf 1908841)) (lf 3424633) (lf 130849265950746))) (node (node (node (lf 13758734469) (lf 7231799291609604079624) (lf 13758734469) (lf 13758734469)) (node (lf 8389107741) (lf 129749620178970) (lf 8389107741) (lf 8389107741)) (lf 69826975031351) (lf 92369916182568)) (node (node (lf 31337759301641) (lf 666610813532012558) (lf 31337759301641) (lf 31337759301641)) (node (lf 40136939708425) (lf 1108013059601661988) (lf 40136939708425) (lf 40136939708425)) (lf 3260687) (lf 131952334995542)) (node (node (lf 101716168335497) (lf 78073110806542) (lf 101716168335497) (lf 101716168335497)) (node (lf 48934106488855) (lf 107759924707378) (lf 48934106488855) (lf 48934106488855)) (lf 3342661) (lf 927841584568451126)) (node (node (lf 29140480991253) (lf 1062931982679490582) (lf 29140480991253) (lf 29140480991253)) (lf 1117020815994978472) (lf 734170311808974864) (lf 891803990382395425))))) (node (node (node (node (node (lf 90119) (lf 1071947978161569825) (lf 90119) (lf 90119)) (node (lf 103366442524820) (lf 82466727821334) (lf 103366442524820) (lf 103366442524820)) (lf 1941613) (lf 783715955024183312)) (node (node (lf 918828892453732490) (lf 675614718681071624) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 12685058205) (lf 4966465562) (lf 12685058205) (lf 12685058205)) (lf 17047675062) (lf 783720904101576748)) (node (node (lf 84628054252200188107194376) (lf 8781316789903305113614) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 128106595147973) (lf 135247850012708) (lf 128106595147973) (lf 128106595147973)) (lf 3490065) (lf 1135039058432458864)) (node (node (lf 1044936279962468488) (lf 8781713106670514438158) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 103367511432038939215052822) (lf 1071965570347876402) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3342663) (lf 747672307484598280))) (node (node (node (lf 1220741) (lf 17247928370) (lf 1220741) (lf 1220741)) (node (lf 135802505322663) (lf 891795194289405974) (lf 135802505322663) (lf 135802505322663)) (lf 69826572574767) (lf 819744752580083736)) (node (node (lf 783713206245908618) (lf 7305658325498614562824) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819325111) (lf 1062977062656868378) (lf 12819325111) (lf 12819325111)) (lf 2089195) (lf 1080959579020197934)) (node (node (lf 86441664369572614550798350) (lf 78068144357390) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1679437) (lf 9076680881059448520742) (lf 1679437) (lf 1679437)) (lf 3490079) (lf 6862900443329807499280)) (node (node (lf 61026184060967) (lf 81366679322644) (lf 61026184060967) (lf 61026184060967)) (node (lf 8389369885) (lf 135247850012722) (lf 8389369885) (lf 8389369885)) (lf 3318163) (lf 78073983025166))) (node (node (node (lf 40134926016521) (lf 129753177555052) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639513) (lf 891795194558070806) (lf 8120639513) (lf 8120639513)) (lf 111225898279995991730552880) (lf 927831143905607708)) (node (node (lf 114910844559497) (lf 1044909887320375304) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564833) (lf 108856349114404) (lf 1564833) (lf 1564833)) (lf 1056893) (lf 100066497577014)) (node (node (lf 29140078370853) (lf 8560036925811680657422) (lf 29140078370853) (lf 29140078370853)) (node (lf 130855844044998) (lf 130849266090026) (lf 130855844044998) (lf 130855844044998)) (lf 3522857) (lf 7600842268271616311320)) (node (node (lf 3288719401) (lf 1107966880112787476) (lf 3288719401) (lf 3288719401)) (node (lf 1777825) (lf 9076843028238220197958) (lf 1777825) (lf 1777825)) (lf 3375473) (lf 891795194289332246))) (node (node (node (lf 5033287691) (lf 666607514057605128) (lf 5033287691) (lf 5033287691)) (node (lf 11584834534455804051498) (lf 129749620129818) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 203417570934834) (lf 1116982328389730334)) (node (node (lf 47830836371463) (lf 74774575923208) (lf 47830836371463) (lf 47830836371463)) (node (lf 1630279) (lf 1107993268392067108) (lf 1630279) (lf 1630279)) (lf 3350935) (lf 1135017068199903304)) (node (node (lf 26940786663461) (lf 882783597256802318) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174948557) (lf 1071984262045827114) (lf 16174948557) (lf 16174948557)) (lf 3375425) (lf 756691604588527646)) (node (node (lf 11879653521) (lf 1062930883168256020) (lf 11879653521) (lf 11879653521)) (node (lf 1621357445551554600) (lf 9076870068527682142312) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3187075) (lf 10804871204)))) (node (node (node (node (lf 1335435) (lf 8657453098) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 1044917583901655062) (lf 1499191) (lf 1499191)) (lf 68726792233005) (lf 900809545336029200)) (node (node (lf 25840603766799) (lf 747672307484622856) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091037) (lf 7785037850) (lf 16980091037) (lf 16980091037)) (lf 113643749955257345633878072) (lf 927836092177694764)) (node (node (lf 7969822190145161576596) (lf 675618011847245838) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 119310502125705) (lf 91267250077734) (lf 119310502125705) (lf 119310502125705)) (lf 3211543) (lf 5756068777307456864272)) (node (node (lf 1342104577746755594) (lf 9076870019049658892302) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 5973401625) (lf 129749620441138) (lf 5973401625) (lf 5973401625)) (lf 3539273) (lf 882794046778015752))) (node (node (node (lf 1543577607) (lf 107762944655428) (lf 1543577607) (lf 1543577607)) (node (lf 1107989974287310998) (lf 1107967979624415254) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 140203907735759) (lf 89620398915608)) (node (node (lf 927837191354310794) (lf 747672312719130632) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819292319) (lf 129750157590554) (lf 12819292319) (lf 12819292319)) (lf 14020102025498824769596) (lf 819754099167117364)) (node (node (lf 104464343359638) (lf 747675606019506190) (lf 104464343359638) (lf 104464343359638)) (node (lf 15906513101) (lf 91267250339878) (lf 15906513101) (lf 15906513101)) (lf 3227941) (lf 6346391613663047041048)) (node (node (lf 61026049810447) (lf 1044916484390027284) (lf 61026049810447) (lf 61026049810447)) (node (lf 8523604047) (lf 107759924756548) (lf 8523604047) (lf 8523604047)) (lf 3490145) (lf 88520216100878))) (node (node (node (lf 79791760605869319544422404) (lf 5534662808028219293704) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16711622839) (lf 1044917583901966358) (lf 16711622839) (lf 16711622839)) (lf 132507192074449) (lf 1144003926019784732)) (node (node (lf 29138736029701) (lf 1107960283043086344) (lf 29138736029701) (lf 29138736029701)) (node (lf 1515697) (lf 135247849406500) (lf 1515697) (lf 1515697)) (lf 2105597) (lf 1144014371850010678)) (node (node (lf 1315079681447600132) (lf 882783596853936142) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1712209) (lf 1062957271447273514) (lf 1712209) (lf 1712209)) (lf 3260715) (lf 6198817663272125448220)) (node (node (lf 3288702993) (lf 1044916484390141972) (lf 3288702993) (lf 3288702993)) (node (lf 1876131) (lf 1107994367904088134) (lf 1876131) (lf 1876131)) (lf 3482023) (lf 10804871194))) (node (node (node (lf 1171595) (lf 7305577260705321746440) (lf 1171595) (lf 1171595)) (node (lf 1548349) (lf 91262820859930) (lf 1548349) (lf 1548349)) (lf 2023543) (lf 783718705078321192)) (node (node (lf 100615985504407) (lf 1062924286635638792) (lf 100615985504407) (lf 100615985504407)) (node (lf 1468220762757849094) (lf 108859436351524) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 3547567) (lf 1117004868713644108)) (node (node (lf 57727649128487) (lf 9076680867865308987406) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174948497) (lf 1108016358136594474) (lf 16174948497) (lf 16174948497)) (lf 3506497) (lf 6862999535715749363752)) (node (node (lf 3691421747) (lf 9076861015148939018260) (lf 3691421747) (lf 3691421747)) (lf 136904835899561) (lf 3359103) (lf 10805133348)))) (node (node (node (node (lf 2483101701) (lf 10805133354) (lf 2483101701) (lf 2483101701)) (node (lf 34638307680279) (lf 747680004871340054) (lf 34638307680279) (lf 34638307680279)) (lf 139104396091597) (lf 1116982327450206224)) (node (node (lf 81604190059559036492267526) (lf 891787497707962376) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4228341791) (lf 1062957271447273498) (lf 4228341791) (lf 4228341791)) (lf 1153058410315186392) (lf 1135001675037114412)) (node (node (lf 10404224882845128286218) (lf 7231799294908138962958) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 128107132035209) (lf 1044926379994791974) (lf 128107132035209) (lf 128107132035209)) (lf 3490073) (lf 6862873421732043227152)) (node (node (lf 33538124898341) (lf 675621311321653268) (lf 33538124898341) (lf 33538124898341)) (node (lf 1777865) (lf 1062977062656868402) (lf 1777865) (lf 1777865)) (lf 3260747) (lf 1071945231127920648))) (node (node (node (lf 2617368583) (lf 1107994367903711265) (lf 2617368583) (lf 2617368583)) (node (lf 3825655861) (lf 1044917583901769750) (lf 3825655861) (lf 3825655861)) (lf 1144046262788374702) (lf 1144003925751349272)) (node (node (lf 10035389090458612408328) (lf 891787497708011528) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 17114325151) (lf 882796790993436708) (lf 17114325151) (lf 17114325151)) (lf 14093889002893308837950) (lf 98966985949236)) (node (node (lf 270365) (lf 1044913185855143950) (lf 270365) (lf 270365)) (node (lf 44535523139655) (lf 1071947978564812838) (lf 44535523139655) (lf 44535523139655)) (lf 3162407) (lf 7600770210677578252312)) (node (node (lf 105015105872015) (lf 747678909788897300) (lf 105015105872015) (lf 105015105872015)) (node (lf 778321) (lf 1071964471239229508) (lf 778321) (lf 778321)) (lf 3309929) (lf 1071945231530573838))) (node (node (node (lf 110512261243017) (lf 7231763262812585050120) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524441) (lf 9076843001849941131286) (lf 12416524441) (lf 12416524441)) (lf 132506789224625) (lf 810737553727979550)) (node (node (lf 12147957909) (lf 891787497976676360) (lf 12147957909) (lf 12147957909)) (node (lf 1613893) (lf 127550328553508) (lf 1613893) (lf 1613893)) (lf 3195139) (lf 1080966176089964602)) (node (node (lf 1324083581899038726) (lf 882783596854001678) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 7583965257) (lf 1044943972181000234) (lf 7583965257) (lf 7583965257)) (lf 3457327) (lf 7600770212876601507868)) (node (node (lf 7583703057) (lf 1107966880112853012) (lf 7583703057) (lf 7583703057)) (node (lf 15638241477) (lf 1071986461069115466) (lf 15638241477) (lf 15638241477)) (lf 3252619) (lf 108862456250394))) (node (node (node (lf 11611119755) (lf 675614713312362504) (lf 11611119755) (lf 11611119755)) (node (lf 8389107771) (lf 107756703268890) (lf 8389107771) (lf 8389107771)) (lf 8523800663) (lf 900812295390167080)) (node (node (lf 12215107735) (lf 5534689832924518449166) (lf 12215107735) (lf 12215107735)) (node (lf 1687751) (lf 135247849668644) (lf 1687751) (lf 1687751)) (lf 3326217) (lf 1117005968225271886)) (node (node (lf 89464347826477860678582280) (lf 9076689875064563744782) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1613973) (lf 1044942872669356082) (lf 1613973) (lf 1613973)) (lf 3195205) (lf 7600869301964008489006)) (node (node (lf 31339638579237) (lf 747680004065935382) (lf 31339638579237) (lf 31339638579237)) (lf 1117024664621449416) (lf 3473791) (lf 91270269976614)))) (node (node (node (node (lf 4630814725) (lf 108856349179937) (lf 4630814725) (lf 4630814725)) (node (lf 65424633258007) (lf 8781397859094644441110) (lf 65424633258007) (lf 65424633258007)) (lf 9298240007368016167116) (lf 756694357796782104)) (node (node (lf 113809185431691) (lf 74774575611912) (lf 113809185431691) (lf 113809185431691)) (node (lf 8523341879) (lf 1062958370958917658) (lf 8523341879) (lf 8523341879)) (lf 1153058409375531192) (lf 837765199141748782)) (node (node (lf 1302559) (lf 8707538820807587446798) (lf 1302559) (lf 1302559)) (node (lf 8560262138234951729288) (lf 1107976775717503014) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3375389) (lf 6198817656675055681552)) (node (node (lf 1433647) (lf 9076473705580984451092) (lf 1433647) (lf 1433647)) (node (lf 14564270233) (lf 1071986461069115442) (lf 14564270233) (lf 14564270233)) (lf 3440975) (lf 747686058359308302))) (node (node (node (lf 4765048839) (lf 10805477450) (lf 4765048839) (lf 4765048839)) (node (lf 3825639465) (lf 7305793441184017317910) (lf 3825639465) (lf 3825639465)) (lf 1974385) (lf 810737553593761820)) (node (node (lf 114908697059465) (lf 1071931485487185928) (lf 114908697059465) (lf 114908697059465)) (node (lf 96718788214909369626001440) (lf 91267250044964) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114783935) (lf 837769597188259894)) (node (node (lf 1319069) (lf 747675606824828942) (lf 1319069) (lf 1319069)) (node (lf 61028197523471) (lf 108856349179946) (lf 61028197523471) (lf 61028197523471)) (lf 3326247) (lf 9371657641756916432920)) (node (node (lf 1071953480082833550) (lf 81368826855444) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 729121) (lf 1062958370958950470) (lf 729121) (lf 729121)) (lf 3244399) (lf 141297176576020))) (node (node (node (lf 900812294652502148) (lf 8707502788712033533960) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33539064487979) (lf 2818867226) (lf 33539064487979) (lf 33539064487979)) (lf 9445818463007429755056) (lf 918823944785068062)) (node (node (lf 30238650343447) (lf 891787500795248648) (lf 30238650343447) (lf 30238650343447)) (node (lf 178125984538628) (lf 135247849472036) (lf 178125984538628) (lf 178125984538628)) (lf 3285391) (lf 927851485340483656)) (node (node (lf 95668787273890) (lf 1062927584633176078) (lf 95668787273890) (lf 95668787273890)) (node (lf 14027448521) (lf 127550328750122) (lf 14027448521) (lf 14027448521)) (lf 3359035) (lf 9371657643955939688476)) (node (node (lf 16174686383) (lf 891794095046443028) (lf 16174686383) (lf 16174686383)) (node (lf 66528037642313) (lf 1108016358136594506) (lf 66528037642313) (lf 66528037642313)) (lf 3449251) (lf 130850541649946))) (node (node (node (lf 13758734493) (lf 7305586267904576503816) (lf 13758734493) (lf 13758734493)) (node (lf 12685107381) (lf 130849266024474) (lf 12685107381) (lf 12685107381)) (lf 140204444672183) (lf 1080956280485314600)) (node (node (lf 48929945346057) (lf 7231790287708884205582) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729259986953) (lf 129750157590564) (lf 57729259986953) (lf 57729259986953)) (lf 3293455) (lf 136350381572182)) (node (node (lf 128104447402121) (lf 8707908115977032499214) (lf 128104447402121) (lf 128104447402121)) (node (lf 65426780905495) (lf 1107993268392067122) (lf 65426780905495) (lf 65426780905495)) (lf 3162439) (lf 725157614459142152)) (node (node (lf 64324987412517) (lf 82471156924438) (lf 64324987412517) (lf 64324987412517)) (lf 1117024664621220008) (lf 734172510832263184) (lf 91270270238758))))) (node (node (node (node (node (lf 141837671120900) (lf 1071947981584711718) (lf 141837671120900) (lf 141837671120900)) (node (lf 12617973941) (lf 882787994900398102) (lf 12617973941) (lf 12617973941)) (lf 68727060930637) (lf 810737552788455440)) (node (node (lf 918828892453683332) (lf 9076473698983914684424) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 16980091061) (lf 127550328553498) (lf 16980091061) (lf 16980091061)) (lf 66528440393833) (lf 819749701120606252)) (node (node (lf 84122774184073) (lf 666610817961197582) (lf 84122774184073) (lf 84122774184073)) (node (lf 110514274869385) (lf 91262820892710) (lf 110514274869385) (lf 110514274869385)) (lf 3522833) (lf 1144046257687216240)) (node (node (lf 1044936280432255112) (lf 1062927585170522126) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1777753) (lf 108859436351538) (lf 1777753) (lf 1777753)) (lf 3424585) (lf 747686057956655112))) (node (node (node (lf 1613957) (lf 135247849472033) (lf 1613957) (lf 1613957)) (node (lf 135801968320663) (lf 82468338483222) (lf 135801968320663) (lf 135801968320663)) (lf 62129856700463) (lf 837759151089598488)) (node (node (lf 927828394321764490) (lf 747672309900558344) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819325103) (lf 1071984262045827098) (lf 12819325103) (lf 12819325103)) (lf 2089147) (lf 1116988376039227438)) (node (node (lf 86441664369572614550765582) (lf 78068681228302) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 59928551710789) (lf 8707755006783841157158) (lf 59928551710789) (lf 59928551710789)) (lf 3522847) (lf 711647911733346320)) (node (node (lf 25841409253391) (lf 81367216193556) (lf 25841409253391) (lf 25841409253391)) (node (lf 6376054863) (lf 891820483325509700) (lf 6376054863) (lf 6376054863)) (lf 3375457) (lf 882794047180668942))) (node (node (node (lf 40134926082057) (lf 130852689182830) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639157) (lf 8560181045397803286550) (lf 12416639157) (lf 12416639157)) (lf 111225898279994892218925104) (lf 89620667351068)) (node (node (lf 7674638256168252850312) (lf 1062924286098292744) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548473) (lf 4966400036) (lf 1548473) (lf 1548473)) (lf 1056889) (lf 1080963977066709046)) (node (node (lf 24741763391493) (lf 8781397854696597929998) (lf 24741763391493) (lf 24741763391493)) (node (lf 114363102445710) (lf 7785037866) (lf 114363102445710) (lf 114363102445710)) (lf 3162411) (lf 7600869289869380583448)) (node (node (lf 3288719377) (lf 882786895388885012) (lf 3288719377) (lf 3288719377)) (node (lf 1712289) (lf 1062958371496099910) (lf 1712289) (lf 1712289)) (lf 3408241) (lf 88520753315862))) (node (node (node (lf 2885902347) (lf 6124985639985762959368) (lf 2885902347) (lf 2885902347)) (node (lf 11584834534455804051482) (lf 130849265975322) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8121131061) (lf 1134996726899245086)) (node (node (lf 47832447049751) (lf 8781695088973470040072) (lf 47832447049751) (lf 47832447049751)) (node (lf 47834058006599) (lf 108856617779236) (lf 47834058006599) (lf 47834058006599)) (lf 3449251) (lf 1144024267454660680)) (node (node (lf 31338833174565) (lf 8560172033800502018062) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027432081) (lf 127551134302250) (lf 14027432081) (lf 14027432081)) (lf 3408193) (lf 7600878300367170224158)) (node (node (lf 16174686377) (lf 81371645689876) (lf 16174686377) (lf 16174686377)) (node (lf 1621361843598065704) (lf 1108016358136643694) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3219847) (lf 3355738145)))) (node (node (node (node (lf 10872766596) (lf 17247387690) (lf 10872766596) (lf 10872766596)) (node (lf 31339772698647) (lf 1071939182068531222) (lf 31339772698647) (lf 31339772698647)) (lf 1639371844329504812) (lf 927831143100301328)) (node (node (lf 43432789811215) (lf 74769609555976) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564735) (lf 135247849472026) (lf 1564735) (lf 1564735)) (lf 136905775456473) (lf 94568939438124)) (node (node (lf 7969822190145161576584) (lf 6124994650483552600078) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 128106595147913) (lf 882796790993535014) (lf 128106595147913) (lf 128106595147913)) (lf 3277079) (lf 5829855753602429288464)) (node (node (lf 1342104577880973322) (lf 1107963581578510350) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 8120901705) (lf 130849266286642) (lf 8120901705) (lf 8120901705)) (lf 3162443) (lf 88519813447688))) (node (node (node (lf 2617319431) (lf 108862456283206) (lf 2617319431) (lf 2617319431)) (node (lf 1107986675685179542) (lf 882787994900512790) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 140203907735727) (lf 1080953530968047640)) (node (node (lf 1187857) (lf 9076545756577952743432) (lf 1187857) (lf 1187857)) (node (lf 17114325175) (lf 130849669234714) (lf 17114325175) (lf 17114325175)) (lf 14020102025498287898684) (lf 837768497676632116)) (node (node (lf 104464343359630) (lf 78068144439310) (lf 104464343359630) (lf 104464343359630)) (node (lf 15906480325) (lf 8781695105466144456742) (lf 15906480325) (lf 15906480325)) (lf 3260709) (lf 6420178589958019465240)) (node (node (lf 61026049777679) (lf 81371645378580) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989279) (lf 1107993268392116292) (lf 6375989279) (lf 6375989279)) (lf 3514795) (lf 1044913185855119374))) (node (node (node (lf 84122371432581) (lf 639585916293333000) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416622761) (lf 1062931982679883798) (lf 12416622761) (lf 12416622761)) (lf 132507191877809) (lf 756694358199435294)) (node (node (lf 29139004465157) (lf 7305793433487435923464) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515681) (lf 107756703334436) (lf 1515681) (lf 1515681)) (lf 2105593) (lf 900822190994817082)) (node (node (lf 1368103) (lf 78070291972110) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 1071964470836232234) (lf 5436465225) (lf 5436465225)) (lf 3309867) (lf 6346391615862070296604)) (node (node (lf 7583703085) (lf 1062930883168059412) (lf 7583703085) (lf 7583703085)) (node (lf 1925283) (lf 1071984262045827146) (lf 1925283) (lf 1925283)) (lf 3506545) (lf 3355713562))) (node (node (node (lf 10537279627) (lf 666607516607741960) (lf 10537279627) (lf 10537279627)) (node (lf 4094124085) (lf 91267250044954) (lf 4094124085) (lf 4094124085)) (lf 69827109511255) (lf 810740302842593320)) (node (node (lf 100066162573463) (lf 9076861008551869251592) (lf 100066162573463) (lf 100066162573463)) (node (lf 13826064583) (lf 1107994367903711268) (lf 13826064583) (lf 13826064583)) (lf 3178761) (lf 1135019267223158860)) (node (node (lf 57727112241161) (lf 891790796511559694) (lf 57727112241161) (lf 57727112241161)) (node (lf 8855378520966094717072) (lf 135247850012714) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3522881) (lf 819747496929968168)) (node (node (lf 3959857203) (lf 1071938082960162836) (lf 3959857203) (lf 3959857203)) (lf 136905372803273) (lf 3383707) (lf 127554154201124)))) (node (node (node (node (lf 4630585349) (lf 127554154201130) (lf 4630585349) (lf 4630585349)) (node (lf 65425170161715) (lf 7305658333195195957270) (lf 65425170161715) (lf 65425170161715)) (lf 139104396091565) (lf 1134996725959720976)) (node (node (lf 81605370723237347941498886) (lf 74771757039624) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8523341883) (lf 1071964470836232218) (lf 8523341883) (lf 8523341883)) (lf 1153058410315186360) (lf 1144008874291871788)) (node (node (lf 1270046982769172490) (lf 7305586271203111387150) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 128107668906121) (lf 1062940778772709414) (lf 128107668906121) (lf 128107668906121)) (lf 3522841) (lf 7600743184681767469072)) (node (node (lf 59926403964965) (lf 7231799298206673846292) (lf 59926403964965) (lf 59926403964965)) (node (lf 2040025) (lf 1071984262045827122) (lf 2040025) (lf 2040025)) (lf 3293515) (lf 88519813791752))) (node (node (node (lf 4764852231) (lf 1107994370789785670) (lf 4764852231) (lf 4764852231)) (node (lf 3825655849) (lf 1071939182068645910) (lf 3825655849) (lf 3825655849)) (lf 1080995317913600174) (lf 734173611149213724)) (node (node (lf 9731956873) (lf 74771757088776) (lf 9731956873) (lf 9731956873)) (node (lf 516129) (lf 891803990382395428) (lf 516129) (lf 516129)) (lf 14093889002892771967038) (lf 1080962877555081268)) (node (node (lf 270361) (lf 1071934784022020110) (lf 270361) (lf 270361)) (node (lf 61028197556295) (lf 9076870032243798425638) (lf 61028197556295) (lf 61028197556295)) (lf 3211559) (lf 711652309779857432)) (node (node (lf 131403384938639) (lf 81367216242708) (lf 131403384938639) (lf 131403384938639)) (node (lf 778273) (lf 9076870048736472842308) (lf 778273) (lf 778273)) (lf 3342697) (lf 88520216444942))) (node (node (node (lf 756688309946753156) (lf 7305550239107557474312) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16711622825) (lf 1071939182471790614) (lf 16711622825) (lf 16711622825)) (lf 9445818464107210014928) (lf 819744752982736926)) (node (node (lf 12147990677) (lf 8560181037701221892104) (lf 12147990677) (lf 12147990677)) (node (lf 42336097181701) (lf 129749620244516) (lf 42336097181701) (lf 42336097181701)) (lf 3227907) (lf 1116994973108994106)) (node (node (lf 1324087979945549830) (lf 891790796242960398) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 5436416017) (lf 1062958370958917674) (lf 5436416017) (lf 5436416017)) (lf 3277107) (lf 711654508803112988)) (node (node (lf 11879702701) (lf 882786895791685652) (lf 11879702701) (lf 11879702701)) (node (lf 15906676933) (lf 129750157590602) (lf 15906676933) (lf 15906676933)) (lf 3375481) (lf 108860308766746))) (node (node (node (lf 13758734475) (lf 6124994647185017716744) (lf 13758734475) (lf 13758734475)) (node (lf 8389107765) (lf 108856349114394) (lf 8389107765) (lf 8389107765)) (lf 8523800631) (lf 918826693899681832)) (node (node (lf 1253401) (lf 666610812592488462) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 1071984262045827108) (lf 1646665) (lf 1646665)) (lf 3211535) (lf 1135020366734786638)) (node (node (lf 89464347826477860678565896) (lf 1044913185855455246) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14564237461) (lf 1062957271447273522) (lf 14564237461) (lf 14564237461)) (lf 3227973) (lf 7600896323561772761134)) (node (node (lf 33538661834789) (lf 82466727739414) (lf 33538661834789) (lf 33538661834789)) (lf 1117024664621449384) (lf 3506559) (lf 141298384584742)))) (node (node (node (node (lf 1122437) (lf 127554154201138) (lf 1122437) (lf 1122437)) (node (lf 65424633159703) (lf 747680009300525078) (lf 65424633159703) (lf 65424633159703)) (lf 8855504637150434525356) (lf 774708756306296856)) (node (node (lf 96217938927759) (lf 1107960283042971656) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228243487) (lf 1071965570347876378) (lf 4228243487) (lf 4228243487)) (lf 2089213) (lf 900815593925050414)) (node (node (lf 17044242358287) (lf 8781325797102559870990) (lf 17044242358287) (lf 17044242358287)) (node (lf 1486230763086635018) (lf 8707745999584586399782) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 3391773) (lf 6346391609265000529936)) (node (node (lf 26941189349415) (lf 81367216111636) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711884953) (lf 1108015258624950322) (lf 16711884953) (lf 16711884953)) (lf 3457359) (lf 88520215838734))) (node (node (node (lf 1122313) (lf 135250735710282) (lf 1122313) (lf 1122313)) (node (lf 8120639541) (lf 882787995303313430) (lf 8120639541) (lf 8120639541)) (lf 62129856946281) (lf 819744752848519196)) (node (node (lf 114910844559503) (lf 882780298319118344) (lf 114910844559503) (lf 114910844559503)) (node (lf 1564861) (lf 1107976775717404708) (lf 1564861) (lf 1564861)) (lf 17114718399) (lf 900819991971561526)) (node (node (lf 1319065) (lf 7231871352502177021966) (lf 1319065) (lf 1319065)) (node (lf 100949364644900102929432590) (lf 4966465578) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3375401) (lf 6715371531134182948888)) (node (node (lf 1071961176731410574) (lf 1044916484390076436) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 663585) (lf 108859436384326) (lf 663585) (lf 663585)) (lf 3285391) (lf 88520618557460))) (node (node (node (lf 1138699) (lf 8781289765007005958152) (lf 1138699) (lf 1138699)) (node (lf 34638576115755) (lf 3355738138) (lf 34638576115755) (lf 34638576115755)) (lf 974965) (lf 927831144039825438)) (node (node (lf 47830836387863) (lf 9076689871766028861448) (lf 47830836387863) (lf 47830836387863)) (node (lf 13758963909) (lf 891820483057057828) (lf 13758963909) (lf 13758963909)) (lf 3293443) (lf 109962102227016)) (node (node (lf 100066833784994) (lf 1071934784022134798) (lf 100066833784994) (lf 100066833784994)) (node (lf 16174948559) (lf 130849266286634) (lf 16174948559) (lf 16174948559)) (lf 3391803) (lf 8855193845887406506012)) (node (node (lf 11879686313) (lf 8560181044298291658772) (lf 11879686313) (lf 11879686313)) (node (lf 66528037642281) (lf 135247850012746) (lf 66528037642281) (lf 66528037642281)) (lf 3473785) (lf 135250735710234))) (node (node (node (lf 774704907479498884) (lf 675614715862499336) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 12685107373) (lf 7784972314) (lf 12685107373) (lf 12685107373)) (lf 17047683319) (lf 1116985077504344104)) (node (node (lf 84626873552489231146975240) (lf 666610815142625294) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57729259970569) (lf 1108015258624950308) (lf 57729259970569) (lf 57729259970569)) (lf 3375377) (lf 138549404860502)) (node (node (lf 828759099802173576) (lf 8781695092272004923406) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12617996333166656798742) (lf 108856617779250) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3211591) (lf 725160912994074632)) (node (node (lf 64324987412501) (lf 1107967979624284182) (lf 64324987412501) (lf 64324987412501)) (lf 16040960235) (lf 734173610343907344) (lf 1044926379994693665))))))
set_option maxRecDepth 524288 in
private def p20219 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c01680e90a1e136a3dec02b09c11d16193801705b1179e0cb85e68bd70d7c0f3845c8bcf05c42f2c0150291177601684e08bab06dc0ae45d3831615560b1819d02b906c60d8855509a5174618f82f7064a0b8a2dfc0370b7d173661b843a8b7f0ce417645b983a6310a2d9c4c518f116c63de87448b5f1324651448d898e12322d2c1371935162e2628ca08917131c2454119826a046225ac4c3096912de26184b68967130c2594489898e1222255c4c5095502c609c80b0888313242204105826e0412080c137020103fe09b80fe820704dc08144ad898a12b2257c4c5095d110e26484428ac716bc2c545258b5e1492271c56309c5146e2b1851a89eb158c27a450b8b4a142a279c5a509e5167e2e6859e8aab17342aa45538b9a154a2d1c5dd0b45161e2ee85868adb17ac2b6455f8bd6157a28cc5bf0a3114262df85088b5717542dc45a98bce16ca278c5e709e1169e2f285b088cb174c232456d8ba211921e0c5ab078115ae2d483c08a4f169c1e042bd8ada0af2269c56b0579001e269800689c7138c00344d589aa001a091c133024504960998124824304cc09040b3827202ca093c133024d134609c8526899f132463d4319872a0c62266c13b18e9031e0a080c6823704f408d412d827604b222dc4d108b51166268845888af134422b44cb89922fa2088c13f0221043609f810c82bb050c0ae44b1899a12c224ec4cf0939057e0a1815e8983132c260449b899e126a24cc4cf0931125e2678496892b133c24a412b827604aa097c13b025d15a60ba82bd0ad215062ee85408acb10f4199843684cf0af4133855d0ac915c62b282bc8adf0af42b8856e995b0d0c17a41c1816e02920dec1bd0586070228bc0610a2d14f601e853c89b7136c0034c7d98fa0ba2655c01d05b53146628815889fb169427e4ca9807a30ec5f645bd8baa16f2653c15909bf001c26f853a983f00f460f4c9585da15fe003857f0bce13522ddc5e70b7530de1998322983f30dc0ac4517823e00cc27cc099000e307c27c431d992a145a18dc31b07860c72652c363079111162648444994707242214ca184f612ba642c02307aa321264fc3d705c532761f783f100b5326e1c680df020132660fe82031391325e02880a48a7b14f40ab45078a0e32562b8858c992700941bc4c918b9e14162d785048a4f07541ac80b0891b04dc12283930202145424644ed89da149a621c3df0486111e6218446991f0c1c02c4c8d8042003a63cc27b074a12b463c84888a2717742894c8b8ad20af205ac137016917be28985dd0a01156e2f7855a8a2b1784281c5af0a2913a627485028a4317bc2904c89820e03ca643c3f50301321618982e29907084c6224c8185b215e40a445cb89d2172a038c071001d16262ef85cd0b1131fe2c385dd0b911516276854498fb0b6c2bec5730af931ee0ea8359088d31e62ec85e98bd617a22bcc53109cf16942bc40b5820a144c2738501016930d6032831e89df1794277453d8a7a30d41754bff84062ffa63bc4cb079131d6154812e98e70af424585ad0ad10c661b1831898e30f0425a85ed0b4d31be09e83c898db0aac0ec815b037131862678c6098d704f414082a505a52fae16682c117d51ef6048808f0e5d0c6616f831888bb134422e47bb8f7a1eec16947458e6a02343a245678ace0af2634c43f0855319663282bc98cf050c0bf45db8286003a2d6c4e70bb513ae27585ad078131962b285ed8bde17b2286c5e70a19318e0bf816182860582630c3f30939317e2008c5498bb100462dc3d307a104a609d812898b310041e84c5780ee003a407c13b027e1caa405c80f10160b4a3fbcb0708c22c323fac7f50fee0b4a57ac2a504d5153622f8af489bb045c28c84dd0a9a063a62ac3d707a1043e09f810e89ef13dc2f3859098a70264626858098a30264627c539189b175427c4c4b897612122aec5ef0ab9312620183d089b313e426c853902a912e626183ad0971311e26184b88a3f17ac28f4c4589921114621c2bd0b9617342b545958006045c28c84dd0b2a0c8a2d0c5ef0b4131062e2859b8bde166a61fcc1b0a91143e2df850e987b007c0074c3b98620ba22c1c5a50b053086610832289af135c0034c1380d60c8c609818e981b018c0d3818e905301b44144551823a045a272c4e50aa121262a784e1800e137e27084de904b30344248824981f303c1744849981a212261cc4e50a7930de29e82ed186b13942c24c338bce13da618c5830b4a14ea2c9c5d50b2530be00e814c985b00742a5c54b02921364296453389ca14ca615c197029a30a62948546980b001c602814c984f00f40ab4c258352062a611c035035e0562424c461109120a6013800e904b20a422f88249093118c42445298bca14a22abc5bf0aad30860038593183f175426b4c1d80da02a260dc53702a930660358320982f00740a44bef80d62fba60ac5970645304e2a785978b4a165a608c2ed181f2fe42c8458f86420b7616e858f0ae717942b94c0d899e132c23f4c0b8072087c0ab4c098296301e0038c058a5217942694c0380da003a600c32705b92ffe00c814c97fb05645f9818e97f7019c0c74bf98bce15fa5fbc5d50a952fc60d48bf117eb05645f9c5490a6f179c29b4bf180ce06a40c74bef866e0c8a5f6c03d02b12fae0a181b897d30d540e983e10889) (ReplayFast.packedGroup 6 0x35122d3cd97087515ce17c85290ae6169c60b8d1b08160f92492c06b00d224926e3c16b02d2216a6e2c19700ce30126e1c13d028201fa279c4f30a61370601d84e09b7f00ec49045ab8b5614b26dec01f02fa030c18a805a9b770a941054db982fa057a6dbc2c1025136d6157843a9b670f0c1bc4db185ce245a275c3a109d536be489891104c6242a06cc13f027a03626d6cdad120e07ec4b04dad83fa080c47d4dab8352341a6d4c06909c5369e18782f29b2f06746834481879610cc1f484808ba301942e844478272111a639c13718e5041609c81049abf01946af4d1380c6344a698c0391a61349e1cc8d2698e304cc63845b9898e16e26b1c01d1ac52fa60328be88b7b07542de4d938392365a6c7c3931b2506161ac8d8e8307061416681829ae7100c6b94d578726355a6d2c03d02a9162e1d2858a9b470ad40944c6187363182661c2591985338e1ce8ce28acf159c1f34d1b85f2346a6d0c2c3059a08a22dec359016232446c742eb86fa0baa29cc5bd0a71367e11381609b3b0e3c1ee848a9b37075c0dc4d99839211126cbc4270889365616682c90409364e122848a9b23100420983d082b7056c0dd4c5b89d202c2223c1d506b2111a1ffc3ff18b5363e0ea84429a47348c0c54105848204126c6c1a71961362e19d81ad196131ce122839318e5348e0ce80a4997b0ec4691455b88fa32f2082c04103a235b408242218ae2156c11043c1878236262d183809b0f13a42694d8585960b440cd4c1188c6118458247ff80c630423a9c135027204cc38d80530ea51e4612880d5073204423c2c7ff0f2205ac3c247ff82d205c43ff4cbf835a10aa063ccbf018d360e03084e29b03019c2714d7f807a138a6bec2f306ba0bd2141c2830409344e689818e9af70c1c17942d9802e0b626bcc599064535de284852e9aeb007c6014d73897610ca39ac13b027e1cd407087689a3f050409d80a68b07160c68f4d7182d232026b7cd6f0f5a01843ec4d6f80d201943cc4815827604fc07847cd8f9a205403387d88f9b01a403587cc9027204c17d87888a3b046409185210a3935b62898c8a9ad70ec415181249ad313bc0034d67804a009c1e283789acb138c2bd82da9ac715cc16d4d6185f61d8a393c30f05e11c6639380dd0e31357e01b8339192935760ea83590889356e158842f098117be1228393020617bc0594d59811a0a7c0934d57848a12226aac39505e5354e6a4845b06da016a68bcd170b8135366a68d5306760cf45bf4d53971e0ce45c24d51856a04ba6a7c46b147135364af8957066e2562674c2b319d1352e21d81dd08b9146e28d85989a930da422d4d4797020bec5ba42d985f60b626a2c0f90099350e0be815c9a830cec1914d3f849a127227bc33b064613dc04c4d3d83be09fc1054d3b80c6138a3a5c1410276029239bc141027604fc3a58719011e1cda69cc5830b69115e1b484569a6f12ec23f45eb886a10ec2f5815c9a6b00c400884f10a6e01340ab80f7041a03ca699c32719ed159e29b8bf9007a159c23981569a6308646794d2f8512046a695c4091a55318612b8c609a5b08fc23584889a57073c2214d29873e09640884d27822232141bc4cc3873e1272652c3cd07ed20964128cc298df20946524c6b904a31ba1e4c82518d50b4e41283c884172094169420984160b1c1044d25806e0ba2686c3cf1a1931c61d882a318e1348e15184b69a4317b425b45df848a0e4c24584450b96177a3b7c445192202ca3b1c37d043e14f239fc7630ede037c39f4d1f85ee0ba268ec197064e3202283c5070601340600c8d009a37007416c4d1980c6025a68bc4fd013134561e6800e9a2732d404c4d11867200dc6078c349a1f066c0414d0d84d612a2685c4030869027604e800e9a13175c2f684b498ab0ffc62a4d0782d60552682c18100b5340e0a183d0993f0cbc64f4d018406052a640c01d190132c60358cb099ff0ffc1e84cb199620c7a64fc027193d33f608f8098999b05ac6664cfb835e00d40aa4cf980c21382616c6ab08461a922b5cc2d031913462f4856a899f133c64884d0982b30542a74cf780d60c7a67ac2d5003a0222679c4df02ad13d617484f50b0933c62e585f499df050c62c4ced80623382675c2f905b215f62be82e899d310c42604ce7849a126a672c2b1025d338e02a825502210bbe1ca82ee99c315fc1744cdf85ee0fe266ec2ab19b7092c1154cd9805e00e443e4cd7866e0c7a66ac2a904d52fb61068bec99a70e640864cd192aa0bec4294ccf887a0f922e8c0370ba1333601c815698cb319425b4ccb85fe1d12658ccb10b31332618f840b0855331e00b888c998b13942e14cc385ea0bcc1ae82f306160f22044c089002e004c4d440899126006c4324085811200240424cc189520abc2604cbf803e017265ec24d0931174619c85d084631b14117c231058208ba2e8c5d105d132ee00d89a699730fe41fa8257093102e605c807e98eb31d416c445986ca116265bc43f07c932d627e854e9967076c0dd4159843e00e40ac4cb189ca062a2f2c1690bc932be0d6818a994700542ee4ca1834e00d40ac4567807a0baa182c30505e5157e2af8566993730a40c54c7b87aa0f42010c1070042017263cc01d002a228a63ac573000d310e12580f0986f065c0a64c11834e062a5f4c0370672304418f40e981f2)) (q (ReplayFast.packedGroup 6 0x5743fd461f80ea0f2615680ed025101d609a8137009e04cc3948075055a04ba03ac135026e013c09c80b70e1901be0ba85450bc5013e02782ad00de092c076807502e7050c1144075809e01bc07682ad1aea04a2037c01f026e04e403780b700da17ec007406f803e202409b807500f201bc0608af5026230f42ed861f1c92062431041318c4e003a03ac01f009e0ab44048137026204e440d80570e2231b4389818915ea1c52027c075009e007c05b872c80eb01b4027c1730e3a013c03a880900de030438f824b079204cc39081890e471964007472182661944007471f8e3a05cc027806f01821c7c12581310266082c15587208e3f05cc38e804f018201bc09982bf0e3e1c86329800e8e3f176c0dc471d827204cc38e8af50e491c7603a81731012034c09981390e3e06243908c6d0e3a046c14287cb0e4501d603c801f00ea1cb609c81330bfe003a395c803034e1ec20b9c137027204cc3878079027204cc09b870f10120efc15d82b9056e0edc098803f0e5a2bd439981890e5e31b415581db037e06e43958421029e1f9c105828d050a1cec398814502e615042f985c9096e34ac39e842f0e711f9e09981370e5a202412387310f9705143e582630fcd3b0e140826a9037015c124881a9d830574114481b8512082c0ef881a95eb0a0457a481b83c2015a404c80908c2206a75fc137026a04e40998729009e1c6a2d7c03d003a154e17c8c7c8333073c2a985cb033206a42d74ebd82de0bf43b14dbb848e36ea74dc0351d353aee0d481549d73139c16d410d81aa043208bc061022d3ade09680a49d6709bc7594eb586da116a759c23d0ae13ac615581dd0415034607c801301a13abe69b8c49189609341ea849c99db0bf46764ead866e16f2755c2ad04553aa60a187f69d4f1ac435982e70d6932e61e68cb896132d3c0d78b089d4b1a9434284090d513a8e0d381af16890136009804c89eb00c427a44478992111a638c4c318e1249603289249b270d446c94c8f8046323a13fc27f04d53a8660385e499bf001418f442b885600f45fc853705d2337c6d24e9f832e3802112c163184d06d611281b502c133ee29d8cfa9837306c26a4cdf82c6337a6a2c01b1a893a76124822a887b0ad4260442b887a10aa611c4df18453a6e26f8ca09a7700d469d45dd802e177208bc11f022d3a662d0838482a7054c0c74e979442118c50a4e9580c23062749c4611671103e20781489aef35dc0a54dff8352065c033818a81d70184019811f01d6136a287c0631bfd03ae28780ea9d23311c09384ed89da17e2747cb9708c62f926a2c02d1a893a362018b5e97e300e4131821917e13a2e5c98e8988be2e42653c0390432329a72ac33b1ca93a1e2308a829d0b07fc5764e8388c22efa740c461149130660b58035183137fe01a8dfe9cff019c13180351092303273ec0351b0539867308aca8a2f069c28b4e7b956639e62308abc9cef117c56e4e739ce639d658d8463167139ce2308e7188be2c72737c461178d39b622f89629cd7118449c4e699c5a2b4a4a4c4611291399e2308b829c33386452f4e6595a2398e2308aec965b2c4c2308b2c9cc311845604589891616241804e5f88c22d6228dc06b0a35397608f82631a25396e19682d29cb3065c0c54e5780d2019c59f4e55835a145a6a2c2ff1a892d9e5b583d316cd394e034806716c139464c383d31301306626f8cfa8a37306428d81169c9f0b0c0cd4e4d834e341a725c06900d629ea2e9c06b032e174a6ffc4e11bfd345e68b8c68861b0c341794e49855606e2723c0331b05391610c8c229c87065c6f7404d80760bf407c816f009939060b781549c7f2a641eb8aac9c7b01a471dc3391c7337cc6bc4e37890a34fc23f4be3855204b25d8cbb107aa0f5c5f14e3587861272719cbd107aa2eb257ecafd07a62be26f7c0671bdd38060338e009c6311845654e2f88c22d9a716c46115e538ae2308b609c5311844e14e2788c2279a712cbd107a62f5a607cc0f063d388e25d84a8954711845514e2188c229fa70fc46115f938762308ae2945711845154e1b88c2284270cc46114d1382608f8e089bf700646fd4e1783de063270acdf702d6384e29a85291c0938066e082631c0138460db85ea9c1f07f40fd89c298a700dc62982e89c1b11845914e0b867a06bc28b4cbb803a32ea704c37d01d5381e01d833d035a047c6894e05803207ec0a542d985f60b626eec0311bb931d60188c749c07065c298854f0ba7174c60b4e018a9e06326ffc54f0ffd37f60cb87fe99f300dc67c4bb197660f4c5d84dfb840630126fcc19717fd30de00c81fb186d37de10c8ccc9beb0584124815c9be700dc6c14df180c233826f7c263031937b607b80d09bd705ac613457d87d234da16cc57d05b137a617c88989bcf05740b08249030d379656a816f1565378e5718461159d37860b58d009bbf22fc469c46111a5377601d88789a7322742308890996f0ba469c8cb69ba300c46e845ab80b2015c17b81631901103e2d5840e9bb7089c0af4d779aee03426ecc97308c2255a6ebc93908c224c26eacbc307a62f1a6e9c01305f60b6a240c4bb0901374617d82e889eb0bf427a8d969b9f365c2798d009b9b0be42be8d1a8a7310ac29c8d069b9703e43a14dc9802a00644354d4b879612ec6a58d729b2f00ec00c82fd02e2) (q (ReplayFast.packedGroup 6 0x1ec013806d00ee370a055c45f09f60df441e85bf0f6d0216162881500920b3c116813f00f6050464782d101f2061c0af80d9010a02aa07cc30500f5021604284fa81b30b743c9878302d61e1a055c4fb027604fc39f4085810a039c070880e810b13ec09d813f0e8203743b2404980f601241e5808507ae0b2c25882c504d6388a042c04908da0b3c03d82cb040e02ac06c8023027e01ec0a0813d00b20b84283808481b30b4403d83d707aa0b3c0c380d908c20b3c1688187078e117427d813f0f161fa440f882110461efc0b8843f1b95036616883c700f60f5c1ea845d059612c41e282cf093a13ec09e813f0fe6211442388410f2e10fc0b887430ebe1dcc3b880fb01fa16ca055c07b00520362024c2c5102a0b3c0248229028204ec1e382d1189606ec16f8345015603e216fc07b078a0b3c2418305093903e640a82cf058a08a419783bc80930b143e6807b02860f4440a8375076e13ec167813b078e04fc03b8c4905be009c2088dc30a7e01b419281611d820d242ad816309c613542cc84f106421eb43c780f90b62012216fc13f00f6008c0a0805905be10421dbc07b028204fc00884110ac615fc16f8058865f0cbc1e3834909f604fc1db83bf01ce037c3a4457f8afe1e0c00c877e8aff0b3c16582d1058a005400987ba8ac70dd403dcd6700f5156e2ad84fa8823050409e84108ab700b4019877c8a8b06b42a1c849031d150601b84e08a7f050409e8077010a0f1c16882c5080610040df833100da009c6e1450787ae361227dc81509f50ef61de87a289f71f0c23087c689b335a402544b79ac6001a23ac03d09be3692222c1a717ea303216ec44505ba2002222c16902de1fba20dc01b09c50dde1bb8c0c883300740a5441180ee021204bc4d9012d0ff600a816918110f2619b8c0e81f31e3c07c87c0877f0f1c1a3813b065e1cdc3bd80dd0ed10cbe1df882f065e20c21dfc339067a20ea1bbcbf3194105de2bf8d2480ef050409e82cb05a2066c03b817707ae009c1bb43b782761cd43b343778102003462c432f866e0cec3d5430f982a062a0bbc077078a050409e8177192602020bbc00900f70f1416782cb06ee0de203bc17705a20b2c0cd832f00ee01ec20d8411064a0edc3c68d03105a204403587f9059e0504168813f00b2015c17b8181061e20ac01e8d11181e1e9c1998d1e876f05dc16882cb03360cbc416881100d61fac03b8191028204ec00a83b70ff200bc28784e10f4e153c69143b782860eda1dec4610f6d0ede03d8c5686ef081c06c4301805e3a8216ec17102de1f8a15dc1a71b490ade22f883282ef01ec15b832505960b440cd8411083610640bb42b785aa0f1c19884110836340c1e382d500ee01ec1988419083610440c88325058a0c0415d8d9b086e0ccc15b87e30fca36343cd42b783220b3c16582d1058a0adc0bf82dd0fea1e246b882ff05ee0fe440b42dd803a0b7467b42bb80ee050409d80a7064a01ec03b830103220ccc1a1874b033a32c43f282b705750c060a0813b05a20b140dd80a503220b3c1688377056e05fc18043778fca1fc46c5879a86030f1c1a48d6f05a20b140dd82cf05960c0440c87890fea1e7c19d81af02d21daa180c3011b161e5440385e518521ffa180c7b50efa1e740d48c9b0bc90aee16782cb05a20b143c487f5102635c215bc191056d0ae60d48337196105de0c887ed056e340c0bb42b7828204fc2d541778f1e1fb416782d102fe1ff46b882f705fe0fe441c417586ee0b4a095c3d507f504361cc810c8137250c4a383371281025615680f3025501d6079812c80e30e3c02283e30a0e02ca027c075009e03b4156812c809f01c40278135027204cc38d8ebf0c6e025404d800e813b0b9c1804095826a013c099807502721c6c028874d0ea6025404e411585ce0cfa04ec133026a013c0388ebf02721c6c31b8115013a1674027813502661d4403a81390e3601443a680710ea6022c40483bf077a0aec15c83b7007e05dc2c6854502ea06a41fe417782ee0c0204ec133026a013c01f807500e23afc3a981390e3601443a683bf077a0ae42d68587013a1d5415b83c90eba11b423e875b07c6122a04ec135026618dc09c809d0e350ade2c3804f026a04cc3a8807502721c6c028874d00e21d4c04583bf077a0adc1db803f08520f242368c470bea167c1fec177067d0f260bb830107b60f8c3ad839f19cd05de1738756822b02743aa40c1877e0aec15b83b70846111467884b680e301d41e48075009e04d409c81330e361d4c028874d00e202561ed83e30eb60e7c69f4071826a013c099807502721c6c028874d0182014c3a98115012a007c404803f09f6053c7248751034e06a43d787b307fa11243958135026618dc09c871b05760ae423a854102ee065c038874e87fb0fe41fe83cb073e156c21a44758f6604d409983bf056e0edc2f985c91b3211d227dc13502661d341df83bd05760ae40ba853f0a8615042f685630b920c04172834b026a04cc3a682b7076e108426584758eb210b43ae8475188d025604a8115826a04cc027807507921d5a04ac2f500ea013c4048135027204cc30f871b0ea61d5402880c105ce1ea431387511c92025401987c5044e20742318834812b202403a8139009e04cc09a871b00a2189c031809509f614643e9881d04c60452313c19d034e) (ReplayFast.packedGroup 6 0xa441698309092615a43108629084e0114317836d0bf515a602387310d3e0db421386e0892718ac02386dc86133aa40a182d30e9200341b580a90612114631080410c090c260d6894885a72cbc0b88aba8523096412b8221059a0b040a181bb049a05b407f800d0922130414882f706d60c2405482d30e9a18643028d4d0852118459a42d38286010431581f90c410a461e68143001a0fe4178836d0e6202a431586210bf607e6048809a82db1894390804106d6182207fc71102a2011c020869f06d6181207cc2210286093412c82cd0582041407980ff03761d7c0b68491098207e40a880f882db050c08282d30e561d440b58219111e06a434d40ff849a0f0c07f8c4b092903fe1e1800d049a09641608491089a05b465c8beb06d601d405340f98442050c12682cd058203e407f86ab052206ea0fcc24d01f21b320b6c3cf089a10da082c451114103fe36682c705821cac0f5826b0db503e616e80c90442002c0a1800d079e093412c8233058e0b34160810505a61cac228816b02da1e0444e888f03f203e43af843308960db41b28d0e81f3050c21081bb0352188434d821901f2144c07f4451915a07f4446410589860b7406482210286093412c8233059a0b041ed829103761d7c08286a10d8618ac14c81c502a204dc45088ad03f215a2082c4c30442093412c82c70852108c310869b0d4a0a741b683ef08a2181434f84b107221aa413b810485230f3c22684328443095c129824d04b219bc2498221092a0a443ac875c8ebf226c3af88c88ebb08840a042918442124c12b83cd0eba0502110c22104a6095c337800b049a09641cd805d05211d761e1835d06be0fe424a44938926095c00582590eba1d9402e836b02811d96110825304ae19bc126825905211d7e0fe88f08ebb095c11082530cde002c126825900ae0a4238fc6010016015c33c861d0ce20034077864f014e0374047884c85231874079871f10ea21e40fe88848443095c12c861d026e094c337824d0ce208cc16382c10eb61d7423684910ebe0dac1b486010cfa0754264871f04d619cc0f5829104de08823afc61d0eae19c400583cd05e219d4021860106ce0b8c39781eb04d619ca3aec25704b218743ad8757072e094c337824d092a1d661ed834d0c3a19c41e782c101e619ec38f875908f61a0c2608421089a10dc33e8cb917d60dac045860103aa35742e7850501611d6e1cb81408eb328ec50981fd14b51d5e1b0835d0eab180402186748ea7002c0068082816b1cc439586090d7e1b1c0e8839107c222640fd80b4843b087410c88ae8ea3050c3a888808e97050c3a583210ea321d40b588768e97050c3a4874b14021d3e0b88a1a8e9705a43a5474d8dba0dac307474b82de086c57d47499bca05a40b88b148e8701143144741934605bc4d6473f864a1cf6005800d0322020a39dc16b112d1ce645f82f911810c860a183208e6f05ac45182f911491cd60b588668e6722546f488928e571cac44847318082011c306472b82861caa397cd470e5b0bf417f8b708e5722840b588c48e53044c4fb47258cda051434247218ce2011c35f471f8ce2038433d471d8e3a1b1406e86608e3b037c07086568e3728f452382ff10f91c66320864705ce1912388c61d02a2188212fc25f07621c4238ac1431d391c4613184ed824613b425a470d8992074c2b8462787560ec4380461f88c2263a2f2ce1302ad172612582af045516fe5a4846116dd16ce24f841c8b570f341e7814102ee112c20e849f0865167e0a1800d079e03c407a859d049602b41158db5131916760a180f119ba03d22c6c46114b515fe10481fb0cdd158e0b4801508e9156e0a1803f00860104358866f07e6060a2a5c1a7035216f229fc00b001a034c040450d86c20202283c3cd06c60d941fa44fb8286268c4d48865135a0bfc0b7867486370c6c20b85071126225417c84fa8a0f050c20b816f156a0bfc27dc6e307be1b8220bc67d0cfe0f7433a44118016016431886290c3a0f8c44c80450bf50fb60ef8c66878f1bd417386e2812b025409743c5803a30021dfcb4303fa2daa1dec3bd03f6080c5cc43bd93d607f44e641e38516105c0f1819a83af050c0eb81ba876f2ab40cb8a7e865f094c1034321915223ac10d88c4809f0f6c0a1804f0f0a1f840b7878085d7090c1ef848a85c30754059408581e203d41cc808482f7041c078417982f205ec09f42df851a046a16ec2dd112222740ff886485bb0b74465820310d10b760fe81fb10e50b4e474889903fa2312168c54b03190b3e01a81a71a2505d61ae83691ae5012602481748597012475842c5809236ea15bc0491cb508b60248d3c841701244124177809231ba0afc04918ed050602482d2827f0124105413d809235f46aa82d282770e5c661849d044603ca088c22702be120c1f6825701fb0e5c24e40f989860a7464540d9806e05da055c0491afa0b4a042c24b022101ee25d843a80ef0ce41914049809202141db807b09f6009c208832500ee036407c87ab0f5a1ee401d8da90b0a02aa07cc4fb01b2021402483b71c8e166407c883f106e03ee19c8c3481f30edc27d8033010a036403084d50a1a391c2c283c7068e0adc27d8033076e050409d813f1c120df417587191abe1cdc17b804300b21e3a06cc085009213ec3ef87d50fb21e641be8be880ef)))) (q (q (ReplayFast.packedGroup 6 0x11b41c0427f84fe1c0433486db0df21b9c1d5829502260b9c1c48123070a168c291427f84fe0ed415286cf075a196a1dac6610da60eb608984ec854b002c0068389054a1c8c32f829705ce1e9c25a42a5871213b43c681130be61b442d182e7070909ee23f80b5090a11b41e784a9054a05cc06d80f1073e1f0c3b3870b1d8605dc13f83ad04f61b9437f86670dee0e2417387a70f190eb631b864704fe1c64320878d07121e9a13fc3b304fd09ee38583cf08fe121405a84a9054a05cc078839f0f861d9c23683a502ee09ec13fc3b507520eb43e286de84f711fc1e784a9090a0a9405a817301e20e7c3e1876702ee0e9413d81350e16130c06d846d02861f2c151878d0be217dc2f48525095e049c045849d0f0609ac13f82c9011610141e681431c92116475283f906b202340bf80510c1d1f2e330865f0f8e196a385c3cf08fe121405a84a9054a05cc078839f0f861d9c06d846d0e0219a438586f9075604cc262826b050219341d287c702ee1b9a3e3c38905ce0d3c74c852689db189c15184ec881b102c206870485230a446168429084e1c1a3e2c6f10cbe1be41c48c708f870f3c2548485054a09fc005800d04d60a0404347bf889a1efa3e0c46117691efe0a1855b1ae606e43dec34102811eee1d083a30c951ee630983dd0c291eae26484c70e051d0619c8cec8e671cdc399433f85ce0cfa39ac2a504551c5e1c887508e271cd43d587408e1f047438e80e70c491916326863b06b219121d8c3b11d2116c62d887170e1e024c38945159b1e0e4c28a8100821b094408647b780620bec19b8ce0816f01b405b8eb68af3374c2bc8d008f6b069c3ff8035187d056e0ec82ab02b51ec610d81568093018c72c4029805234540244009820e00223d7c1ad195e331463447ad802a1ef23d5c16902e226ca3d4c171077907fe5088a0503fe26423d3c5f30b460e123aac5a10a211c96173808f12e91c6e173871a82c305840c0400980120162197c1fb040628e2143c287065d1a3635d86b30caa0d6434c44b98e4a051432886970d1a0d6614f84b881fb0d6405a80fc8e3f03dc3aa871e8f47079c0c04497816a125a3cfc79f0e660bfc17d8ae88f3f224c570816f15691cd6438873510c91e762618c648f370be443d479982d205ac45c4797835206bc48847958f260b4c455479382d205ac473435986b20b246c884b08eb31d641c0478f89860a5c6908eb28f1b0a8c25a478b9a6e33fc62583d3072e34fa3c4c0811a5e020a162cd9505891e1e1ae836b014d03be08380ee8f07100c6b9843b03ba3922001c003000208641318bfc8f03007400b8d388eff098c609477d889a156a3bdc77b10d102e603680b88ef71184439434787860d1a039c17d00e51dce0328d408ee3047407a476f85f631d2070c23901c204023b5c2a704590b1613e82c48ed3127c23f476786b605023b2c3970905176e1cb8d3680e70c4c0118c8500b601cc2ed475f857e0b240dc475d848e08ac15f82068d6f1adc0aa47598b4617ca111c0b50446120a024c02905c60d6c0244225841a08923a1c46308c22ac2142c285040d1c862738c008e2305ac20c46b78122012a354cd7d02bd182e15a812c86130ea4184424d875209322d2c5a5052a0eac06f85110a42048a2b4c1e7049204fa2adc4bb1a150d5e1ab81c6822b0d3c08a406f87be01bc17544b98762024c2148e9086a309540bf433f86a2109c6c98c41067d0ebe14d83af024d06fe15f82c9037d12560fd81ff14d112462308bc288273574648822087d3123c0a0435986b2116c67f845c86b30fa4209845c824b0a54092430988de12d20e3c08d038e02ca170c0dd0472040a12cc259073e043a12bc0ed0259094e1cf82590931093623d84b4822b0e9c08a422186b20b8207cc0df020502d607c80b5020b0e6c1ae8140816b094c12681050d5a096431280f90442002c1e68257046601741cb8141069a0d841af83f90169041607c8221079a095c129824d04b20e5c0a0834d06c20d741af813107f20e4408286070d6e0c241f086b0861307440a188a902da054434c41058e56050c082821906110e4639887430bf508760a1821d0e550c26079875085231a8437984250df109de36181510d410856388862481f303e43ad417584de09dc36c40ff885e06ea07cc22104a6096407c80ff0c46156c023860706d61ac207cc25904ae04c411083cd04a603e414882f10d6205d41b686b707f20f8475388d682eb09641298257026203e431182910d620e44359824d0d5a0f0c1a68221028608cc16682c10c0e05d40e88beb0376022c21083090166125439584ff0a02141423685ed0a26173c08184cb042a1adc25c842f0d750a4612c825304ae04c407c8623049a1ab41a6822106d60da430386b703a205d40b683db01e61ad4070875082eb181c3598143001a1a640548151012221420b6c143059a0b045f581bb011610843b741318016015c1b5805c81ff088412b824d04b20b1c160816d01fe0a441b58175092204c40b481ed09272b7422f8ada8263050c09881eb1ce22c6a098c1310082124a098c00d001609ac098449384d6182a0bac3c302ea1252148c0ff04b2095c11083c306120a4424a4309879a11341fc429186120a4439843098c5201142fd829186da35ca07fc259049a095c110816d02860b3416081bb01fe) (ReplayFast.packedGroup 6 0xe640e0810e82131b1438783cf09521af4547811303d218fa082c04f01c22d240a18b1d01820f3c11780db0b3a03c412580fd045612a41478a8f00ce07bc08980f101ca2e242ce80db15ba2d240a18b1d0c4e04143c685f70a4a049c0d385630c7623340bd82de820b03c42ce8b4902862c74355864d0352069c16f8ba30b3e258c084834118d50396179839d015503860608627009e0f3c09280e10952039407a86cd0d8a1e342f985f70bf217b42d685250b7e1af4082870f021a1ab413782a3098604cc1318d6b01160814119825517d615bc0d08118840b0434356839909321b241c5823f14d607d60fe8488820b097c51640e581c203040278143045e036c2ce80f104960e641158499051e039408285bf04c607be36d869d0352069c1d8410582863a4a072c62709da048c38087090a460e2c6c440e1809e038408280f481c3096c09280c10c4e013c0a1822f0d9a1b143c685f70a4a038407281ef1ad607d422285be83eb050c53841ef824a013c0a1822f01821b14387810d0d5a0e642df81ef157e07f459c41ef8182047c0278143045e1b1407286cd0546189c099800d00ce2fc45fe819d033e07bc49d8b030f7a02b20f7c1f503ee1e72070c627028608bc366878d0bee14941518a21145a049c04581a701c21a6a092c0c1009e083407a812481af035c10441258b1a0374073862d021a07b435a40e182860a9c3af826a8183013c0a186610cd204941178657053a11ec12685f30a2607bc13d80c10c361c741c6823901c2040c5108a13019205a40fd864f0caa093c13e82048183013c334812503de09ec3308143045e195c14e824d0bf211ec261810d0caa03040a1822f0cae08d43e48a21142607dc2b78a2d033e064c0b286530ca2193c12a876a8183086455f81fd018109ee12d8661028608bc32b829d049a17dc23d84c30752209c51d8b490e3a186c1cc80ab17120dec0a08a8f1726128c1a6851b09d6199a0f7c6610cd2013c0a18125045e195c14e824d0bf211ec261800b001a0f3c254872303de1c7430d810d0caa09bc11a81eb104e2c745a48add0ade070c0c981650ca2193c0f1835100a2198c0ea85fe83df00340058723147628b40e5c26313fd049633486610752013c06d859d01ea03c4329824b07320a8424c866508de0e2c3ac8308820b310c07ec1430e6903065d28143167208bc52d82190cad013e027847f016a121406082ab02e603c41cf8767020a05041af80f1073e02d41e6849d1a4e0fe40bd81d918cd0306027847f016a121400680c1057e0b240b980f1073e330c082814105e60d843df80a506950306027800d024a11fc13d80fd018202941b0834481fb156c1af80fd089212c2092c04f08fe041417940c18696013a029c3f90939013e23f827b050e1214236800b028600341e784a3009e0a3c16182ab087602b402987230cc219a432f86550ca60ea425a84290bea172c060864f038a1e3c40487b3034e2012060c0b5028606041ed83f11b26198a029c3cf087602d40a1862700a6319c0c0803f07b60fcc1f88291024a1e342f985f50bee161c2e5852501821a8436e86f306aa3662060c0c10d461a7c1c4834f013903060608d930da9049631387010df21aac373870701260cfa029c62702660f3c21d828700a61c0436d86f90d761a0c35581c50126072c7598521024a049c08980df0c9a18d40f4c0d305bd072e0f787a480a704cc0a184c30f1a17dc2f6852500a604640498429018224dc4a3895f0d5e19cc0fb816503ea15c208cc6990cda07a40e981cb0d4a078c34240c1812610a4092895104c6257a029c6d10d6619e435081c51d65013e13d84a308fe0a1c05a848508da050c0b980db00a6013c09986270182046426182a30f1a17dc2f68525024e022c3c181bd0c8a1a34146813f038607a41ac86d11d6619e20f4c69d1d6619b208cc46d001a1b6c37c86bb0c9a1a0c14a826f051a08f408c81e305961a5c35580ad0972024c0c4892e82331be409981431ae61c1c3868521024e022c04981bd0d550306027827b08fe02d4242800d02321b6c37c864d051a04fc2b481df03b235cc14886970d5602b404980c08233189c24280b502e6036c236814305461e342fa85f70b961494093808b18da191414682df027e15a40bd81c303ca0a440c183db096210142208613011e1bca027c47f04f60a1c05a848508da002c00687230cc219a431b865f0caa0a5c1d4828d096a04fc2f6804f0c9e15a40ef81d903ca35cc32880ad0522194c2ff8091018306244a8404f8386130c14b8eb30272013c06085ff03d2198a029c48508fe02d40b980f101b609ec251846d0016003409a827f054a130c1da83a902320c4c3918297096a17d42f684e905ea014a189c46d02860a8c3c681130bee1b442928359024e1a74045878303790bd61cf80b5093a035463083ef0caa193c33181d31d65046623680db076a0ea413f80f105ea11fc242800b001a13b43918273052e12d42f885f50a3e13a402980c902f604641d183190cb9014e32f8143001a34a4671803f00a6193c2ff80a706a607443c181bd0166024432942a588da09ec251848508fe02d40b980db04fe03c41cf87010cd21b6c1d5829504e6044c15283b90a3a032424e8d2906260de2152c4a30db6044c14a848508fe02d40b980db0e020eac09185230b46)) (q (ReplayFast.packedGroup 6 0x1bf408486a3053e0d342638133001a048409f817f04da19ec12180ff09a615bc27485e30346011437d810d1b3a064c3c386de808b3ad46a486110dbe01140e341a3879a0fec1b48ca482431a8c090815f0cf6068c0c984551949064e0a18193034e06b416941938286064c0b781711259068e00680bf0149067e0d381ad165d064e0a1893502d225120afc00b028600340f281df0306141c041412185921a8c6be820d0cc20f340a1800d0242058c2b481e50306184405283f5011a0bdc428853d10ad04863518d7d0cc2002c1e68143001a19ec086845508a6115c1af83650dbe1bc405682e30e66024c42d410d8cf61bf41e681430df60fdc1ef88e7035222a2084c34d041a050c006819d037a056c0dd81db03ba022c3c380a70cf6070c30886fb0dbe0ccc1218071071e011460f806e820b04340a1810881bb013c0a1805701ea0abc078824b045612ec03c86a301ba03f4082810d0213042449e410d8286069c0d68b18820b064c75440fd801a067a06ec04f00ae03d4157814301e2092c11584bb00f21a8c0bd847d0dfa036c33080dd020a1b4c08681130c8e0b7c37f828501f90436754810d04121ad2086c29f098e04cc11f826f04d215842ae85250ae2068c09041058dfa128416286ff01fb1ad42358e0f15950376027805701ea0abc0a180f1049608ac25d80790d4605ec23e80dd094e1b4a06ec03f069a1bf4263866102660a54131825d03121a3c14186b5047e037409f81c3018a134c30884e9038d037635a86fd05161bfc2358495134101e60a181050375015e330804f01c21b4c02b8079097a12ec0b986c5090603f406e862d073e09640a081f1028600340868ea91632057c0dd86a3035a24f40cfc0bd0149057e0a18b191d5200340628105014a1a8c0d6893c821b198406e862d052a04cc006820f021a057c0628105014a1a8c0c9cea31295057e5a2880d0286202c0dd826d0d4609940d2855e821b050c006810d03761a8c0a881a7035219ec64b895e821b003406281050d4602940d381098352257a082c0c50016050c00681bd03b21e1c02d40fd80ae013c03c84bd02e61b1425d866101c21b4c14a814301fa288c5028a15146e06a435181bb03ae07640ed81dd0d1e19ec30886fb032e065411b816b088d03f607086d300f2015c02784bd02e607c4362407981c21b4c0a1822f0d8a07c403c40e39d52086c516407981c201e437e804f093e03f436986ff04ea13140848143045e1b1402b8661052a04cc1e683cf1476288c5028a15146208444fb81130c8e041407185210ae2070c0c981650d1e19ec03e8289033606041f8841c820b050c04581a70d460acc67481b903b61bc4047861081c7288c0338143142a00f451d822f0d8a198448983af192a038c1cb815e81fb050c11786c50cc20374129862c80f303840278079093e050c11786c50da61bfc08286b503d611ac07e41058cc2050c11786c501ba0434316407980ae03843698661009e127c03c8105050a1ca432341058dfe353c35a4079828608bc36286d30cc207ac35a82850c8e044c4fa821b13fd015e33080e10da60a54099804f00160f3416082cd046602d437e81050c5a067c35a8247049e1b1438e84830cf603fc0e0827304e209d4323868f0dfe01e40f1805707ee1d2a07fc143038a074c35180ff0df507061c984c7057a140c08080c90411067e082862d016a1bf426382cd0582198407086d3052a013c0a1826f033e08bc124846d097619ec0dd86a3038a31cc1ed83df07c61bec6a486de833f041431680b50dfa0384369804f0d8a1c740f5849f1a9e1bfa082c0b50dfa0384369804f0286092c12886c509061ad40f5849f0dfe11ac51c80fd9636087c5d240e1894e013e0708463009d0396355846f0d4d030606081fb03fa278a060ce851355013e0f4804f0182038408280e501ea050c3ae80f1049608ac15f83cf01fa12a425881330c4e16741618253073205040e0817b01a605fc0f78ab314be067c36d81130c9907be0a181ef08be2c6a0f7c133033e1b6c3268683022605a4444419f88de1b5c353867f0d7206a40cf878e83d3050c02780e1020a039407a80f1049608ac15f83cf01fa12a425882c304a63aa45608399028207040bd817f116205a4341846f0cfd0706078839900160f341bc808506220ca417140e5828608bc0d08159072e03920d0c46f08e61b320acc70908f61b2208cc1431462087c588410985e60e6c05541058e0203840278109020a0e64078410582860412084c10902b21c0407080c10c4e013c35181190546050c4a5893d035232f42fb8525024e036c10f8230823303043518093011a1bc408c861082b3003408480ad014a04661b0814082131c04070804f02861674082c22f08ee1b12072c0b50931038e00687870dbe000400583cd02861bc4176835b06c2161417186e9014a30e416b819d0b3a28bc0ac8b0e81c30304027800b079a03845a48add020a03d451d871d01ca038c073862d073202ac5c4810900ce047c4b18119172605040d086f1192a0d6c00e82e316f9068600683cf06660cdc0538ba306da10ca08cc00d0f0e0502084c04f01c22a3a072c0e1009e2a3c02780c101c2041407a8a3b02121b34362870f023e258c08c863f094603943658b89074a0dec638834d024b0e640a04119801a0a0413582c1054e) (q (ReplayFast.packedGroup 6 0x182407c835f0e4a1b0a07cc6bf0d920f340a183f50d8e06041ee81d91662260c5b481a70d35038e06a83cd0286195c332865b0476038c1fa866307ba03e459840e3869a050c1af87a30cbe0f6c1738588818b050c11781a301c2038c01f80c50cae199411d838b0202194c0a881c500de2cc433183e306d2196a080c23b02860acc0de81b9085e070c33183df00de03e610c8b9a818b00fc0d1814301ce1b241c580f9018a1a6c15981bd037233a4210842f03b61b0c363860907be023c20940c5848600fc005819d038a040413680c509820b0c6a986c707be01bc4c181a716d1031600583cf097e04fc22780c5086e0d7402d4101838a0a7c12184c702660d34269856f09d2178c0e382eb0c120db436340f98266050c16082cd058e09445f584c10d5a03e434d40e3828608bc07081a30786043c16082cd058e09445f584c101c604cc073869b0d921ab407cc29f01f21a1c0a28abf1276069c56640f9869a0f341e7819b080a0cb4225841d0d8e12842dc826f0d79038e0a186570ca608740a88abf02e22cc2053c0850052013c00680a50566038c1a080bb014d038633880e70c9d033604280970052013c1e68143001a03343c380a50566038c69b8341085e029c1fa80bd14aa04240c18416819b021404b8029009e050c06682b3037a06e469b843103b2076c5098a211246068c52a816b0c9e19e40478600819b03840428097019a28b451d80f903961a72066c0e1010a00a4022804f097a12ec2418173049208cc123824b034604c4084864f0c3a19cc337866d019a3aa43cb8a28819b050c082818904c616940fd80cd1402143c48640f9828628b451081a71245038e0a184c10376368424140a5801a02941b080ac81ab0e2c1c486e2810b013c253849f01ea050c15780f1049608ac23e84bb01b6025c014804501c603e404286370c9604cc1d58649098e0f0c1a6800b02860e042d085d71a5a149c31e83a10f2203546ca864302ee0d9c2838d04810b03c4005800d01a602146d980c306561e2207cc00b001a0e2c1c486490dc6034c1b583630f11038e06d8d7d069a038c13980f90756044c14a81230a46168c1c083b907160e2428e86e3019202141888db281f304d41a686650cce131c1c583a507820e9c32f835b06be0d741b0834b0cba198c32d85ff0116101c1ee84ce81c704d432c86d70db20eac263838b074a0f0204bc04f028611b404b80f50b9203c204bc46d005235f4022804f028608bc253809701ba0df4071846302322a0c32b86bd022618fa071c0d302360b1c669409788da11e40a1822f001a195c35e80970d8633a41b0869b0c1202940468dae812f195c14a814301c636bc049809681c7195c1d5800d01161e1c09386bf0a460e2417385a306fd025e047869b0c120acc02bc1db037100a6092804f0052015c179830b0d51015e3ad804f00ae00a408083db008a037407a83cd03260fec1fa81e70356038c1c5809681c706ac3ad83cd0052064c1fa804f00ae040402280dd01ea050c0e080e301f2285a0e0c75b079a00a40c983f5009e015c02280dd01ea28c407cc3c7085a0d12071c21b01c6292c1e38ce9085a1a9c0d48a58812f058c0a18473047628ec5168a211426292c2458213007a175c29080f90c3618a41d582e7024e07a403181a7012d03e624585e10a06175c0a18515020607ec01f80f902fe093c32a41ab8eb600a41ed804500ae037407a804f0c4a1b2424f81410d960dcc10486ad03fe11ac197848c834b050c00681bb037a076c053410187d2120a014c0570052125c3b281408053011402b80dd01ea050c24181a50052060c338864f0cfe187414d838b08e608ec4438a3b145a288450980f90a220404064857e81f30eac29085a1024e0e1403181a70ac500a602b8483008a037407a81431d2e00fc02b8483008a037407a800b028606ac0e08a3b14aa064c179805d00b2292c0f281810466093c014838d0206140c2f080f90cca07d432a402994760034314862305ce0be40fd862b148600a44ce40f987560e3407c85110b420e020f4c1271ab2023c3108ce90c5507060c980570356011406e80f5009e002c0a182f300ba01640f28181049e070422f8a388383003410d86570c4a1b2435f86ad03f607f424683dd0d8e3ad4217842d0d3602b436180931b6106ae241804501ba03d45098a05141a086c36484871421069602b804501ba03d40058163021201740c9c395028104260a18751034a042206ec70f0e3a186a02bc045009e002c1e68143055e015c1668233016a0924123824b01e208bc23684bb028206ec1c3839500ba0fec22d80dd021b050c086879503261d440d2c1690e9d064e0a187850f5604840e2815f1d5206ac0c980df0cca195433183df162a07dc63941938f56050c31186310c5e0f7c1758b150bc607dc2b7415f83521e62090c65301be1882086c1430212048406f86650ca604343314121828618c43178621021b0f7c5648af703522ae2084c1430ea228040b78a0c81bb050c327861d0cda037c06e8a03141e06a450040dd8c3a19bc33f80dd072a105a06eca3503f6145202bc04f055e050c114812501e1011602b80f1024a013c02b80f502860abc078824b045611f425d80dd008a04240d1815f18cd04267548143030619ec3cc888f02de2b22022c661055e050c115846d08fa) (ReplayFast.packedGroup 6 0xdb402a814303ba06ea022c029056a003421e804f008a0d7c6ad805581523542022c029008a022c6a84045808a02d402b870300aa0b1c1668029087a10840388693033610142de4071808a02d402b870300aa00a415a843d009e108402d86ed011a0d8c2838d5d0dc60214265841680b7102c2de4057808a00a415a843d009e0b1c16683c30016003402b832500b60d041b785ab1a1d016e6a8802880af016c02a804500520ad421e804f058e0b341e683cf011a01c402b868a80e3173c28285c50b3602d4210834d079e0d6c1b18507086e2fac045808f010a01c433d40858016050c042408f83a202c2046c5cf0a0a015401482b5087a013c022834d079e073439e835b086e2fac04580b080e319e408a867480b70154014843d008a0b1c166842100b61bec6ae818507ba101436f819b09620d8c347840d0dd1016e02a8029056a10f40278045058e0b3421083c300b601c4046819b080a0adc0c286ea811b1a443458d5d06c60f743444071858e10841a681cd00e235740c28d2b07ba101425886ef06c61b92038c0b5069a002c0a183cf0dd60d6c1b18507086e1bcc3708beb05ce022c038867d010b095403cc0590305016e02a804500520ad421e804f08421cfc19282c7059a016c0c28407080a066c258869480b70b1c16683cd079e1a4402bc5b3033501560228029056a10f402782c7059a0f0c1e683cf0c220154301819b056e16ca02ac0b50c2a184c1638421069a0f341e78191039e015430b84b1080a107c221835b06c6171421b860f0c1a166c5f5808b0229015620482791a56171c2f484ab0b1611ac2fe80d70c0d013e1b68054808b00a421e804f089a0f0c1e683cf093232e41fb804506ba076421b4055879e0d8402a809f086d013e014804f1aa101560a183cf06c2015c21b404f8786126c02a814300520ad4115843d084235f41a6811d01160d040278181027e09b402d819d1ab6027c03c86c50dfa19ec37d8611047603fc1ef808f0272024a03cc7ab00f2023436487030c2a11e40424093988a104c10b8748810b050c04280931d522c74538806704c61372049c13903a608dc0b5816f15ba08841098d86810b050c042408d869a024c04686c3012e1bca049c24302861824309847307be074c4218b3119062e6a046c34d011a0d8c04986bf0dc2025e239808e812707441738070811f050c047408d8286023436080930dd5023609c83a707160d3424f809708e61b1c04686ca812f0e2c1e083810742168438285d705d5024e239808f87be02165988afb02d2104a03cc34d0ce219fc33c867d0c020e2c23983a7027201e41b18677011a127c34040798cea105c1738bc480b70d0400683cf01520db421b404f86820034027405580520ad406d812c809f06cc05f80a8808b11341e6814307ee0fd418a817e805300a41e18097016a126404b80b5010a00a46be8045009e050c25e84bb08fa015404d805b00f2023c048c1d90375023e052834a811b0e84264840709a212ba03cc143034a029403c865f0d421bcc26481c9011e183c0468911121e06a448f408f8d861a8414c8133015e07943a68c63027e0e2401f805104da18ac17082391ad901e60d280a5069a01e4047836b03ca318c0b0813f007e01441ed826d0122024c34d869f0c420e2404e831d05c1024632b86530cc6186c14c81c9084e04dc11c8c44811f023c32980910bfd01e648b891f066e246202dc0291afa021404b804f097a12ec23e8055013601140058143014e01e407e80e100b60d7418a80cd018a037407180e7011e24340b5891a811f024c047860481cf286419c890e81c7050c30786a104ee023448740e1810a025c0148d7d009e12ec23e8055097a026c05a83c3079a037e1b5805281bb050c50b8a0902d6291a053c00b079a0964053836b06ce0d841fc82e3021219d438d8678814f050c00680a70f0e0d740de80cd01be038406e804108a2183c213861281bb050c43b887d01ba21fa070c143042a16c448740df828628745078169110503360a181bd0c9e180433e86790cda109c047891e814f002c1e683f90e2e18743008675019a010c1ad888110fa0b8c3cd409b82860d7c1b68369034a026c12c80a7019a0e4443b887d10fe220c06ec33704ed033638f861c814f02d40a180de81370db405a800b0286029c64e87a280ab013c04b847d097612f405a8085005235f4022814301ba096401f807901fa026c02a8051019a037e1f887a2819b0334329865b0bfe198c1a5865f084e0b9c0488970819b039c34d86c70d7e1824046835709fe166c066834b0d8503362138114813703f401f834d0016038405380c501ce1a6c363809b00b61afc1b0838907c21b0c04e8c7f1b25026e0a1836b06ba1824361808d084e104c04d816b126d03160a186570ca60544062836b06ba17fc0fc865e818b198c75483cd0286196c1fc83e1033e2512053c00b06da0da402d4097810a025c0148d7d008a013c0a180cd014e031425e84bb090606f40b982490466091c12581a3024204c407180df071a193c086835f06da0da432f83910bfe196c173809110ad038e09881a300160f340a1861d0c620e2c086835f06ca0db41b4862b05c60e44208862905ce1cdc46b40c5814e03340428097005235f41e18045009e050c11780dd018a0954087803f00aa014407180e70d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x14402982cd033602d402083cd079e12c4027860b1aa2088c660805708ba064c1fd4057879e10dc04f8055801a002c03f405180a200a2029c029049201461608074808b0f3c21b82f3090601bc14880788083010402281e300160d94006836d01050116020836d06ca0114014800b001a0f3c25482a91d860202027c2c705823432020c029079a050c02080b5009e0dac02983f900a207940bf80bd0129014e02080b51c69013e02080b50786015c02c832d00b20d8c1ad8325005201140208055016a35f400583cd001a013c03f819100a601f40eb83f9052202a4038407d879e08b40ef84a9051604fa038c14312fe2f3c5b28bc10672067c6584053857e393a027c36306b600a4006804f015204bc04a82bf00e1013e01480450082015405a83c3079a013c0294059808a010405a83c300b2121424c4059808202d41e1802900160f34156817301da1d4c03e835d00b20fb4029407d8052011402a82ad0ea6075c00680a9025d016e19c8ce080ab002c0a1800d079e10d4219834105620d6c1b08d9b010501060228029079e010421a843306823392020c045005211fc020808d00de002c006805500b6021414882b103ae01f41b1808280fb00a4022847f00820234037805500b6021414882b10286075c0de800b001a0dbc03e807e810b11fc046806f00aa016c6be814306b60d7404280a3037902161e683f500160b8c037847f028602145988b2516560be437386e1084a1a7a042c00b079a0b8c037847f011602145728aef159a0be40d4869e81170f341fa806f08fe2e6c5b481a90d561a8c35386a50d361a7c1d4823b042634246ce4085879a0fd4005800d02d6105c12a816103be020a02dcd7d00160f340a18b0317962cdc02d808506660d6c1ae82e307ea2edc2d78be480b7050c59b8b03056206f40eb804f011632945f2816b0c0219f420b866b06c6016c33b4085801a02a4042408d82860ab466d40859afa050c4c68b6d17962cdc0d386a106722f72037c06f02b21bf203ccba316062f2c4f881fb1d4d01561b080850522015412a805080ab0dac1e683f508fe01540468e8e80ab0f341fa847f011d0106022847f1afa00a400583cd079e01041b5836706c20fd4171843300aa04c4042829100f2023e341867f0cf6105c2378be4810b050c1588cb280f3050c3ca831b15ed01560a1805503ca060c02780f302c202f46db4041808a11fc014800b079e010402a80f3010a016418a835d0866013c03c812905820b0c0b04085879a050c1e7818307ea0d74219804f00f204a416082c302fd01be0d0870108e21b1202ac2ad0e29013e0a182b101210106022847f1afa0d341e78131009e0d74219806f00821a0c300867d0cf619e41d481d508de108c2598bcb17ba17d419c8c5a80830114098804f06ba01bc652847f0286021438386fb0c2618bc23781d10082015444f816b115d02160228131009e0d7403783cf08660bdc652847f03a60f7c04980550c6a0214047862a80ab010402a40938c3218443a6846f011f108c5f2406f879e10cc65287090e061854318867f0dea01042118092809f04c4022804f00de0236046870307c21b8a046c3df07c61b82037c0450262013c1c88ca508fe23ac03780858c5a18d4237863080df22640a188a902ca22e46be88d7008a11fc4758321069a00a402a87030dfa1854364837d055a08ac047816d034e039202ac8eb008a015430c846f0c21015645c8143115223ac190834d0052015437d86c5055a08bc11580db02da17bc0d386a280ab35f446b8045069a00a40d0837d055a17bc045812e809f329423f86830cfe180433d861d082e19d4237804311d501166be80290016050c00682b5008a11b425d804f00aa11f4042860b1aa2095c06d8223011a3294098806f066602ec05481bb03ae0b2408d808301920d8c04b867f0c3a105c1228514812f050c1c88093012e0cdc45288d702d6225204bc14311c21cec45340938286226c3c988aa811b0f340a1815b00f20dac0f28c8680f3002c1e68143001a02a41ae83f500f101be037808b069a003465281310176023405480930cfe180433e875703aa17ba046c1430376028c164808d0192046a049c08b1afa0d3400583cd02860034054835b06ba0b8c398808f0c2a184c30687b903a61e7c2ef808b069a050c00680a906ba1cc4047860d0c0a1ee40af88a8811f09040e880b30bde140437e851301aa040a037c00b079a050c31686310c5e18ac1c5835d06c2028c1fa80590bf618840c181d50c3a10441c882430f2a057c037408d8dea18ac379867904860f7c28a4085810a011425d8029056a002c006807f0102075c1ad8c1d1aa1021601480bb1aa1015624f805480af0f6c24e4055808a120c05a84bb00520ad402a8d5100ea015c05d800b001a020c03ec143001a0d6c05481bb059201c6069811a80af00a415a8289027e078408d807d0a7d01560228483016a013c1e1800b079a003402a816300ae037c040405782c602d41e183cd06c6014a02ac00b001a01541b5836301010156005800d00aa0d6c2864055808a120c05a804f08da00a402a83670176368c07980db00a219f433d86770cf219d431c84c9074e1eec09a87c680a3050c0f2805102fd0156014800d056a011425d80550016050c0dd81bd03ae02e2027c045097600a415a800d06be) (ReplayFast.packedGroup 6 0xf540768a5d14ce2994182806b0352298c01e816d066e15242c8831f184a0c94664802705c6160c2e041b9832e14cc2728e17185d06ce26f8daa804b00940d9400b80163aba0d9c00b180506ae0058d74834b002c1ff41a3801632320c2c00b18f506060058828801f002c007417780160f420b6c1a9066e05da0acc16b01e9050e17c8d1b1b9a15d419985a9199e35ca09bc159024e386409e816d026e050c1ec40f589c2302429d80f4828710140c24137824e04cc0ac8e19027a05b40a18137097600741e5818102d6068c19381a5007a15cc67585350666169a0d2ca7700d6163a0d1c16b153a00f417c8103151214c429d80f50e21060653c8aa5153601ac0c0414380161e2c0a141a180161e2a0a1c12702b606845578a9f15160be40a141a1833e066a0b6c00b18920f442008137152a2a445498a9702da29d209bc01d03420c9c09b816b0346065c640840f05f210fc54f41a394ee29f401e833719d504de53c8aa7026e2a6a0d0caa515562a740cfc3370b5d06160c28e3e82b72a1c2308aa880e301c427383c482b3002c1ed812718ba386409e815902b6049c0c7819f007a064c03580e2833f00743eb87d3154229dc3908070830300f4071417f841a312a0acc00b189205fc0c0801d064e064c0358197033e2abc54f87db0fba0564038419f8572066e7438aa0832729fc2308a7282ff002c62e8c4902fd06460fe8c0882b7056c072418f953206162308a8082ff2a5454e8aab1c9629ec00e817e830329d454b8a9103520cdc04081770a9105fe01e8337035213540bbc5bb085504c60988c8882eb2a1c5468de1133d05ce0058c5482db00f421f8337035214e20b0c02f02d205820b2c00b18bd058626f8eba81f70c9c07d413f801604fa0afcaad02b711845444159807a13820a1c10303fa14c4388413f911235d44934137832e0ae2038c06b00e103fe01a80fe826704cc09b413980d6038209bc743151d04d6536846114dd04ce231845f151904c6004802103ca09240c0412f8016089c0888485094a0f42096c2fb195504a601a8c22824f2a8c5424125844e36e206bc3d701ad048e25d8d37072e38da08dc3370352046a090c1fb1aed03c617c805a812b0254078411b807a0bf461d806e823301ac0c74117832e1ed208ac19705a1044e5f98eba821f002c62e410d85ee327a085c015060103ae10f80ea82132cec4aa81a7161d041e0b48418820b065c2b54033806603fa081c4e71955040623383e681ff0194270405b806e019402d405d87320c5c02e40fd99f214ea07cc21b04c60dda07ac1ed02ad03be0d78e45189e02ea076c00b189103965b38e2501ca394409e8dd5006e0ce457e8bb1003a01e2073c11d01dd039607380e51c4a2d9c0358afd1762007409e8dd505f600c46b240e7879a35d2072c8e907a623b2071c01d01c3138c06fc57b1801020e10c808281bb018c0d38c1a81b70cec0d68c1281af0f541e68d4b07863aba06ac03b05f23382069c031007a2232068ce1f15ad033618182f28197118458040c988be2e2204ec2030139031e298850b01a1031622f8b9e817f39b44b040bd809232d405dc061006633f205cc1ad014d02d62308bc8816711842318bcc816305ac00c8c071c09029e0198e5c814b098c08b40a388c22eb2050c46112d5023e0cb808e813f0cec047409d8122328c298409b88c22ea2021c09b008624fa04dcb09034e06b4590409782f6041c04a4093844e03d2048c171002a052a047c0630f5d023600b876e8117019427b408780620b62042c72d0e71020e0318e9a810301ac72c407f80d60c8a03ec34305e101e60358c2080eb098c0f94071803a065c298854f182e05340c6818b047a07140fe82010526099a037c02f1c81015e4ae84631311015619e833917a9014e131854280a3242422f8906809f11844304043808625a2022c46112a5010e0d4894c808301ac18740299316117c4c6400d931611844af400b808601040a0804f0052002c00683cf07320dcc1cb8d3700a203cc03a860b17c60afc15884350952046c02a84b0808701040a08387009e00a402280db00a611b41cc839506e60dc41cb8d55041211fc3b48345094e015c02186fd0d720f1c02cc0c100de2e1a021c20900861bfc35a86d31a5a09d423585d90bd212ac256840507420cc43744043848a082402c80710d62010c75381030eaa0e0a038c46b0dca1bdc17380c100df326456840599aae175c2ec85a10bd20e0c1c08ea707660e9c0ba84ad0ded015e104862d0c62188c31486330c5611ac17380c1170d010e01f8047008619bc30381e518cd014e028839901e5011602980290c1604b415683cf17c60ac415f84a900820504027800b001a0d141ca8373072e081c258811b008a01560f18415010d014e0208d55028101460a18eaa809f013c160804100520504085812c809f013c0288c9f016a0f3401482c1058e335403a824900a20fec005805d05e6091c020814106e6046c02a805300ae187433786750c72030406582fd077a13ea02bc1430e26015c31486b10196190202bc143008e1e7c3d4862280ab0f341fd82dd0d7219bc35886af0e560f8c45c82631115014e0a1872f0e9219d2028c0410325013e02782c70082046c1b98140809f013c0298041005205041ca82c7059a066c02a80a1018d013e01482c719aa)) (q (ReplayFast.packedGroup 6 0x35ec4ef4147937235ec4dd41318252006400e8083018607b40988019034e1184001899a826326e44c983d501de03b44e040ef867603ba094c0830186018401a81290212018401a84d50a6e04c405584911bee02c44cc41319cfe00d403084db0a12118c098821b03be07ec6f6809482632da405889c4825300d40308109021e02ac23081ba81fb135429b80fd02d61ec405889e881fb118c5e940eb88c22942041c0c301fa020c00e8375028e2d2a041c0fd0186018401a84d50252020c10b818f01f203ac11580fe81f3053c1b981a302f604c40a08d5106ba0da467284388107002404140eb80c203ac0d380f9194e294a075ca2701d62d8a094c1e1006a018426d8519001204a207ec0c301fa07e400c8e2683f3018401a84d5040a085c0c781f901fe086c115c16b149a2d740d38ca6843704ec69b41f980c200d426a853703f2069c07c8d0717a508160f680839c5611840418a5083db072c1bc8399012903f607e801d003227746bd89d681fb03f40f0c13d040903f607e80c28253369c5a980a5148903f61058e828187030c09480fd003a07b402081e0842b2d2422f8b4683db0dd45b940fd8186045c07e41e186ea2cea07ec0c3025200d40f080fd0429078659f80091466382c5c780ed034a0782094c129003226dc02089ca8253018401a810900c200d459f81a708ea135c094816b17ee2e3c5c58dfd034a2e320f0c061006a135426b853717ee32846fe820d149e03ac28b81e117b1072e64283710656050208bc3390335042619c8c208187030c00e814f0456072c04b81ed06ea00d40a78b3b021228bc5ba8b7302d6341c08b853b16ee13f405d8b7b0676117c5bc81a116f907b600e8305021e1c9c59d8109145e07b45bb41cb803200744db89c71b4e086c0e5422d88be2eba115c0c3003200745b883751391030e09e80c281570c3405540c3818605d2114c0c9170d088e19d819a8443018401a810f16e203845c140c39b4e030a0cdc03500c2308206bcb3b01c22d0a061c10f033500260d1837302820c54061800880830ce40d38040801703b4005834701ad051e1318377041a08646448a3e8083010403f81470b2214dc15d421d88c2239210dc307193d084e09881a2835f100c0c2419192fe257c0c8898a827f2de45ba816b01fd026601e806109aa30cc19e81af1c16306409f8099042629320c7cb5f031e2f3a10bc12918322d7210acb8b1c9a2cfa109c20d0ee107264aa81c912d508464ac820788c225ea013c027001d081601a8bbb02d603745a941ff88c22f7a0fcc46316c5044e0b48112832305ac0c841f782662e3a0fac9ab00362b7a0b3c461125504a6287833d032e06a401a80630a1e07d469d80dd09aa306409481950536170c0b38c33197e111c68c41f580c600d40d384f883e7018c2a241f1867a1dc416740e7867a06bc6548c53041a039a0f7c93b08be24e20f6c333017907ae0d5886a83d300644dc41e3803a37220f0c3330901072e4e681cb139d077e47c89bf1d2a27020eec3e50a96012a0edc19d015107664ad84611301075e050895483ab23240d288c683a7007401e81691ba20bec35b40eb86fa03aa0e8c03d1afe13542db8566839f25b42318954839b260c231895a839705ac08b41c983fa07020ddcbc716b2065c0dd419b97062cf40cb819a83872f1c5ac88dd032e019c08541bb96b2143c4b9419b967a143c4ab418f82d603720bacb8112ae2cf40b5815a82bf255c46080610265056e01a80dc827f0184094413581362dc2089c1131bfd04ce0b487ad19f5048622f8b5881ef03dc090410399460402066c337184101c617d8c7c807f04cc0388e19007e388409380cd026a01ac1ba84610376040c2988c36826b05940e4413394e6049c035807102ca386401f80cd150627dc544803b032e0dd45468dfb133d00fe099812f007d040e55089fd026a2682074c37d01d1035619b807880e304cc0c7803f1c3201c4093812f027e040c09e801d039a035420184bb1c2224940af80e102e9035600e812701aa0c9c68d85770af62fdc2c9853302b6337c675415b824e0cdc2e98a7c81ab392c55589fb066e035209fc103027a072a081c13d0336056c081803b13fa11844fb410383360be40c9806b003a040c0e1813f067231f20e1c46109c616640d081c2827f2a34080813e839b2a944fc8a79007604e20e5c01d14ee2a740dcc06b02d901c60388e1882bf00ec01b890a80e3049c087801d02be064c03580df03721f443e78071151907262308aac838f0fac2ad41c3954229fc5f78aae803f007c007418380d6380a080c1710a6216d4080809082eb2a9454e80f1125105b63908e02826f00540b8802b181104d600c8dc0807f00fc09a40ff8a6e05fc613403f8266071c0b68137024e060c70c815b0336070c01f8375039205d44cf8531003203fc09f41c98376118470a89fc838700f40b583750276120c1068deb0a6a06ec29485e502e9060e09b8133038e05b40c1812702ca38641ba8371024638dc253815b02d6066c01e81c3041206ec24a85e503e21db20e1ca8b1112070c54441c7826e033606680aa83870bf419b8cb6838300bc1fe416d826e049c0b6830502ca0f541ba80ed032606ec0e0806b003211840fd8aa1076e00f460241c195062a245458337032e06a402041bb934211844cf416d82ca) (q (ReplayFast.packedGroup 6 0x25b2028cdad0381009e028896500ae017c013405792ee01444b2803d12b202c41ba88fe80a300f40148067129d003600480ab008204dc034800d06ea0724021c069007a00a600a84e30af604b200fc33718f9003609b8069001200540b480ab007a010400680e101ea01a406684e112aa14c41ea80ed120a34044c540098012007400f804106ea075a004c01f001202ac01e80410052084403484e10a76052c01e8069019a010c07781a10321010e03480e105aa138429d895d028e37dc4be402986ea084403481d7007a0384006401f8082007c0208009015600f4014813100d2033427084d50a7604cc077804301fe05ac0ec4043923e257c70a897e80530104055803d026e01a4066800d01c236b46e281d707aa03b44a8400d821e25742308986801302ac020800d0052007400480510086013c429404386e605040a7817b042603e42668ce506ba0c444a689690086255413183370eed01461ba896480130dd40044029801a02ac020802900a201a401e84e109aa033429d80971b8e015c07f885e80a30104055800d005200f442c897712b2068c0b5805f01e900a6028806906ea00a4004c00910a900a601e80090051014604b885880530334070885f034a2172006c041001a007e00c80d6801b0104055803d001a007c03482e5019a00a4028811d0016064208ec21b12d1014601e8051023a260c0588962823b118c22f896080af218c4298dc70f6100a603480ab007a0104271857b019a00a402b81a105b60be44bf4057808202ac01e806909c214c46d68711039900a607082d512fa04740b58128803f23fc42c897712b2007c058400d8156010409b8069001a007400c884b039623f2006c03d019a015c014800d080606140ab40298052100c0c281ce80af0b5401e80cd01c2015c087898502af34dc083c48f06f1015e01481a500ad007e02f801e81570104055813d020d052e0a5837512aa37dc4b3414b86ea24520a3c069122a038448e413780820842099c8f511f637dc480413191fe24644bb8e1512b104a6270853101c238144ae411d91fa0384481411782d200bc07a410792de255c03481c103fa25ca055c041015604f442b40ab808202ac6ec40ef81de07340b58d3108c22482077c96312b6244c0b5803909be302a06bc90708c223ea041c46112e50106041804101ae0dd407740fd91ba118446040ef802a00746ef40d78082020c00c80150ef5026e6188dd08133082c46a40838106010404c809b00c200d426a853709e2138c2c2837501ae05a40e987b1184e083408480ef18962eba06bc03500c2042410e409b8132010404d80d7006a018407e40d7827a018401a84d50a6e235c0b58e950f62055c46d817f11bd026e04c8061006a020c02083750136035c73f810f038207f41df80e116a1035e01a806101361384298820b06ea2e9c08381fd177d026e1ba803500c2087473f810f0135026604180410132018401a84d50a6e13c4271858506ea035c0e9810916e5035e03080350187042446140998106010404c813d02e90266030803506ea02640618169021e056c06b40c386ea02640308035117e043c07088c6813722cc07088ba8133018401a84d717ee043c5c68dfd167d020e04c80830082018401a809b0212018401a80c301fb05a407a40c380c200d423180c3016204f443640c391d6088c09188e68137018401a80990212018401a8083013605a4061813d00c2016409b40c389c214c44e68d011731026e020813d11810266041804100c200d408b809b09aa026407e80c302d203fc01a818e8137010404d411780c200d404d84e10a62030c0b48e0501bb04f44ee40c391c202c4437409b80c200d42708531118605a40a589cb04062e42041c04100c200d4041809b0212018401a84e10a62135429b84f11cfa16141ed80dd080603b40c280c303a6087206ec061006a135429b84f11cfa161410e81690266074c06e8e8d030a2eaa04dc083022e020c02083db00c200d46bf84d509c2161427885370a62026c20180ed030a030c0e988c2818723444eb80c31c65026e030809a81df23440998baa813707dc461408387b60104030803501361384298808301de043c182811d01da118c098812901c206ea077c061006a03bc20181a5030a03040e088cf01c22362077c0611cfa166401a84e10a6203ba041c061006a1384298820b01050476182811c8107277446a8169010504a609480e48263176c1bc412993da030c477411d86f20f0c1a482ee8233117c072409b8082082c04d83d501da057c5c240ef8ee6278446d8bc9018705a4680409b80820884105806113ba23540b487ad0a62020e6808bbe8083018406180830082046400e812901360ce408e846306ea04c407781bb02461f0208ec14f06e605ec07c81410426047417b83110086314a04dc0c30082046400e8375027a026a094c01d00c200d41ba8129067200242318147023e08640778c51033a0dcc0a0801d03761df43e041bb88c22ee20a3c375026311845204129803a04a208cc08300c200d408480c30106010408c8097027a018401a84d50a6e39fc5aa8df7144904660308035021200d4030811901c204a66d383750135046673f810f1b4e2d5a020c083018604a409881190082030c09480191c51046600c801d006a051c0d382630232152429b8d0713b2) (ReplayFast.packedGroup 6 0x6ac1a581bd0eea033c3b082df08d21de2011cadb004600ec0988a0480472b6c0398ad515a60cdc01c803f004606ac49881ad0262281405d811f025a345c1eb8ad6826304bc73b40e381c602e4035889100620dd400780cc81c72b4c05cce31026200fc71680e3066e06ac2308a11017224e2071c12706ea00fc0c080d508c2038c07a8a10826700dc01d890c826338b4098803f030204d4131806b1cf206a42308bfd026624e209ac037007a24b2099c20d03e104c60978c10825b313461985810b221742094c0cb15b1049e018803b10e904860d5889482370cf46f840af866602bc0ed411780d6395c093411388c63a22085c1ff172503e613181f281e703cc07c400f801e21a400a89a6801f006400741018202007400d89908203281c00c899681f307a456140f7926200744aa40f5867602e2044c1e3011103ce00e801b134903be077801d002e2242077cacf002a22fa06ecc7901b9038e071884f0032212a071c015002623da06eccc71569035e00284928163106c06f408b835a022a04dc1711a890266231861e810b38345874081832e14c42a781490aaa020203ec06501c101ee193858e80eb089c644405380ce014a02bc0170f6d01464a4893c808705bc17f8ccb03ba01ba007c013112100260d588e4800b0014004801d00320054012818103d500160288005001e010c7174051801e01ec0288043000a04f45dd4051801e015c01e803f00d60144270854f1bde051407a4057800a003c0218461027a2f0a028c06b09c21564029807502a203d2002c009004a015c02880051379015e02b800f00f701f401f405780a20014004802501b901460078051007a015c01f4051827a014472f800e80a30024007800500a200f4017813d004a06ac436405f84c600fa02bc06902b101460b5805e800b0144007800900ae001403d809902d6179410680f701e501ee075800e800b003c0b58e050a5e155c2968bf703f60214002807b007d021600780390161015e004808500ae026601e802f027a06ac45a4057801e015c0584085801e05ac702852f0aae14b45fb81fb00d602c401f806900f7098c0a9807480a3003c0288e2b001e05ac698805780d200fa028c00f02d634c401cc067007d003e004800f003a006400a809906ea045a007c0d7001e00e4021807b00a202140b5805705fa3af404d80e300d6328c298853b0b6a04042f38149199a341c1f383e50ada11940ca820f0bb206641dd848881c72e446e780ad86ea272a04dcb7316fa046c09f8b790a5606842f38b7680af02140b5805100f6003c01c800901320dd402b806b03560b746044099835622fa042c05100f6003c01c8043001203e45ba8b8b02d201ac1ba83bd1811014603d8051001101ee06b800f0072010c0048085013605ac17c8763035602b42d7833300f601ac68e833519460404298853b0b6a11940a48d0707ca06540cc407b8ec62e4c04c819d035201ec5c740ad85f205ac46188cd033e347446481a1118d026e07c8b8b02d20bec04d8d611a3a2e5c5cd81a11729021606b800f0072010c59f8b4102d60be40cf8763168a2d240a1832703422d0a03dc40300f5003e01f8043001e28d40b58a3301ae00240348a23035621e400a811b05fa28dc01e84d503a2038a007c03f01ae042c0898009015a0094089806702d6002401e82e500da06040d5800f010a22fc6e480ee815b0074033803d024201b40564121807a04760d580291185044e01f800900a200f40048b3f00d2044a08bc1ab10d1044e0d580291161042e06b803d008600245c58b4100d603e40c0802916e9035e09e80d70086002459e806b020a060401780150e5e12dc5b841058356230207fc13d167903f60908b5a81af002406b8b7f195a2e3a06bc0fd001200fc07f802f01ad03fe08280ff167d041600e805681ff019c0d940fd80862e2a056c16b09c2136c61085310a76146419981491a0e06740c48551015903e60d588c481df34d426a40e381fe28ea06bc1ab118501f6033807c8157007400c89d680bf01ac07a4043801206040218015003a017c6ef40438086060400440438156010c01f800901ae01a401e84e10a9e017c08780e301de2cec08b88b281df390c0cb810b117d038e0348b4d00fa2dda06bcb4b00ce00f41ed84e109aa14ec0d588d102d23aec5d580ed01fe08b471940ab808600fc0558069007a0334070802900be035c03e81d481af22f40d288ba8157010c01f8009035602ac0338e2b1cad02ae01e802909c222dc461854f1c86043c4714021807a335c1e4859105ee14dc010409b807a0cdc04d8eba81330bec0b4803d02aa3ae429d407d807a13842ac854f00a603d46f78151028a01d2021c13d00be00fc021813500fa069407e802f00d2038c73381c280fb01f40348117001901f603488c1167a05845c2404380fa017c021813d174d010e01f813d0085025e7218bd6808723545a9816900ce098c082804280fb2dcc004803f00be025c03e802f013101f65bf810f1b0215ec055807d05ee32aa055c8c3171e044c5c64097827a2d4a02fc1ab0011015e0c08b7280a3060459d4043821e2ef2010c021044a3222004c009007d010620184bb0b99009e6158080801b118446e4009808202ac004800d004e01a40218051002a00f40668375007a005426a816912ce25a417e81d101fe)))) (q (q (ReplayFast.packedGroup 6 0x2e2c5c68b8f011e2cfa00ac00d002a00ac0b984610132261c097897b12a604a4490402b802a00ac006803f00d2118404c898b025e36fc066402b840e00560068015005605cc006803f19f2153c230809716c100ae006803708c200fc5b080f917b500a6030803e802b0ce403280371841003e00a802901de0dd40074029807e011c00a800d0052019c4ac8853006225840a784e30af6117c4b1812f122600ac66889550e8a040c02b895d12b606944af402b80ce135c5fb80070a5225843d087a5019a257c027817312b900a60238015001a00cc0338df30056010401b806700522dca020c03700ce030a019c04700ce00540068df319f216640418033008a010402d8b9d035e024202dc3d7193e03b417b805b171d02465c68741172901062a78531032e179c024845f17fe06740488b9b171601045cb4091835e0dd44e840839c7a230a03cc5310a9e05242aa8048809f019c0cb8dc5031a062c0a4823d040209840e281b0808f005453980151296018400680151c762cfa022c06117222e8419c8ced035e2e62019c00d19f214c4030803705ca108419e80cf069633b41ba82090066308417b8b8b1396080c6808163008e04ac69487468067018401b80cd172100560198015003a234c00a801908c20dd443940338066059c019800d008a00e402784611b02135c4bd88610b6e2fdc721898700f2043c4c0407985fa05c467684d91d5a0f92027c031009d00ce006803f00c211840198037021200a44724033806600dc07c846119f2153c7218083067201e2041cbdb175a05cc5eb4033806e360c230806116c200ae19c8d78804f0244279809a801b009c006813d15a1009e006813d004e2dc4058895716fe00ac5c18033170e117c0d08b88806704f400680b112ae009c5b88b7f003a2e145c38a831caa28c409780c880570074031816c804f003409e8957016200ac01381651705009e5bf8073118200541ea837501da2e140d68059004d00ae09e800d005602e45c1402b827a00345bf8b810162255c0cb809f170a2e1c22f800b1711003609e8e63027a020c006813d01623a0c01f8263005601cc6a1819d08c202cc5fd8ba9024a153c00e8033149100ae05a810f1cdd003609e80b100560032049c0cb01bd00ae01f802b01260684059409387b203b2015c17308c22f1c721854706ea14a461b89e2801b02c409e80c5001a00fc05984611792024c07a8a48801b00fc015800c818b04f474140b987ae33ba05ac06308c2390c46e87ad0a9d00ae015801501f202d2058c0ff015704f472f40a9827a3a02004c00900fe02ac59f80a9168a0cdc010812f144606ac0128181116226dc05c84f51686043c5a040ab804a01fc05580a90042060405840bb80320332055c07f01520024010812f146606045b98117015502e60048b4516760cdc0d58327010e22c2058c06b00fe04bc00481ab0162377405c8b790052232205ccddd019902ae01d811c801301fc0548021007e002405c802500d202ac01d80a9030203cc0668b4f035600a445e40b9801238aa055c12f14550026012807f007e00e40548021001202ac01d81810162370402984610a6206740ae80cd02c638144f740b1803a006400a81ea8157002409780a9030204042308a4114ae1edc0d58884801304bc075803b030202ac6e0846109aa14c42a784f11c8602c40878bd113ce365c00440b18156279402985551c0902a60db85d5080612ec06a81a10bd501fe03f813d015208a203fc1ab01520854054813300d601fc0db85d5080603b409b8493030202c405d8de703ce10dc19980b9064502ee1ed810f018a0392058c5d502c606dc035812d010202ec45f407f826601ac0548021030202240588115021e04fc19b807f0173046c2c8845f17f202e209fc8c9026a2de208dc13d00fe16445fc88cb00621cbc17440b1811204cc0358025023623245bc89d1006202c208dc133066e01ac071811b117d04565ce88c70f6e2dda054c13d016606ac09f846108c630445b78133007e01a409b80ed0baa058c0db8df504c6045407283db030e01b40f280a9066633b4479413f826606ac010846108c600fc0348be7023623ca09bc1810111046e19b8015023504d60188028826704cc2308e8a8267044c5ef413189c2380a081c06b020504b600e819701c60c9c2b2840e825301ac6e08080824f100c25d81850bd5038e699859703050236193808c81ab100c0e38d028197139472140bb8062138205cc8cd1ba22df2038c13d1cc5017e010813d1cc9008e17c82da8043008456c80cb004339847348021004601c46eb80b900be06b4035833701aa00fc08f80bb18a630cc16b80e280bf017c50240d58266035205cc05f159d00860388e69066e008c05c8127004224c449681a90efe00fa010c06b066e00fc02f8ab3033603bc0108cba824f04bc734807103de017c24940db806e033205ccacf1266017e02f80da8127367c6ed8093056202e2038ce69004601c40d5812700d604b2038c1ab025239a4035802300e2034c096c0cd01130094044407180d61e04097807108c6015c44f4071866e224401880708253008c6f1411b80623082073cd9f19ca024a071c59119ad033e01b811a8043008416b80e6817306fc0bc4023825202e456080e301720b94569833700462acc01e81a906ea2b6c4d3820901aa) (ReplayFast.packedGroup 6 0x2adc0d581a501a6011c55c400d800a005c00c810f001a118400e8005027a0094027400d802e043c00e8005007e0044007800d16290046002801900e602540d584611142015401589b0801b003c0088055001a2c1a00bc13d021e0004005812f0012005c5c38a3100722e045688105004a02744e4402d83562282015c7490af1009e02d80050041006e0078009002f01c400b800f000204f401280c0802f04f400b80ab001e000403b8461175206ac01288dd13c600b40138bc3027a043c5df801b178d005e007801383020002007c043001e118409e800515d9003e0078043000a000c23081ab1139003e03b80790086001401d8e61004201ac009800f002e11844d7837515c5003e035821919e61184007816f15c603b409c80e480270084019801308c200ac57c8ca7160a0674076857d0ab501e659680051c5901de03b80051c3501de02d80a880eb008c5594055827a0152032c33900ca35e2039c39906f101be0d580dc80d300dc03e406188c22c3a02ec463004500e601f803900d22d4a007c13d001e304202dc0090085015602a8b3c8023004450a4057827a28c2008c0231445001e01781ab0022001c44a4029807200a2018c0311bba2c4202ac0231621010e2308018801b00ec0064019957a010c59a8019034239d200cce75027a2ca45998a6f161a065c02a8a1f16362c347008019003a26d41ba8b2280ab2c340cb8043166a2c6c6f7821b0a9e2cb427383c5035e2c8a021c13d1652015455e8b0d14de019c02181351645015609e8b29161a29bc55e88ad00862c8c00e806703562cb406d8050808704f45948a6f157a2cb4021813d165200dc0c0805080a7008455b401b803604e2026c04d1615013e58a8b13162203c449e402f803a00ba026c0051589010e0348375017626d2011c13d004500be00180170241008e002804315a1001e035802f09c2138c07080070a7616d42bd8aeb09de06940118ae88087001402180210006124c569806b0356224404681a115ad012e0d58cf4808b0014001404381ae0014567800f800a003c008404180422b7a01ac03d09aa14dc01e84d509e20bf40b78ced00de02bc0254033802600bc6b4804c806300f466c402b843e03a2014ce570325008e00b8042803f00e40348ac680130024000400b80fe0002001cdd7027a39940108003027a007c0058c10803f0084001813d003d000e730813d000600460108e648007018c09e8001004600a455b8adf15d6069c01a8ae715a203840fa8017112a298c131800306ee00441068c88805300047348015004639ec6f181a701a203ec2c8853717da312a011c1a1002b30442494011827a2822006cd81004500060068001002a00a401880110f0200ac0108adb08be048c56e4031801a000400a893115a60ce40328029006e154c56a810f01c22b5a014c00d00020054567802105ca007e56d845f00162b7200ac015000239aa00ac01f002a003400080290f0200440154029807e008408780ed006e01846c184db0b321464014811100ee282c0528ac6805300dc03083db0052038408c8afe80531534579401f801a000401081231821005600a80011c390056006800100423044007c1af0245000600a80190002003c07b837511f5003e0008015003a02842308001002a00641ba89068003005400e80110002003c00f802915022cec5b98b7b08be2df40978a2f00622de401581228063047c045402b82fa00aa014c01f002a0064007800d007e02b419c837500e627344e9845f13aa04bc0b28995136e273c05e808f033a049c4e8401f802a0074007800d003e00a419c846308c200fc0188bb916a201d41318a41023e1652018c019003a276a015cdbd00ba0502014c01d0145007e00a8019001a007c19c846308c200fc1ba89f3025e266c0b280291386049c0ce80a6805327cc4e189ef025e098c703899a803f005400c846106ea279a00ac029002a00ac4aa803112b2007c4a581b90342257200fc02b0052003400a895500622564172895f1a9a252c071895d021e33bc4ad811105f2244c01d801e806300ac01480be805700a400a800d014200fc04c812f08c200ac2028cef1ca6248401d80408057118401589530126261a015c94f12f23a7c48c4029806200ac0068033034a01140148037009e04245c5404f806e138c2bd82f91955011e27180238af6008a022c015006200345408e3d16e500ce01980310056003417280291a9a043c01b84e30b32036417c8b970ee62e2a019c031002a2de40188015150200346f985990ee62dca018c02b001a00dc00a803100ca0422018c461080a003401b8029175a0104677402b8056003401b8015005200c40848b8c806300dc2718599006203ec0988b3e80632cec03181970a8201e2015c00f001a11840158031005200dc02080ed00650106271857b00460392019c03700aa036417c803f16d6014c07c819d1a862f82018c02b08c20034014803709c6166407d85411c062d82015c461002a2ecc0068015005211842a0854f007e390c5a840158172003400a802b12b22574493803100d2244c01d84e10102252a018c0e7017d00ae0158173001a00ac0148037002a0b946a6810d19c100ae00a800d007e00ac03085410a9e38f45c68b3f02260124085819d024d00ae006803f002a003c03982e51a9a00ac0308e388057)) (q (ReplayFast.packedGroup 4 0x2600781af001e048c0054003800600160048001000a39ca005c0011ce500160048005002900260c0800f0356009404480091a6e041c09d4009800204f400d80310052015427085310012003459d40098002001c0118075162e26c46fc80188003003c003813d001604bc00d8001036e06d40c080b7005200240448ad10056015c5c18b7f11822dc42ee8080801f003c0108005001e005c0098027160e2c6458780190302004200bc00f0042004c0138007003a005c58b8b19165a0c9c034833700a2021c01640138012003e019800f003e04bc00d8057027a00bc0098b70805f04f40038b8315a200040178197004a01644e4814d018e0412019c00b001d007e007801f005704f4097801b1679007e09e80fc801f015402f8461001d005e002805e8023008402881ad08c201440038b2d00ca13940248b16801f001400c400d800e00345a18b3f00760382006c01b1445001e200800707ae05da003c00d000a005c0038084801b001c00b813d00062ad40208ac315be29840d281ab00da019c5708893011200d2003c00d000600fc00f8017027a003c0038ae7004a008401e804b034a011c5784007800604f400880070099004600180250042069401e8003007e007c02580471592068402e8afa801f0034001803f003e005c09e806f00a6) (q (ReplayFast.packedGroup 1 0x2c03180090006001c09e800d164e2c7c01b8339003a3082006c00100322cb400280510016018c001800d003a01ea006c00900020182005c0010fed) (ReplayFast.packedGroup 0 0x4002804480030004596800500a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20219 : (runProg 6 (evenMask 217) (s20219,get4 s20219 0) p20219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h57 h67 h70 h73 h82 h85 h89 h105 h107 h115 h122 h125
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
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
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u106 := (R (R (R u105 (R (R Z2133 u73 73) u97 97) 105) u107 107) u121 121)
  have u109 := (R (R (R u105 (R (R Z2135 u73 73) u97 97) 105) u107 107) u121 121)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u125 (R u109 (R u105 Z2327 105) 109) 125)
  have u111 := (R u125 (R u109 (R u105 Z2333 105) 109) 125)
  have u101 := (R u125 (R u109 (R u105 Z2338 105) 109) 125)
  have u77 := (R u125 (R u109 (R u105 Z2340 105) 109) 125)
  have good : Claims4 f s20219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6426,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1325,(R Z7307 u82 82),Z1325,Z1325⟩,(R u125 (R u113 Z2712 113) 125),Z3986⟩,⟨⟨(R u70 Z295 70),Z6773,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u96 Z1548 96),(R (R Z7434 u77 77) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z3047 u115 115) u121 121),Z4306⟩,⟨⟨Z588,Z7047,Z588,Z588⟩,⟨Z1843,(R (R Z7561 u82 82) u122 122),Z1843,Z1843⟩,Z3394,(R Z4690 u107 107)⟩,⟨⟨(R Z1037 u82 82),(R Z7160 u122 122),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z2212 u41 41),(R Z7699 u89 89),(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3645,(R Z5973 u82 82)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6514 u89 89),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1383,Z7330,Z1383,Z1383⟩,Z2787,Z4066⟩,⟨⟨Z335,(R Z6807 u89 89),Z335,Z335⟩,⟨(R u32 Z1581 32),(R (R Z7458 u77 77) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u125 Z3135 125),Z4390⟩,⟨⟨Z745,(R Z7065 u122 122),Z745,Z745⟩,⟨(R (R (R Z1896 u33 33) u45 45) u53 53),Z7593,(R (R (R Z1896 u33 33) u45 45) u53 53),(R (R (R Z1896 u33 33) u45 45) u53 53)⟩,Z3460,Z4770⟩,⟨⟨Z1151,(R (R Z7199 u77 77) u122 122),Z1151,Z1151⟩,⟨(R u48 Z2362 48),(R (R Z7727 u89 89) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3716,(R Z6125 u89 89)⟩⟩,⟨⟨⟨Z158,(R Z6662 u122 122),Z158,Z158⟩,⟨(R u32 Z1430 32),(R Z7359 u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2862,Z4150⟩,⟨⟨(R u70 Z391 70),(R Z6830 u89 89),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u96 Z1644 96),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z3262 u111 111),Z4478⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7098,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2013,(R (R Z7637 u85 85) u89 89),Z2013,Z2013⟩,Z3510,(R Z4946 u107 107)⟩,⟨⟨(R Z1200 u85 85),(R Z7234 u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2471 48),Z7783,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3824,(R Z6202 u101 101)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6745 u122 122),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1480,(R (R Z7401 u77 77) u82 82),Z1480,Z1480⟩,(R u57 (R u49 Z2902 49) 57),(R Z4230 u107 107)⟩,⟨⟨Z522,(R Z6857 u101 101),Z522,Z522⟩,⟨Z1750,(R Z7525 u82 82),Z1750,Z1750⟩,Z3326,Z4574⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z7125 u89 89) u122 122),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u112 Z2065 112),(R (R (R Z7664 u85 85) u101 101) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3595,Z5107⟩,⟨⟨(R u96 Z1241 96),Z7261,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2647,Z7833,Z2647,Z2647⟩,Z3863,(R Z6349 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6449 u85 85) u89 89),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R Z7311 u82 82),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,Z2749,Z4002⟩,⟨⟨(R u70 Z299 70),(R (R Z6782 u77 77) u89 89),(R u70 Z299 70),(R u70 Z299 70)⟩,⟨(R u96 Z1559 96),(R (R Z7439 u77 77) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z3075,Z4330⟩,⟨⟨Z595,Z7051,Z595,Z595⟩,⟨Z1850,(R Z7568 u85 85),Z1850,Z1850⟩,Z3417,Z4726⟩,⟨⟨Z1044,Z7165,Z1044,Z1044⟩,⟨(R u48 Z2247 48),(R Z7703 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3656,(R Z5982 u85 85)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6528 u89 89),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1407 u89 89),(R Z7339 u85 85),(R Z1407 u89 89),(R Z1407 u89 89)⟩,Z2807,Z4082⟩,⟨⟨(R Z349 u67 67),Z6812,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1601 96),(R (R Z7476 u77 77) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u125 (R Z3153 u121 121) 125),Z4414⟩,⟨⟨(R Z771 u77 77),(R Z7077 u77 77),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1962,(R Z7602 u122 122),Z1962,Z1962⟩,Z3488,Z4904⟩,⟨⟨Z1161,(R Z7205 u82 82),Z1161,Z1161⟩,⟨(R u48 Z2407 48),(R Z7738 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3759,Z6133⟩⟩,⟨⟨⟨Z162,(R Z6704 u122 122),Z162,Z162⟩,⟨(R u96 Z1444 96),(R Z7367 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2867,Z4178⟩,⟨⟨Z459,(R Z6835 u89 89),Z459,Z459⟩,⟨(R u96 Z1649 96),(R (R Z7506 u82 82) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 (R u32 Z3284 32) 48),Z4502⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7104 u122 122),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z7641 u85 85) u89 89),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,Z3519,Z4994⟩,⟨⟨(R u32 Z1210 32),(R Z7239 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z7791 u122 122),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3828,Z6285⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6753 u89 89),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1490 u61 61),(R (R (R Z7408 u77 77) u82 82) u122 122),(R Z1490 u61 61),(R Z1490 u61 61)⟩,(R u57 Z2953 57),Z4250⟩,⟨⟨(R Z536 u9 9),(R Z6871 u122 122),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7533 u82 82),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3335,(R Z4598 u107 107)⟩,⟨⟨Z992,Z7133,Z992,Z992⟩,⟨(R u112 Z2073 112),(R Z7676 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3616,(R Z5286 u107 107)⟩,⟨⟨(R u96 Z1247 96),(R Z7270 u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2665,Z3874,(R (R Z6358 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6454 u85 85),Z35,Z35⟩,⟨Z1369,(R (R Z7317 u82 82) u122 122),Z1369,Z1369⟩,Z2770,(R Z4026 u107 107)⟩,⟨⟨Z310,(R (R Z6795 u82 82) u89 89),Z310,Z310⟩,⟨(R u32 Z1573 32),(R Z7444 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z3087,Z4354⟩,⟨⟨Z617,(R Z7056 u85 85),Z617,Z617⟩,⟨Z1857,(R Z7579 u89 89),Z1857,Z1857⟩,Z3432,Z4736⟩,⟨⟨Z1095,(R Z7174 u82 82),Z1095,Z1095⟩,⟨(R u48 Z2260 48),(R (R (R Z7709 u89 89) u101 101) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3663,Z6005⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6586,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1412 u89 89),(R Z7344 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,Z2833,Z4110⟩,⟨⟨(R Z377 u6 6),(R (R Z6818 u85 85) u89 89),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1606 96),(R (R Z7486 u77 77) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z3210 u110 110) u122 122),Z4430⟩,⟨⟨Z777,(R (R Z7084 u82 82) u89 89),Z777,Z777⟩,⟨(R (R Z1971 u101 101) u110 110),Z7621,(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩,Z3495,Z4924⟩,⟨⟨Z1173,(R Z7216 u89 89),Z1173,Z1173⟩,⟨(R u48 Z2411 48),(R Z7756 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3793,Z6149⟩⟩,⟨⟨⟨Z184,Z6735,Z184,Z184⟩,⟨(R u96 Z1451 96),(R (R Z7374 u101 101) u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2878,Z4194⟩,⟨⟨(R (R Z483 u9 9) u42 42),(R Z6840 u101 101),(R (R Z483 u9 9) u42 42),(R (R Z483 u9 9) u42 42)⟩,⟨(R u96 Z1655 96),(R (R Z7513 u82 82) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 (R u96 Z3310 96) 112),Z4522⟩,⟨⟨Z941,(R Z7114 u85 85),Z941,Z941⟩,⟨(R u48 Z2038 48),(R (R Z7649 u85 85) u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3525,Z5059⟩,⟨⟨(R u32 Z1218 32),(R Z7244 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R Z7805 u101 101) u122 122),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩,Z3835,(R (R Z6307 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z6758,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u32 Z1521 32),(R Z7421 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z3006,Z4266⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u107 107),(R Z6878 u122 122),(R (R (R Z560 u67 67) u73 73) u107 107),(R (R (R Z560 u67 67) u73 73) u107 107)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7540 u82 82) u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3352,(R Z4626 u107 107)⟩,⟨⟨Z1005,Z7141,Z1005,Z1005⟩,⟨(R u106 (R u105 Z2164 105) 106),(R Z7688 u89 89),(R u106 (R u105 Z2164 105) 106),(R u106 (R u105 Z2164 105) 106)⟩,Z3620,Z5412⟩,⟨⟨(R u57 Z1267 57),Z7288,(R u57 Z1267 57),(R u57 Z1267 57)⟩,Z2672,Z3882,(R Z6386 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6478 u85 85),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1374,(R Z7324 u101 101),Z1374,Z1374⟩,Z2776,Z4046⟩,⟨⟨Z326,(R Z6800 u82 82),Z326,Z326⟩,⟨(R u32 Z1577 32),(R (R Z7450 u77 77) u122 122),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z3101 u122 122),Z4370⟩,⟨⟨Z694,(R Z7060 u101 101),Z694,Z694⟩,⟨Z1866,(R Z7584 u89 89),Z1866,Z1866⟩,Z3446,(R Z4745 u107 107)⟩,⟨⟨(R Z1119 u6 6),Z7179,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z7720 u89 89) u122 122),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3670,(R Z6110 u77 77)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6606 u101 101),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1419 32),(R (R Z7350 u89 89) u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R Z2838 u115 115),Z4126⟩,⟨⟨(R u70 Z382 70),(R Z6823 u85 85),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u32 Z1637 32),(R Z7495 u82 82),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z3236,Z4458⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7092 u82 82) u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1990,(R Z7630 u122 122),Z1990,Z1990⟩,Z3501,Z4933⟩,⟨⟨(R Z1195 u85 85),(R Z7228 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2461 48),(R Z7766 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3813,Z6162⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6740 u101 101),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1458 96),Z7393,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2890,Z4210⟩,⟨⟨(R Z506 u73 73),Z6851,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7518 u82 82) u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z3322,Z4546⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R Z7120 u89 89) u101 101),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u48 Z2050 48),(R (R Z7657 u85 85) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3560,Z5069⟩,⟨⟨(R u96 Z1232 96),Z7251,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2574 u82 82) u122 122),(R Z7810 u101 101),(R (R Z2574 u82 82) u122 122),(R (R Z2574 u82 82) u122 122)⟩,Z3859,(R (R Z6318 u77 77) u101 101)⟩⟩,⟨⟨⟨(R u70 Z287 70),(R Z6768 u89 89),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u32 Z1534 32),(R (R Z7428 u77 77) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u57 Z3015 57),Z4282⟩,⟨⟨Z567,(R Z7041 u85 85),Z567,Z567⟩,⟨Z1821,(R (R Z7554 u82 82) u122 122),Z1821,Z1821⟩,Z3385,Z4646⟩,⟨⟨Z1021,(R Z7147 u101 101),Z1021,Z1021⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7693 u89 89),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3639,Z5564⟩,⟨⟨Z1314,(R Z7301 u77 77),Z1314,Z1314⟩,(R Z2677 u115 115),Z3886,Z6410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6429,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1327,(R (R Z7308 u82 82) u85 85),Z1327,Z1327⟩,(R u125 (R u113 Z2718 113) 125),Z3990⟩,⟨⟨(R u70 Z296 70),Z6775,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u96 Z1556 96),(R (R Z7435 u77 77) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R (R Z3049 u107 107) u115 115) u121 121),Z4310⟩,⟨⟨Z590,Z7048,Z590,Z590⟩,⟨Z1846,(R Z7562 u82 82),Z1846,Z1846⟩,Z3395,Z4710⟩,⟨⟨(R Z1038 u82 82),Z7161,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z2213 u41 41),(R Z7700 u89 89),(R Z2213 u41 41),(R Z2213 u41 41)⟩,Z3649,(R Z5974 u82 82)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6518 u89 89),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1396,(R (R Z7332 u85 85) u89 89),Z1396,Z1396⟩,Z2795,Z4070⟩,⟨⟨Z346,Z6808,Z346,Z346⟩,⟨(R u32 Z1582 32),(R (R (R Z7465 u77 77) u101 101) u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u125 (R u109 Z3141 109) 125),(R Z4398 u107 107)⟩,⟨⟨Z747,Z7066,Z747,Z747⟩,⟨(R (R (R Z1897 u33 33) u45 45) u53 53),(R Z7594 u122 122),(R (R (R Z1897 u33 33) u45 45) u53 53),(R (R (R Z1897 u33 33) u45 45) u53 53)⟩,Z3463,Z4771⟩,⟨⟨Z1154,(R Z7202 u82 82),Z1154,Z1154⟩,⟨(R u48 Z2363 48),(R Z7728 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3719,(R Z6126 u89 89)⟩⟩,⟨⟨⟨Z159,Z6665,Z159,Z159⟩,⟨(R u32 Z1431 32),Z7360,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2864,Z4154⟩,⟨⟨(R u70 Z392 70),(R (R Z6831 u89 89) u101 101),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u96 Z1645 96),(R (R Z7502 u82 82) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 (R u32 Z3274 32) 48),Z4482⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7099 u101 101),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2022,(R (R Z7638 u85 85) u89 89),Z2022,Z2022⟩,Z3514,Z4948⟩,⟨⟨Z1201,(R (R Z7235 u85 85) u122 122),Z1201,Z1201⟩,⟨(R u112 Z2481 112),(R Z7784 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3825,(R Z6250 u89 89)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6746,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1483,(R (R Z7402 u77 77) u82 82),Z1483,Z1483⟩,(R u57 (R u49 Z2908 49) 57),Z4238⟩,⟨⟨Z529,(R Z6858 u101 101),Z529,Z529⟩,⟨(R Z1761 u97 97),(R (R Z7528 u82 82) u122 122),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z3327,Z4578⟩,⟨⟨Z989,(R Z7126 u89 89),Z989,Z989⟩,⟨(R u112 Z2067 112),(R (R Z7665 u85 85) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3613,Z5196⟩,⟨⟨(R u96 Z1242 96),(R Z7262 u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2648,(R Z7834 u122 122),Z2648,Z2648⟩,Z3864,(R Z6350 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6450 u85 85) u89 89),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R Z7312 u82 82) u101 101),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,Z2750,Z4006⟩,⟨⟨Z300,(R Z6787 u77 77),Z300,Z300⟩,⟨(R u96 Z1560 96),(R (R Z7440 u77 77) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z3077,Z4334⟩,⟨⟨Z601,(R Z7053 u77 77),Z601,Z601⟩,⟨Z1852,(R Z7569 u85 85),Z1852,Z1852⟩,Z3418,Z4730⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z7167 u122 122),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u48 Z2248 48),(R (R Z7706 u89 89) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3658,(R Z5986 u89 89)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6534,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1408 u89 89),(R (R Z7340 u85 85) u122 122),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R (R Z2810 u51 51) u53 53),Z4090⟩,⟨⟨(R Z351 u67 67),Z6814,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1603 96),(R Z7479 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z3180 u61 61),Z4418⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R (R Z7079 u77 77) u122 122),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R u70 Z1963 70),Z7603,(R u70 Z1963 70),(R u70 Z1963 70)⟩,Z3489,Z4921⟩,⟨⟨Z1163,(R Z7206 u82 82),Z1163,Z1163⟩,⟨(R u48 Z2408 48),(R Z7744 u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3760,Z6134⟩⟩,⟨⟨⟨Z164,Z6731,Z164,Z164⟩,⟨(R u96 Z1445 96),Z7368,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2869,Z4182⟩,⟨⟨Z471,(R (R Z6836 u89 89) u122 122),Z471,Z471⟩,⟨(R u96 Z1650 96),(R (R (R Z7509 u82 82) u85 85) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 (R u96 Z3300 96) 112),Z4506⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z7107 u85 85) u89 89),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z2029 u101 101) u111 111),(R (R Z7644 u85 85) u101 101),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,Z3521,(R Z5030 u107 107)⟩,⟨⟨(R u32 Z1212 32),(R (R Z7240 u89 89) u101 101),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u113 Z2507 113),Z7792,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3829,(R (R Z6293 u77 77) u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6754,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7409 u77 77) u82 82),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2959,Z4254⟩,⟨⟨(R Z538 u9 9),Z6872,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7534 u82 82),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z3337,Z4606⟩,⟨⟨Z993,(R Z7134 u122 122),Z993,Z993⟩,⟨(R u112 Z2074 112),(R (R Z7679 u85 85) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3617,Z5332⟩,⟨⟨Z1255,(R Z7280 u122 122),Z1255,Z1255⟩,Z2667,Z3875,(R Z6362 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6458 u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1371,(R Z7318 u82 82),Z1371,Z1371⟩,Z2771,Z4034⟩,⟨⟨Z320,(R Z6796 u82 82),Z320,Z320⟩,⟨(R u32 Z1574 32),(R Z7447 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z3088,Z4358⟩,⟨⟨Z621,(R Z7057 u89 89),Z621,Z621⟩,⟨Z1860,(R (R Z7580 u89 89) u101 101),Z1860,Z1860⟩,Z3434,Z4737⟩,⟨⟨Z1096,(R Z7176 u85 85),Z1096,Z1096⟩,⟨(R u48 Z2261 48),(R (R Z7710 u89 89) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3665,Z6006⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6590 u122 122),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1413,(R (R Z7345 u89 89) u101 101),Z1413,Z1413⟩,(R Z2834 u115 115),Z4114⟩,⟨⟨Z378,(R Z6819 u85 85),Z378,Z378⟩,⟨(R u96 Z1607 96),(R (R Z7490 u82 82) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z3232 u61 61),Z4438⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7085 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1977,(R Z7624 u122 122),Z1977,Z1977⟩,Z3496,Z4926⟩,⟨⟨Z1184,Z7221,Z1184,Z1184⟩,⟨(R u48 Z2456 48),(R Z7760 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3794,Z6153⟩⟩,⟨⟨⟨Z185,(R Z6737 u89 89),Z185,Z185⟩,⟨(R u96 Z1452 96),(R Z7375 u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2882,Z4198⟩,⟨⟨(R u106 Z498 106),(R Z6845 u122 122),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u96 Z1658 96),(R (R (R Z7514 u82 82) u89 89) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3317,(R Z4530 u107 107)⟩,⟨⟨Z953,(R (R Z7115 u85 85) u122 122),Z953,Z953⟩,⟨(R u48 Z2039 48),(R (R Z7652 u85 85) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3531,Z5063⟩,⟨⟨(R u32 Z1219 32),(R (R Z7245 u89 89) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u113 Z2549 113),(R Z7806 u101 101),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3839,(R Z6313 u77 77)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z6761 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u32 Z1522 32),(R (R (R Z7423 u77 77) u85 85) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z3009,Z4270⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u107 107),(R Z6881 u122 122),(R (R (R Z562 u67 67) u73 73) u107 107),(R (R (R Z562 u67 67) u73 73) u107 107)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115),(R (R (R Z7543 u82 82) u101 101) u122 122),(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115)⟩,Z3357,Z4634⟩,⟨⟨Z1010,(R Z7142 u122 122),Z1010,Z1010⟩,⟨(R u106 (R u105 Z2166 105) 106),(R (R Z7689 u89 89) u101 101),(R u106 (R u105 Z2166 105) 106),(R u106 (R u105 Z2166 105) 106)⟩,Z3632,Z5413⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7290 u122 122),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2674,Z3883,(R (R Z6390 u82 82) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6481 u85 85) u122 122),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1375,Z7326,Z1375,Z1375⟩,Z2779,Z4054⟩,⟨⟨Z329,(R Z6802 u82 82),Z329,Z329⟩,⟨(R u32 Z1578 32),(R Z7455 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3103,Z4374⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z7062,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1867,(R (R Z7585 u89 89) u122 122),Z1867,Z1867⟩,Z3449,Z4751⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7185 u122 122),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u112 Z2285 112),(R Z7721 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3680,(R Z6114 u82 82)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6614 u101 101),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1420 32),(R Z7351 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R Z2839 u115 115),Z4134⟩,⟨⟨(R u70 Z383 70),(R Z6824 u85 85),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u32 Z1639 32),(R Z7497 u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u125 Z3248 125),Z4466⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7093 u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1993,(R (R Z7633 u85 85) u89 89),Z1993,Z1993⟩,Z3505,Z4935⟩,⟨⟨(R Z1196 u85 85),(R Z7229 u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2465 48),(R Z7770 u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3820,(R Z6178 u82 82)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6742,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1466,(R Z7395 u122 122),Z1466,Z1466⟩,Z2891,Z4214⟩,⟨⟨Z512,Z6852,Z512,Z512⟩,⟨(R (R (R Z1736 u33 33) u42 42) u50 50),(R (R (R Z7519 u82 82) u89 89) u122 122),(R (R (R Z1736 u33 33) u42 42) u50 50),(R (R (R Z1736 u33 33) u42 42) u50 50)⟩,Z3323,Z4550⟩,⟨⟨Z967,(R Z7122 u89 89),Z967,Z967⟩,⟨(R u112 Z2058 112),(R Z7658 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3572,Z5070⟩,⟨⟨(R u96 Z1235 96),(R Z7254 u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2628,(R (R Z7812 u101 101) u122 122),Z2628,Z2628⟩,Z3860,(R Z6333 u77 77)⟩⟩,⟨⟨⟨(R u70 Z292 70),Z6769,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u32 Z1535 32),(R (R Z7429 u77 77) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z3018,(R Z4290 u107 107)⟩,⟨⟨Z573,(R Z7042 u89 89),Z573,Z573⟩,⟨Z1822,(R Z7555 u82 82),Z1822,Z1822⟩,Z3386,(R Z4678 u107 107)⟩,⟨⟨Z1023,(R (R Z7149 u101 101) u122 122),Z1023,Z1023⟩,⟨Z2198,(R (R Z7694 u89 89) u122 122),Z2198,Z2198⟩,Z3641,(R Z5681 u107 107)⟩,⟨⟨Z1315,(R Z7302 u77 77),Z1315,Z1315⟩,(R Z2678 u115 115),Z3974,Z6413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6433,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z7309 u82 82) u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2734,Z3994⟩,⟨⟨(R u70 Z297 70),(R Z6776 u122 122),(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R u96 Z1557 96),(R (R (R Z7436 u77 77) u89 89) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R (R Z3051 u107 107) u115 115) u121 121),Z4314⟩,⟨⟨Z591,Z7049,Z591,Z591⟩,⟨Z1847,(R (R Z7564 u82 82) u122 122),Z1847,Z1847⟩,Z3397,Z4714⟩,⟨⟨(R Z1039 u82 82),Z7163,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2214,(R Z7701 u89 89),Z2214,Z2214⟩,Z3651,Z5977⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z6524 u89 89) u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1404,(R Z7334 u85 85),Z1404,Z1404⟩,Z2796,Z4074⟩,⟨⟨(R Z347 u67 67),Z6809,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1599 96),(R Z7474 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u125 (R u109 Z3145 109) 125),Z4406⟩,⟨⟨Z748,(R (R Z7070 u77 77) u85 85),Z748,Z748⟩,⟨Z1924,Z7595,Z1924,Z1924⟩,Z3465,Z4773⟩,⟨⟨Z1155,(R (R Z7203 u82 82) u85 85),Z1155,Z1155⟩,⟨(R u48 Z2364 48),(R (R Z7730 u89 89) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3756,(R Z6127 u89 89)⟩⟩,⟨⟨⟨Z160,(R Z6678 u122 122),Z160,Z160⟩,⟨(R u32 Z1432 32),(R Z7362 u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2865,Z4158⟩,⟨⟨Z398,(R Z6833 u89 89),Z398,Z398⟩,⟨(R u96 Z1646 96),(R (R Z7503 u82 82) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 (R u32 Z3280 32) 48),(R Z4490 u107 107)⟩,⟨⟨Z894,Z7101,Z894,Z894⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R Z7639 u85 85) u89 89),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,Z3515,Z4971⟩,⟨⟨(R u32 Z1206 32),(R Z7236 u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2483 112),Z7785,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3826,Z6257⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6750 u82 82),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1488 u61 61),(R (R Z7406 u77 77) u82 82),(R Z1488 u61 61),(R Z1488 u61 61)⟩,(R (R u57 (R Z2916 u41 41) 57) u61 61),Z4242⟩,⟨⟨Z530,(R (R Z6860 u101 101) u122 122),Z530,Z530⟩,⟨Z1765,(R Z7529 u82 82),Z1765,Z1765⟩,Z3328,Z4582⟩,⟨⟨Z990,(R Z7129 u101 101),Z990,Z990⟩,⟨(R u112 Z2070 112),(R Z7674 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3614,(R Z5202 u107 107)⟩,⟨⟨(R u96 Z1244 96),(R Z7267 u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7838,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3866,(R (R Z6354 u82 82) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6451 u85 85) u89 89),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,(R Z7314 u82 82),Z1360,Z1360⟩,Z2754,Z4010⟩,⟨⟨Z308,(R Z6793 u82 82),Z308,Z308⟩,⟨(R u96 Z1561 96),(R (R (R Z7441 u77 77) u89 89) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z3078,Z4338⟩,⟨⟨Z614,(R Z7054 u82 82),Z614,Z614⟩,⟨Z1853,(R (R Z7575 u85 85) u122 122),Z1853,Z1853⟩,Z3424,Z4733⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z7168,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u48 Z2249 48),(R (R Z7707 u89 89) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3660,Z5990⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6538 u101 101),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1409 u89 89),(R Z7341 u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2821,(R Z4098 u107 107)⟩,⟨⟨(R Z352 u67 67),(R Z6815 u122 122),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1604 96),(R (R Z7480 u77 77) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z3181 u61 61),Z4422⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z7082 u82 82),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨(R u70 Z1966 70),(R (R Z7609 u101 101) u122 122),(R u70 Z1966 70),(R u70 Z1966 70)⟩,Z3491,Z4922⟩,⟨⟨Z1164,(R Z7209 u82 82),Z1164,Z1164⟩,⟨(R u48 Z2409 48),(R (R Z7745 u101 101) u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3762,(R Z6138 u101 101)⟩⟩,⟨⟨⟨Z165,Z6732,Z165,Z165⟩,⟨(R u96 Z1446 96),(R Z7371 u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2872,Z4186⟩,⟨⟨Z473,(R Z6837 u89 89),Z473,Z473⟩,⟨(R u96 Z1652 96),(R (R Z7510 u82 82) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 (R u96 Z3306 96) 112),Z4510⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z7108 u85 85),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z2030,(R Z7647 u85 85),Z2030,Z2030⟩,Z3522,Z5057⟩,⟨⟨(R u32 Z1215 32),(R Z7242 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u113 Z2510 113),(R Z7794 u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3830,(R (R Z6302 u77 77) u85 85)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z6755,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1519,(R (R Z7412 u77 77) u89 89),Z1519,Z1519⟩,Z2999,Z4258⟩,⟨⟨Z544,(R Z6875 u122 122),Z544,Z544⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z7536 u82 82) u122 122),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3339,Z4610⟩,⟨⟨Z996,Z7135,Z996,Z996⟩,⟨(R u112 Z2076 112),(R Z7683 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3618,Z5341⟩,⟨⟨(R u57 Z1258 57),Z7285,(R u57 Z1258 57),(R u57 Z1258 57)⟩,Z2669,Z3880,(R (R Z6370 u82 82) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6462 u85 85) u101 101),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1372,(R Z7321 u89 89),Z1372,Z1372⟩,Z2774,Z4038⟩,⟨⟨Z321,(R Z6797 u82 82),Z321,Z321⟩,⟨(R u32 Z1575 32),(R Z7448 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z3099 u122 122),Z4362⟩,⟨⟨(R Z639 u9 9),Z7058,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1863,(R Z7582 u89 89),Z1863,Z1863⟩,Z3437,Z4740⟩,⟨⟨Z1100,(R Z7177 u89 89),Z1100,Z1100⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7718 u89 89),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3666,Z6014⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6593,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1414 32),(R Z7347 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2835 u115 115),Z4118⟩,⟨⟨(R Z379 u6 6),(R Z6820 u85 85),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1608 96),(R Z7491 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z3234 u61 61),(R Z4446 u107 107)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7089 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1978,(R Z7627 u122 122),Z1978,Z1978⟩,Z3498,Z4929⟩,⟨⟨Z1191,(R Z7224 u122 122),Z1191,Z1191⟩,⟨(R u48 Z2458 48),(R Z7763 u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3799,Z6154⟩⟩,⟨⟨⟨Z187,Z6738,Z187,Z187⟩,⟨(R u96 Z1456 96),Z7386,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2885,Z4202⟩,⟨⟨(R u106 Z501 106),(R Z6848 u101 101),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1712,(R (R Z7516 u82 82) u89 89),Z1712,Z1712⟩,Z3319,Z4538⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7118 u89 89),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u48 Z2047 48),(R Z7654 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3540,Z5065⟩,⟨⟨(R u32 Z1221 32),(R Z7246 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u113 Z2551 113),(R Z7808 u101 101),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3854,(R Z6314 u77 77)⟩⟩,⟨⟨⟨(R u70 Z281 70),(R Z6765 u82 82),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1523 32),(R (R Z7424 u77 77) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u57 Z3011 57),Z4274⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u107 107),Z7037,(R (R (R Z564 u67 67) u73 73) u107 107),(R (R (R Z564 u67 67) u73 73) u107 107)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R (R Z7544 u82 82) u101 101),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115)⟩,Z3359,Z4638⟩,⟨⟨Z1014,Z7143,Z1014,Z1014⟩,⟨(R u106 (R u105 Z2171 105) 106),(R Z7691 u89 89),(R u106 (R u105 Z2171 105) 106),(R u106 (R u105 Z2171 105) 106)⟩,Z3633,Z5513⟩,⟨⟨Z1309,(R Z7294 u77 77),Z1309,Z1309⟩,(R Z2675 u115 115),Z3884,(R Z6402 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6497 u89 89),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1376,Z7328,Z1376,Z1376⟩,Z2781,Z4058⟩,⟨⟨Z330,(R (R Z6803 u82 82) u122 122),Z330,Z330⟩,⟨(R u32 Z1579 32),(R Z7456 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z3104 u122 122),Z4378⟩,⟨⟨Z724,Z7063,Z724,Z724⟩,⟨Z1868,(R Z7586 u89 89),Z1868,Z1868⟩,Z3451,Z4768⟩,⟨⟨Z1148,Z7186,Z1148,Z1148⟩,⟨(R u112 Z2286 112),(R Z7723 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3683,Z6118⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6618 u101 101) u122 122),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1424 32),Z7353,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2840,Z4138⟩,⟨⟨Z386,(R Z6825 u85 85),Z386,Z386⟩,⟨(R u32 Z1642 32),(R (R Z7498 u82 82) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u125 Z3250 125),Z4470⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7096 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1996,(R (R Z7634 u85 85) u89 89),Z1996,Z1996⟩,Z3506,Z4936⟩,⟨⟨(R Z1197 u85 85),(R (R Z7230 u85 85) u101 101),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2467 48),(R Z7771 u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3821,(R Z6180 u82 82)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6743,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1471,(R (R (R Z7399 u77 77) u82 82) u85 85),Z1471,Z1471⟩,Z2892,Z4218⟩,⟨⟨Z518,(R Z6853 u122 122),Z518,Z518⟩,⟨(R (R (R Z1737 u33 33) u42 42) u50 50),(R (R Z7520 u82 82) u89 89),(R (R (R Z1737 u33 33) u42 42) u50 50),(R (R (R Z1737 u33 33) u42 42) u50 50)⟩,Z3324,Z4558⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7123 u89 89),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u112 Z2061 112),(R (R Z7661 u85 85) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3589,Z5072⟩,⟨⟨(R u96 Z1236 96),(R Z7257 u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2645,(R Z7813 u101 101),Z2645,Z2645⟩,Z3861,(R Z6335 u77 77)⟩⟩,⟨⟨⟨(R u70 Z293 70),Z6770,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1546 96),(R (R Z7430 u77 77) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z3032,Z4298⟩,⟨⟨Z574,Z7043,Z574,Z574⟩,⟨Z1828,(R (R Z7558 u82 82) u122 122),Z1828,Z1828⟩,Z3388,(R Z4682 u107 107)⟩,⟨⟨Z1025,Z7158,Z1025,Z1025⟩,⟨Z2209,(R Z7695 u89 89),Z2209,Z2209⟩,Z3642,Z5958⟩,⟨⟨Z1316,(R (R Z7304 u77 77) u122 122),Z1316,Z1316⟩,(R Z2679 u115 115),Z3978,(R Z6418 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z6434,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z7310 u82 82),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,Z2748,Z3998⟩,⟨⟨(R u70 Z298 70),Z6777,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨(R u96 Z1558 96),(R (R Z7438 u77 77) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z3054,Z4322⟩,⟨⟨Z593,(R Z7050 u122 122),Z593,Z593⟩,⟨Z1848,(R (R Z7567 u85 85) u89 89),Z1848,Z1848⟩,Z3399,Z4718⟩,⟨⟨(R Z1041 u82 82),(R Z7164 u122 122),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2242,(R (R Z7702 u89 89) u122 122),Z2242,Z2242⟩,Z3654,Z5978⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z6525 u89 89),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1406,(R (R Z7335 u85 85) u101 101),Z1406,Z1406⟩,Z2797,Z4078⟩,⟨⟨(R Z348 u67 67),(R Z6810 u101 101),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1600 96),(R Z7475 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u125 (R u109 Z3147 109) 125),Z4410⟩,⟨⟨Z749,(R (R Z7071 u77 77) u89 89),Z749,Z749⟩,⟨Z1930,Z7600,Z1930,Z1930⟩,Z3467,(R Z4778 u107 107)⟩,⟨⟨Z1160,(R (R Z7204 u82 82) u89 89),Z1160,Z1160⟩,⟨(R u48 Z2406 48),(R Z7733 u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3758,Z6130⟩⟩,⟨⟨⟨Z161,(R Z6690 u122 122),Z161,Z161⟩,⟨(R u96 Z1440 96),Z7364,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2866,(R Z4166 u107 107)⟩,⟨⟨Z404,(R Z6834 u89 89),Z404,Z404⟩,⟨(R u96 Z1648 96),(R (R (R Z7504 u82 82) u85 85) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 (R u32 Z3283 32) 48),Z4498⟩,⟨⟨Z895,Z7103,Z895,Z895⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R (R Z7640 u85 85) u89 89) u122 122),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,Z3517,Z4983⟩,⟨⟨(R u32 Z1209 32),(R Z7238 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2485 112),(R Z7788 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3827,(R Z6282 u122 122)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z6751,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1489 u61 61),(R (R Z7407 u77 77) u82 82),(R Z1489 u61 61),(R Z1489 u61 61)⟩,(R u57 Z2950 57),Z4246⟩,⟨⟨Z531,Z6870,Z531,Z531⟩,⟨Z1770,(R (R Z7531 u82 82) u101 101),Z1770,Z1770⟩,Z3333,Z4586⟩,⟨⟨Z991,Z7131,Z991,Z991⟩,⟨(R u112 Z2071 112),(R (R Z7675 u85 85) u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3615,Z5250⟩,⟨⟨(R u96 Z1245 96),(R (R Z7269 u101 101) u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7849 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3868,(R (R Z6357 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R Z6452 u85 85) u89 89),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨Z1368,(R Z7316 u82 82),Z1368,Z1368⟩,(R (R Z2757 u50 50) u53 53),Z4018⟩,⟨⟨Z309,(R (R Z6794 u82 82) u85 85),Z309,Z309⟩,⟨Z1572,(R (R Z7442 u77 77) u89 89),Z1572,Z1572⟩,Z3086,(R Z4346 u107 107)⟩,⟨⟨Z616,Z7055,Z616,Z616⟩,⟨Z1854,(R Z7578 u89 89),Z1854,Z1854⟩,Z3427,Z4734⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z7170 u122 122),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u48 Z2259 48),(R (R Z7708 u89 89) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3661,(R Z5998 u101 101)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6570 u101 101),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1410 u89 89),(R Z7343 u89 89),(R Z1410 u89 89),(R Z1410 u89 89)⟩,Z2822,Z4106⟩,⟨⟨Z353,Z6816,Z353,Z353⟩,⟨(R u96 Z1605 96),(R (R Z7483 u77 77) u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z3182 u61 61),Z4426⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R (R Z7083 u82 82) u85 85),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨(R u70 Z1969 70),Z7619,(R u70 Z1969 70),(R u70 Z1969 70)⟩,Z3493,Z4923⟩,⟨⟨Z1167,(R (R Z7212 u82 82) u122 122),Z1167,Z1167⟩,⟨(R u48 Z2410 48),(R Z7746 u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3763,Z6145⟩⟩,⟨⟨⟨Z178,(R Z6734 u82 82),Z178,Z178⟩,⟨(R u96 Z1450 96),(R Z7372 u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2876,Z4190⟩,⟨⟨Z476,Z6839,Z476,Z476⟩,⟨(R u96 Z1653 96),(R (R Z7512 u82 82) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 (R u96 Z3309 96) 112),Z4514⟩,⟨⟨Z936,(R (R Z7110 u85 85) u101 101),Z936,Z936⟩,⟨(R u48 Z2035 48),(R Z7648 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3524,Z5058⟩,⟨⟨(R u32 Z1216 32),(R Z7243 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u113 Z2517 113),(R Z7804 u101 101),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3831,(R (R Z6305 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z6756 u101 101),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u32 Z1520 32),(R (R Z7420 u77 77) u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z3005,Z4262⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6876,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R (R Z1812 u97 97) u107 107) u115 115),(R Z7537 u82 82),(R (R (R Z1812 u97 97) u107 107) u115 115),(R (R (R Z1812 u97 97) u107 107) u115 115)⟩,Z3351,Z4614⟩,⟨⟨Z999,(R Z7137 u101 101),Z999,Z999⟩,⟨Z2079,(R (R Z7685 u85 85) u122 122),Z2079,Z2079⟩,Z3619,(R Z5357 u107 107)⟩,⟨⟨(R u57 Z1261 57),(R Z7287 u122 122),(R u57 Z1261 57),(R u57 Z1261 57)⟩,Z2671,Z3881,(R Z6378 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6470 u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1373,Z7323,Z1373,Z1373⟩,Z2775,Z4042⟩,⟨⟨Z323,(R (R Z6798 u82 82) u101 101),Z323,Z323⟩,⟨(R u32 Z1576 32),(R Z7449 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z3100 u122 122),Z4366⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z7059,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,⟨Z1864,(R Z7583 u89 89),Z1864,Z1864⟩,Z3439,Z4743⟩,⟨⟨Z1102,Z7178,Z1102,Z1102⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z7719 u89 89),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3668,(R Z6018 u122 122)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6594,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1418 32),(R Z7349 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R Z2836 u115 115),Z4122⟩,⟨⟨(R u70 Z380 70),(R (R Z6821 u85 85) u101 101),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u32 Z1630 32),(R Z7492 u82 82),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R Z3235 u61 61),Z4454⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7091 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1989,Z7628,Z1989,Z1989⟩,Z3500,(R Z4931 u107 107)⟩,⟨⟨Z1193,(R (R Z7227 u85 85) u89 89),Z1193,Z1193⟩,⟨(R u48 Z2460 48),Z7764,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3800,(R Z6158 u122 122)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6739,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1457 96),(R Z7392 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2887,Z4206⟩,⟨⟨(R u106 Z504 106),Z6850,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1725,(R (R Z7517 u82 82) u89 89),Z1725,Z1725⟩,Z3321,Z4542⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7119 u89 89),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u48 Z2048 48),(R Z7655 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3559,(R Z5067 u107 107)⟩,⟨⟨(R u96 Z1229 96),(R Z7249 u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u113 Z2554 113),(R (R Z7809 u101 101) u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3858,(R Z6315 u77 77)⟩⟩,⟨⟨⟨(R u70 Z283 70),Z6766,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u32 Z1532 32),(R (R Z7425 u77 77) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u57 Z3012 57),Z4278⟩,⟨⟨Z565,(R Z7039 u82 82),Z565,Z565⟩,⟨Z1818,(R Z7553 u82 82),Z1818,Z1818⟩,Z3384,Z4642⟩,⟨⟨Z1015,(R Z7146 u101 101),Z1015,Z1015⟩,⟨(R u106 Z2177 106),(R Z7692 u89 89),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3635,Z5534⟩,⟨⟨Z1312,(R (R Z7296 u77 77) u89 89),Z1312,Z1312⟩,(R Z2676 u115 115),Z3885,(R Z6404 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z6510 u89 89),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1380,(R Z7329 u122 122),Z1380,Z1380⟩,Z2783,Z4062⟩,⟨⟨Z334,(R Z6804 u82 82),Z334,Z334⟩,⟨(R u32 Z1580 32),(R Z7457 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u125 (R u109 Z3134 109) 125),Z4382⟩,⟨⟨Z735,Z7064,Z735,Z735⟩,⟨(R (R Z1894 u33 33) u53 53),Z7592,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3452,Z4769⟩,⟨⟨Z1149,(R (R Z7191 u77 77) u89 89),Z1149,Z1149⟩,⟨(R u112 Z2287 112),(R Z7725 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3684,(R Z6122 u85 85)⟩⟩,⟨⟨⟨Z141,(R Z6622 u101 101),Z141,Z141⟩,⟨(R u32 Z1426 32),(R Z7354 u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2841,Z4142⟩,⟨⟨Z389,(R Z6829 u89 89),Z389,Z389⟩,⟨(R u96 Z1643 96),(R Z7499 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u125 Z3252 125),Z4474⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7097,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2002,(R (R (R Z7635 u85 85) u89 89) u101 101),Z2002,Z2002⟩,Z3508,Z4940⟩,⟨⟨(R Z1198 u85 85),(R Z7232 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2469 48),(R (R Z7773 u101 101) u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3823,(R Z6190 u89 89)⟩⟩,⟨⟨⟨Z194,Z6744,Z194,Z194⟩,⟨Z1477,(R (R (R Z7400 u77 77) u82 82) u89 89),Z1477,Z1477⟩,(R u57 (R u49 Z2895 49) 57),Z4222⟩,⟨⟨Z519,Z6854,Z519,Z519⟩,⟨(R u106 Z1749 106),(R Z7522 u82 82),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z3325,(R Z4566 u107 107)⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7124 u89 89),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u112 Z2064 112),(R (R Z7663 u85 85) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3591,Z5084⟩,⟨⟨(R u96 Z1238 96),Z7259,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2646,(R (R Z7815 u101 101) u122 122),Z2646,Z2646⟩,Z3862,(R Z6342 u77 77)⟩⟩,⟨⟨⟨(R u70 Z294 70),(R Z6771 u101 101),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u96 Z1547 96),(R (R (R Z7431 u77 77) u85 85) u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R (R Z3046 u107 107) u115 115) u121 121),Z4302⟩,⟨⟨Z586,(R Z7045 u101 101),Z586,Z586⟩,⟨Z1834,(R Z7559 u82 82),Z1834,Z1834⟩,Z3392,(R Z4686 u107 107)⟩,⟨⟨(R Z1036 u82 82),Z7159,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z2211 u41 41),(R (R Z7697 u89 89) u101 101),(R Z2211 u41 41),(R Z2211 u41 41)⟩,Z3644,Z5962⟩,⟨⟨Z1317,(R Z7305 u77 77),Z1317,Z1317⟩,(R u113 Z2708 113),Z3982,Z6425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20219 ok20219)
