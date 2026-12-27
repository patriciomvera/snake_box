import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s19557 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9297996778346138517550) (lf 1122313) (lf 1122313)) (node (lf 3825655849) (lf 666609714020384780) (lf 3825655849) (lf 3825655849)) (node (lf 6241820701) (lf 1125984577426145306) (lf 6241820701) (lf 6241820701)) (lf 3178861)) (node (node (lf 1269909) (lf 9371909873022863589454) (lf 1269909) (lf 1269909)) (node (lf 17114325167) (lf 693632415322816526) (lf 17114325167) (lf 17114325167)) (node (lf 139104127393965) (lf 107759119401002) (lf 139104127393965) (lf 139104127393965)) (lf 8043555114444149587984)) (node (node (lf 14698373275) (lf 882794047985975322) (lf 14698373275) (lf 14698373275)) (node (lf 59928551661581) (lf 882786895388819476) (lf 59928551661581) (lf 59928551661581)) (node (lf 114852675792889672121417788) (lf 1126010965704917062) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 6346391615862070296604)) (node (node (lf 828759099802157192) (lf 630578717978099720) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832804051) (lf 7453367393773962166294) (lf 14832804051) (lf 14832804051)) (lf 3162407) (lf 7822239229252087496734))) (node (node (node (lf 614413) (lf 9372062977818008420398) (lf 614413) (lf 614413)) (node (lf 33539064487963) (lf 7748371178268217606156) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376054863) (lf 90166933209124) (lf 6376054863) (lf 6376054863)) (lf 3449251)) (node (node (lf 99516339658901) (lf 88520082333708) (lf 99516339658901) (lf 99516339658901)) (node (lf 2105533) (lf 882783596853936142) (lf 2105533) (lf 2105533)) (node (lf 140753663295664) (lf 1062964968028782634) (lf 140753663295664) (lf 140753663295664)) (lf 8855419019271705673744)) (node (node (lf 17044242358287) (lf 17247322150) (lf 17044242358287) (lf 17044242358287)) (node (lf 130306960629901) (lf 7748515297854340235284) (lf 130306960629901) (lf 130306960629901)) (node (lf 1056895) (lf 1126015363751723090) (lf 1056895) (lf 1056895)) (lf 8043537106642709839900)) (node (node (lf 846773498580074636) (lf 7231817306008113594376) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12617996333166656798742) (lf 7748371185964799000602) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3359031) (lf 7896161313535881281566))) (node (node (node (lf 112160656195725) (lf 7896161326730020814902) (lf 112160656195725) (lf 112160656195725)) (node (lf 4094124061) (lf 909804095509250060) (lf 4094124061) (lf 4094124061)) (node (lf 1827033) (lf 107756703268902) (lf 1827033) (lf 1827033)) (lf 3441023)) (node (node (lf 14429708439) (lf 909815644810723340) (lf 14429708439) (lf 14429708439)) (node (lf 13691846853) (lf 7748515294555805351950) (lf 13691846853) (lf 13691846853)) (node (lf 17114800343) (lf 115454224416818) (lf 17114800343) (lf 17114800343)) (lf 7895918115857467949080)) (node (node (lf 270367) (lf 17247879210) (lf 270367) (lf 270367)) (node (lf 114363102478478) (lf 693636808805924886) (lf 114363102478478) (lf 114363102478478)) (lf 3178761) (lf 8043618171436002656284)) (node (node (lf 3288719401) (lf 74771488653320) (lf 3288719401) (lf 3288719401)) (node (lf 14564368585) (lf 84669375004698) (lf 14564368585) (lf 14564368585)) (lf 3162439) (lf 7822203205952626606120))) (node (node (node (lf 927837191354318991) (lf 9150566947541339553850) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564735) (lf 666610814874189838) (lf 1564735) (lf 1564735)) (node (lf 66527500509225) (lf 945866977925742630) (lf 66527500509225) (lf 66527500509225)) (lf 7822122127965194256400)) (node (node (lf 32437673631771) (lf 909815645347594260) (lf 32437673631771) (lf 32437673631771)) (node (lf 114362699776136) (lf 7453160227091591118868) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056315) (lf 137447141654578) (lf 2056315) (lf 2056315)) (lf 8855256894083166552088)) (node (node (lf 12080971941) (lf 141304022384710) (lf 12080971941) (lf 12080971941)) (node (lf 16174948553) (lf 82466727870486) (lf 16174948553) (lf 16174948553)) (lf 3375389) (lf 9372080982320913285148)) (node (node (lf 16174686377) (lf 9224254817156718952456) (lf 16174686377) (lf 16174686377)) (node (lf 138003676356811) (lf 909811792090808346) (lf 138003676356811) (lf 138003676356811)) (lf 3424599) (lf 9371900844932887904296)))) (node (node (node (node (lf 1188989886728962057) (lf 8855364992568851546158) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8120639541) (lf 7231799293808627335180) (lf 8120639541) (lf 8120639541)) (node (lf 14832853205) (lf 945846087204519972) (lf 14832853205) (lf 14832853205)) (lf 3162479)) (node (node (lf 1728667) (lf 9372081009808703979598) (lf 1728667) (lf 1728667)) (node (lf 499761) (lf 738668407570071566) (lf 499761) (lf 499761)) (node (lf 69826572574799) (lf 111055641034794) (lf 69826572574799) (lf 69826572574799)) (lf 9371765723749927010320)) (node (node (lf 33537051025429) (lf 1157536165243994138) (lf 33537051025429) (lf 33537051025429)) (node (lf 114912724082829) (lf 81370840121364) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980598973) (lf 1126015363751493702) (lf 16980598973) (lf 16980598973)) (lf 6862900449926877265948)) (node (node (lf 1417261) (lf 9224002615577585745928) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 7748542320551616135190) (lf 119311307415701) (lf 119311307415701)) (lf 3309863) (lf 8043618172535514284062))) (node (node (node (lf 352283) (lf 9371864822732938641460) (lf 352283) (lf 352283)) (node (lf 67623924949019) (lf 76969169698828) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523603999) (lf 882795694300626980) (lf 8523603999) (lf 8523603999)) (lf 3187075)) (node (node (lf 1237015) (lf 1157506477221642248) (lf 1237015) (lf 1237015)) (node (lf 1450145) (lf 78072305238030) (lf 1450145) (lf 1450145)) (node (lf 679987) (lf 7382827050) (lf 679987) (lf 679987)) (lf 6420169582758764707864)) (node (node (lf 52228882915343) (lf 141303082745894) (lf 52228882915343) (lf 52228882915343)) (node (lf 8707854109071898083468) (lf 1125981278890934292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2105599) (lf 7822203199355556839452)) (node (node (lf 1433647) (lf 693629116385280008) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 84665751093274) (lf 14430134423) (lf 14430134423)) (lf 3375425) (lf 8043744273325080887326))) (node (node (node (lf 918828892453732493) (lf 9372026953419035902006) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107765) (lf 76973196328972) (lf 8389107765) (lf 8389107765)) (node (lf 1810649) (lf 137447141097510) (lf 1810649) (lf 1810649)) (lf 5756068777307456864272)) (node (node (lf 84628054252200188107210772) (lf 1157554856002420748) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 179226167279687) (lf 945833992576876558) (lf 179226167279687) (lf 179226167279687)) (node (lf 16711868599) (lf 137447141326898) (lf 16711868599) (lf 16711868599)) (lf 6715371531134182948888)) (node (node (lf 1319071) (lf 111061479538738) (lf 1319071) (lf 1319071)) (node (lf 7583965263) (lf 7453178242589612261398) (lf 7583965263) (lf 7583965263)) (lf 3440913) (lf 8043681221830785957916)) (node (node (lf 3288702993) (lf 1062924286098227208) (lf 3288702993) (lf 3288702993)) (node (lf 14564270233) (lf 882790193923768346) (lf 14564270233) (lf 14564270233)) (lf 3293511) (lf 9297978760649094119464))) (node (node (node (lf 44531361898505) (lf 9372026955618059157562) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228309023) (lf 675618012249899022) (lf 4228309023) (lf 4228309023)) (node (lf 1941613) (lf 1126015363751493670) (lf 1941613) (lf 1941613)) (lf 9150287701274697891856)) (node (node (lf 50031738724379) (lf 1157509776696098838) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663051) (lf 693635709831168020) (lf 1663051) (lf 1663051)) (node (lf 68727731871803) (lf 1126007667170000964) (lf 68727731871803) (lf 68727731871803)) (lf 9371864807339775852568)) (node (node (lf 161631833489447) (lf 1157562556744679498) (lf 161631833489447) (lf 161631833489447)) (node (lf 120410953392339) (lf 945838390623158294) (lf 120410953392339) (lf 120410953392339)) (lf 3490077) (lf 9297915704756752678942)) (node (node (lf 29140480991253) (lf 7748542312855034740744) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 7748542322750639390746) (lf 120410684874907) (lf 120410684874907)) (lf 3375457) (lf 9372080988917983051816)))) (node (node (node (node (lf 110512261243017) (lf 9298113871936450363438) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639157) (lf 693631311784656908) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 90164651442212) (lf 16980353237) (lf 16980353237)) (lf 3408241)) (node (node (lf 46731190542357) (lf 9372081013107238862932) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 78068144455694) (lf 1564861) (lf 1564861)) (node (lf 1648386740367253582) (lf 7382548522) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 9371783738148436525072)) (node (node (lf 85837127663781805736280084) (lf 88521021702170) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 130306960629963) (lf 81368558485524) (lf 130306960629963) (lf 130306960629963)) (node (lf 14093889002893577273406) (lf 945866979804856394) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 7822131141761518780444)) (node (node (lf 59926403915789) (lf 666607514997129224) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832803989) (lf 1125982378402840598) (lf 14832803989) (lf 14832803989)) (lf 3375405) (lf 9371783745845017919518))) (node (node (node (lf 5167751181) (lf 9371783759039157452854) (lf 5167751181) (lf 5167751181)) (node (lf 104466222637210) (lf 882782497342308364) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038159) (lf 1125990074983956516) (lf 14967038159) (lf 14967038159)) (lf 3416479)) (node (node (lf 47832447049751) (lf 725157614727577612) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 882783596854001678) (lf 1613893) (lf 1613893)) (node (lf 16980287669) (lf 107756837699634) (lf 16980287669) (lf 16980287669)) (lf 7895909108658213191704)) (node (node (lf 86441664234464075638292494) (lf 17247387690) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 43435743043599) (lf 909808495971876884) (lf 43435743043599) (lf 43435743043599)) (lf 3252619) (lf 8043591149838238384156)) (node (node (lf 61026049777679) (lf 738665112659066888) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401625) (lf 945840589646381082) (lf 5973401625) (lf 5973401625)) (lf 3506497) (lf 9150566932148176764958))) (node (node (node (lf 43433863553039) (lf 9371846811632964010042) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107381) (lf 945832893065248780) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 115454224252966) (lf 1777873) (lf 1777873)) (lf 7600743184681767469072)) (node (node (lf 119307280507017) (lf 141296773971982) (lf 119307280507017) (lf 119307280507017)) (node (lf 40136939708425) (lf 909805197436993550) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 111058056986674) (lf 2039929) (lf 2039929)) (lf 9371702677753190219800)) (node (node (lf 1351717) (lf 141303082745906) (lf 1351717) (lf 1351717)) (node (lf 5436416017) (lf 7231862349700968775702) (lf 5436416017) (lf 5436416017)) (lf 3326229) (lf 7896161312436369653788)) (node (node (lf 7583703057) (lf 74771488718856) (lf 7583703057) (lf 7583703057)) (node (lf 67626072694811) (lf 84669375070234) (lf 67626072694811) (lf 67626072694811)) (lf 3391821) (lf 8855337967672552390696))) (node (node (node (lf 82209907429036952849072136) (lf 9372026963314640552008) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341855) (lf 693632410490978318) (lf 8523341855) (lf 8523341855)) (node (lf 68726792233005) (lf 115454224252970) (lf 68726792233005) (lf 68726792233005)) (lf 7822131135164449013776)) (node (node (lf 6107389979) (lf 1157536164975558678) (lf 6107389979) (lf 6107389979)) (node (lf 119860593524939) (lf 693635713455046676) (lf 119860593524939) (lf 119860593524939)) (node (lf 139654890217658) (lf 8707809066472044118084) (lf 139654890217658) (lf 139654890217658)) (lf 9371873814539030609944)) (node (node (lf 57727112241189) (lf 137449758998632) (lf 57727112241189) (lf 57727112241189)) (node (lf 119861130461395) (lf 882787994900512790) (lf 119861130461395) (lf 119861130461395)) (lf 3440927) (lf 7822203200455068467230)) (node (node (lf 12685058213) (lf 945830695921139720) (lf 12685058213) (lf 12685058213)) (node (lf 8191345281055680184474) (lf 9224281848650087874586) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490145) (lf 9372026947921477763116)))) (node (node (node (node (lf 900812294652559497) (lf 9298140893534214635566) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622837) (lf 7748326142271943819276) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 882795691481907236) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 12147957909) (lf 9372081016405773746266) (lf 12147957909) (lf 12147957909)) (node (lf 2105535) (lf 945833992576614414) (lf 2105535) (lf 2105535)) (node (lf 111225898279995991998988336) (lf 1062960569982205994) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 9298059812248247402512)) (node (node (lf 8117414157133615939732) (lf 141298250367012) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912724033677) (lf 81371242840084) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114816703) (lf 1062964968028962898) (lf 17114816703) (lf 17114816703)) (lf 9150296715071022415900)) (node (node (lf 97318390243469) (lf 675614714251886600) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106587207) (lf 738675004639838234) (lf 48934106587207) (lf 48934106587207)) (lf 3457327) (lf 9371864810638310735902))) (node (node (node (lf 95118293082253) (lf 7822347328837284118582) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451571470490) (lf 76972793610252) (lf 137451571470490) (lf 137451571470490)) (node (lf 761945) (lf 945846089083928612) (lf 761945) (lf 761945)) (lf 3539325)) (node (node (lf 12282175639) (lf 725164211797442572) (lf 12282175639) (lf 12282175639)) (node (lf 178126521434181) (lf 78072305303566) (lf 178126521434181) (lf 178126521434181)) (node (lf 16644735156) (lf 1062957271447273522) (lf 16644735156) (lf 16644735156)) (lf 6420178589958019465240)) (node (node (lf 8191210140627843104918) (lf 141300800765994) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912858300559) (lf 945837292990906388) (lf 114912858300559) (lf 114912858300559)) (lf 3482023) (lf 8043600157037493141532)) (node (node (lf 11812593806) (lf 74771488620552) (lf 11812593806) (lf 11812593806)) (node (lf 5973286937) (lf 882790193923702810) (lf 5973286937) (lf 5973286937)) (lf 3195205) (lf 9372026940224896368670))) (node (node (node (lf 43433863667727) (lf 9298086856935755857978) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058205) (lf 945832894944395276) (lf 12685058205) (lf 12685058205)) (node (lf 1712289) (lf 107759522054182) (lf 1712289) (lf 1712289)) (lf 6420169578360718196752)) (node (node (lf 7969822190145161576584) (lf 1125988427059118094) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 114912455598217) (lf 945833994456023054) (lf 114912455598217) (lf 114912455598217)) (node (lf 13872528070709319761976) (lf 115456103563314) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 8855220865286147522584)) (node (node (lf 160532187643941) (lf 141300398358596) (lf 160532187643941) (lf 160532187643941)) (node (lf 16174948559) (lf 82466190966806) (lf 16174948559) (lf 16174948559)) (lf 3408153) (lf 9150566931048665137180)) (node (node (lf 11879686313) (lf 1062924286098292744) (lf 11879686313) (lf 11879686313)) (node (lf 138003542139091) (lf 7453367395972985421850) (lf 138003542139091) (lf 138003542139091)) (lf 3391829) (lf 7896134297435675148328))) (node (node (node (lf 7674638256168252850316) (lf 9372062994310682837068) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325179) (lf 693632412638461966) (lf 17114325179) (lf 17114325179)) (node (lf 1639378441399271468) (lf 137447141163050) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 6641602564839673528336)) (node (node (lf 12550643867) (lf 88521021145114) (lf 12550643867) (lf 12550643867)) (node (lf 14631420107) (lf 738671706104954900) (lf 14631420107) (lf 14631420107)) (node (lf 2072701) (lf 945866977925742662) (lf 2072701) (lf 2072701)) (lf 9371909843336049639448)) (node (node (lf 97318121808009) (lf 1157562559026380908) (lf 97318121808009) (lf 97318121808009)) (node (lf 12544200349672429617172) (lf 82470351814678) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3195173) (lf 6862999530218191224862)) (node (node (lf 11437260579666835947542) (lf 639588115719241740) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 6241869901) (lf 9224317877447106904090) (lf 6241869901) (lf 6241869901)) (lf 3211625) (lf 7822239238048180518958))))) (node (node (node (node (node (lf 22541666230281) (lf 9371783754641110941742) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 6051207673089068548108) (lf 3825655833) (lf 3825655833)) (node (lf 8389369933) (lf 90162772361252) (lf 8389369933) (lf 8389369933)) (lf 3195245)) (node (node (lf 1728661) (lf 9298140911126400680014) (lf 1728661) (lf 1728661)) (node (lf 9371806279240076607646) (lf 9224065669270903930894) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138554573168844) (lf 1062957271447273514) (lf 138554573168844) (lf 138554573168844)) (lf 9297933711458680799248)) (node (node (lf 981886983952629915) (lf 88521021374490) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 100344827939109294114897932) (lf 81368558419988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 14020102025498287898684) (lf 115455700910150) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 6420178592157042720796)) (node (node (lf 3154485291) (lf 7231754255613330292744) (lf 3154485291) (lf 3154485291)) (node (lf 14295916741) (lf 7748515298953851863062) (lf 14295916741) (lf 14295916741)) (lf 3211559) (lf 8043600158137004769310))) (node (node (node (lf 221199) (lf 9372080992216517935150) (lf 221199) (lf 221199)) (node (lf 67624193450035) (lf 738667311682322444) (lf 67624193450035) (lf 67624193450035)) (node (lf 8523604055) (lf 1125990074983792676) (lf 8523604055) (lf 8523604055)) (lf 3473785)) (node (node (lf 117108525703317) (lf 88520619204628) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515697) (lf 78070023536654) (lf 1515697) (lf 1515697)) (node (lf 1153054011597390000) (lf 115456103563306) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 9372026932528314974224)) (node (node (lf 34636696870935) (lf 17247387686) (lf 34636696870935) (lf 34636696870935)) (node (lf 8707854109071898132676) (lf 8707745989688981749780) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1056893) (lf 9371702679952213475356)) (node (node (lf 1062952877965025444) (lf 693629114103578632) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14564384979) (lf 738675008263716890) (lf 14564384979) (lf 14564384979)) (lf 3424567) (lf 8043735266125826129950))) (node (node (node (lf 112161729937549) (lf 9298113876334496874550) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107771) (lf 945832893065084940) (lf 8389107771) (lf 8389107771)) (node (lf 1827025) (lf 4697964582) (lf 1827025) (lf 1827025)) (lf 3473791)) (node (node (lf 963870386419859607) (lf 945844441829752844) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 14228717765) (lf 882783599270068238) (lf 14228717765) (lf 14228717765)) (node (lf 17114800311) (lf 6979895346) (lf 17114800311) (lf 17114800311)) (lf 8043492068447412797464)) (node (node (lf 270365) (lf 137449758998570) (lf 270365) (lf 270365)) (node (lf 122059751022734) (lf 693636809342795798) (lf 122059751022734) (lf 122059751022734)) (lf 3211529) (lf 9150422815860589019164)) (node (node (lf 3288719377) (lf 909801896485928968) (lf 3288719377) (lf 3288719377)) (node (lf 16711885013) (lf 1062934181702877210) (lf 16711885013) (lf 16711885013)) (lf 3211591) (lf 9297942731852075089960))) (node (node (node (lf 113261375897743) (lf 9298140900131284402234) (lf 113261375897743) (lf 113261375897743)) (node (lf 4228341807) (lf 7453151216593801478158) (lf 4228341807) (lf 4228341807)) (node (lf 1621361844068098120) (lf 115455700910118) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 7895909104260166680592)) (node (node (lf 50029859676187) (lf 141297177133076) (lf 50029859676187) (lf 50029859676187)) (node (lf 118760746287240) (lf 9224047658170929299476) (lf 118760746287240) (lf 118760746287240)) (node (lf 8523849851) (lf 909834881834991684) (lf 8523849851) (lf 8523849851)) (lf 9297978751853001097240)) (node (node (lf 12081004709) (lf 945866983227408458) (lf 12081004709) (lf 12081004709)) (node (lf 16174948497) (lf 882787994900447254) (lf 16174948497) (lf 16174948497)) (lf 3391773) (lf 6715371534432717832222)) (node (node (lf 16174686353) (lf 909801896486158344) (lf 16174686353) (lf 16174686353)) (node (lf 122610245001371) (lf 945840589646643226) (lf 122610245001371) (lf 122610245001371)) (lf 3359067) (lf 9298122875837170237480)))) (node (node (node (node (lf 92919001391241) (lf 9298086850338686091310) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541145) (lf 7748308127873434304524) (lf 3825541145) (lf 3825541145)) (node (lf 14832853197) (lf 1125990074983694372) (lf 14832853197) (lf 14832853197)) (lf 3211631)) (node (node (lf 115459056910484) (lf 8855401042256591503444) (lf 115459056910484) (lf 115459056910484)) (node (lf 466993) (lf 7748371179367729233934) (lf 466993) (lf 466993)) (node (lf 69826572574767) (lf 115454224416810) (lf 69826572574767) (lf 69826572574767)) (lf 7379535378184181071888)) (node (node (lf 51129237069845) (lf 88521021653018) (lf 51129237069845) (lf 51129237069845)) (node (lf 121509793849541) (lf 1062930883167993876) (lf 121509793849541) (lf 121509793849541)) (node (lf 9445872513899808129212) (lf 137447141605446) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 7379409283991684235292)) (node (node (lf 24741897609229) (lf 639585917232857096) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368533) (lf 9224281846451064619030) (lf 14564368533) (lf 14564368533)) (lf 3326247) (lf 8855274911780210950174))) (node (node (node (lf 614427) (lf 9372026952319524274228) (lf 614427) (lf 614427)) (node (lf 67623924883483) (lf 945832893064986636) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967070935) (lf 909817289648947236) (lf 14967070935) (lf 14967070935)) (lf 3219847)) (node (node (lf 30238650343447) (lf 725164211529007112) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105521) (lf 1062927584633110542) (lf 2105521) (lf 2105521)) (node (lf 16980582613) (lf 137447141605418) (lf 16980582613) (lf 16980582613)) (lf 6715317487938654404632)) (node (node (lf 52231030431771) (lf 17247879206) (lf 52231030431771) (lf 52231030431771)) (node (lf 1695823) (lf 7748542319452104507412) (lf 1695823) (lf 1695823)) (lf 2105597) (lf 9297942725255005323292)) (node (node (lf 25841409253391) (lf 9224065665972369047560) (lf 25841409253391) (lf 25841409253391)) (node (lf 999917878962176150) (lf 882790193923670042) (lf 999917878962176150) (lf 999917878962176150)) (lf 3408193) (lf 9298122870339612098590))) (node (node (node (lf 1171471) (lf 9372062982216054931510) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 1125976880844259340) (lf 4094009373) (lf 4094009373)) (node (lf 1810641) (lf 107756703334438) (lf 1810641) (lf 1810641)) (lf 5829855753602429288464)) (node (node (lf 84628054252200188107210760) (lf 1157507577135939598) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 179226167328839) (lf 78072305467406) (lf 179226167328839) (lf 179226167328839)) (node (lf 2089175) (lf 945866977925742642) (lf 2089175) (lf 2089175)) (lf 7379454317788934766616)) (node (node (lf 1319069) (lf 141300800766002) (lf 1319069) (lf 1319069)) (node (lf 7583965261) (lf 693636812966674454) (lf 7583965261) (lf 7583965261)) (lf 3457297) (lf 8043699236229295472668)) (node (node (lf 7583703085) (lf 74774173007880) (lf 7583703085) (lf 7583703085)) (node (lf 16711884953) (lf 84667093368858) (lf 16711884953) (lf 16711884953)) (lf 3342663) (lf 9371765736944066543656))) (node (node (node (lf 44531361882121) (lf 9372062984415078187066) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523341879) (lf 7231799294908138962958) (lf 8523341879) (lf 8523341879)) (node (lf 68727060930637) (lf 107756703334442) (lf 68727060930637) (lf 68727060930637)) (lf 9297861653864642740240)) (node (node (lf 3959676955) (lf 141297310810134) (lf 3959676955) (lf 3959676955)) (node (lf 50033081294923) (lf 7231817312605183361044) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827243499579) (lf 7748542345840383574084) (lf 69827243499579) (lf 69827243499579)) (lf 7896134288639582126104)) (node (node (lf 161631833538599) (lf 141301337882706) (lf 161631833538599) (lf 161631833538599)) (node (lf 14430150867) (lf 1062931982679621654) (lf 14430150867) (lf 14430150867)) (lf 3522845) (lf 6862963501421172195358)) (node (node (lf 11363464596172608782372) (lf 9224281838754483224584) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 138003407855771) (lf 909811794104107034) (lf 138003407855771) (lf 138003407855771)) (lf 3408225) (lf 9371765739143089799212)))) (node (node (node (node (lf 92369178460297) (lf 9371900848231422787630) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639145) (lf 7231817308207136849932) (lf 12416639145) (lf 12416639145)) (node (lf 14832803997) (lf 909817289648717860) (lf 14832803997) (lf 14832803997)) (lf 3441009)) (node (node (lf 46732801155093) (lf 9372026971011221946454) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 882783596853903374) (lf 1564857) (lf 1564857)) (node (lf 1648386740367253550) (lf 137447141326890) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 7600959357463881646096)) (node (node (lf 85837127663781805736280076) (lf 141297579835418) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 121509793849485) (lf 909808493555761172) (lf 121509793849485) (lf 121509793849485)) (node (lf 115457138711704186097745982) (lf 9224317903835385970762) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7895918118056491204636)) (node (node (lf 90671650296583557193433100) (lf 7453151213295266594824) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14295802005) (lf 9224434968838395494422) (lf 14295802005) (lf 14295802005)) (lf 3391789) (lf 7896107270340352737310))) (node (node (node (lf 24740957921293) (lf 7896107283534492270646) (lf 24740957921293) (lf 24740957921293)) (node (lf 137451705696443) (lf 76970511908876) (lf 137451705696443) (lf 137451705696443)) (node (lf 17114587343) (lf 7748542328248197529636) (lf 17114587343) (lf 17114587343)) (lf 3441021)) (node (node (lf 1252047979033067543) (lf 725160913262510092) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 46734412161093) (lf 78070023602190) (lf 46734412161093) (lf 46734412161093)) (node (lf 16913465556) (lf 909834881834975282) (lf 16913465556) (lf 16913465556)) (lf 8043483061248158040088)) (node (node (lf 86441664369572614550798358) (lf 107762944606250) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 61028197556239) (lf 9224281845351552991252) (lf 61028197556239) (lf 61028197556239)) (lf 3350935) (lf 6863008536317934354460)) (node (node (lf 91277957943850287122137102) (lf 9224110701968642834440) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120901717) (lf 84669374971930) (lf 8120901717) (lf 8120901717)) (lf 3522881) (lf 9298140884738121613342))) (node (node (node (lf 3154370575) (lf 8043699252721969889338) (lf 3154370575) (lf 3154370575)) (node (lf 12685107373) (lf 7748542315054057996300) (lf 12685107373) (lf 12685107373)) (node (lf 2105561) (lf 6979731494) (lf 2105561) (lf 2105561)) (lf 7822104113566684741648)) (node (node (lf 119307280490633) (lf 909815644944941070) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729259986953) (lf 9224281842053018107918) (lf 57729259986953) (lf 57729259986953)) (node (lf 1693423836756508760) (lf 1126010965704917042) (lf 1693423836756508760) (lf 1693423836756508760)) (lf 7600842268271616311320)) (node (node (lf 29140078370853) (lf 17247879218) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965201) (lf 7453223278585886048278) (lf 7583965201) (lf 7583965201)) (lf 3277079) (lf 8043735265026314502172)) (node (node (lf 11879702701) (lf 909801896485994504) (lf 11879702701) (lf 11879702701)) (node (lf 67626072629275) (lf 1062934181702942746) (lf 67626072629275) (lf 67626072629275)) (lf 3490125) (lf 9371846801737359360040))) (node (node (node (lf 82209907429036952849055752) (lf 9372081006510169096264) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325111) (lf 693632410759413774) (lf 12819325111) (lf 12819325111)) (node (lf 1639378441600868428) (lf 6979731498) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 8043492064049366286352)) (node (node (lf 10671595675) (lf 141297311350806) (lf 10671595675) (lf 10671595675)) (node (lf 119860593524939) (lf 8707556838504631844884) (lf 119860593524939) (lf 119860593524939)) (node (lf 1144052860663316666) (lf 945863681269973060) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7896161310237346398232)) (node (node (lf 57727112241161) (lf 141304022384744) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 82468070113302) (lf 1744981) (lf 1744981)) (lf 3490079) (lf 8043564129339985739806)) (node (node (lf 12148056213) (lf 9224317867551502254088) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956933029675162) (lf 945840591123136538) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3514795) (lf 9372080991117006307372)))) (node (node (node (node (lf 122893) (lf 9371927869829187059758) (lf 122893) (lf 122893)) (node (lf 12416524441) (lf 9224065668171392303116) (lf 12416524441) (lf 12416524441)) (node (lf 6376087639) (lf 90164651507748) (lf 6376087639) (lf 6376087639)) (lf 3375481)) (node (node (lf 14295441557) (lf 9372063014101892137072) (lf 14295441557) (lf 14295441557)) (node (lf 1548473) (lf 78072305205262) (lf 1548473) (lf 1548473)) (node (lf 111225898279994892218925104) (lf 111058056986666) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9371864802941729341456)) (node (node (lf 8117414157133615939724) (lf 141298250874916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 130306155323533) (lf 1125981278890770452) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114587327) (lf 115456103743570) (lf 17114587327) (lf 17114587327)) (lf 9297870667660967264284)) (node (node (lf 130304007577765) (lf 9224047651573859532808) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106587159) (lf 7231862351899992031258) (lf 48934106587159) (lf 48934106587159)) (lf 3277107) (lf 7822347315643144585246))) (node (node (node (lf 112711552868493) (lf 8855364996966898057270) (lf 112711552868493) (lf 112711552868493)) (node (lf 137451705688218) (lf 1125976880844193804) (lf 137451705688218) (lf 137451705688218)) (node (lf 761937) (lf 9224317882944665042980) (lf 761937) (lf 761937)) (lf 3359103)) (node (node (lf 14429659287) (lf 88520081621004) (lf 14429659287) (lf 14429659287)) (node (lf 178126521466949) (lf 78072707956750) (lf 178126521466949) (lf 178126521466949)) (node (lf 16913170612) (lf 107759522054194) (lf 16913170612) (lf 16913170612)) (lf 6862900447727854010392)) (node (node (lf 8191210140627843104910) (lf 115459526115370) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 122609439694991) (lf 9224317874148572020756) (lf 122609439694991) (lf 122609439694991)) (lf 3514795) (lf 9297978754052024352796)) (node (node (lf 104465417232526) (lf 945830694041731080) (lf 104465417232526) (lf 104465417232526)) (node (lf 8120901657) (lf 84667093303322) (lf 8120901657) (lf 8120901657)) (lf 3227973) (lf 9372080983420424912926))) (node (node (node (lf 95668115996815) (lf 9371873833230728282170) (lf 95668115996815) (lf 95668115996815)) (node (lf 16980091061) (lf 9224317869750525509644) (lf 16980091061) (lf 16980091061)) (node (lf 9445732885817342951584) (lf 111055641034790) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6715317483540607893520)) (node (node (lf 7969822190145161560200) (lf 1157507577538592788) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 119310502109321) (lf 9224317870850037137422) (lf 119310502109321) (lf 119310502109321)) (node (lf 13872528070709319761976) (lf 7382827058) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 7600878297068635340824)) (node (node (lf 160532187676709) (lf 1157562556342026308) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027432137) (lf 82466727837718) (lf 14027432137) (lf 14027432137)) (lf 3424537) (lf 9298140883638609985564)) (node (node (lf 11879686289) (lf 74774173073416) (lf 11879686289) (lf 11879686289)) (node (lf 138003542139083) (lf 7748515301152875118618) (lf 138003542139083) (lf 138003542139083)) (lf 3424597) (lf 9298086847040151207976))) (node (node (node (lf 7674638256168252850312) (lf 9372081008709192351820) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292335) (lf 7453178238191565750286) (lf 12819292335) (lf 12819292335)) (node (lf 139104396091597) (lf 107756837699626) (lf 139104396091597) (lf 139104396091597)) (lf 6862963493724590800912)) (node (node (lf 14698127515) (lf 141297579278362) (lf 14698127515) (lf 14698127515)) (node (lf 1679437) (lf 81367216209940) (lf 1679437) (lf 1679437)) (node (lf 14020102025499227553884) (lf 111057654333510) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 9372026936926361485336)) (node (node (lf 101716168319113) (lf 141304022384750) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311307530437) (lf 1062931982679687190) (lf 119311307530437) (lf 119311307530437)) (lf 3227941) (lf 8043591150937750011934)) (node (node (lf 11437260579666835849238) (lf 639588116256112652) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8389369947) (lf 84669778165786) (lf 8389369947) (lf 8389369947)) (lf 3228009) (lf 8855256906177794457646))))) (node (node (node (node (node (lf 40133852274697) (lf 9371846805035894243374) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639543) (lf 675616912738271244) (lf 8120639543) (lf 8120639543)) (node (lf 6241755165) (lf 90163309232164) (lf 6241755165) (lf 6241755165)) (lf 3244397)) (node (node (lf 1269911) (lf 9371927887421373104206) (lf 1269911) (lf 1269911)) (node (lf 516153) (lf 738668406764765198) (lf 516153) (lf 516153)) (node (lf 138554573168812) (lf 107759522054186) (lf 138554573168812) (lf 138554573168812)) (lf 7822203192758487072784)) (node (node (lf 1286173) (lf 141297579507738) (lf 1286173) (lf 1286173)) (node (lf 114912724082885) (lf 909808493555695636) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980599021) (lf 1062964968028782662) (lf 16980599021) (lf 16980599021)) (lf 6641539521041959993372)) (node (node (lf 3959808043) (lf 630578719320277000) (lf 3959808043) (lf 3959808043)) (node (lf 14295916693) (lf 882787997316579350) (lf 14295916693) (lf 14295916693)) (lf 3227943) (lf 9371765731446508404766))) (node (node (node (lf 352271) (lf 9371765743541136310324) (lf 352271) (lf 352271)) (node (lf 32439015923739) (lf 738667312084975628) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376054815) (lf 7748515306650433257508) (lf 6376054815) (lf 6376054815)) (lf 3506553)) (node (node (lf 117110136316053) (lf 141303082745889) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515681) (lf 909805195020812302) (lf 1515681) (lf 1515681)) (node (lf 1007699) (lf 1126015363751493674) (lf 1007699) (lf 1007699)) (lf 9372080975723843518480)) (node (node (lf 52228882915351) (lf 141300800765990) (lf 52228882915351) (lf 52228882915351)) (node (lf 8117504253868195217548) (lf 882786898207604756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1056889) (lf 8043555121041219354652)) (node (node (lf 1062952877965025420) (lf 7453178234893030866952) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14564384919) (lf 9224110711864247484442) (lf 14564384919) (lf 14564384919)) (lf 3522871) (lf 8855392005370522796062))) (node (node (node (lf 918828892453732493) (lf 9371900852629469298742) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074925) (lf 76972793675788) (lf 4094074925) (lf 4094074925)) (node (lf 2105567) (lf 111055640805414) (lf 2105567) (lf 2105567)) (lf 3506559)) (node (node (lf 1253401) (lf 1157540562351046668) (lf 1253401) (lf 1253401)) (node (lf 14228750533) (lf 882783599672721422) (lf 14228750533) (lf 14228750533)) (node (lf 2040023) (lf 129749620408370) (lf 2040023) (lf 2040023)) (lf 8855148807692109463576)) (node (node (lf 270361) (lf 141304022384682) (lf 270361) (lf 270361)) (node (lf 122059683872910) (lf 7231817313704694988822) (lf 122059683872910) (lf 122059683872910)) (lf 3326217) (lf 9297996768450533867548)) (node (node (lf 7583703087) (lf 945830694041763848) (lf 7583703087) (lf 7583703087)) (node (lf 14564368537) (lf 84669777657882) (lf 14564368537) (lf 14564368537)) (lf 3227975) (lf 7822239234749645635624))) (node (node (node (lf 1187857) (lf 9371927876426256826426) (lf 1187857) (lf 1187857)) (node (lf 4228341791) (lf 666610817155891214) (lf 4228341791) (lf 4228341791)) (node (lf 1621357445551554600) (lf 1062964968028782630) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 8043483056850111528976)) (node (node (lf 3959660571) (lf 1157554856539291668) (lf 3959660571) (lf 3959660571)) (node (lf 118761216090248) (lf 693635709025861652) (lf 118761216090248) (lf 118761216090248)) (node (lf 69827377979483) (lf 945863679390826564) (lf 69827377979483) (lf 69827377979483)) (lf 9371765728147973521432)) (node (node (lf 30239724216359) (lf 141300801011786) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 82468070047766) (lf 1728595) (lf 1728595)) (lf 3440925) (lf 7822176178857304195102)) (node (node (lf 1378133375436881971) (lf 945830694041993224) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 138003676356763) (lf 84669375234074) (lf 138003676356763) (lf 138003676356763)) (lf 3539291) (lf 9371909852132142661672)))) (node (node (node (node (lf 110511187435657) (lf 9371873826633658515502) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639529) (lf 693631310979350540) (lf 8120639529) (lf 8120639529)) (node (lf 14832853149) (lf 90163309264932) (lf 14832853149) (lf 14832853149)) (lf 3244399)) (node (node (lf 1220629) (lf 9298122900026426048596) (lf 1220629) (lf 1220629)) (node (lf 1056825) (lf 738668411193950222) (lf 1056825) (lf 1056825)) (node (lf 62129856700463) (lf 6979895338) (lf 62129856700463) (lf 62129856700463)) (lf 8043618164838932889616)) (node (node (lf 33537051025421) (lf 141297579786266) (lf 33537051025421) (lf 33537051025421)) (node (lf 130305886871749) (lf 81371242774548) (lf 130305886871749) (lf 130305886871749)) (node (lf 2089087) (lf 945866979402203210) (lf 2089087) (lf 2089087)) (lf 7526983236581629083676)) (node (node (lf 59926403964965) (lf 639585920856735752) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832804037) (lf 945838392099880982) (lf 14832804037) (lf 14832804037)) (lf 3457321) (lf 9150422816960100646942))) (node (node (node (lf 614443) (lf 9372080995515052818484) (lf 614443) (lf 614443)) (node (lf 138001394393243) (lf 1125976880844161036) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070927) (lf 945846087204782116) (lf 14967070927) (lf 14967070927)) (lf 3375485)) (node (node (lf 47830836387863) (lf 141296371826696) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105505) (lf 78072707891214) (lf 2105505) (lf 2105505)) (node (lf 16980582581) (lf 1126029657402867754) (lf 16980582581) (lf 16980582581)) (lf 6862891440528599253016)) (node (node (lf 34636696838159) (lf 141304022384678) (lf 34636696838159) (lf 34636696838159)) (node (lf 44535523106831) (lf 909808495569223700) (lf 44535523106831) (lf 44535523106831)) (lf 2105593) (lf 9371729701549977747484)) (node (node (lf 61026049810471) (lf 7231862342004387381256) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973401685) (lf 84667093270554) (lf 5973401685) (lf 5973401685)) (lf 3440961) (lf 9371909846634584522782))) (node (node (node (lf 25840603766799) (lf 9372080996614564446262) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107757) (lf 7748515293456293724172) (lf 8389107757) (lf 8389107757)) (node (lf 2105565) (lf 4698030118) (lf 2105565) (lf 2105565)) (lf 6346364587667236257808)) (node (node (lf 84628054252200188107194376) (lf 725164211931660302) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1646665) (lf 7748542316153569624078) (lf 1646665) (lf 1646665)) (node (lf 17114521783) (lf 111057654333490) (lf 17114521783) (lf 17114521783)) (lf 7895963151853741735960)) (node (node (lf 1319065) (lf 10805379122) (lf 1319065) (lf 1319065)) (node (lf 5436448785) (lf 9224065673668950442006) (lf 5436448785) (lf 5436448785)) (lf 3490065) (lf 9371864809538799108124)) (node (node (lf 3288670225) (lf 1125974681820938248) (lf 3288670225) (lf 3288670225)) (node (lf 1794139) (lf 909811792090644506) (lf 1794139) (lf 1794139)) (lf 3490121) (lf 7379535391378320605224))) (node (node (node (lf 82208726765350394861289480) (lf 9372080998813587701818) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228243487) (lf 675618014128947214) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930605) (lf 4698030122) (lf 68727060930605) (lf 68727060930605)) (lf 6198817656675055681552)) (node (node (lf 6107160603) (lf 88520752709654) (lf 6107160603) (lf 6107160603)) (node (lf 1486237360290627659) (lf 693635711173345300) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140204713140443) (lf 9224281871739832057924) (lf 140204713140443) (lf 140204713140443)) (lf 8855364980474223640600)) (node (node (lf 1384489) (lf 141303082745960) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 82470754402326) (lf 14698586323) (lf 14698586323)) (lf 3359007) (lf 8043555122140730982430)) (node (node (lf 11363464596172608667668) (lf 945830695518486536) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 138003407790235) (lf 8707773014585280905242) (lf 138003407790235) (lf 138003407790235)) (lf 3440993) (lf 8043618180232095678508)))) (node (node (node (node (lf 109961364504713) (lf 9298122879135705120814) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622761) (lf 693631313126834188) (lf 12416622761) (lf 12416622761)) (node (lf 16980353229) (lf 945846087204552740) (lf 16980353229) (lf 16980353229)) (lf 3457393)) (node (node (lf 1243039680132513813) (lf 9372081014206750490710) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564849) (lf 78070023503886) (lf 1564849) (lf 1564849)) (node (lf 1648379043718479918) (lf 945866977925742634) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 7896107262643771342864)) (node (node (lf 85837127663781805736230924) (lf 1125988427864424474) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 130305886871693) (lf 81370840186900) (lf 130305886871693) (lf 130305886871693)) (node (lf 14093889002892771967038) (lf 1126010965705162826) (lf 14093889002892771967038) (lf 14093889002892771967038)) (lf 8043492070646436053020)) (node (node (lf 90673421238059478307651596) (lf 7748299118475156291592) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117540287063797563540) (lf 1125982378402889750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3457325) (lf 8043681222930297585694))) (node (node (node (lf 42333143965709) (lf 9371846809433940754486) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126004373065261210) (lf 909804095509184524) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14966972575) (lf 945846088681275428) (lf 14966972575) (lf 14966972575)) (lf 3473789)) (node (node (lf 1252047979033116695) (lf 1157506477490077708) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1459212463857270853) (lf 909805195020877838) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16913465524) (lf 945863679390810162) (lf 16913465524) (lf 16913465524)) (lf 9371648634557661675544)) (node (node (lf 86441664369572614550765582) (lf 17247551530) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 61028197523471) (lf 945837292588253204) (lf 61028197523471) (lf 61028197523471)) (lf 3416479) (lf 7822239228152575868956)) (node (node (lf 104465417232526) (lf 74770146443272) (lf 104465417232526) (lf 104465417232526)) (node (lf 5973385241) (lf 1125984577425555482) (lf 5973385241) (lf 5973385241)) (lf 3547567) (lf 9371927861033094037534))) (node (node (node (lf 5301854223) (lf 9371864826031473524794) (lf 5301854223) (lf 5301854223)) (node (lf 12685107357) (lf 945832894541742092) (lf 12685107357) (lf 12685107357)) (node (lf 1777825) (lf 137447141163046) (lf 1777825) (lf 1777825)) (lf 5829873768000938803216)) (node (node (lf 6789122479188201341064) (lf 1157536164438687758) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 57729259970569) (lf 945833994053369870) (lf 57729259970569) (lf 57729259970569)) (node (lf 1693423836756508728) (lf 115455700910130) (lf 1693423836756508728) (lf 1693423836756508728)) (lf 7822203197156533583896)) (node (node (lf 1315079681447624741) (lf 141304022384690) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14027448525) (lf 7748371183765775745046) (lf 14027448525) (lf 14027448525)) (lf 3326231) (lf 9371900838335818137628)) (node (node (lf 11879702697) (lf 945830694041829384) (lf 11879702697) (lf 11879702697)) (node (lf 104576584825608357357895706) (lf 84669777723418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162451) (lf 9371864816135868874792))) (node (node (node (lf 79724190736521) (lf 9371927886321861476428) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325103) (lf 693632411296284686) (lf 12819325103) (lf 12819325103)) (node (lf 1639378441600868396) (lf 129749620244522) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 8855148803294062952464)) (node (node (lf 102815008792731) (lf 1157554856673509398) (lf 102815008792731) (lf 102815008792731)) (node (lf 13826097355) (lf 693635713857699860) (lf 13826097355) (lf 13826097355)) (node (lf 138555311210682) (lf 9224317900536851087428) (lf 138555311210682) (lf 138555311210682)) (lf 9371900836136794882072)) (node (node (lf 57727112224777) (lf 141303082762348) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734814781461) (lf 909809593067388950) (lf 46734814781461) (lf 46734814781461)) (lf 3522847) (lf 8855220868584682405918)) (node (node (lf 846777897163456660) (lf 5534662810227242549260) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9224371956933029609626) (lf 8707809043382299934746) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3539297) (lf 6863008546213539004462)))) (node (node (node (node (lf 221197) (lf 9298239972726016966702) (lf 221197) (lf 221197)) (node (lf 16711622825) (lf 738667307253137420) (lf 16711622825) (lf 16711622825)) (node (lf 8523604059) (lf 909817289648783396) (lf 8523604059) (lf 8523604059)) (lf 3408249)) (node (node (lf 12147990677) (lf 9372081028500401651824) (lf 12147990677) (lf 12147990677)) (node (lf 1548465) (lf 1125977980355788814) (lf 1548465) (lf 1548465)) (node (lf 140753663525072) (lf 1126010965704917034) (lf 140753663525072) (lf 140753663525072)) (lf 7822347307946563190800)) (node (node (lf 8117414157133615890572) (lf 1157554857613033508) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 121509793800333) (lf 882786895523250196) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153061709118423230) (lf 1126015363751673938) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 9371657643955939688476)) (node (node (lf 103915460010125) (lf 693629112224530440) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470487) (lf 738675005982015514) (lf 52232641470487) (lf 52232641470487)) (lf 3391797) (lf 8043708244528061857822))) (node (node (node (lf 112711552966797) (lf 9298086854736732602422) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124085) (lf 882782497342373900) (lf 4094124085) (lf 4094124085)) (node (lf 106390194915959185433296928) (lf 1125990074984235044) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3383707)) (node (node (lf 100615985504407) (lf 88520081686540) (lf 100615985504407) (lf 100615985504407)) (node (lf 117111747322053) (lf 1125977980355887118) (lf 117111747322053) (lf 117111747322053)) (node (lf 138555109834932) (lf 1126007667169984562) (lf 138555109834932) (lf 138555109834932)) (lf 7600770210677578252312)) (node (node (lf 8191210140627843072142) (lf 17247830058) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 122059751022794) (lf 1125981278891212820) (lf 122059751022794) (lf 122059751022794)) (lf 3547567) (lf 9371765730346996776988)) (node (node (lf 104465417232526) (lf 74770146476040) (lf 104465417232526) (lf 104465417232526)) (node (lf 14564384981) (lf 909811792090578970) (lf 14564384981) (lf 14564384981)) (lf 3293509) (lf 7379481348182792060968))) (node (node (node (lf 113260302041231) (lf 8043735281518988918842) (lf 113260302041231) (lf 113260302041231)) (node (lf 12684992669) (lf 666610812995141646) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642313) (lf 115454224416806) (lf 66528037642313) (lf 66528037642313)) (lf 6862891436130552741904)) (node (node (lf 1269787) (lf 88520618491924) (lf 1269787) (lf 1269787)) (node (lf 118761216090308) (lf 675621310784782356) (lf 118761216090308) (lf 118761216090308)) (node (lf 2040025) (lf 137447141605426) (lf 2040025) (lf 2040025)) (lf 7822239225953552613400)) (node (node (lf 99517413531813) (lf 141300800766022) (lf 99517413531813) (lf 99517413531813)) (node (lf 16174948557) (lf 909809593067290646) (lf 16174948557) (lf 16174948557)) (lf 3490073) (lf 9371927859933582409756)) (node (node (lf 16174686381) (lf 1125974681821003784) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 882790196339834906) (lf 122610245066955) (lf 122610245066955)) (lf 3539285) (lf 9371873823335123632168))) (node (node (node (lf 7674638256168252833928) (lf 7896161339924160348238) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292319) (lf 7748326143371455447054) (lf 12819292319) (lf 12819292319)) (node (lf 139104396091565) (lf 909834881834975274) (lf 139104396091565) (lf 139104396091565)) (lf 7527046280379342618640)) (node (node (lf 120409073885339) (lf 88521021210650) (lf 120409073885339) (lf 120409073885339)) (node (lf 59928551710789) (lf 945837291111497748) (lf 59928551710789) (lf 59928551710789)) (node (lf 14020102025499227553852) (lf 1062960569982206022) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 9372080980121890029592)) (node (node (lf 101166882300068) (lf 5682227753418909384712) (lf 101166882300068) (lf 101166882300068)) (node (lf 14564368595) (lf 82470754467862) (lf 14564368595) (lf 14564368595)) (lf 3309861) (lf 6863008537417445982238)) (node (node (lf 12819292311) (lf 7453124193896525578252) (lf 12819292311) (lf 12819292311)) (node (lf 6241869853) (lf 1125984577426096154) (lf 6241869853) (lf 6241869853)) (lf 3309929) (lf 7600896323561772761134))))) (node (node (node (node (node (lf 40134926082057) (lf 7822347324439237607470) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639449) (lf 675616913275142156) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 882795691481808932) (lf 8389369885) (lf 8389369885)) (lf 3309933)) (node (node (lf 1728663) (lf 9298239990318203011150) (lf 1728663) (lf 1728663)) (node (lf 499769) (lf 738668407033200654) (lf 499769) (lf 499769)) (node (lf 138554371571884) (lf 1126007667169984554) (lf 138554371571884) (lf 138554371571884)) (lf 7822239221555506102288)) (node (node (lf 15944730714125) (lf 909815645750247450) (lf 15944730714125) (lf 15944730714125)) (node (lf 130306155323595) (lf 945837291111530516) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980599005) (lf 115456103563334) (lf 16980599005) (lf 16980599005)) (lf 6715326497336932417564)) (node (node (lf 1342104577880981547) (lf 7748263089678137262088) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14564368581) (lf 1125982378402562070) (lf 14564368581) (lf 14564368581)) (lf 3260711) (lf 7822257243650597011486))) (node (node (node (lf 614415) (lf 8043618184630142189620) (lf 614415) (lf 614415)) (node (lf 67623924949035) (lf 76968632827916) (lf 67623924949035) (lf 67623924949035)) (node (lf 6375989279) (lf 882795693897973796) (lf 6375989279) (lf 6375989279)) (lf 3539321)) (node (node (lf 954862087519273109) (lf 1157502079175065608) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 2105529) (lf 945833992576647182) (lf 2105529) (lf 2105529)) (node (lf 1007667) (lf 129749620686890) (lf 1007667) (lf 1007667)) (lf 5829873772398985314328)) (node (node (lf 34636696870927) (lf 17247830054) (lf 34636696870927) (lf 34636696870927)) (node (lf 8707854109071898132620) (lf 909808493555925012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1056881) (lf 7600842270470639566876)) (node (node (lf 8707709976289488437388) (lf 7748326140072920563720) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967038163) (lf 84665214222362) (lf 14967038163) (lf 14967038163)) (lf 3350935) (lf 9298113863140357341214))) (node (node (node (lf 112161730035853) (lf 9371909859828724056118) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094074909) (lf 1062926485121548300) (lf 4094074909) (lf 4094074909)) (node (lf 1826977) (lf 115454224187430) (lf 1826977) (lf 1826977)) (lf 3539327)) (node (node (lf 13745439023113) (lf 141296640262156) (lf 13745439023113) (lf 13745439023113)) (node (lf 179225630408775) (lf 909805195021041678) (lf 179225630408775) (lf 179225630408775)) (node (lf 2039991) (lf 7382548530) (lf 2039991) (lf 2039991)) (lf 9297870665461944008728)) (node (node (lf 270353) (lf 107762944606258) (lf 270353) (lf 270353)) (node (lf 1712209) (lf 693636810684973078) (lf 1712209) (lf 1712209)) (lf 3408145) (lf 9371783744745506291740)) (node (node (lf 3288703017) (lf 74773770354696) (lf 3288703017) (lf 3288703017)) (node (lf 16711885001) (lf 1125984577425588250) (lf 16711885001) (lf 16711885001)) (lf 3260743) (lf 7896026211044618059816))) (node (node (node (lf 44531361898509) (lf 9298239979323086733370) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341883) (lf 666610817558544398) (lf 8523341883) (lf 8523341883)) (node (lf 1621361843598065704) (lf 115456103563302) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 8855139796094808195088)) (node (node (lf 6107144219) (lf 1125988427461771284) (lf 6107144219) (lf 6107144219)) (node (lf 972891882211803272) (lf 693635709294297108) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 69827377979451) (lf 107759119417412) (lf 69827377979451) (lf 69827377979451)) (lf 8043618169236979400728)) (node (node (lf 161631296618535) (lf 141300801060938) (lf 161631296618535) (lf 161631296618535)) (node (lf 1522266157846528083) (lf 909809593067323414) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3473693) (lf 7895963155152276619294)) (node (node (lf 1482805) (lf 1125974681821167624) (lf 1482805) (lf 1482805)) (node (lf 138003407855819) (lf 1125984577425817626) (lf 138003407855819) (lf 138003407855819)) (lf 3318163) (lf 9372026945722454507560)))) (node (node (node (node (lf 110512261177481) (lf 7896161322331974303790) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639513) (lf 693631311247785996) (lf 8120639513) (lf 8120639513)) (node (lf 14832804045) (lf 882795691481841700) (lf 14832804045) (lf 14832804045)) (lf 3285391)) (node (node (lf 29139004497941) (lf 9372026969911710318676) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788214909369626001440) (lf 9224110705267177717774) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69826438094895) (lf 129749620408362) (lf 69826438094895) (lf 69826438094895)) (lf 9297996761853464100880)) (node (node (lf 51129237069837) (lf 1062938033081122842) (lf 51129237069837) (lf 51129237069837)) (node (lf 112713566560397) (lf 1125981278890704916) (lf 112713566560397) (lf 112713566560397)) (node (lf 14093889002893577404478) (lf 8707809069770579001418) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 7600770212876601507868)) (node (node (lf 59926403964941) (lf 666607514460258312) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330671253) (lf 9224317875248083648534) (lf 121510330671253) (lf 121510330671253)) (lf 3244331) (lf 9297996769550045495326))) (node (node (node (lf 1155085) (lf 8043618185729653817398) (lf 1155085) (lf 1155085)) (node (lf 138001528610971) (lf 76969169731596) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070879) (lf 90166933372964) (lf 14967070879) (lf 14967070879)) (lf 3391869)) (node (node (lf 47832447000599) (lf 1157554855733985288) (lf 47832447000599) (lf 47832447000599)) (node (lf 9445588753034933305504) (lf 1125977980355821582) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16711852213) (lf 137447141654570) (lf 16711852213) (lf 16711852213)) (lf 7600761203478323494936)) (node (node (lf 52231030431767) (lf 10804936746) (lf 52231030431767) (lf 52231030431767)) (node (lf 61028197556295) (lf 8707773011286746021908) (lf 61028197556295) (lf 61028197556295)) (lf 2105585) (lf 6862999529118679597084)) (node (node (lf 61026049810447) (lf 738665110377365512) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120901719) (lf 909811792090546202) (lf 8120901719) (lf 8120901719)) (lf 3473729) (lf 8855419026968287068190))) (node (node (node (lf 43432789811215) (lf 8043681238323460374586) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107741) (lf 882782500161093644) (lf 8389107741) (lf 8389107741)) (node (lf 1810593) (lf 111055640870950) (lf 1810593) (lf 1810593)) (lf 6420151563962208682000)) (node (node (lf 84122774184073) (lf 88520215838734) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259987013) (lf 909805197034340366) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654621479094) (lf 1062960569982206002) (lf 139654621479094) (lf 139654621479094)) (lf 9297915701458217795608)) (node (node (lf 1319057) (lf 17247830066) (lf 1319057) (lf 1319057)) (node (lf 7583965257) (lf 738672805616582678) (lf 7583965257) (lf 7583965257)) (lf 3522833) (lf 9298086840443081441308)) (node (node (lf 7583703081) (lf 882780298319118344) (lf 7583703081) (lf 7583703081)) (node (lf 50033349713947) (lf 945840589646479386) (lf 50033349713947) (lf 50033349713947)) (lf 3195211) (lf 8043618178033072422952))) (node (node (node (lf 82209907429036952849072140) (lf 9371864833728054919240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341871) (lf 7453160223793056235534) (lf 8523341871) (lf 8523341871)) (node (lf 62129722466349) (lf 111055640870954) (lf 62129722466349) (lf 62129722466349)) (lf 6862900443329807499280)) (node (node (lf 50031738740763) (lf 141297310842902) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410416455883) (lf 7453178241490100633620) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654890217690) (lf 945863680867319876) (lf 139654890217690) (lf 139654890217690)) (lf 9298086838244058185752)) (node (node (lf 22542605918217) (lf 17247879272) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 1125982378402332694) (lf 14698602707) (lf 14698602707)) (lf 3408159) (lf 6862972508620426952734)) (node (node (lf 12416622757) (lf 8707809033486695284744) (lf 12416622757) (lf 12416622757)) (node (lf 9224371956933029675210) (lf 909811794506760218) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473761) (lf 9371864818334892130348)))) (node (node (node (node (lf 109962438246537) (lf 9371909855430677545006) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416622745) (lf 7453178237092054122508) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 1125990074983727140) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 10537345173) (lf 9372026973210245202010) (lf 10537345173) (lf 10537345173)) (node (lf 1564833) (lf 909805195020779534) (lf 1564833) (lf 1564833)) (node (lf 62129856946281) (lf 111057654333482) (lf 62129856946281) (lf 62129856946281)) (lf 8855337954478412857360)) (node (node (lf 86322065875085) (lf 1157562553523453978) (lf 86322065875085) (lf 86322065875085)) (node (lf 130306155323589) (lf 1062930883168059412) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114816735) (lf 1126010965705211978) (lf 17114816735) (lf 17114816735)) (lf 8855148809891132719132)) (node (node (lf 90673421238059478307602444) (lf 9224038644374604775432) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1761367) (lf 738675004102967322) (lf 1761367) (lf 1761367)) (lf 3506477) (lf 8043699237328807100446))) (node (node (node (lf 42334217805837) (lf 9371864823832450269238) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004373065261210) (lf 945832893065019404) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778333) (lf 8707809048879858073636) (lf 778333) (lf 778333)) (lf 3506557)) (node (node (lf 10671562903) (lf 1157507577001721868) (lf 10671562903) (lf 10671562903)) (node (lf 178125984563269) (lf 945833992576712718) (lf 178125984563269) (lf 178125984563269)) (node (lf 138555109834932) (lf 107759119401010) (lf 138555109834932) (lf 138555109834932)) (lf 6198817661073102192664)) (node (node (lf 87421577519247) (lf 111061479538730) (lf 87421577519247) (lf 87421577519247)) (node (lf 61029271330831) (lf 8707809040083765051412) (lf 61029271330831) (lf 61029271330831)) (lf 3449251) (lf 7896026204447548293148)) (node (node (lf 12752126127) (lf 882780298319020040) (lf 12752126127) (lf 12752126127)) (node (lf 8120901705) (lf 84665751126042) (lf 8120901705) (lf 8120901705)) (lf 3178821) (lf 9298239963929923944478))) (node (node (node (lf 5301985295) (lf 8043708259921224646714) (lf 5301985295) (lf 5301985295)) (node (lf 12685058221) (lf 8707809035685718540300) (lf 12685058221) (lf 12685058221)) (node (lf 2105553) (lf 945863679390810150) (lf 2105553) (lf 2105553)) (lf 6346382602065745772560)) (node (node (lf 7969822190145161576596) (lf 945844441963970574) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 99135754527527676485861384) (lf 8707809036785230168078) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1693423836756377656) (lf 1062964968028782642) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 7895990173451506008088)) (node (node (lf 160531650773029) (lf 945863684692525124) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027448521) (lf 9224110709665224228886) (lf 14027448521) (lf 14027448521)) (lf 3375385) (lf 8855419025868775440412)) (node (node (lf 11879702673) (lf 74773770420232) (lf 11879702673) (lf 11879702673)) (node (lf 121510733439179) (lf 1125984577425653786) (lf 121510733439179) (lf 121510733439179)) (lf 3195219) (lf 7822347321140702724136))) (node (node (node (lf 97316511015053) (lf 9372026965513663807564) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819325087) (lf 7231817309306648477710) (lf 12819325087) (lf 12819325087)) (node (lf 1639371844329504812) (lf 7382384682) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 6420223621556246741008)) (node (node (lf 120407194837147) (lf 1157562553255018518) (lf 120407194837147) (lf 120407194837147)) (node (lf 14631403723) (lf 9224065672569438814228) (lf 14631403723) (lf 14631403723)) (node (lf 139654822838458) (lf 107759522349124) (lf 139654822838458) (lf 139654822838458)) (lf 8855401009271242670104)) (node (node (lf 89464347826477860678565896) (lf 1126029660020228204) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12544200349672429731860) (lf 945838390623223830) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3178789) (lf 9371729702649489375262)) (node (node (lf 30239992635415) (lf 5682236762817187397644) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 945840591525789722) (lf 6241869909) (lf 6241869909)) (lf 3178857) (lf 7600878309163263246382)))) (node (node (node (node (lf 352269) (lf 9372026949020989390894) (lf 352269) (lf 352269)) (node (lf 16711622809) (lf 738667308058443788) (lf 16711622809) (lf 16711622809)) (node (lf 6376087583) (lf 945846087204618276) (lf 6376087583) (lf 6376087583)) (lf 3424633)) (node (node (lf 14295670933) (lf 9372081032898448162936) (lf 14295670933) (lf 14295670933)) (node (lf 1548449) (lf 78068681359374) (lf 1548449) (lf 1548449)) (node (lf 140753663525040) (lf 115455700910122) (lf 140753663525040) (lf 140753663525040)) (lf 9371900831738748370960)) (node (node (lf 1302559) (lf 10804871206) (lf 1302559) (lf 1302559)) (node (lf 130305886822541) (lf 7453367392674450538516) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105473) (lf 9224435001823744327762) (lf 2105473) (lf 2105473)) (lf 6420223628153316507676)) (node (node (lf 130303739076749) (lf 693629112761401352) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 7453223280784909303834) (lf 47834326425623) (lf 47834326425623)) (lf 3424565) (lf 9371873817837565493278))) (node (node (node (lf 94568470151309) (lf 9371873831031705026614) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094124077) (lf 76970511974412) (lf 4094124077) (lf 4094124077)) (node (lf 1827037) (lf 3355787302) (lf 1827037) (lf 1827037)) (lf 3408255)) (node (node (lf 12282224791) (lf 141296639819788) (lf 12282224791) (lf 12282224791)) (node (lf 116561924391109) (lf 7453367389375915655182) (lf 116561924391109) (lf 116561924391109)) (node (lf 2089209) (lf 111055641034802) (lf 2089209) (lf 2089209)) (lf 7822131139562495524888)) (node (node (lf 1318945) (lf 141303082745898) (lf 1318945) (lf 1318945)) (node (lf 999913480378728590) (lf 693636808537489430) (lf 999913480378728590) (lf 999913480378728590)) (lf 3383707) (lf 7822257242551085383708)) (node (node (lf 12752117902) (lf 882780298319052808) (lf 12752117902) (lf 12752117902)) (node (lf 14564384969) (lf 945840589646413850) (lf 14564384969) (lf 14564384969)) (lf 3342661) (lf 7527055300772736909352))) (node (node (node (lf 113261375783055) (lf 8855419042361449857082) (lf 113261375783055) (lf 113261375783055)) (node (lf 16980091053) (lf 7231790287708884205582) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642281) (lf 137447141326886) (lf 66528037642281) (lf 66528037642281)) (lf 7600761199080276983824)) (node (node (lf 2080612379) (lf 141297176625172) (lf 2080612379) (lf 2080612379)) (node (lf 972891882211803272) (lf 675621311321653268) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2039993) (lf 1126029657402867762) (lf 2039993) (lf 2039993)) (lf 7896026202248525037592)) (node (node (lf 11544101029) (lf 17247879238) (lf 11544101029) (lf 11544101029)) (node (lf 14027432081) (lf 945838390623125526) (lf 14027432081) (lf 14027432081)) (lf 3522841) (lf 9372026939125384740892)) (node (node (lf 11879653521) (lf 7748515291257270468616) (lf 11879653521) (lf 11879653521)) (node (lf 138003676356819) (lf 9224254827052323602458) (lf 138003676356819) (lf 138003676356819)) (lf 3359063) (lf 7896161319033439420456))) (node (node (node (lf 1237141) (lf 9298122896727891165262) (lf 1237141) (lf 1237141)) (node (lf 12819226783) (lf 693632414920163342) (lf 12819226783) (lf 12819226783)) (node (lf 132507057627309) (lf 945863679390810154) (lf 132507057627309) (lf 132507057627309)) (lf 7822194185559232315408)) (node (node (lf 14698143899) (lf 141297579343898) (lf 14698143899) (lf 14698143899)) (node (lf 59928551710733) (lf 81367216242708) (lf 59928551710733) (lf 59928551710733)) (node (lf 14020102025499227422780) (lf 111058056986694) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 6198817663272125448220)) (node (node (lf 101166882300040) (lf 630578717441228808) (lf 101166882300040) (lf 101166882300040)) (node (lf 121510330785989) (lf 1125982378402398230) (lf 121510330785989) (lf 121510330785989)) (lf 3326245) (lf 7379517371482252951582)) (node (node (lf 104465954168982) (lf 7748272099076415275020) (lf 104465954168982) (lf 104465954168982)) (node (lf 8389369941) (lf 9224434971037418749978) (lf 8389369941) (lf 8389369941)) (lf 3342697) (lf 8043618181331607306286))))))
set_option maxRecDepth 524288 in
private def p19557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83c04784db104a188c0ae85390f9616340e7800702ed036622b80d90002114c172412f8a5614a4426824f080e14bc424835303a2051c296884b0a3e0ab426d861d0c3e14d429b85630a9217b4089806f087a0374094804b02761e1206cc0a10a5214b4425852f109214ac426845708a60aac15380d908be1f2c09788af05ce0604236846b0fd620dc0ae82bd097904be294852f109214b442580d908be1f2c295884d0c22004400786e50d1205141a9812f106e100c235828b005e01cc2a385350ba20c0c1588d22851714a429788490a56213423580a1119200d42de412f8a5214bc424852d1096036422f87cb001e1a2400886e50c2618440508457089a04bc19482bd05160e143f580330b7b046c39e43858a5214bc424852d1096117c3e580a10a560aac15081a702ba12f2145c52b0a52213429680a10a5e212415582a1119211b425e87eb02ba069a097c5290a5e21241a9852d10960eec0a280a10a56213428f844d055a0a8401780730a8e15242a585350a6e14e42b185930c5e156c2d785ef019a032c046812f0e7a00f408c87eb01f211b4126819512a220c411384fc825f02a42958529109a147c22282ad0532101c127843d02260a3c09780dd02721e1206cc0a10a5214b4425852f109214ac426845708a611346be846d08d61fac41b80d91b0216f4194802f007600f4344873d028e0744203824f0516151c29a8563022604540468385072a0ebc1b5884681b314a4296884b08a60ab4153820f0c261b9406d807f01b13606296852b09650a2e017803b0d12051c1454d7d814225b26bdc2c91aef0ae448dcd2b0b81184e106820f0f9600443724611839e07443e5800f0d1116f605085290a5e2124295884d057a20dc235896c870b037405085290a5a212c29788490a56213428f8457089a0ab4150808d02321cf426d85bd020e187c236846b0a6e1fac41b8549065200ec34481d105170d4c03940a18a5214b4425852f0a56114c2268483070a02841d983b70776211441a86e5057a0e5405284b4814335dc0468d7b08d214a4296884b0a5e2124295884d0a3e115c15682ab01421cf40a18407049e16f4281828b041a083c31786370f961b9429a853b0c2215a424d8115069e0d4c01788350d12004403e40a19aee0234297852b090612146bd84690a5214b442588490a3e35f426d861d0c3e189429a85370a7618bc309855d01421b940a280cd0002246c3448d7f83a20d4c24d40a18a5614a4426851f01460284422882507fe09242814d7d841e082437280a1104935de297852b09061214294844d055a0a846bb873d007a04726bbcd7b08d214a4296884b0a5e2124295884d0a3e114c15682a7080e093c28185bd0c5e0a2c106820f0a6a1f2c372861101b6126c008834f106916f6127840709b6140c30e843b8c6218ba1c2c52f0a56120c2428d7b08d214a4296884b1092213428f844d055a0a842de87cb041a073c1c2808d1afa136c30e861f0a6a14dc3178613093610ec1a985030d12093c01d8d769afb14a4296884b075e0ecc423836b1089246e22b82ad055635f21c2c51f0a5614a4426852d109635ec1b285bd0f96083448d83849afb00ec03e491b87660ffc26d83770be218721c2cd7b0a5221141c288e28bcf079c25a45bd8a5e14ac24182fb090a06246bd852d02da12cc25a83730706079c0aac15d02a914ce6a1816882ab246c4ac853302a915fe2f385bc8a6715fc29982ba9af714a4296884b0a5e2124295845708a6117441a8483096635e615e82dc8abf14f42af4d77823a1cf24bac15d02f924fe2038114923b24fc464818b1239046e22682ad05420474040811a925324fc4ba81ad125135d62c085418c52150269ec52b0a5213bc1f58d368b17162c69e82c892a7129c4a944338a5210cc22d413b8532111409d4d73887a144431d85e89ae309640a5809d01f6046235cc051009e1ae219fc357085a35bc19f845b05de0f0416244a38a5e128a6b7c40908160b126b6c6bd009a1b4a6b5c5ab051d35a62548a109acf125c24a4d6581621b6a19fc357067d358e2888d599ab20a3a6b0c15d0301357e29e85f49abb18c42c94d5b8296105c01e811a8be318c42ec45d38a7617c421e4597880611c40cb83030b2e17cc2e94d598b5218ee31e863a9aaf14d430e84d69aab076412b815d0341354e0a680d908a60aba6a8c11503da15946a7c6210b3d03560a680d49a9b24c449782ae923f247c49082ae91bf09cc11848dd91ba237c15740d9829a03621cec24f1a990e6e1ce839b0879145629085149a9b148c203828f022a16ac6a5c6310ac5352614786150c2e16ba307c6310c21177e31e85de8c0318a430045878b0e154e3078552910f14bc29585291112122c44340ff889a1114156829901fe0fcc04381389a8f175c16345c98bce17226a2c16702b2350e2bb85808a6714cc2df4d418a66162a69fc58b059634f629985ca8baf17242f385888b87170c31585d69a7714cc2bf4d39861e0b122eacd2b0ba920ee247848b107534de295852905420a6411884f09a6b06c40b54d33859e0b1a698c383096515de31485769a5f14b429583850965166e307859a9a5b01d402f45cf9a4a173a695c6290b6d34a61c182c49a4f14b429584b49a4b18ac2e1458f8c32163a298c16b0a6216122c1c62b0b05348e22b845305b9) (ReplayFast.packedGroup 6 0x19e06d86fa801714ac294852f113a093c0a1806d0a5a226c22b8453055a0aac2ac809b1056002c37d83bb041e032c0648001012201f444786a3000600143f3887100ce05440ae87f100660b9c0e482b1057a01241a6859680cf0aac1538180801714a4297809b1056114c15682a70016026406b400b8c3a01b4294852d0a5e226c28f8457055a0aac05d8893075e019c351807d0b1a002c3f3820d09b1019e294852d0a5e226c05d8893075e17ac2b7852b113a101c0a1806d0a3e164c142820d040a1f9c01e854f017a033c3dc8425087a04d40348067114d164e294852f0176224c30e85290a5a14bc44d83af0b21153e15682a708a6036c294852d0a5e226c1d785eb0a56227420381430a3e00444388351087a109405b87b881371564294852f0a5a226c2a786fb0b260ebc1d98893111e114c15682a70176026c06b45938a5214bc296889b041218742c8c51f09ad1636005800d0209156e294852f00920b0401a800d0d45153e10481430776023c064454b828a101c04781ea8a8f14b42958d3088e318842ad436b8b5a0a3a060c44d055a0a84079811880db14bc294852d00da0dac3dc80bf0182133a1c2c22910d10dae294852f070a1bec296889b041e0eec28f8d570a5614a4297889d054201b4042844d055a01fc08c875f049e101c1c286fb010e0514017851f088a158c317811309fe038c27083f3112d01b6294852f070a1bec036852f0a5a14ac2948453088a0a9c14c81ff096600f4057889306d60eaa036c8eb0a5e14a4155829900da232c0da854711dd01b603681c385320aac0db406d8a5214bc1c2881f08e2012c294852d0a5e226c1c286fb041e0eec0a2802f000201d406586a30ab6070c29b854900d9151e0d5881e8a7305140668073097b156c310854888e3115c22982ab054e05fc17280a2870b0e1405cc5290a5a02ec05c84ce88db14f42d24461835e24aa201c63d0b410e1615682a708a60a2e06b852b0a5a026c04c84b6849311a428142238be615720f5c24f022904b6254896a820b14bc294810508ba04b2082c52f0a520414438419785560a9c6b04177825e17a209ec55b0c4217b2098c5390a9504be31e856c81eb360404f8d2680f714bc295852900f603d444e412d88c21f9a082c45f0fa503d623787f280f714bc294807a814714bc296852911361bec3f3887108c2001c456407b88d611c43f840658a7a153a01cc2ab007214a4082852b10f614bc43b82a1034e1fbc236891c809300e4082804905420aac0d1404980720414294852d10f214ac43d852f10ee0aac15387ef08da25b422e845f10de1f540c0800f0d3601243a68043023500e6296852910f214bc43b80390faa117c29582a10532253c03284f109de12a411883eb12d501964a7893d0a520a8414c89730466089c42a4039825e00bc0a885290a5a21e4295887b0a5e21dc28f803910de0d3c22e80650fde05746934065839611b412681970936183c2c94039825e00bc0a885290a5621ec297887700720004007869b028e07441a980730a8e14d42c98065105205743f7846d049a065a032c52900720044374800f01ea1a6a01cc12f005e0544296852910f214ac43d8453055a0a9c032869b00721d340238407049e0574414820900f60234047817680f7050c6a8403988ae0aac156807b009604bc0178151020a14a4295887b0a5e21dc28f8453089a0a9c15080390fde072c236824d114a22bc0cb85910b2a058c29f853903e615b431a80db11ca046428186e9018e037421b88f5026204dc3cc4065825e0194051815d0085028e2948147025e00bc0a8852d10f214ac43d8453055a0a9c4148249041203d437480db011a07b42cf85370aca028c49f874c814714b429580a3096d03d6296852910f20824295887b049214bc43b81d1028e054428f844d055a0a841dd812d011a023c3a68119027a14d42ce862f03d603d407bc28f0b5a14dc30f84d681eb14a4295887b0a3e0a2c3cc80f501ee215443a822307f613fa145c52904ca03e442a413d8a5a14a443c82090a5621ec124852f10ee07440a3851f0b560a3c07c885501e609943cc412d8a5a14a443c83bb041214ac43d82490a5e21dc1a981d1028e04bc01781510a3e1114156829903da167429a85470ab216ac03780c9051e012c054812d027a1e62097c10505560a840d285290a5a21e42978877025e1174437845f0faa0a2c34d81050a5621ec22682ad05421fbc23688c900661d3408e830383e6058a145c457055a0aac007807c82ef036c37441558a5a14ac2f3412f854214a429588c70a5a1134156894f096a07cc08e88e30e9a041c48684a9011225aa082c52b0a5e120a06cc5630c621562050c5390c290126082818908da00cc02488c8807b36041b985290a5e2124296884b01b220d422e83b7014214ac4268457089a25b4236846b0fd620dc0bb8329005e00ec01e86890e7a04bc10682090f96055441241778a5214bc424852b109a0284296884b01b220d422e896d08d620dc23687eb1b020edc15382a1072605dc017803b007a1a2439e812f096a08343e5815d03e905de294852f109214b442580d9106a1174471852b109a02844b6846d0fd6114c22682ad05560a9c15081a7118e047439e8107121a05dc372808501ad05de0a885290a5e2124296884b01b220d422e83b70a3e)) (q (ReplayFast.packedGroup 6 0x133a036c40703d6140c31b85f30ad100de01b875d0e8e03bc38e4037806e1e44071886480cf019c0368229045624c2036c945044a2552034c53d0ae9019e47d8917044e23fa01ccd49093500de07480e10f69002e294852f00161d7c036811a801701b4294852f08ae0ab415582a705420a6400580a9006e01f46a986a30df600e40248035114e031c07a88b48073115c0368067089a0c9c23485290a5a14bc44d82ab05320a84153800b015200dc6a986fb041e0eec295889d049e101c28f807a806f019c29585290a5e2274127840700da14b444d851f08ae113400080b9111e01a437d83bb041e00dc01c80a5064d00de0a1852b0a5214bc44e8407049e000405c888f0146027c089806d05560a8401b87f1034a14a4297852b113a101c12780010172223c03486fb0a5a226c1dd820f0a3e0296234807b80f6140a04fc5630a6a1874294852f000202e444780690df614b444d83bb041e1642034c0a300ce002c054852b0a5214bc44e824f080e050c036852d1136147c22b8453089a0ab415582a70542035c052808d105604442b285690a6e14ec2cf863700d2140c0a88469034e027a051c067001602a4297852908a6113422282ad054e0a6406e81390f72038c44b83f101461bec69780d68173019c00580a90a5614a4297889d049e101c296889b0a3e114c2268445055a0a9c14c83b30172037409c87b901c6225c1fa83f109c20d9427f86330a6e176c1bb808d012202ea05cc5290a5a14bc44d852b113a002c054824f080e114c15682a701720ecc0a1820f0122033406c811080cf019c2978529017a225c00583ed015214bc2948453055a0a9c04080ff01ae1ee437d80ab01be00f205ec52f0a5202f420d8893001602a422984450756022403340bd8a5614a4297889d017a21a427480ce817b02f415082990465037e153829903fd033e03380dd05d214ac294852f113a093c203851f07aa178c29f862d09fd02f61e6852b0a5213ba05dc0d70df5019e00580a90a5e14ac2948445055a0a6409c87b900ce225c07180bb09de245a05dc52b0a5214bc44e82a105321384274823510d1019e00580a90a5214bc22982ad054e019c05cc28b0df5019e294852f0a5a226c1dd80670a56227412784070286028c44780910222159447f85370952176c1bb40a38a5214bc14c8445001602a415681390f7214ac44e852d1136147c22683bb041e02b4449836907e6138404dc24f080e13fc03dcd570c5d019e294852f0532111400580a9055a04e406f87b8801714ac294852f113a093c203851f001614d4317824900f6050c29585290a5e22741278407001614d42b18115011a01b445b8067054e0a8405c86fb03ea152c415407b80f614a4297806d05420aac03381a70fe2063c0c8891880f714a4297800b0a6a18bc295889d049e101c28f850280cf002c29a862f0a5614a4297889d049e101c28f824900f6002c29a85d90a5614a4297889d080e01b4296889b08ae1134033832905620af444783b301360de2033c00b0a6a114c22680a300ce02ec05e80f5072902f604180870112236c08388e88177019c00585350146158c29585290a5e22741278407028601b4229844d116e045404680870729019e033800b0a6a18bc2b1852b0a5214bc44e824f080e14b444d851f09fe02f42ad86fb077602ea05ec4e10a5614a4297889d049e101c0a1806d05420a6408980dd046a0e1445f40bb8a5214bc28f80670002050c296889b0ab61bec10780cb0aba14ec31284d681470124317852b0a5214bc44e824f080e14b444d851f111e0ecc28180a30bb2158c203814303d60c041bc40a38a5e14a404dc091017501ee00585350c5e176429585290a5e2274127840700da14b444d851f08ae113443883b70136223c281846905860ca402482b300f60de425b815d0145027e193807b0091026e294852f0136028c04f882b011e02ee37d82ad054e023422980b901ad028e036852f0a5214b444d810511e6231c08380851219027e00585350c5e14ac294852f113a093c203806d0a3e115c226815d0fe213fc281846900f600e4194838309c2002c29a85630a5614a4297889d049e101c0a1844d088a0a8414c823310d213a444b83f301ba0214089818f11dd026e294852f0a56227400585350a5a226c127859d02a201a4415809b02ba041404f88e2813714ac294852f113a093c00585350c5e101c28f85030a5a226c2ce815100d220ac0a1856303d60aac15382a105321fc40c7809f11b901a610481ec80cf14bc294800b0a6a019c447845705560ab4036807d0d4618bc2b1852b113a093c203851f08a60a9c28184690136023406d86fb011e20ac03482e7057a012401a807b114e057400187e680d314a429782ad054e114c04680db0df6023c4158457055601b403e86a310e2028c034815d00661fc204dc5290a5e115c15582ad00da01f4351852b113a101c0a1844d03d600d401c8329057a21c41c985290a5e115c15582ad00da01f43518453054e036c45480050df5019e294852f08ae0aac156806d00fa1a8c31785d90ac614ac44e824f080e050c296889b0a3e11341d9850308d2019c0f58379006a0ac4194803880cf14bc2948453055a0a9c046809100cd01a6294852f08ae0aac156806d00fa1a8c295889d049e101c0a18453054e0454453808d000a) (ReplayFast.packedGroup 6 0x1282124c52f093d08de297849c81b7053406d40d7829a035a119c5290a39070e295850a837f10346b841bd84ba356a0dcc28f087a357c2d941b58b520a3a0cbc28f0b6a16ca0bbc13700b904ee03a804281bf01d402e40a3868a110c1a0406783720a540df403d9aee0b1a005c0670016012c22b844505560a8414c81b502ee08cc0de80df0686092401e8197014604ea01ec52b0a521ff4406880b0fee139c01e892c837b021c03341779a7a019a09dc13b12c20cd44bd413b83860a8414c8237055a012c09d81bd02ee08ac19a8904838724d419a8940837b09241558299009606d402a876e820305cc0b440a387d20be2033c52b0a520a8414c806709e213bc080823080cf028c04282a1053208cc005824900960aac0de844508ae0d0c226806707e61ff417c81978386065c4af4249849206ac0d889408493118449041c386660cd44ae41978662259a096c2cb092a033e03d85c4813f351c0b5407b8c321832024c5830b7100f64aa81f711ed002e005804911a214a429584ef05560a6415382a1123e34dc1f6893908ae111449a81b7007a2502024c2ab053206dc294852b001613c4277852d08ae114c22282a104620fb41f5833d0092092404f4049805a2352005c00b05560a6415382a1128a129c6a6400b80f60b5c0cb807b05420a6411982ab036e0b8414580cf0a5a14ac2948453088a133c024800b10062004272812d0ffd002e297852b0386089c00584e7103a20642448497101625441778482801714bc296852b0a52115c229800b1042125c22e82b312a10126294852d099e065c03d82a1053208cc15581b705c20a2c067852f0a56114c22281ad1246089c024848b10ce139442f812d87d202141d540cf8a5614a44a780cf044e200c40084e50ffe0fa4096428b85c224b4145896112aa0b8c16b89730a5e14b429484cf072e0d3c3fd81f7010a23da1a7c52f0a56122424b82cb12f21704241830d0c520bec4ad85b7034d0b8e4b9852f0a5a14ac294845708a6002c410849708ba25e4159c2b310090b864a9897a85af021406f42b385ae120a03dc2b305560a640db82a1046e14b42958529089a111403382e11002200c27287ff07e60dbc043807a85c30acc4a981ad094e248a024c52d0a52115c229800b10d6012424b845d1252214416bc30d05b90ace0148916814b14c4306404980160294297852b090601242358928832f065c15988d1128224e422b844505560a9c1508299123e06dc49a803d867a0cbc12488ef0a5e0aac15382a10532353406f81f7007a20ec3fb42b3832e00b446a896708ae11141558299036e24940d6833d049223c44b482a1053208cc4a580df044e07dc3fa428b92f606b44964249826e018a104c62b0c1507ae69f816a838713ac27480a4832f113422282a1053208dc1fa81970386251449c88fb07a6250449c852b0a52115c2228935067a0cbc124888509ce220a0e1c44d088a0fd41508299046e14ac0168969121208ac0e181eb0411065e226844507ea0a8414c82370516251449c88fb07a625040cb82d70566215a16bc457088a0cf2159c1970a52221c2738884851700b44b381ad12490926295852910ae216c2728858846b138c43142098a52029440d84e9100507ae3ff84e51001069e16782b6832f123c246800a82ef244c115897a82ab076c03c413d85c21144171411d86b6102c22d411b838a126208ac14b023904160ed81a481ff093c28040fb887e110c19340f9877e10c41ab845a81eb10f40bb813481b310f409e80c8819f25bc0d689268183162c0b440bd861e010205dc5f30a9902e60e8835300dd029615080f5089a0ab4052811901ba14ac294852d113e147c2298445054e03e404480c101f6021443687bb1132035c1328141083e1bf410783bb09ae186c31e856d026602b405d40a58a5214ac07a852d113e002c156845708a60a9c05c80bd01b60b9c37e887308ba238c05288ad018e021c47940bd817214a4295852d113e002c22b8453017a117416e8872817b14ac294852d113e02f41dd820f000202e43b0814301ea147c15684450532238c05284db0122189444885f30aba032c054808906da04e4486889901c61eea05ec0b908ae114c16e82ad054e03d422985290a561bf406b80b90a5a227c005887308ba021c052c52b0a52114c2268395014a224205cc5290a56055441680f50a5a227c005851f0562151c05c8873069e11741db80bd00020b5c2e685f30c4a134a05ec00b0a5614a4296889f08ba25ac47182ad08ae114c226844505560a9c06d88ad0dfa001c00280c70fd21a94479819700fa011c187808512ca0fc448683cf113102e6294852b0ec2115c22982e50a5614a4296889f0172083410787e900221bf205cc0010a5614a4296889f0016147c05c86fd077602f422f87e9001e1a9426b800b06a6074429585290a5a227c1dd81430c3e189431085f30a92157403980cd006a024443d82bd112102f629585290a5a227c05c86fd077600042a3814301ea002c28f8453088a238c4b584db0122187c31288910c4217cc15e85ed0aba21ec065834b080a02a41cd80bb8756225205cc001028614ac294852d113e002c28f800d00221a943f481d106a6117c26a861f0966188415e854910f600d403940a591c625641ba896a814714b42948453088a027e1d5807b81be))) (q (q (ReplayFast.packedGroup 6 0x52c154814d0e2a199413280f70eb606d425684ab0e62029c3a9823d040e024c1da88a3039a1c84305875703a20dac2388d4f019a07b400081510301073600181cd0bb203320dac14b02921c54132860d08b20aa43ac84a30eae06d411f823d04421c9439881f90e42117c4a641f9853e0aa429d41b58296053c33281d10776083c292813f032e189c2db40f78292052c38a82650c1a090c0da8759041e0eec291814b029e199409f84590552128c07b8756836b090c29184f90292052c38a8265029e19943068235027e116415481b509e600dc4bb84a312e21d5c24b81d108a618fc323843b032e10f410383ff0e6212bc3a941b58486148c0a4814b0e2a09940a786650c1a04fc22c82a9029a130c2608739018602ac10184a30eae23b40e88225036a100c0fc4235846a187e270861b888e0a5c1194619829e052433781d10f15185e0a4814b0f1a038c3a142ff8292052c17f46158292052c0a686ad01c61aea309c0b9020e032207bc1d101ed18463ac80e10f61183e07084070f6518360a4814b029a1b0c07086b28c17116415484a2846b05240a58037089e0a7c27081c30aca103411a45658292052c27584e70acd10360a4814b09ca0bfe2b2878e84bb241c45c82ff121d076e206825c80fb076c03e4605870e0e3415745f9861a0bda2fac2f706aa0be22f7c50509e915e6170857886b30d6414545b388160b0c1ad85b28bdb12cc10c84ba85e70c3c17945998aea10b417b43e987d217b42cc802d095225222f6c3e90bde0bbc2fa801f003a17b22e1c2cb0b860d9a2fac14f0296010425488bc8be7053c0a580408bdf17a41f485ef119e00a446684a507da23622f7c3e9004600942f6c8f907da12944a145cd8b9a007c00d88ce8bd3053c0a4805c8a1f350c0ab43e98bd2053c0a4814b0bde17b42fa8029003e17cc152829f05520a5c28783e9117117de48182d1115517d62f785ed0bd224ec1f488f9003a22ec0a7814b029217ce02082ef00b917be2f48023004a23e41f4893a8bdb17a446b88cf07d200a446645eb8bd600b401388ce8bd724dc01288d28bd3179c2f4802d011224ea2f4c08912c5179e2f189370052241a2f1c02b0bc300b447c45db8bb600b400f88c08bb722ec01089368bb311c41b545d19a5615dc15c809302b117364588025117517160cf8162897b0cd46994071841e0eec06584bd00e116f610981d502fd16de107844c8b6b0c3c160419d8332067411d43338afe17f2198c5b506620ccc19a8cbe866333441988cc68b6b2aec559832f15690f0e1e383c3058516c62d882f48b6710ac15783bf077a0b0a2d8c2c505ee0b041e0842d08120d5c15745af96b602145d4459f8856167a08ac4170229104e2098114842b058c10a815e8b5b0b5415b45ab86c20a2a2d4ccc305a232da2d3c15f04ae05822d2c3850b7d168e16882b68b43031c004459f877e04722cec2fb0575138e0b7816709c616022ccc4a9125d165e1678465058e16562e485fc8b27121c242835d051508de1b08236875702d416583ab0b95164603a813b0082097612e81188b1b101c21d8d4b1aba0fac089822b032915d618682f48797097c24081c281b70f2c10f80da8ae705cc233856f8a6a05a222dc3cb01ad0f661f382f68017002c1ec422d801608b208ec00b023903e600580f8867f002c19f42af8016116a11dc00b055d08e611c8291047515b6068854e8ad70f3419582f88ad30bec19582f48acf15243d9456581c61d12269c46509a611da2b1c42904e235ca2aec71301561ac22adc707015a1aaa2aac74b0f2e038442945518e021db4074876a8a9f01d400a454d822602e409885668a9705b4233454990c603843ad4117822e011a2a3c2e308ed151627287908a870c3c17a453f84e21182250c4a1054d14f631d84608a7705740d1453782e2059a29acd410bfd14c60b881688a5f06c40b340bf817e04e2296c43b054d14ae1c285ca8a530c5417a451f859e147615b891b058d144e12e81a48a2310ec6b542b588ba0ad2269c18909a5143e46288c3055d142e25884f48a070b444d444579ab2115a280c21502fd13fe0f7816082ab0d7c0aa44fd86e20e5c16182cd059113ee1c182c287b30f641ef845a89c715dc26b44db80ee00fa26cc49708c9135e0b7815682b706340ad44d585a60b22269c16d02bd12de16a89a2826f04dc02d422d845a08bc15744a1887610f218ec31d058912760c6849c893f079c25c449d82ea055a24dc1c506d5126612981a489130e4c162409b8a46026a036c14300d911ae35c8d6c873b050c1ce411b8a4e046a07fc52301fd044e0a181128223050c08844618a42144222bc5210a25114e290850e889b149426b44458a4613f2039c14700e501be0a3806e819b051406640c9828a0322065c145019510f629184fe884b148c28143f38a4613ea1f5c5230a010f3e2938498876f16d42b543af8be615ca1d5c5a70aa90e6e2d38550870b169c2a2436f8c2e16621b4c6170b290d3e31085e0868b18842d143418c7a178a171c6190c090b8631585f885af18ac2a142b38c5217da156c5f508790aae2f7843c854f17ac21e428f8b620a3a150c5af051d04ce0a0813280e3051c0384135828204d20aac14f02a902e60a380b88533149c6bf407d829e01f208cc14b023101e60a780788273052409c428b8a5e) (ReplayFast.packedGroup 6 0x6e4098810f00dd044e2038424821b01c40f680bd0212053c346814d0dce05243c4806508d204fc0a585ef0c3600dc29080b910be074405d819708720ed431c885d084a12ac43140bd8212053c346814d0dce05243c4807100ca11a409f814b051a080c1078207017a039441384c3006e10a425684af01e2217420383b5012210940368637006600d42e987ed0aaa0d4c23f885e821301c403282870512092c08682470212093c3f6882710c611f442f8113029e1a341a9814d0dce14e41da83bb10ba12bc07241138fda209c0a7868d029a1b9c15282a90002000c6b087ce807307441a9803880d705240a5807100ca17bc089809301c6186c01b841d0a42053c33783fd0c2a04fc0a684ab095a029c3c38779076a0244103806a812701c4089861500ca17bc234814f029204fc0a5814d0cba1c2430d841f006e148409084ab095a029c39f872f07ee0ed4103809300d7239c1e983d111c20ddc04785dd0be222cc2af82a700d60332090c14902961c24138841f05fe10341fd812107e5044e03285ef00e211a40a4814b01d203bc30d803709d6107413381130e36090c22281218a7a18b2089c149029a052c35384ab095a029c38887050126239a088c14902961d5c07087ae81cb01c4072886081e301c40a4814b0acd03960a4814b0c2102f60388149029620bc3be80e30e6501c603285ef00e102e622c82a90515023e18a82f680e305240a5810302422452032c14b011e053c0328189007d0196047806505f617ca032c29f00ca01c40a4814b0206053c22780b90386245405e861b01ca13a4272869081cb1a3c27586a4817b01c40a4814b0206245403288f9029e1a3411388fc817302e4032814f0292052c0818071121e182c07886a08173023c03281490296040c03880b911f211540a7814b08b2179c01280bd119a24040c085f705be1a2a05cc0e5083e1384047802f00ca01c40a4814b020623e40a7814d022219241fe82410172044a088c0e5083e1384047802f00ca01c40a4814b0206053c0888907017a13dc480860b024a0ff4120811307aa0d042b0412584ca107c270814f0296199c09283d50bca01a409980ad0156198c266865a824b243c0a7814b07f60fdc33584790cc2181c255857f0cd20ad4485411180e205240a581030bc102e62b08341005a0f52047c06500e205240a5810311f2243c0a7829f08b2113c15488b9034a063c047832704ba19f2047c1490296040c038806505520a7c0d2890f11f222e40c7814f0cf61a0405c84e10cae09041fe80e5083e053432682e907aa17941db8111011e024433c850b0cfd02e60a7829f089e070c48a84e90d05019603881490296040c03285e3120e0bec17b40658292052c0818071121e23e40a780650312063c01f88b880cb05240a581030bce05240a5810300e2243c47c80e5029e0a7c1548125034a00bc05e8901036a22ac0dd841f02560ba402581291206168c2dd858f05c6061c23c8477024e02e403285e4837701c40a4814b020606d4455890f029e0aa414f8125034a02f4480802f11f2115422c8025120617dc16f85a30e9216ec171847908ee101c2a68241109d06d60a4814b020601c447c82a9053e04940d2812b0303052c0a780bd08aa11640a682dd0a9d04960a4814b020601c447c8125029e052c01f412b804a2332094c14f029206a402d412787f613a41ea4125803e22e2090c4a711f9039603881490296040c09080e4824708cc09184e909ce1ed2091c5450f11039603881490296040c14f8459089e0aa407281c3122a128c3c587af09d21eda072c4f701ca048c03881490296040c092890f122205240a784590552128c33a850d02961244304860108e611d417d80350312011445c40e5824601c40a4814b0206116415482970656049407284a312221ee424787750bd206ea072c4590552128c195814f029219d4093877500c20392093c149029e19d43d7850d121e06a4488832b029e052c24986090c0211cc23a82fb006a0bac0c482f1008a285a092c4f909e9048e0a4814b08b20aa409184a30e2d048e0a4814b020601c4090c90f01e3244424b890a81cb0144466407181ca03c403840e580e205240a580e501ce1c22072c0ed00e3039422c82a9036a053407286e7030221841dd820f03f2052c3a0814f0d1a05243c4813f053e0aa40e8835300e202ec123824b0212043441387ed0a72000c29d87ce80e30534373814f0d1a05243c48127024609b413480710ffe20bc00080030b7a1f3a05dc12506a607440dc828f0216043c05d822301720484064412583a204ac0948125051e02ec1118612830307e4072814d0dce052c0a7868d02921e2411a81cd0302080c103882f104e182c261885f006e0d4c214814d0dce052c3a081490f1204fc25784ad10ba152420083b5094107e607284590552149c0dac4a310bd060607281ed039a06040a7868d046a182c0da835310bd07b60a48789029609c41348037098620ba0e6c14b01ca1d040a48789048e093c41384ad0a9106d60a686e702961d040a48789027e0a3c6b58223087606d442e8401076a02440dc81250191001611180bb077200120dac4ab0a92101c21e4181829e1a340e8860b10bd03de0a48207095e1dea039c1490c7212ac21e87b2800b00141a880cd020e01ca072c0e50c1a0a940a78149027e)) (q (ReplayFast.packedGroup 6 0xdae00f8a3c86cf05c41a9c50f0a6d0d462548c6a869b00a4508434197a602145bd418186ea03a60c0856901d10cde18081a686130f041e2854e85ff0cd425e80cf1acd0bc61f682f885d700a463542e780522fda16fc1e902b10ad62538d20855b05bc2998158855700a45cc42a5894e0a860148ba485333034147c4a7182d088e17d8222851b009463f4289983e129c61d428799aa129c68e4285804a2efa139c2cf0b9616fc1638569034d08ce17d823284e300a45e4415b83d2056a133c1f70a61099603a801284c701d401f418f95be021457440e9873e03a42b5818e848f091c5cc425d97aa02145be425585a21472125c2cf1361091e0428b4e848712a46104241805231ca11fcb99047b00a46064235858e165426c410d821a11da119c2f904470cac28f4221956e087e2538ada8437129c547420f894a12a455e42078952306a099c2d106ea04ca0e4c075039107e616882c683db0a4414a81cd834604820e4c54f00f701ec00b41bf8052322a092c125002506ee0148c7e8373151c2dd41b585a200f2032c49500ca14da0cbc02918f5063e15d85d506cd061e16981750b4106061cf80e98596170c2e083cd1a5603a20a6cb9b0052303a0a5c0751a5a017409fc27f027104ce15c891b025504c616785771a560acc0ab81a708de1192095c39f059104a61ba8127873e0b3c6bd412581aa035c1e4801682470ef41ca4121807e010c20b811882230c84157410d85c615ea023c1bf008d03f607e810c821f09cc11d40e78612039a086c2550231042e53d8a81065e29e2084c1ad0a6d03fe0d68aa681ef102420782f681e30b3c16440ef870a17fa076c1a902cd03ae167853700920ae2074c59d05ed039e18982ae80e70ed403940e58282158a036c24f00d901ae1aa806a81c70c342cc40e187260b0a066c40701fd02f610f845a817710541e540b985aa0ae2049c0150102021403dc21b01ad01c617e851e80df097c20881c280d70d5c160406580f61612022c19f02bd00e60b280cb03f6100c2ab4037860a0b04019c35705e900160a4814b00e202e401b800500d603bc074861f0066106c2658712806701c4002806b01d203bc0a4814b0066098c0378702806705240a580710066001403580e9029a03bc353820f0776053c32a852500ca11a422a813f08b2011405d8551047e024c1fd83f907ee1c6c386871108f61c5c01c845d1af21c2a049c63908d2052409f814b055a0fac049871a8177052c0a781490caa04fc05d82ad069a0d4c386847f0e2d02ee0a4814b017501160198071000a01ac0748149029a052c07786a7041e053c32a852500ca04fc05e8551008a02ee1fd83f90e361204386404580e2052c0a4800500d603bc09f80330a4a03a40a78655029a1a9c10780bd0aa20eec0328469054a0aa405d871b01260aac050847d0e2e074402281b90dfe08f44ba8704817b08fc0e48196817700cc038800500d603a40a4814d029603bc353820f0776053c32a852500ca11a409f824307d6065c31b81d10392174c38b8551069a11fc38640b9806601c4002806b01d205240a6814b01de1a9c10783bb029e1954292806508d204fc275841d04ce02e438d83fb04860fac31b86390ba6065c1a6835303921c3438b847f0aa102e60358267000a1074275803300e203a40a4814d029603bc353820f029e19542928065027e02e41fc870d08f6120438b855103a208fc6b140b980ca01c4002806b01d203bc0498267083a13ac0198149029a052c35383bb0a4a04fc6b940938296053c0a48655069a0d4c386847b0e2d01ae002807101ce01aa039c091019a0de42f8855880d701c40028149029603b4384404588be0a62019c00500e200cc07180e908b20aa4022828b0c3101160198071000a03a407181490f1a01ac17f824f07fa019423484250c5a18ec0a585ef0c3600dc206841d008a0a142304045806601c400280e901c605243c6806b05fe093c1fe806508d2109431c814b0bde186c01b8521029204fc1548297032e09bc0db876e8067001403880930292052c30b80ef0e3100160a580050e8201c40a480eb0e29001603880bb01c200cc02280050292098c3b9806f85520a5c0db4045829e052403880bb01c219cc032814b0a4e148c08887b308f611f43cb8045006a2282019c14f029201c405d80e10ce6074405c8110800b052403880bb01c20904306813f0296001421c83b1076a0eec3d487a301ca130407b8037032e01cc2558564800b052403880bb01c21834032846902960014101820f040e1e0c072877b098600dc25680f10c1e159407f862d0c76118421184c90f5100160a7814900e202ec07086730482183422a813f029611641508d6b051e028411180050f2a02f4019806f0372101408584010aaa03343d18001057a0b9a037c071017601942348459055201bc1e7828b022101be025814900e202ec070844708b20cdc1a1879c806704fc05d82411ad602f40cb8639054204c40a7814900e20384339806508d2111c0a58297021e01bc21b8033006a15442aa848101e20fac2708122817b053c0a4807101760384339824100ca11a40a5834d06a61554088847b08fe03c42a880330b1902ee0388065029e052409f814b08b20aa40a687890dce1a3408480bd021a039429283bb0bde186c01b827101760a2c42f410f8542) (q (ReplayFast.packedGroup 6 0x2bc0558792800b0a7c14b814f07d200140448230829f052404a88d7004a24ea0a4c14f02920aa414b81b700b506ce1c4838f055d065610e816983b205fa0acc15d0975046e0d9836f0c861452050c1d90a2500c60b882cf0a3e165c10882c7007a0d2c2e085cb0aee0acc6a0815908ce05a40b38245040a0ecc01880a10c461132050c1cb06d202840ca81ad0235084628f846f0b2d043e108810e87d706b40b3439b820205cc6ba853a873305bc6a2436188160bbc1fa413980b604e402f434188da191a164c54102de174400442b986c2120a12fc5f508660be212ec59f061603e417c4253990a06c4620424d835606bc6334247835606c463b420d83e60582039c40100e5039629080e48413104420641c78b660b12036c52300d906e603a8016832700a40118aa8831f076412f81a48303094c11841538a0a13ba098c02900462a8a074c1710a65026e01480231521025604a80e90952026c22f40eb8a0a121a04dc4a901d2025404d824702a6063c1ba85a504ba113c167803d05720cac2dc85bb05e20bd417082e305f6134c1a085d50792115204dc0e9012a12a40a9818f06ea097422785af01d606b422a40958052189401484a918ee31cc0c085a5095204c41ba8c6d059e0ae42df839b0b760b8c2dc82e11a4a138424b84d908c6083400e803d05920cac1cc82f5089a0bec30e81b908e635740e3809b049a02540c94181895203a40148600819f359c06782c6826300a425486210952169463a85d5024f007451740e981d212a40938131030204a409384a90bc633320c0c5b7083d04c6254812709ca32fa093c4a901d216940988181059e04a41f581270b820dcc69582b3034e0bec27382090b321344574420981d204a425485f10bee0fac2e58d410a6e06b42744181826212a407481810c3104c62d284a901d211ec1ba8cc7189a330c5e582f109ce0cac17d82bb0b72082463681ad003e359c51f85d5198903a62ce81310b4a12a4074837308fa037405483650116152c0958029004609042e08d2b034e0bec17b82f507c20f6c1f48c0d153e07cc19c84b909ba0aba098c4a908fa152c0958029003a17046398c3f0b4a05c451781310baa31d22a5c4a908fa0b3c12044d183e612e40b084d10a9503a6014847d01d218962548621805631ba2ecc51909e1175629483150a0a120c24381dd06b111f6254847c8b4b175425285a5095217622d2c5d5094a12a42d28cc90252337230fc2cf02e203020a9cbcb010a2dca04ac1530129186e2258590808f023c18a819f008e171230ccb1501022f4230bc1ab15b1185628284ba8c27129c6894611833e044409d460f894e27ca2acc4a70ab108a61148cac8a6714cc0ab410d821a055a306c53305bd17862f08c4e89eb13d4665445f88b2117a305c0270c1300b454f460196c201fc57f45598ab2020c0448af686ef0ddc041808915cd17de58c808117a9127e268849e8be32bec0408ba88bdf129466945e98952313a2f3c02d18ed179601680271521178e0168c728bc300b461f44d3892e134a034c515026a01a432345dd895212942eccb7f010a2f5a2eac0290b8712a42528c788b7b00b45b045b7805a13a22d2cb1b01022f5a2d1c2d502e602e42d285a08b3b12a422245999732020457c45518aa22e7a2cac02d1819163e2c684a7005a332a2c6c02d1a2501be25c806f0969161665284a718e10e5625c84b50a0e0e522bdc4a7167915e60168bc08ad7129c5c54567810a2da22b2c027154d158e0f881628ac300a4638455f80462a9a1bbc377160d156659d808117f11256016802b15cd02960d681f7014a12522aac02d182915460168b968a9b12a46454549895233e22a3c02d16d11516623808716b114f60408be2863702240148b9c82230c6c08844178312105a26bccd7031a135a222c02b088914ee16a85a08a7315e426c4531855e002c1c083708a4b05d416f451d80562a5a287cc610a1b00b4623450b804a311a27ac02d18e113ae1f6808e89d32edc0408afe8127024c00b44e787da0bda272c02d18d9133600f8a168993007c52044c3804a31ba257c01f13ed12b600f8029142906e60dc82ba8947129466444a1895200b45db4493805a2bfa23dc47b17951246222841e890331dc0128aba88fb00a4636435382e206b41a9447b81022c4223cc1f71a69117616980c702e60022191c44908a20c8c2c8423782e6059a0c7c45d031d078e124823703c6078400b445f96ea02145e6445d810201fc5a1445b97a2022466a43bb877602240438b4288b300b422acb61010a2eda227cb79010a2f42223cb75010a2f34222c02918dd10f60168c7e887300b4635443781122eda212c02d177d019624b8064883f2f340408b12883b332c0448bcc88372e8c0448c34882f0bec09d4411811202145c1440d97b6021c5a244098812020c0408bb088132bf40448ae4880b12a463f43fd986602245cf43d187a202240408b3487f70fec044808716950fee5f9808517190fe61fc808300fe2e221fccb2b010e2b821fbc3f7010602045f443f79656022457743eb859e04aa1eac01d14690f4e2548d0c87a32bc40418bf2879f008451b43cb895230521e4c01f06990ef60118a1887772ddc0428bce8773129c5c74139886a04e21dbc01d17710e1613381710b0215dc16f4379803a2eda1bbc081177d) (ReplayFast.packedGroup 6 0x6f4205852b04ee11bc087826108d2138402580030072013c23087e50da21fa43ee87e707620514056404f8c7e190421d847107e61f8c03486cf01921f2201cc7e10eca1f0413687d680071384027814500720004003800305ca127434a86930d321a5c08d826e8073082c03980790196155c31d84610f0a00e43bb407987620ed43d04073841601cc03c853f0c8211c406583b1076a21f203cc20b1102203441f83b1007101ce105807300f2016409a857108e20d1406581fb07620ed442040798e5a208c409881f0a460ed41a480d880e714fc136864108e2032c1d883b5101d013e02786a70d521abc13686b4809f01f402786d50dea09b435f404f82861004027807900e60eb437c826d0dad01f60a186ef0de21b4c36d86ed049e122c0e0835680f30d2437d826d0db101ce15380e50df9013e0e286c08097185428284b301c6095c10c848309ba01440c0823b0a32054c1ef84f1045e10ac20c844308de06f4205852b04ee043c130846909c202bc0a1804f00fa00ec03c80011aaa0c94025849b056201cc055810b020e071636386c50d7a046e1a4819a82171be437b86df0dae1bac0e2848d0235041e05883ad0db61b8c37080ad86920a9a055c6dd0de602c435f4073841601cc05687a101562102027c0e30c2a095c28284b3043208ec278822f037a09dc08780af02a6102c295846f00c2041c14b810b02b2011424d832505860ac41728001009d042e0d0817d063e126c15c8019029e092c003844f07fd041e30a850509660864278846f01c6095c11d827700c208bc0de810f012207cc0d0817d063e126c15c8019020e00b4543857f1521041e55f80951599024603080c30a820134531802d14b901461838311053e0f84118404f852e0d741058072809b0184083826b052e0d74026809100a2013a083c061015e152c211810b020e27f401689f88a97152c3758d650d79152e2ba809110f9013614b835d01221c3c32f804d0e4d013e381804f0cb1108e14b809106b9014614b835d00b20144048865487ff271c012898c830306042a5419b875a0a9a0c0c0e303361414259861504ae08640c0808103e90fce1ff83f2854f148c1ff82a68303038c14a81808573108c1ad82b88ab712a45e4454184ae067c0fa42a7854e10ec1f940c9875a0322235c50503ba08b42ec823a88470f1c16e435d84de0d743cd804d100d0d7602780510ee109be34e826f0d090a5e23586510c960164327426b94de00b453440af852e156c05880af0d4d03ae56e802d15c1038e075854102a6102c2118505090a0d7414f861507ca13c412880e280d31d3c3b0871b0e561cec13580688b5712a45b845418a0a15022d4c4bf09e115d604880ac8847141426e84b286af080421140e381c60a2a118c51702a5038e14a8230800b0c342ba80e3058a0b041ab80048b4b12a42d7459f80160dc22cec33d00c516662548b5a8b2301d409c43e3859e13621cdc1f707350bce1f182f28b17141416080eb0292120a119c4a5148504fe1ec83e70465017e02e813f00bd02b605680af0f01161e25489de88af33242528cc084db09b4034424b88ae092c16a82d1185d115e4d68c2702e6301a211c52108ad108621084230fb909be34f86710ca61a1c13780ab00d115fe0b78171138d059660c84a91849032604880c88237059408d455d88461f622a5c50509e2150625f84b28a770c1414f453989522712281c5430b6a34e41ab85028a6726f425389cc83b7038c1a583390ae906560f98303041a065425c40418082076c02144cd866a033a101c02d00521332064c203015e0322087c251021d14ae2168355053d0af615e85908a070d2c15e83e105ed072e0478529085a0c540e5806b058a0f046b7829e801314ac00444b7896e0b3c28144b7896e2f92038c32f00e114c617d84e68a5b17242bf82c70ad20ada213c2cf084d10a619582f0884f0b544f241fb840205940fd40d9828a100404880d880d310a402c848f00d109a61348427026914561bf82c48a272bb45a38b9d17ca2f2c1c28bac89a312942548bd68227093c08944078286101c29680cc81eb109c07a449d86be01f224dc49b093a1b3405886c8893b02ac05687c689371d9c35b80af0ec511f6293849a88f7323464784971921093654c824d188d11de0d881ad155d11be1288275047511b624b810c88cf125c26c847705c617ea157c5750bf20abc0e5437b86f60a7a0bac1750a721272231c2af05ed117e4e782cf13a1113e0b889b7059e26e2125c9af049626b2226c5a908670b4c16a8cb0883f0c7c1624411882a10421edc3db05ed104620784ba881b12a452243e9895231d21d9c4a918190e3e2548a2e842f085c06a438982d6161c05a41b39a7e059a002c0050365097e002825e821f0014087425d800a09721b7c0050c210446002811086d3001429840e7800a039a1a5c0050c090676002819c838f00140e3433f800a16c2005c005001508b6002822c823b001408e40f9800a03e2157c005067d0aa60028432853f0014157423b800a08ea0a4c1dd0b5501f601d807c800b0fa400285f305ee176a002c149000a17ac18785cc852f157439b4005800a0a5c4ab8089120200a449942978952251a122c4c5096508762c5816a84231f0c3ed80590ed108161c1832883970c34160414f829e20cc056877e829f))))) (q (q (q (ReplayFast.packedGroup 6 0x36a0d5c9ab094e267a0d0cbff094e2f4a0cac2d10591061625383ba823f30042538bd4821b2f9c2538bca81e32f1c2538bb6818b12a45db40c1892e063408640b597f2129c5e74057859a06e2008c1f306060384008805681670e4c0ca4099873e002202bc39301320b1200cc01909522f3200ccbcd00322fa405a8057070613ec16d82d90b3e068200ccbaf179a02d40598be9094e2fc400c800306fa0db45de8153004a080c28b836f14f500665f78bd9003202ca05ac9a5179a2f845f48baf01062bbc05a8b4903ee2fac22e8d75020102d60438be881672fa45cf8bcd07ee021c5f58b49070a2eba02bc0f117b20e5c5d78beb03562f340c28b9f17c22fa41c18d29038e0b0c27e82cd077e0d6c04385c7018208741728b490aa605b40d4815f016a02cc08f80c500260e9c2ce8056830b2f840b880c10c1a0b340708aee81e32f340d58beb17c22ebc1cb82cf01e2187c060821d0b8e2e7c0b6859b02c2079c0f28185177906ae5d78be903562f32004c0c7001106ae0fb83a91691006600c8bbc817302e402482368343129c5f8401997da2fac0d68203033626940d08199004a29ec03a8be1059e033c1958d2d003201720d0c1ad0406066c4d281a117c2033c266832b14f601d4696803f00ba057c0b1821504b209fc0bc823a83430b3c5f0419b85aa042a07ec1b1099901ee16d80fc802b01ec00a418b878a0f0400a4181805a316a0aac02514f9053e0c6818b148d052618f8488828f051c0a4822917850526113822517fd051e63a8cdf04562f4a0a2ca7d003a27fa0a1c3871a71032619c80c88283016c21a833c81ff09340d880fe826b0db4161412f881e0dea08ec4b9023a12ca085c497021502ee05d81c304b6058a08ec25b0385046e1c1837082270d6c16e411183b21262087c37f0639042e11b81078a6a036a07ec2d9053d03ee69480f784ba13ea07ac30b0a7500ce01982be81d70e0c00140e59a3e129c66b409187ba0242071c311060e0a7a06dc17308c903664de898b035626d2066c30d03b60b1205fc509096902be0148a1a80af00ec0aa4055852a02ba029c0530712015c1d5405380a6172c02a82ca80a73504029816a817b02f46138037017e16d41878543019a118a05fc0bf003a288a066cd390b6a150c065c0f70782032619d829e818709741b840bf8486106a05ec0950836025461a8c21094e30f41f382f90bea008c546833b01620a7c1b483810a0e0912058c37d07460dc2057c1df027102b628e8a7080a301445d540ab80462ac2053c439196502660538081037900d604c80351525026612981ab035e3162048c3d7053d01f613e80be80f3102c07d83f480e727fc0c58a8a80db074c0eb812080d310cc22f4061863e067c2e282c50962121a004c2d302e6002426a405997a207dc5d9405180523102027c40b085a0bbc1f7808906c100d601a8ac4809b2c340128a6680732c940d68b00806b06b4550402f937a007c4c0401984fe06da00bc4a91a21001e25489ec8007038c00181dd06b21854071800303ba1414259821904ae08ec026810f04ee005c00383630515005e07181490005001e282861501c6095c25982190006077411d8019000e0184026827902a60984235847f08d21384145844b068e110c4ba802f098a01442a080fd002e126c0618039009e016401a806908a61184247855c80d31f943f48421033500d63df871f006a19da02cca05004a27d2026c5050bb10066140827509e1001e0b680e3000611fc15f861504ae1414259821903ba08ec235828b0896110c28c84c509e2054c028854101fa005c06182f5009a03ac048816d00320a5c011814f000e12dc4d0405184ae07cc04181a10a520fc2003c007029d005e00b80da80970d5429582a902a500be0a081470cd9000e28284830c2a038c12b84b3043213740288181047614642788153045e043c2378277081614ac0de897500060fc408e8111053e021c16181a106be07cc26280bd0032013404880eb052e008c0a784b715d5000e30a850509660864071848309ba06044ba825704761464278822f037a054c205852b04ee11bc087826108d2138420c842b000601cc017807900960164054806c80b30eb40348143080201f404c87bb1046227402c8527069203d204cc52108c21904322834f075e174c1d0832d069204d43db407d907a22244058461068207ea025c3ad07e618b431d812f0806177c230807d009605040588135054e0e840fd832d1019012e291871d0f72012c3cf407d8a4620fc39e804b109101e612b82190476098403680a900f20fcc316863b025e118444087ad102e016409a4079902a1eac44a826d10fd01b604c80bc805f095c10c823b04c201b401787a1111a222c42087510282148c08981cf0402093c288406d80da080403c84610eaa204c448888f049e07ec1a2814308f901e631f864108760d140fd8729019a2042036c8450f021fe41368838805f095c10c823b04c202a405e808d03e60684017803b00f21cd4036884280f302c410086710e221e9c3d281d1073901ce03987df0f8a1d94058803880e701cc230863f0c8a10ec1d783f30fc61f243b482110fb602c413440738fca1fa43ee87e70e460eb4291804b8692101a001c6150a0a12cc07182570432120c26e8181047614640a984f1045e10ac20c844312ea) (ReplayFast.packedGroup 6 0x3e4024805303b603a40448aa681f30094013804900a6076c0748089192903a625480a481a712a464a40c189522cd205ec02d156902960528609004e02960248ab50092130a029c0490097008c015802915490126024805307ce012c17b8089061e02940698b9d00b22e6a052c0530186012e02983e705f20bdc2fa804b013f0f9c1ec82f9040a0c2c1b880f905850196218834280b304fc05e4053809201940298059013e30d40608ba105e213ac1958085187230dc5aa8497014903060148052813f01240328c1e811f10a404f405980a60124032801f1441014e024806518290126032808f00b2012417884e706560bec044805301d20c3c2758085018233cc67881e519dd0306060851f1a362e3468c81ad03ee0f440b58d4302b503066818d071a0a05c406040e980a601241f682f101120cac03280e9028617e40a78a5914aa079452b414f803e014a0a1c01f149903a6029804905e2139c04482fb06560194074851f03e903a600f8a5080a7012417884e701120bec19580651916014c187814f18fd014e02483ed0112019402c8a3700a631fc2fc8ca1010a06445b481f701d2327a029c04905e2139c044806519160bec195814e8093014c024814301870f9c05880e680a7050c02483e705f20cec04185f507b20164047806502aa030c029415582860f9c2fa82f907b20ac402541438092023c032815517b62efc00f8a190286039a0aac08f00ca2efc5f18bf302e209cc69d8d41045e055a02cc06500b2139c0448c7102aa32d418780c482ab0bc4273808919820bec195851f19a9031600f8a4280b30124047805907ce0f6417c85f5067603145e480c3825e030a062cbcb06560bec28f8bd080b3023c0328bce8093023c062815507ce0f6417c808905f60c3c195804914f229dc28f8a7e8093064c0aa80c5011e02241ec830f01060194024805383ae2f72024c06502aa065c0c9808f07ce02241ec82f906560bec28f83fb00b2014c1cb837106e62fec15d804908f1065e0aa808f0112020c0438512832703140aa83d9061e02240478bc9179604fc5e84155818a023c032815514fa0bc4273832b05f60c3c5608ac90a3e2b520aac065011e031414284e7061e0a34032808f050a009427382fb05e20cac645814f8a3e327a062c06502aa0224062814f00ca055401280c5811203120aac15507ce023c0c98197003e06ea0aac065011e05540cbc08f14e601940478193032e0f9c00d81bb81f6284a0c9c065037602240c980c48377023c0dd82b1011e01940f38bbe83eb007c52a41979432006c53e4193804a053e00f89fe818b2a9c00d8a3680cb03140a782f109ce0cac18780650326021404a8c0f183230a41058b5080cb03140a784e7061e0bc419584eb012a0d442548cb9197606b40328cb6832703140a784e7061e02540fc414f818a140c0c980950ab503160a7819703ea031417880850656080c00f8a250416280a101c01f143d07d60a783b2832f081c0a7c197018a139c18681f5003e12a40a78a4506a629220fac38f032e0314273830d05f60fa42548c7303ea31da062c193018a007c6b441978452065c178832b04060d44042801f149e28f4504820b835a07aa101c1970452139c17d82f10656147c105801f0819065e0cb801f040508a60c98229012a284a117c1830a6d08a600f80c5832603120f5c1f7073e07aa113c01f147d08760128ab08377009425740db85a6036a0c9c4a9011e08f2098c2d10a59034e011808f00522a1a055c0251821023e10e80ab01ce08ac114821d0156039c1138131011e050c0dd408f845e01fc069808f05a214b40148589193e099c5b440d380fe110406e80d30326052c13282cd065605b4296857d0052055c0188c9e845f032c0dd822f0462023a117c0dd011615b406882cd04ca14b40b6822e846305bc168852d045f00a42be82df160d08a610e80ab01ce08a4115c3e7016108a6113856083cb06b4032419381a6153a073c19305ea0be41f080e683270cec06480e707b502ae0558227043a04c40c980830455064e0f283d9061e021c0118193158629ac1c28a5e832704fc0c940ab844e0874098822904560f6418780aa8457089c0f2422983ca04fc120408f80522712020c08f062a0102113c4a9043a140c04a82ea844b29940128b08843b089400e822700520872112c01d044a00741138131005228dc09f8a38844f0074014838e844b00a4518421d842228da10cc30d0b1508461f380fa840b0c14207830d0409082e2548c72807700ec02f41f582e207d2101c4a918d908060128ab2837f01ec1604197895228fa098c13101ba00742568a32826304c40658197012a06fa0fdc0cb0b6a0c3c2318542819716d469c8543006e032a0fcc4a9196107d60c8846c837f06fc1f380fb03ce0bdc043831305f2020c05880c900462b2c5598a61070a29b207dc0fb0235079e1f383d905f217d4025c0b1009610fc2838369099613ba025c04b0651030e06182c283cb00a42af41dd804a2b620edc01903a2128421241b983722f7a0ebcaeb070a08220e8c0190aa215e40168ba7005a2edc0418ae7070a021c5a041cf85a207e416485c0839300840168a0e816b134405a41c7869612ca0e2c2c3070e07220e1c1f50982094427941c185a606f619782348373129c5e441b197fa129c5e841af8666)) (q (ReplayFast.packedGroup 6 0x8340f98303017e038c28284b5097e054c1f68144817f07640d2818f022216a405f4197800a31fc014808117b5029e053819704fa0a84155c09519810a86002843884fb029c0cb8269805a15320cbc0a7197e1524053c269060608340cf816d032e029c15085e7041a05b40168c7504fa31ca150cccd18de333c167811319a1029e00280a6832f08340b682690606067c254819705120a8401684a919450a86106816d005a328413e8c9e851332546878d0d1a220b3c0894197800a065a13ec2cf037909a613482a1037706ec63742698952056c254824f879e3252120cc8f05fa0a220e0cc7d065e32120b8c19d02bd00460b884bc800b020c0028009002209040e04243835a185a120c0050012004402c40c988820322002c0830009082e25282430952086c107826901fa33720a2c2ab028907ae13e82dc82e3175c29740e5865e0b1c2e782ec81c30cac0f5400584f2038400280e50b1d05260128ab681cb03840a4828a81c309e407282410416063412782870726038424481711a720b3417d8467003e2962127c20b031a12a425280e10912337467082cd05f605c423340e584360392120c279010208f210dc4a50952337a0e4c2a5197d055e0ab81c9003104e60db813884170044120414d82320aea07dc441029902ae0558a870156082c07d8a84841702ac10d40fb809200b41054033849e0e0c01980fa8157016405541d783ae30c216fc24319b10ae615c89d485bb17bc66542d18952183a165c4a9193d0b2666f84a519ad0b062538c86857f269c1688bda857b129c1348d08857732f42528cb4857312944ee421f8952087a15ac30d09cd0abe55b809515610aae00d83bc855312a44ca42a780362a9a152c4a71a0101de03b8120854300b414cc4c918dd0a5e1c682bc82b700b40ad428d80b2306a071c00307160e4406480e28517129400f84a91495055e0158156851327042d68c8c850b0164616428186d631aa13ec4a90c2509e62e1858484ef00b425484c8824b01d40924273805202d2121c4a9048509be25482b519b109b6134826b9982129c68442698952128a062c269018905d6169817484d3129c12dc01f14b509561dc8b76847f07c425d416582ca016418d8c1083af01240168c2a8197032c04f41c1983612a4616413582e6070208ec2db00f60e9c2cf403383ae00cc09a83dd053e0f1c08e41c785fa09520a6c4dd038d01661358165029a08fc0448b9700b200ac609423f8052022402c81da829b0594044823f0299059611f826904d6059404a825b00923022135c241053202241558089054909a660780951829086e10d8a8884cf0bc4273825d86560bec12a4165847e0592120c2890952090211fc25d181a00b412e823f1839097611f825d04ce080c6094267805a09741b2823f00520ff2130c089047909761e5823f0952096e0168c3284af0e1c1c6834b019303241f082f884a7129c12d423f847e301412984a71816140c00f8a1c847f0ba411f82530092095c15080490112096e2548c3a82170b4c085425785d2129c11f4253981a300c024828e84a30cec17940cd819a0aba127c30d1a5108fe60e8c050092090411f4107820e040211fc23f0112307a126c2cf01f9092e1878d2881c7032407182f4848b0254638418b894a3372049c18b0125046625384a919e902762538c68807f01d40cf85c5027600fc1908259013a0462121c4a519c109062528c22847b00b411a41e183c2164a0bcc17902bd08d60148018846332742538c6e845f00a453a422996a600245ae420b80a62a5a102c027005a129c557416982c205a40b140a182c202840b141f9894e32ba0f2c2e903c907d601581d083cb009c056405583aa0152036c29d00d902ce1878204802300440594033860a00ca05dc4150175072601581c88023004410641d786161452004c151001107162538caa8367009c5544155859e033a095c1ad0215044e1f5853509b103e6004804901f230cc25480f90092002460e40f981f212a4084c0090aa903e60048594814b044c30d82dc8013012405280f9192e00240448154801303e40528009193d03e60048049014a00b46868049025502960d98009009202940e283f8814b03e40848009009207140468c95010e02920e2c0f903660024024802b03b602242b340f983660124016812b001201245c4808501f106ce0d981090152002402481c5192a020c05241c5836604241c2800900560dda0d9c109070a0024024802d00520fda084c04902120646044820a8257022407c410980120642074c02b0775002625480e90bce0424074812b038a01242f1839f03ae00240b88053065e00b40d981f9137a00840d48a2f028334b403a806b0281075e0b8839f09d2075c2fb41c5805603a2095c4e501d1042625481f501d312a4114805300921244046822f088e02a41cf800903ca03a400f89d314820714166812b0b9635040848cd0845f012465f422980923332105c44503b5080e044814e83f3025463541f5805611620f2c095009232ca0ebc1ad065e06ca0ddc021145d065e21e8cea832700b45834191809213d20b5c16d0249056e00f8a5282af00a41ea405782da015a0aac049029f00ac0ed40f98052076a074c04918dd029664b8b05070a2d9a029c0a50092014c0ed80f901d200b425480891599050e1b38ad481d3) (q (ReplayFast.packedGroup 6 0x3bc06d411199a207ac66680a7038e0e0c55a82c3059a03f2082c0350461039601a8021014e00fc253802515a5033e01a84a7012607aa037c16300de05a2049c03519da34544f5839b010e2e2a038c12f033a158c04f403d895200945644035807a00840ac80a7006a01c4096802d18f611ec0138aa3012600542a64093991a270412082d5035d01c601a803d0042056413480610706021c16182cd023a00b4646847b16ca27040fb8106806b00f40108159005a024c01a812d059610142548ca100e2328a01ac093005a00f40108159014e04b40678015014606cc01a8027155a01c4555403580ce320c01a8c850382125c0f18808819f04b40678c81194e271c0bd8ca8819f04b404380cf01ca0bf44e4839b16d503960d3851f0b720cbc16b89cb08ba2db2067cc83137e04d46424093805a00f4010815901ca047404984a90ac9024e0108159007a00b4072811d028206a4165807500c212a46508ca3065e033c16682c301260442072c021005a00f407282cb00c212a4650810513890396694838301120bec18c82c3059a0b941df811b079a03940158bc4833f12a468d411d9a520e0c0878319023a0b0a096c505008a067c0f08484807b13940968021014e06d40168c7318d60b3c0138a9f002a01d46388375025200f45b0832b02ee06aa0dac12d005a26f4635820d18e231dc1ba832f036904b6305802100c206f40168c7518e631dc1978497041a31c40a081a9005604b41cf8454837b0084030802d18ea31cc4de817305a606f463b4205894e0a846858ce907362e1a0e3c03f049d05ee19781c682b30564102822282b3029c010825702f600fe03a812f0112029401f80151a520e0c05d823f02b2048210fc025043d095e0bd82230042093c043825704b200b42538cab07362dba12cc02d0a65095e01682c0849f34a41c1810f01120c6417a82c2847700a45e540a5810e049200ac087011201d401f8323014a0052111c17b005a0836222843682f700b413c406f89be01ba010c021011e0a62010c08f004200b4517412f82f613fa07ac305025e03d20f3c42902a906ae2228bb68317062c66a415b9966025466540578b063494163805702cd04ae1d38370822b00a45f98bf5134e2f8c15f812a822300ac5df4105826a328a035c06b067903160b1811102c1028605082590826045416240af8bfa0f8a03bc19d00ee08ea04fc23b033a05e2047c0af018a023c04f828a811f00bc06280af011e12a451b8021192a032415340c5815e023c0628105146228cc51c813f0515041604780af018a056c1458089020a007409f8bc082b7022400e8bba818b12a463f8c8b049e327c06280f189ce088c17840af811e03c412e408f82b600bc04781ab013e007c05741ab8952009400f89ff04b6032601b833f04ae0c2c06480f4811f056c047801f03ce02ba047c2bb094e12a400f8a4d14b629640d680290132295450c81f7059e023a0adc28b05d503d616282c305b603d2062c0c5020b0edc51840c5812a083451b4099812a28640428a0a805f0264062802e819b00a40d540c58132031425480cd020a26fc17689c4820b041417684a904f9041600f8982819b129c299801f1311026605380cd018a0a040828aff02b628bc63682ed18e231cc00e809908a9056e51780f181e209e2082c0cd018a0a0408282ed014e007c1e48a01147e290c0428a0701322912082c0cd04ee08ca066c2f3095203340ad82ed146e328c6458021192a327c10c82d3003a32845df8497010a0414083415b894e12a465280f11475033617982f702b60844254801f019a294452c8a5714aa0c0e0b982d30225056e254815b05db03ac17642f785e60bdc019825b894e12a412d42f78952129c145858c85eb0b7417242f3895203141798a3118fe02241db42f3818a12a4014801f1426022452642ef805212ba176c3831a520b0c04f835b064e112417242dd88820efc1fa811a818b031416e89c1003e261216ec0c505ba06ea175c4a902b50b7625480c5014e0aec6458b03010e2d941cd8c8c857712a400f84ad01122942150c4a713cd08d613c8233803e089e1198a4a8377089c63640c5818a06ec11a897f005202244be423583760314044801f003a26720ddc0c5037608d4145c08902ad08d611a825d015e09de04483c8815f129c04480ae84bb28ec2538a2e837703140dd808902ae08d61f383d904ba0be20ddc0c5003e03c600e808901e1031606281bb046a056c1274235818a06ec11a827704fb007c4c3427784ce007c0148a18846b28dc4e28267041b00745df41bb8952083413b81ba841b12a401784a904ce0f242548379145d031613c828b018904160fb8b68814f020c053401382be169c082801283e700b40f540a7814e09e401480810169069619a81b4832f2ad407e8cd0814f020c05340bf811208d2053c0bf014e00140c7ccbb028b025466c40a7817e001405380e3855632c2053c0a7041a05b405f8005028a009400f83eb0b0200a4159818f01c6011c4fd418f82da02045e48bd307c62f420a2c005048a31aa05fc0a7095205140f9820d0606328c0128ad901c602fc073838b09ba12e20a2c1450952322c014853c828b12a40cb820d02da0c0c0c480a7028a011c0c783eb0b1200a42968081059e2fca0c7cca1193e125c16785970ad2119a0a2c0a70952) (ReplayFast.packedGroup 6 0x1a4254806b991632846518131015d01a625482d502e6004400b804700d2341c0898d0480d3004400b8503008e099c08a82e680cf004400b80e70456140c2028011002e039c11584a90022005c281804719e233cc1818ce4808b0044017801701ce08ac00c80450a72018e2548011002e140c02389e513e227bc08a81ad03cd0116008801701ce08ac2818586805f0064017804500c312a414340458022005c01781fb00320b440b9811907360b5413c8011002e011c2538045010a025408a8d20805f0064043802f038a00de0148089036100be00b8011008e01bc053803f0a0207bc06a824b027a00640178173006e1b2c06384a7008b2e4c5b78113172900de1698204805f006425380890a6600a44d540198022005c0538037005e0114281801900ce018466a8cc313ae336c55c8375034901860f781f10022005c2818019027a011c053806900c205cc031815f02fe077c0908267198a31b40898cc680c7004400b804703320924031406782d2058426f8213072a12e425a844908a211040918343099e13b417c406380ce005c0f7815d033a14643e887bd0fa6091c2458aba80c327444ed898b13b203642664045805e00dc15c8061089a0112030c011006e00bc00b85b5059a01160088017008e09e41058148805f00dc0088017005e010e04483e707b202c42fa82f90626097c03284f709de0dc428484ab11be133a017c011002e029c023806f007e021c017403f83de07c414a819902e2077c0448120806f004400b80a7006e08540b1815f03e205b40bf829503aa077c03b8043026e0bec187801901120184034806b056e16e416b85830b4201c411b40378022005c0cc803700c6140c073801909ba0114030806b007e12e41b985a3017201c65b081ad16f900fe00c804500c2140401f406199aa330c03089d6807f011409e8069007e01aa022c019008a091201fc173014e085c01f86cb018e2d82035c01913a227544de8129008a2662031c0170022066401b804700de14040fd8019027a09e415c844d008a00fc66a8cc300c304cc5bc4045802e00440238085012a045466c403f82e6004400b8047014e085c36580c716f6044c5be4037802e004404380c3005f004400b8047049201bc28080a7002e0044023806f042e092c09e803700d200bc0b987d10d96031c5bd849716f900de639802901122f42017c9bd0112033200cc011002e011c65c89cf196231ac65d8303196d005e0478011002e006401782190502091400f8095148500be001850507ce006c1c0825f02a5006611a80890032007c1bc4019869a097200bc0a70032023c00b4019811e0062010cbcf012a2f2200dc4dd06fa12ca00cc01900360a040dd8245003e00a45228a430252026200dc02f002200640108a2f00362a7c0648278804300bc09780a70022006411980c90792028404282f107da00dc1a184350882040c06b80c5045a004c0ae8178803300440178019050209dc6368c73145e31d463b82cf06020cdc2dc85bb05c20b8c26940199a5203d41ee8015874e046a008c0110032029c5898015004204b42538b32802b006400880a7007e2c7c5968b27059e00845978b1309522cac5988b0501fa044c5318173002a264a01fc0110032029c5938021165a2cbc58984a9094e2cac599811d1662264c1818b04806b12a401a4019803200fc00880a70952064a01fc0890022029c24a4035894e2cea00cc0a70022124a00bcaff003e2802008c021006a005c0088cbf025a0a92008c021002e004401a812d03d500460108017025a0064022816d014e018401a80110042005c0968021002e018400c84a70125006601a8021002e01840ad803518de0d94014841c802f00d401080a7007e005c65f8cfd19fe33ec6448ce3035a066c01289e3158e00542a44017806a00fc0318017193631f464b8c99059e03f455280d3006a325c63e8021014e021c00a8b670736270a00bc03f00c600d4035801700e20f4c01a84a919d6343c1268acc802f01ac01f8063006a0f4c035803f00c600d400b81ad017612a40108075025e06b401a80a719d6343c1448155005205b4195805d003101c601a802515a101ae01a80be80c700d401080a7199e33346688c6f196606b4167819b02aa00a403d811313a60cac00c816d025e01d402ec177024900fe01a803f197e322405f8548807f008401f803500c601ac0698021006a00fc031806b00ba019c03e8071052a09241e980a3006a005c0d684a91a1e2b3424b8335101101f601a807d004a2b3a03ec0cf002d01760108035007e018c03580e500fa017403840e5806a0f4a03ec03500fa033e0d680bb8952343c08589e880fb00d400b406b999e33346688c6f092e06b408589d300e20a5402e82490146019c198880880bb146403a814104ea09fc02e806b085a13da031c021007e00d4694838301120474043831905860064172844107860efc05880fb067a12e427681ef099e07fc03e827b00c6012a03dcccf032e333201fc035039200d40f5807b0209004601f84a719da345468b801115a501ee03d811101ca033a03dc0350042029c0f5824f038e34a41c1810f00e2022405d82c3096601ec1d3851b023610bc0338239098e0a0a088c0350042333c6668cd1092e044465982cf01fa2ad40f58035199a00840538087002a2dd44e9845d01df)))) (q (q (ReplayFast.packedGroup 6 0x9404d8ba6809b00f4624404780ea01540268085008e016c05b826500ae0a740ec812080af05f414d81cc809b0154026808b00aa01d402b805b01e6098c02c82a303b2049202cc1a30536016202bc057036e0a4c02cc17d0249015e15181d50249015603f808100aa16441488293052a015a02ac055036e0a441498057834605f402b826280ab074c02a84db00af025c132404d80ea02240418087008e07b42c8404780da06dc14881cc808702240158ba8807f2ed400e8a2c807312a404e4031803200c401c800908ad00e60038c2d000e12940eb40318032022411d40198032008401f803900860024023800904e600240268189031a0b2429483150656045c09d8031162a073c15c404d81ba002416f81ad06ce025422d4043804200240f98039807202240214039807e00640108089010e020c01c804d00ea015c0c4812105220a7409c405780120224014811f035a0d9c5e8403982de015c014818300722ba202bc4e3005206b45ea404d8012033201cc03902cd00fe0108277007d011e012820f0441010e012822e807306542c04021800e016200cc019043a009400c8039000e02ac0048abd0042022412582ee8073006405e4021800e02ac252824300422b5c0e58073028500861218007015606340a14019803201140048021029a007c0028009008600e41134021808a00640104045800e0a32021c04300120b7c15c81ad09c6063401f81cb0435010e66c89d502de007c1f58a430b02072c2bb84d6807f00241194021801207ca00cc261003202241384019800e01240194017801200460b280078022005c00c800718e6008401e81c480430b2c6394007803200440038017014e0084281803d0086018c01e812f01ce137418484b903e2027c14a8519007e022c0fe83a5099d010e66a8095196d00f6061804280430064010802f80c2062a010c021094e0064014808917f900861b280190052116a00cc011002e011c0108019005e00f4281804309522a9c6458c7f1942328c07f82fe807b00bc13c8011002e00bc00c8021049607e42538011002e011c6498aaf195a321c23b82fe805f00640108011002e00bc0218045035a004400b8503008e12a401e804d004a00a456b81e714f9013625480251581011625481dc805f0064010821f0032008401284a70052022454140198042004400b8007025e029c03a8019005e039c26e830904560112017c2790022005c0538039025e021c052816d03f2129c0088017008e324c6568c8716de0f8c0fb856e8033005c0038075002204bc0538019005e039c26e8309008b12e40f8809f052a146401f808b024203440ae8264807f0fb411684f6805f00640038021005e0af40538011002e00e40a682cf012a00a400b8075025e004402380a7094e02d468f808502d6044a017c01904de008200cc0a70022005c0038039025e0224052816d018600640178029021900be0d68011002e011c0b38581056600a40dc83e3034100860038011002e011c0108c7518da31dc0178a9f01fa0b3416785b518d500be0088017008e31d424b812f014e00e4635809518e202940b683e30b2e17fc1958d4101da34b2010c011002e001c01785030042010c01282ae8043004400b8503008e039c26e8309045612cc27c818f008a00fc01080e2808b32e404a8cd6807f125c01f4021835a004400b85030c06015c014832b05e2008201fc475082e11ca017c02f007e0b7c026821d05560b3c022404d80220b7c00b85b5059a01160088017008e082c110826b01fa335a01fc02f0022005c125821d090200a41008011002e011c167808914ea03f40d0402f8022005c003812f008e029c03a802f007200fc04a81450556335c0d682cf02aa00a4089832b004205b402e403f814e004400b814d00730c3c69c85b5071a06fc1288296805f004400b8007025e029c1258089014a05b41388011002e011c00c83eb005216045e581a105660f8a00cc029023d001e0538007008a089402280a70022005c0038047003200bc2818043055200e416a803f16162c3458180fd14b900fe0b98067003100be0038019014e00d400b8011008e01bc0038019008a029c125803f027a09242808089047200bc0b9803905aa1f343e88147092e0132017c0a7005d01160538011002e001c0228b1500d2039c11580c080d3029c00380450af62c52022c011002e001c02380a7003201145858b0d131e2c0c24b82d3020e12a40fb8b07010e2b72022c011002e001c00c80a7008a140c073822b055205cc033c4a900cd00e60088017008e029c01c8b23164a042c58e4067814e004400b8047166e2c8459c8427022501160038019014e00d40538011002e07ec0038019005e05cc0148089014e004400b804715d62bcc25b811315e900be25389968033004400b8047014e2c5c57f8b1916220c0c4c840078022005c00c8007005e010c02282cb00c712a40128ad4808b004400b8007005e010c2818019008e011429c8173095201ac63f4045808a00940088017008e12a401e824315ae042c56c40458022005c28180630b0d001e00c8011002e00bc073822b008a001c03382cb0022005c28180470952067c68182670229019e008801701ce08ac2818ce719de33dc64081ad00522f7404282f101c22e12022c011005e005c073822b0032011c022817300ce) (ReplayFast.packedGroup 5 0xf42d58208807b00cc04a803d0086022401f8b4c808702545c7803f80c600ea01ec033012a061201dcb3f01122d7a019c03300522d62019c03300622d82019c0070092129c0148b6e804f03bc0c34015802a019c5064015803a00a451340138112005400980070012081c00d40138026313200ac027002a314c2f0800301e2312a00ac4a9004e005427382fb05e20cac030851f18c5009e00480450952006e0038049021201aa00bcc51012a312a00ac0710952022428640138952022462e40038026000c282834b07ca145c2774013862e162a000c00b0002004c00385e08027000400581908003129c000400b9a5203dc00084e10066002a006c00703e9002e04484fb000213841c182c50236102c16e804f0016074400684e108160fd4217835b00f20b9406f804a801f00c4637400d883e055a005c00700e2001c00084a700850006000800b001a01c4044824b007d0036000800b011200ac5da400b800208440388001001a002c04481e480170e0c005400d801e00340138052801f0844038400d85da00341c182c31a520d6c04380cb0112020c172800f00360f0c28484b903de01da007c29505260d6c172817f0882057c19e803a801b032c044807303b5000600b8001001a00c401e400d8002020c594804d000e30c41c28087170d000600680330022020c0008d1516660e1466940018706021c000899b00f62e2a006c00705d2080a000c011000200c463c400182de00041c180830562021c00781e90c1a07dc5c8800d05a6172c2ff82c701b60e642468b94801f2cf457182d303ee15cc24f82ac801b001c006805713660e144cd400d9a8234ec003810103ee2b8c2928b5680170b0c16d82d9002a34a404180870112167c075800b074e0cf414f814b00be1054208800d001e17b42598013038501ee16280f507ba04aa039c02b00e301c41308c4480e317a4630406f80723142036c00904f1019662b8c5d059e318a00acd2901ea024400a405380a62a5403683e707b217d417c806506e202cc549813f153501b604480ad00a7001c029406b98c2001c0048c32807b00f46214069988e02546204067803e2e9a031c0070091018604482b518ad01765c0802d16c5016e0108007051d008602d80090041016e270803c80b307445fc405793c200144cb4055895200c2026c007185e0024685403d800e30440048c92804b009425384a9009a310c62e8c5f007a0602026c4a70952054402a8c47009a02240a78c4480ab01542538151005202240e8803d176901562548c6518ce26ec0ba8c62804b054402384a9094e009454c8a9d007a179454b402582a2011c254850b0112)) (q (ReplayFast.packedGroup 4 0x6c00180128037000c62e8009000609b2009cc2d000e3172001c0030042000c00d8035000a000c00d8013070a00ba009c0390006006c129400380720014054808b15fa30246288003056201bc00980251456007c0344039800e0014054808b007a00e4632403d800e3144009809c8073001c628803d00d20014054808b000e314401e8c5718c6019401680710a5a319c2fe8607007214c4269403d8a1e00f4281809c8033000c0008cb1189600646354003800600ce0108c50800700cc62b8039011a0014054808b0006009401ecc47003e28aa019c005070a00240174021806231c2002c033000e001404280870042076c03180b4804300cc0038021000a021c1428005010e00cc01dc009005209e2019c005010e00840428bb100521512010c4a90066008461f403380420014043806d000e016c606402180aa00a42d2400b803e28a2002c00b0042001402e40218042001c04a803b0042001400380728043002c002805d007a001401f8095007a0014015802d0076008425380330112016201fc2290ad500f60058b71012a00140748b7480170004002800b007a12a42a3403d800a16f4005cb75095200045c44005801600142cc8b5e800b018c002800b006712a412a400b801600ca002c033000a018c005808b16ee03742ee40338066) (q (ReplayFast.packedGroup 3 0x26f40018089176e008c54f8007008e049a002c009000200c40018c6d008a020c57f800518ee00640ca81cf02de16040b3848d004e31ca004c001000e0594000800500260e142538009002232aa009c001094e0024008800301062c3a008c001000e0594014800100121564000800500220e140008009006e000a008c0110003000c00080130006022400f8015003600840448ba7047a02242538bb5027e2eca010c0290056026c03884a70186312200fc0030112014200dcc43005202245d64013800602245d48029187d000e001808d002610240148c46802700cc0018081094e004c0048bf90076004e00382848007) (ReplayFast.packedGroup 2 0xc25480008007000c0008365187e005c2528c55005a01c4281800a800700041b28007006203e42e14001800200240018089000a00340074005800200240188003010602245db8023153e00144de8011003a28bc03a8040802300040048031000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19557 : (runProg 6 (evenMask 217) (s19557,get4 s19557 0) p19557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h85 h89 h114 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u123 (R u115 (R u113 Z2603 113) 115) 123)
  have u119 := (R u123 (R u115 (R u113 Z2612 113) 115) 123)
  have u99 := (R u123 (R u115 (R u113 Z2615 113) 115) 123)
  have u83 := (R u123 (R u115 (R u113 Z2616 113) 115) 123)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have good : Claims4 f s19557 := ⟨⟨⟨⟨⟨⟨Z141,Z5540,Z141,Z141⟩,⟨(R u32 Z1418 32),(R Z6906 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2361 48),(R Z7485 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3810⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z5827,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,⟨(R u96 Z1607 96),(R Z7078 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2780,(R (R Z7646 u85 85) u116 116),Z2780,Z2780⟩,Z4808⟩,⟨⟨(R u73 Z663 73),Z6310,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨Z1943,(R Z7228 u85 85),Z1943,Z1943⟩,⟨Z3182,(R Z7775 u99 99),Z3182,Z3182⟩,Z5058⟩,⟨⟨(R Z1041 u116 116),(R Z6720 u89 89),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u122 Z2168 122),Z7354,(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3498,Z5251⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5585,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1472,Z6952,Z1472,Z1472⟩,⟨(R u48 Z2406 48),(R (R Z7516 u89 89) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3861⟩,⟨⟨Z497,Z5879,Z497,Z497⟩,⟨(R u96 Z1651 96),(R Z7108 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7668 u85 85),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z4894⟩,⟨⟨Z735,(R (R Z6404 u83 83) u85 85),Z735,Z735⟩,⟨Z1970,Z7250,Z1970,Z1970⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7829 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5083⟩,⟨⟨(R Z1142 u85 85),Z6783,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2214 u59 59),Z7404,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3572,Z5292⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5687,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1522 32),(R Z6984 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2473 112),(R (R Z7568 u83 83) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3883⟩,⟨⟨(R u73 Z551 73),Z6070,(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7130,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u123 Z3031 123),(R (R Z7698 u89 89) u99 99),(R u123 Z3031 123),(R u123 Z3031 123)⟩,Z4931⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6480 u85 85) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z7295 u85 85),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,Z3351,Z5143⟩,⟨⟨(R u32 Z1206 32),(R (R Z6820 u85 85) u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2279 112),(R (R Z7428 u85 85) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3642,Z5333⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5744,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1572,(R Z7044 u99 99),Z1572,Z1572⟩,⟨Z2648,(R Z7605 u83 83),Z2648,Z2648⟩,Z4761⟩,⟨⟨Z621,Z6202,Z621,Z621⟩,⟨(R (R Z1867 u99 99) u116 116),Z7180,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z3105,(R (R Z7729 u89 89) u119 119),Z3105,Z3105⟩,Z4998⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6600 u99 99),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2073 112),(R (R Z7332 u85 85) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3451,Z5192⟩,⟨⟨(R u96 Z1245 96),Z6847,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2335,(R Z7453 u99 99),Z2335,Z2335⟩,Z3719,Z5402⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5562,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1426 32),Z6922,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2375 112),(R Z7494 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3818⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z5837,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u32 Z1633 32),(R Z7084 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2795,(R (R Z7652 u85 85) u99 99),Z2795,Z2795⟩,Z4848⟩,⟨⟨Z677,Z6320,Z677,Z677⟩,⟨Z1954,(R (R Z7232 u85 85) u116 116),Z1954,Z1954⟩,⟨(R u122 Z3191 122),(R Z7781 u99 99),(R u122 Z3191 122),(R u122 Z3191 122)⟩,Z5062⟩,⟨⟨Z1095,Z6730,Z1095,Z1095⟩,⟨Z2177,Z7370,Z2177,Z2177⟩,Z3505,Z5263⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5624,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1485,(R (R Z6960 u83 83) u89 89),Z1485,Z1485⟩,⟨(R u48 Z2411 48),(R Z7527 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3866⟩,⟨⟨Z512,Z5964,Z512,Z512⟩,⟨(R u96 Z1655 96),(R (R Z7112 u85 85) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R (R (R Z7674 u85 85) u116 116) u119 119),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,Z4907⟩,⟨⟨Z739,(R Z6432 u83 83),Z739,Z739⟩,⟨Z1976,(R Z7264 u99 99),Z1976,Z1976⟩,(R u112 (R u96 Z3300 96) 112),Z5108⟩,⟨⟨Z1148,(R Z6787 u116 116),Z1148,Z1148⟩,⟨(R u123 Z2231 123),(R (R Z7412 u83 83) u89 89),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3614,Z5298⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5704,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1532 32),(R (R Z6988 u89 89) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2477 112),(R (R Z7577 u83 83) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4733⟩,⟨⟨Z588,Z6084,Z588,Z588⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7138 u99 99),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u123 Z3035 123),(R (R Z7704 u89 89) u99 99),(R u123 Z3035 123),(R u123 Z3035 123)⟩,Z4940⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6502 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2038 48),Z7299,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3394,Z5152⟩,⟨⟨(R u32 Z1215 32),(R Z6824 u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2286 112),(R Z7434 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3649,Z5361⟩⟩,⟨⟨⟨Z360,Z5749,Z360,Z360⟩,⟨(R u32 Z1578 32),(R Z7056 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2734,(R Z7617 u83 83),Z2734,Z2734⟩,Z4765⟩,⟨⟨Z628,Z6236,Z628,Z628⟩,⟨Z1871,(R Z7191 u89 89),Z1871,Z1871⟩,⟨Z3115,(R Z7740 u99 99),Z3115,Z3115⟩,Z5028⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6628,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2110,(R Z7336 u85 85),Z2110,Z2110⟩,Z3456,Z5206⟩,⟨⟨Z1315,Z6856,Z1315,Z1315⟩,⟨Z2339,Z7461,Z2339,Z2339⟩,Z3758,Z5417⟩⟩⟩,⟨⟨⟨⟨Z187,Z5570,Z187,Z187⟩,⟨(R u96 Z1440 96),(R Z6935 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2386 112),(R (R Z7503 u85 85) u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3827⟩,⟨⟨Z472,Z5852,Z472,Z472⟩,⟨(R u96 Z1643 96),(R (R Z7095 u83 83) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R (R Z7656 u85 85) u99 99) u119 119),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4858⟩,⟨⟨Z694,(R Z6334 u119 119),Z694,Z694⟩,⟨Z1958,(R (R Z7239 u89 89) u99 99),Z1958,Z1958⟩,⟨(R Z3234 u59 59),(R Z7799 u119 119),(R Z3234 u59 59),(R Z3234 u59 59)⟩,Z5066⟩,⟨⟨Z1114,(R Z6753 u89 89),Z1114,Z1114⟩,⟨(R u122 Z2181 122),(R Z7387 u116 116),(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3527,Z5267⟩⟩,⟨⟨⟨(R u5 Z257 5),Z5662,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6972 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2432 112),(R Z7538 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3875⟩,⟨⟨Z531,Z6030,Z531,Z531⟩,⟨Z1712,(R Z7118 u89 89),Z1712,Z1712⟩,⟨(R u122 Z2991 122),(R (R Z7688 u89 89) u99 99),(R u122 Z2991 122),(R u122 Z2991 122)⟩,Z4915⟩,⟨⟨Z746,(R (R Z6452 u85 85) u89 89),Z746,Z746⟩,⟨Z1990,(R Z7268 u119 119),Z1990,Z1990⟩,Z3322,Z5122⟩,⟨⟨Z1167,(R Z6800 u116 116),Z1167,Z1167⟩,⟨(R u48 Z2249 48),(R Z7416 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3618,Z5304⟩⟩,⟨⟨⟨Z310,Z5716,Z310,Z310⟩,⟨(R u96 Z1546 96),(R Z7002 u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),(R (R Z7581 u83 83) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4743⟩,⟨⟨Z600,(R Z6124 u85 85),Z600,Z600⟩,⟨Z1822,(R Z7148 u119 119),Z1822,Z1822⟩,⟨Z3052,(R (R Z7708 u89 89) u119 119),Z3052,Z3052⟩,Z4951⟩,⟨⟨Z883,(R Z6516 u89 89),Z883,Z883⟩,⟨(R u48 Z2048 48),Z7310,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3420,Z5172⟩,⟨⟨(R u32 Z1221 32),(R (R Z6830 u89 89) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2314,(R (R Z7438 u89 89) u116 116),Z2314,Z2314⟩,Z3672,Z5378⟩⟩,⟨⟨⟨Z378,Z5785,Z378,Z378⟩,⟨(R u32 Z1582 32),(R Z7069 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2754,(R (R Z7636 u85 85) u89 89),Z2754,Z2754⟩,Z4777⟩,⟨⟨(R u5 Z638 5),Z6264,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7196 u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7749,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5035⟩,⟨⟨Z993,(R Z6670 u116 116),Z993,Z993⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7343 u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3463,Z5228⟩,⟨⟨(R u122 Z1351 122),(R Z6865 u119 119),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2343,Z7467,Z2343,Z2343⟩,Z3762,Z5505⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z5579,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1452 96),Z6939,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2401,(R Z7512 u89 89),Z2401,Z2401⟩,Z3854⟩,⟨⟨(R u73 Z488 73),Z5868,(R u73 Z488 73),(R u73 Z488 73)⟩,⟨(R u96 Z1647 96),(R Z7100 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2864,(R Z7662 u85 85),Z2864,Z2864⟩,Z4866⟩,⟨⟨Z720,(R Z6356 u85 85),Z720,Z720⟩,⟨Z1963,(R (R Z7244 u89 89) u119 119),Z1963,Z1963⟩,⟨(R u123 Z3250 123),(R Z7818 u116 116),(R u123 Z3250 123),(R u123 Z3250 123)⟩,Z5070⟩,⟨⟨Z1133,(R Z6768 u89 89),Z1133,Z1133⟩,⟨Z2191,(R Z7400 u89 89),Z2191,Z2191⟩,Z3540,Z5284⟩⟩,⟨⟨⟨Z287,Z5680,Z287,Z287⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6976 u85 85) u116 116),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2461 48),(R Z7548 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3879⟩,⟨⟨(R u73 Z541 73),Z6042,(R u73 Z541 73),(R u73 Z541 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7122 u89 89) u116 116),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7692 u89 89),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,Z4923⟩,⟨⟨Z773,(R Z6464 u85 85),Z773,Z773⟩,⟨Z2007,(R Z7274 u119 119),Z2007,Z2007⟩,Z3335,Z5133⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R Z6809 u83 83) u99 99),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2260 48),(R Z7424 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3633,Z5309⟩⟩,⟨⟨⟨Z320,Z5730,Z320,Z320⟩,⟨(R u96 Z1557 96),(R Z7018 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2485 112),(R (R Z7593 u83 83) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4754⟩,⟨⟨Z616,Z6166,Z616,Z616⟩,⟨Z1857,(R Z7154 u119 119),Z1857,Z1857⟩,⟨(R Z3077 u59 59),(R (R Z7714 u89 89) u119 119),(R Z3077 u59 59),(R Z3077 u59 59)⟩,Z4975⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6548 u116 116),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2064 112),(R (R Z7320 u83 83) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3433,Z5184⟩,⟨⟨(R u96 Z1238 96),(R Z6834 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2327,Z7445,Z2327,Z2327⟩,Z3708,Z5391⟩⟩,⟨⟨⟨Z403,Z5815,Z403,Z403⟩,⟨(R u96 Z1602 96),(R Z7073 u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7642 u85 85) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4800⟩,⟨⟨(R u73 Z650 73),(R Z6302 u85 85),(R u73 Z650 73),(R u73 Z650 73)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7204 u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z3158,(R Z7769 u99 99),Z3158,Z3158⟩,Z5046⟩,⟨⟨Z1027,Z6688,Z1027,Z1027⟩,⟨(R Z2162 u58 58),(R (R Z7347 u89 89) u116 116),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3489,Z5236⟩,⟨⟨(R Z1383 u59 59),(R Z6889 u85 85),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u48 Z2350 48),Z7473,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3794,Z5525⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5541,Z158,Z158⟩,⟨(R u32 Z1419 32),Z6918,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2362 48),(R (R Z7489 u83 83) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3811⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z5830,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,⟨Z1624,Z7081,Z1624,Z1624⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7647 u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4811⟩,⟨⟨(R Z668 u69 69),(R Z6314 u99 99),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1950,(R (R Z7229 u85 85) u99 99),Z1950,Z1950⟩,⟨(R Z3184 u58 58),(R (R Z7776 u99 99) u116 116),(R Z3184 u58 58),(R Z3184 u58 58)⟩,Z5059⟩,⟨⟨(R u5 Z1045 5),Z6721,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R u122 Z2170 122),Z7355,(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3500,Z5253⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5586,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1479,(R Z6953 u116 116),Z1479,Z1479⟩,⟨(R u48 Z2407 48),(R Z7521 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3862⟩,⟨⟨Z498,Z5887,Z498,Z498⟩,⟨(R u96 Z1652 96),(R (R Z7109 u85 85) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2892 u116 116),(R (R Z7669 u85 85) u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4900⟩,⟨⟨Z736,(R (R Z6408 u83 83) u89 89),Z736,Z736⟩,⟨Z1971,Z7252,Z1971,Z1971⟩,(R u48 (R u32 Z3280 32) 48),Z5087⟩,⟨⟨(R Z1143 u85 85),(R Z6784 u99 99),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u123 Z2218 123),(R Z7405 u116 116),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3575,Z5293⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5691,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1523 32),(R Z6985 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7569 u83 83) u85 85) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3884⟩,⟨⟨(R Z563 u67 67),Z6074,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7131 u116 116),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u123 Z3032 123),(R (R (R Z7699 u89 89) u99 99) u116 116),(R u123 Z3032 123),(R u123 Z3032 123)⟩,Z4932⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6490 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z7296 u89 89),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z3352,Z5145⟩,⟨⟨(R u32 Z1209 32),(R Z6821 u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2280 112),(R Z7429 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3644,Z5338⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5745,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1574 32),Z7045,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7612 u83 83) u116 116),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z4762⟩,⟨⟨Z622,(R Z6212 u116 116),Z622,Z622⟩,⟨(R (R Z1868 u99 99) u116 116),Z7187,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u57 Z3106 57),(R Z7733 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z5000⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6602,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2076 112),(R Z7333 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3452,Z5196⟩,⟨⟨(R u96 Z1247 96),(R Z6848 u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2336,(R Z7454 u99 99),Z2336,Z2336⟩,Z3733,Z5406⟩⟩⟩,⟨⟨⟨⟨Z184,Z5564,Z184,Z184⟩,⟨(R u32 Z1430 32),Z6925,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2376 112),(R Z7500 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3820⟩,⟨⟨(R (R u73 Z455 73) u89 89),Z5839,(R (R u73 Z455 73) u89 89),(R (R u73 Z455 73) u89 89)⟩,⟨(R u32 Z1636 32),Z7088,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2796,(R (R Z7653 u85 85) u99 99),Z2796,Z2796⟩,Z4849⟩,⟨⟨Z678,(R Z6326 u116 116),Z678,Z678⟩,⟨Z1955,(R Z7233 u85 85),Z1955,Z1955⟩,⟨Z3208,(R (R Z7786 u99 99) u116 116),Z3208,Z3208⟩,Z5063⟩,⟨⟨Z1101,(R Z6737 u89 89),Z1101,Z1101⟩,⟨(R u122 Z2178 122),Z7376,(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3506,Z5264⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5649,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1486,(R Z6964 u83 83),Z1486,Z1486⟩,⟨(R u112 Z2428 112),(R Z7531 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3868⟩,⟨⟨Z518,Z5970,Z518,Z518⟩,⟨(R u96 Z1656 96),(R Z7113 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u122 Z2984 122),(R (R Z7677 u85 85) u116 116),(R u122 Z2984 122),(R u122 Z2984 122)⟩,Z4909⟩,⟨⟨Z740,(R (R Z6436 u83 83) u119 119),Z740,Z740⟩,⟨Z1977,Z7265,Z1977,Z1977⟩,(R u112 (R u96 Z3306 96) 112),Z5113⟩,⟨⟨Z1160,Z6792,Z1160,Z1160⟩,⟨(R Z2237 u99 99),(R Z7413 u83 83),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3615,Z5301⟩⟩,⟨⟨⟨Z300,Z5706,Z300,Z300⟩,⟨(R u32 Z1533 32),(R Z6991 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2478 112),(R (R Z7578 u83 83) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4734⟩,⟨⟨Z590,Z6108,Z590,Z590⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7139 u99 99) u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u123 (R u115 Z3042 115) 123),(R Z7705 u89 89),(R u123 (R u115 Z3042 115) 123),(R u123 (R u115 Z3042 115) 123)⟩,Z4942⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6504 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2044 48),(R Z7301 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3395,Z5160⟩,⟨⟨(R u32 Z1216 32),(R (R Z6825 u85 85) u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2287 112),(R (R Z7435 u89 89) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3651,Z5362⟩⟩,⟨⟨⟨Z366,Z5751,Z366,Z366⟩,⟨(R u32 Z1579 32),Z7058,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2748,(R (R Z7633 u85 85) u89 89),Z2748,Z2748⟩,Z4766⟩,⟨⟨(R u5 Z632 5),(R Z6244 u83 83),(R u5 Z632 5),(R u5 Z632 5)⟩,⟨Z1873,Z7192,Z1873,Z1873⟩,⟨Z3121,Z7741,Z3121,Z3121⟩,Z5030⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6632 u116 116),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u73 Z2113 73),(R Z7338 u85 85),(R u73 Z2113 73),(R u73 Z2113 73)⟩,Z3458,Z5211⟩,⟨⟨(R Z1329 u58 58),Z6862,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2340,(R Z7462 u116 116),Z2340,Z2340⟩,Z3759,Z5453⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5571,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),Z6936,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2387 112),(R Z7504 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3828⟩,⟨⟨Z475,Z5859,Z475,Z475⟩,⟨(R u96 Z1644 96),(R Z7097 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7659 u85 85) u99 99),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4860⟩,⟨⟨Z695,(R Z6336 u119 119),Z695,Z695⟩,⟨Z1959,(R Z7240 u89 89),Z1959,Z1959⟩,⟨Z3235,Z7802,Z3235,Z3235⟩,Z5067⟩,⟨⟨Z1116,Z6756,Z1116,Z1116⟩,⟨(R u122 Z2182 122),Z7391,(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3528,Z5271⟩⟩,⟨⟨⟨Z261,Z5666,Z261,Z261⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6973 u85 85) u99 99),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2435 112),Z7539,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3876⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6034,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1723,(R (R Z7119 u89 89) u99 99),Z1723,Z1723⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7689 u89 89),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩,Z4916⟩,⟨⟨Z747,(R Z6454 u85 85),Z747,Z747⟩,⟨Z1993,Z7271,Z1993,Z1993⟩,Z3328,Z5127⟩,⟨⟨Z1173,Z6805,Z1173,Z1173⟩,⟨(R u48 Z2254 48),(R (R Z7417 u83 83) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3619,Z5305⟩⟩,⟨⟨⟨(R u5 Z314 5),Z5720,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1547 96),Z7009,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7582 u83 83) u89 89) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4744⟩,⟨⟨Z606,Z6138,Z606,Z606⟩,⟨Z1828,Z7151,Z1828,Z1828⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z7711 u89 89),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩,Z4971⟩,⟨⟨Z894,(R (R Z6520 u89 89) u119 119),Z894,Z894⟩,⟨(R u48 Z2050 48),Z7312,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3427,Z5173⟩,⟨⟨(R u96 Z1229 96),(R Z6831 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2315,(R Z7439 u89 89),Z2315,Z2315⟩,Z3677,Z5381⟩⟩,⟨⟨⟨Z379,Z5788,Z379,Z379⟩,⟨(R u96 Z1599 96),(R Z7070 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z7637 u85 85) u89 89) u116 116),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z4779⟩,⟨⟨(R u73 Z645 73),(R Z6272 u116 116),(R u73 Z645 73),(R u73 Z645 73)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7197,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z3154 u121 121),(R Z7750 u119 119),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z5036⟩,⟨⟨Z999,(R Z6672 u116 116),Z999,Z999⟩,⟨Z2136,(R (R Z7344 u89 89) u99 99),Z2136,Z2136⟩,Z3465,Z5230⟩,⟨⟨(R u122 Z1353 122),Z6868,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2344,(R Z7468 u116 116),Z2344,Z2344⟩,Z3763,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5580,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1456 96),Z6945,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2402 48),(R (R Z7513 u89 89) u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3858⟩,⟨⟨(R u73 Z489 73),Z5870,(R u73 Z489 73),(R u73 Z489 73)⟩,⟨(R u96 Z1648 96),(R (R Z7101 u83 83) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2866,(R (R Z7663 u85 85) u119 119),Z2866,Z2866⟩,Z4875⟩,⟨⟨Z721,(R Z6380 u116 116),Z721,Z721⟩,⟨Z1966,(R Z7247 u89 89),Z1966,Z1966⟩,⟨(R u123 Z3256 123),(R (R Z7819 u116 116) u119 119),(R u123 Z3256 123),(R u123 Z3256 123)⟩,Z5071⟩,⟨⟨Z1134,Z6778,Z1134,Z1134⟩,⟨Z2193,Z7401,Z2193,Z2193⟩,Z3559,Z5285⟩⟩,⟨⟨⟨Z289,Z5683,Z289,Z289⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6981 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2462 48),Z7551,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3880⟩,⟨⟨(R u73 Z542 73),(R Z6054 u85 85),(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7124 u89 89) u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R (R Z7693 u89 89) u119 119),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,Z4926⟩,⟨⟨Z774,(R Z6466 u85 85),Z774,Z774⟩,⟨Z2018,Z7277,Z2018,Z2018⟩,Z3337,Z5136⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6811 u83 83),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2261 48),(R (R Z7425 u85 85) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3635,Z5312⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5731,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),Z7021,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2487 112),(R (R Z7597 u83 83) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4756⟩,⟨⟨Z617,Z6172,Z617,Z617⟩,⟨Z1859,Z7157,Z1859,Z1859⟩,⟨(R Z3078 u58 58),(R (R (R Z7719 u89 89) u116 116) u119 119),(R Z3078 u58 58),(R Z3078 u58 58)⟩,Z4994⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6568,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2067 112),(R (R Z7321 u83 83) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3434,Z5185⟩,⟨⟨(R u96 Z1241 96),(R (R Z6835 u89 89) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2329,Z7446,Z2329,Z2329⟩,Z3710,Z5395⟩⟩,⟨⟨⟨Z404,Z5816,Z404,Z404⟩,⟨(R u96 Z1603 96),Z7074,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2774,(R (R Z7643 u85 85) u99 99),Z2774,Z2774⟩,Z4802⟩,⟨⟨(R u73 Z651 73),(R Z6304 u85 85),(R u73 Z651 73),(R u73 Z651 73)⟩,⟨Z1924,(R (R Z7216 u83 83) u89 89),Z1924,Z1924⟩,⟨(R Z3179 u58 58),(R (R Z7770 u99 99) u116 116),(R Z3179 u58 58),(R Z3179 u58 58)⟩,Z5053⟩,⟨⟨Z1029,(R Z6700 u119 119),Z1029,Z1029⟩,⟨Z2164,(R Z7348 u89 89),Z2164,Z2164⟩,Z3491,Z5242⟩,⟨⟨(R Z1385 u59 59),(R Z6890 u89 89),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u48 Z2351 48),(R (R Z7475 u116 116) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3795,Z5528⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5550,Z159,Z159⟩,⟨(R u32 Z1420 32),(R Z6920 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2363 48),(R (R Z7490 u83 83) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3813⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z5831,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u32 Z1628 32),(R Z7082 u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7648 u85 85) u119 119),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4819⟩,⟨⟨Z671,(R Z6316 u99 99),Z671,Z671⟩,⟨Z1951,(R Z7230 u85 85),Z1951,Z1951⟩,⟨(R u122 Z3189 122),(R Z7777 u99 99),(R u122 Z3189 122),(R u122 Z3189 122)⟩,Z5060⟩,⟨⟨(R u5 Z1056 5),(R Z6722 u99 99),(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R u122 Z2172 122),(R Z7356 u116 116),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3501,Z5257⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5597,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1483,(R Z6955 u119 119),Z1483,Z1483⟩,⟨(R u48 Z2408 48),Z7524,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3863⟩,⟨⟨Z501,Z5934,Z501,Z501⟩,⟨(R u96 Z1653 96),(R Z7110 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7672 u85 85),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4903⟩,⟨⟨Z737,(R Z6420 u83 83),Z737,Z737⟩,⟨Z1972,(R Z7253 u119 119),Z1972,Z1972⟩,(R u48 (R u32 Z3283 32) 48),Z5097⟩,⟨⟨(R Z1145 u85 85),Z6785,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u123 Z2225 123),Z7410,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3579,Z5294⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5692,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1530 32),(R (R Z6986 u89 89) u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2475 112),(R (R Z7570 u83 83) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3885⟩,⟨⟨Z565,Z6076,Z565,Z565⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z7133 u119 119),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u123 (R u115 Z3033 115) 123),(R (R Z7700 u89 89) u99 99),(R u123 (R u115 Z3033 115) 123),(R u123 (R u115 Z3033 115) 123)⟩,Z4933⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6492 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z2029 u99 99) u119 119),Z7297,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,Z3359,Z5146⟩,⟨⟨(R u32 Z1210 32),(R Z6822 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2281 112),(R (R Z7430 u85 85) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3645,Z5356⟩⟩,⟨⟨⟨Z353,Z5746,Z353,Z353⟩,⟨(R u32 Z1575 32),(R Z7047 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7613 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4763⟩,⟨⟨(R u5 Z626 5),Z6216,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z7189 u83 83),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z3108,(R Z7734 u99 99),Z3108,Z3108⟩,Z5001⟩,⟨⟨Z941,(R Z6608 u116 116),Z941,Z941⟩,⟨Z2083,(R (R Z7334 u85 85) u99 99),Z2083,Z2083⟩,Z3454,Z5201⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6849 u99 99),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2337,(R (R Z7455 u99 99) u116 116),Z2337,Z2337⟩,Z3741,Z5407⟩⟩⟩,⟨⟨⟨⟨Z185,Z5565,Z185,Z185⟩,⟨(R u32 Z1431 32),(R Z6933 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2378 112),(R (R Z7501 u85 85) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3821⟩,⟨⟨Z459,Z5841,Z459,Z459⟩,⟨(R u32 Z1638 32),(R Z7089 u116 116),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2797,(R (R (R Z7654 u85 85) u99 99) u116 116),Z2797,Z2797⟩,Z4854⟩,⟨⟨Z679,(R Z6328 u116 116),Z679,Z679⟩,⟨Z1956,(R (R Z7234 u85 85) u119 119),Z1956,Z1956⟩,⟨Z3211,(R Z7797 u116 116),Z3211,Z3211⟩,Z5064⟩,⟨⟨Z1102,(R Z6742 u116 116),Z1102,Z1102⟩,⟨(R u122 Z2179 122),(R Z7377 u116 116),(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3512,Z5265⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5652,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1502,(R Z6970 u83 83),Z1502,Z1502⟩,⟨(R u112 Z2429 112),(R Z7532 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3873⟩,⟨⟨Z519,(R Z6008 u116 116),Z519,Z519⟩,⟨(R u96 Z1657 96),(R (R Z7114 u85 85) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u122 Z2985 122),(R Z7681 u85 85),(R u122 Z2985 122),(R u122 Z2985 122)⟩,Z4910⟩,⟨⟨Z741,(R Z6448 u83 83),Z741,Z741⟩,⟨Z1984,(R Z7266 u116 116),Z1984,Z1984⟩,(R u112 (R u96 Z3309 96) 112),Z5114⟩,⟨⟨Z1161,Z6796,Z1161,Z1161⟩,⟨(R u48 Z2243 48),(R (R Z7414 u83 83) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3616,Z5302⟩⟩,⟨⟨⟨Z308,Z5707,Z308,Z308⟩,⟨(R u32 Z1534 32),Z6994,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z7579 u83 83) u89 89) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4736⟩,⟨⟨Z591,Z6110,Z591,Z591⟩,⟨Z1818,Z7145,Z1818,Z1818⟩,⟨(R u123 Z3044 123),(R (R Z7706 u89 89) u116 116),(R u123 Z3044 123),(R u123 Z3044 123)⟩,Z4946⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6510 u89 89) u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2045 48),Z7306,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3397,Z5164⟩,⟨⟨(R u32 Z1218 32),(R Z6828 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2295,(R Z7436 u89 89),Z2295,Z2295⟩,Z3658,Z5363⟩⟩,⟨⟨⟨Z374,Z5752,Z374,Z374⟩,⟨(R u32 Z1580 32),(R Z7059 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2749,(R (R (R Z7634 u85 85) u89 89) u99 99),Z2749,Z2749⟩,Z4768⟩,⟨⟨(R u5 Z633 5),(R Z6246 u85 85),(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7193 u99 99),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3134,Z7747,Z3134,Z3134⟩,Z5032⟩,⟨⟨Z989,(R Z6656 u116 116),Z989,Z989⟩,⟨(R u73 Z2116 73),(R (R Z7339 u85 85) u119 119),(R u73 Z2116 73),(R u73 Z2116 73)⟩,Z3460,Z5217⟩,⟨⟨(R Z1333 u58 58),(R Z6863 u116 116),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2341,Z7463,Z2341,Z2341⟩,Z3760,Z5459⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5575,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R Z6937 u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2388 112),(R Z7505 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3829⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5862,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1645 96),(R (R Z7098 u83 83) u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7660 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4862⟩,⟨⟨Z697,Z6346,Z697,Z697⟩,⟨Z1960,(R (R Z7242 u89 89) u116 116),Z1960,Z1960⟩,⟨(R Z3236 u59 59),(R Z7807 u116 116),(R Z3236 u59 59),(R Z3236 u59 59)⟩,Z5068⟩,⟨⟨Z1119,Z6757,Z1119,Z1119⟩,⟨Z2184,(R Z7394 u119 119),Z2184,Z2184⟩,Z3531,Z5272⟩⟩,⟨⟨⟨Z262,Z5671,Z262,Z262⟩,⟨(R Z1515 u89 89),(R Z6974 u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2436 112),(R Z7546 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3877⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6036,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7120 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7690 u89 89),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,Z4920⟩,⟨⟨Z749,(R (R Z6460 u85 85) u99 99),Z749,Z749⟩,⟨Z1996,(R Z7272 u116 116),Z1996,Z1996⟩,Z3331,Z5131⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6807 u83 83) u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2255 48),(R Z7422 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3620,Z5306⟩⟩,⟨⟨⟨(R u5 Z315 5),Z5724,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1548 96),(R Z7016 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2483 112),(R (R Z7587 u83 83) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4751⟩,⟨⟨Z612,Z6140,Z612,Z612⟩,⟨Z1834,(R Z7152 u116 116),Z1834,Z1834⟩,⟨(R (R Z3074 u58 58) u59 59),(R (R Z7712 u89 89) u116 116),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩,Z4972⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6532 u89 89),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u112 Z2058 112),Z7313,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3430,Z5177⟩,⟨⟨(R u96 Z1232 96),(R Z6832 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2319,(R (R Z7440 u89 89) u119 119),Z2319,Z2319⟩,Z3697,Z5389⟩⟩,⟨⟨⟨Z380,Z5810,Z380,Z380⟩,⟨(R u96 Z1600 96),(R Z7071 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7638 u85 85) u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4780⟩,⟨⟨Z647,Z6276,Z647,Z647⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7198 u119 119),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7753,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5041⟩,⟨⟨Z1005,(R Z6676 u119 119),Z1005,Z1005⟩,⟨Z2145,(R Z7345 u89 89),Z2145,Z2145⟩,Z3467,Z5231⟩,⟨⟨(R Z1354 u89 89),Z6885,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2345,Z7469,Z2345,Z2345⟩,Z3764,Z5521⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5582,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1457 96),(R Z6946 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2404 48),(R Z7514 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3859⟩,⟨⟨(R u73 Z491 73),Z5871,(R u73 Z491 73),(R u73 Z491 73)⟩,⟨(R u96 Z1649 96),(R Z7106 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7666 u85 85),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,Z4876⟩,⟨⟨Z723,Z6384,Z723,Z723⟩,⟨Z1968,(R Z7248 u99 99),Z1968,Z1968⟩,⟨(R Z3261 u119 119),(R Z7822 u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩,Z5072⟩,⟨⟨Z1138,(R Z6781 u85 85),Z1138,Z1138⟩,⟨Z2202,(R Z7402 u99 99),Z2202,Z2202⟩,Z3564,Z5287⟩⟩,⟨⟨⟨Z293,Z5685,Z293,Z293⟩,⟨(R u32 Z1520 32),(R Z6982 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2471 48),(R Z7556 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3881⟩,⟨⟨Z544,(R Z6058 u89 89),Z544,Z544⟩,⟨Z1749,(R Z7127 u89 89),Z1749,Z1749⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z7696 u89 89),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩,Z4929⟩,⟨⟨Z775,(R (R Z6472 u85 85) u116 116),Z775,Z775⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z7282 u116 116),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z3339,Z5137⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R (R Z6818 u85 85) u89 89),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u112 Z2269 112),(R Z7426 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3639,Z5330⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5733,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),(R Z7041 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2645,(R (R Z7598 u83 83) u99 99),Z2645,Z2645⟩,Z4757⟩,⟨⟨Z618,(R Z6186 u85 85),Z618,Z618⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z7176 u85 85),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R (R Z7722 u89 89) u116 116),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩,Z4995⟩,⟨⟨Z920,(R Z6572 u99 99),Z920,Z920⟩,⟨(R u112 Z2070 112),(R Z7324 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3437,Z5186⟩,⟨⟨(R u96 Z1242 96),(R Z6838 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2332,(R Z7447 u116 116),Z2332,Z2332⟩,Z3715,Z5396⟩⟩,⟨⟨⟨Z405,Z5817,Z405,Z405⟩,⟨(R u96 Z1604 96),Z7075,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2775,(R Z7644 u85 85),Z2775,Z2775⟩,Z4804⟩,⟨⟨Z654,(R Z6306 u89 89),Z654,Z654⟩,⟨Z1930,(R Z7220 u83 83),Z1930,Z1930⟩,⟨(R Z3180 u58 58),(R Z7771 u99 99),(R Z3180 u58 58),(R Z3180 u58 58)⟩,Z5056⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6716,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u122 Z2165 122),(R (R Z7349 u89 89) u119 119),(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3495,Z5247⟩,⟨⟨(R u123 Z1405 123),Z6893,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2352 48),(R Z7478 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3799,Z5534⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5559,Z161,Z161⟩,⟨(R u32 Z1425 32),(R Z6921 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2364 48),(R Z7491 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3816⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z5833,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u32 Z1632 32),(R Z7083 u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7651 u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4842⟩,⟨⟨Z676,Z6318,Z676,Z676⟩,⟨Z1953,(R Z7231 u85 85),Z1953,Z1953⟩,⟨(R u122 Z3190 122),(R (R Z7778 u99 99) u119 119),(R u122 Z3190 122),(R u122 Z3190 122)⟩,Z5061⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6724,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u122 Z2176 122),(R Z7369 u99 99),(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3503,Z5261⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5603,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1484,(R (R Z6959 u83 83) u85 85),Z1484,Z1484⟩,⟨(R u48 Z2410 48),(R Z7525 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3864⟩,⟨⟨(R Z511 u66 66),Z5956,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1654 96),(R Z7111 u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7673 u85 85) u116 116),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z4904⟩,⟨⟨Z738,(R (R Z6428 u83 83) u116 116),Z738,Z738⟩,⟨Z1974,(R Z7257 u99 99),Z1974,Z1974⟩,(R u48 (R u32 Z3284 32) 48),Z5107⟩,⟨⟨Z1147,Z6786,Z1147,Z1147⟩,⟨(R u123 Z2227 123),(R (R Z7411 u83 83) u85 85),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3613,Z5296⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5697,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1531 32),(R Z6987 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2476 112),(R (R Z7571 u83 83) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3886⟩,⟨⟨Z567,(R Z6080 u116 116),Z567,Z567⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7137 u99 99),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u123 (R u115 Z3034 115) 123),(R (R (R Z7701 u89 89) u99 99) u119 119),(R u123 (R u115 Z3034 115) 123),(R u123 (R u115 Z3034 115) 123)⟩,Z4935⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6494 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2030,(R Z7298 u99 99),Z2030,Z2030⟩,Z3393,Z5147⟩,⟨⟨(R u32 Z1212 32),(R (R Z6823 u85 85) u116 116),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2285 112),(R Z7433 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3647,Z5357⟩⟩,⟨⟨⟨Z357,Z5748,Z357,Z357⟩,⟨(R u32 Z1576 32),(R Z7049 u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7614 u83 83) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4764⟩,⟨⟨(R u5 Z627 5),Z6230,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R Z1870 u116 116),(R Z7190 u85 85),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3109,(R (R Z7735 u99 99) u116 116),Z3109,Z3109⟩,Z5007⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6616 u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7335 u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3455,Z5202⟩,⟨⟨Z1307,(R Z6855 u99 99),Z1307,Z1307⟩,⟨Z2338,(R Z7460 u99 99),Z2338,Z2338⟩,Z3756,Z5414⟩⟩⟩,⟨⟨⟨⟨Z186,Z5566,Z186,Z186⟩,⟨(R u32 Z1432 32),(R Z6934 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2385 112),(R Z7502 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3823⟩,⟨⟨Z471,Z5849,Z471,Z471⟩,⟨(R u32 Z1642 32),Z7094,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2807,(R (R Z7655 u85 85) u99 99),Z2807,Z2807⟩,Z4857⟩,⟨⟨Z680,Z6330,Z680,Z680⟩,⟨Z1957,(R Z7237 u85 85),Z1957,Z1957⟩,⟨(R Z3233 u59 59),Z7798,(R Z3233 u59 59),(R Z3233 u59 59)⟩,Z5065⟩,⟨⟨Z1105,(R Z6752 u85 85),Z1105,Z1105⟩,⟨Z2180,Z7382,Z2180,Z2180⟩,Z3521,Z5266⟩⟩,⟨⟨⟨Z247,Z5658,Z247,Z247⟩,⟨Z1508,(R (R Z6971 u85 85) u89 89),Z1508,Z1508⟩,⟨(R u112 Z2431 112),(R (R Z7533 u99 99) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3874⟩,⟨⟨Z522,Z6012,Z522,Z522⟩,⟨(R u96 Z1658 96),(R Z7117 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u122 Z2988 122),(R (R Z7684 u85 85) u119 119),(R u122 Z2988 122),(R u122 Z2988 122)⟩,Z4913⟩,⟨⟨Z743,(R (R Z6450 u85 85) u89 89),Z743,Z743⟩,⟨Z1989,Z7267,Z1989,Z1989⟩,(R u112 (R u96 Z3310 96) 112),Z5116⟩,⟨⟨Z1164,(R Z6797 u99 99),Z1164,Z1164⟩,⟨(R u48 Z2248 48),(R Z7415 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3617,Z5303⟩⟩,⟨⟨⟨Z309,Z5712,Z309,Z309⟩,⟨(R u32 Z1535 32),(R Z6997 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2480 112),(R (R Z7580 u83 83) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4737⟩,⟨⟨Z593,(R Z6122 u85 85),Z593,Z593⟩,⟨Z1821,(R Z7146 u116 116),Z1821,Z1821⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z7707 u89 89),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩,Z4950⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6512 u89 89) u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2047 48),(R Z7309 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3399,Z5170⟩,⟨⟨(R u32 Z1219 32),(R Z6829 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2313,(R Z7437 u89 89),Z2313,Z2313⟩,Z3663,Z5368⟩⟩,⟨⟨⟨Z377,Z5760,Z377,Z377⟩,⟨(R u32 Z1581 32),Z7060,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2750,(R (R Z7635 u85 85) u89 89),Z2750,Z2750⟩,Z4773⟩,⟨⟨Z634,(R Z6248 u85 85),Z634,Z634⟩,⟨Z1899,Z7194,Z1899,Z1899⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7748 u116 116),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5034⟩,⟨⟨Z992,(R (R Z6660 u116 116) u119 119),Z992,Z992⟩,⟨(R u73 Z2122 73),(R Z7342 u85 85),(R u73 Z2122 73),(R u73 Z2122 73)⟩,Z3462,Z5224⟩,⟨⟨(R u122 Z1348 122),Z6864,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2342,(R Z7464 u119 119),Z2342,Z2342⟩,Z3761,Z5480⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5576,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1451 96),Z6938,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2389 112),(R Z7511 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3830⟩,⟨⟨(R u73 Z486 73),Z5865,(R u73 Z486 73),(R u73 Z486 73)⟩,⟨(R u96 Z1646 96),(R Z7099 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2841,(R (R Z7661 u85 85) u116 116),Z2841,Z2841⟩,Z4864⟩,⟨⟨Z702,Z6348,Z702,Z702⟩,⟨Z1962,(R Z7243 u89 89),Z1962,Z1962⟩,⟨(R u123 Z3249 123),(R Z7814 u119 119),(R u123 Z3249 123),(R u123 Z3249 123)⟩,Z5069⟩,⟨⟨Z1121,Z6763,Z1121,Z1121⟩,⟨Z2189,(R Z7399 u85 85),Z2189,Z2189⟩,Z3533,Z5280⟩⟩,⟨⟨⟨Z267,Z5679,Z267,Z267⟩,⟨(R Z1516 u85 85),(R Z6975 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2456 48),Z7547,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3878⟩,⟨⟨(R u73 Z539 73),Z6040,(R u73 Z539 73),(R u73 Z539 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7121 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7691 u89 89) u116 116),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩,Z4921⟩,⟨⟨Z761,(R Z6462 u85 85),Z761,Z761⟩,⟨Z1997,Z7273,Z1997,Z1997⟩,Z3333,Z5132⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z6808 u83 83),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2259 48),(R (R Z7423 u85 85) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3632,Z5308⟩⟩,⟨⟨⟨(R u5 Z316 5),Z5727,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u96 Z1556 96),Z7017,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2484 112),(R Z7590 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4753⟩,⟨⟨Z614,Z6142,Z614,Z614⟩,⟨Z1844,Z7153,Z1844,Z1844⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7713 u89 89),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩,Z4973⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6542,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2061 112),Z7319,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3432,Z5183⟩,⟨⟨(R u96 Z1235 96),(R (R Z6833 u89 89) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2326,(R Z7443 u89 89),Z2326,Z2326⟩,Z3699,Z5390⟩⟩,⟨⟨⟨Z382,Z5813,Z382,Z382⟩,⟨(R u96 Z1601 96),Z7072,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7639 u85 85) u89 89) u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4785⟩,⟨⟨Z648,Z6292,Z648,Z648⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7201,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7755 u116 116) u119 119),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5043⟩,⟨⟨Z1015,Z6686,Z1015,Z1015⟩,⟨(R Z2159 u58 58),(R Z7346 u89 89),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3488,Z5234⟩,⟨⟨Z1374,Z6886,Z1374,Z1374⟩,⟨(R u48 Z2349 48),(R Z7470 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3793,Z5524⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5583,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u96 Z1458 96),(R Z6948 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2405 48),(R Z7515 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3860⟩,⟨⟨(R u73 Z495 73),Z5872,(R u73 Z495 73),(R u73 Z495 73)⟩,⟨(R u96 Z1650 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7667 u85 85) u116 116),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,Z4888⟩,⟨⟨Z724,(R (R Z6402 u83 83) u85 85),Z724,Z724⟩,⟨Z1969,Z7249,Z1969,Z1969⟩,⟨Z3264,Z7826,Z3264,Z3264⟩,Z5074⟩,⟨⟨Z1140,(R Z6782 u89 89),Z1140,Z1140⟩,⟨Z2204,Z7403,Z2204,Z2204⟩,Z3566,Z5291⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5686,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1521 32),(R (R Z6983 u89 89) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2472 112),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3882⟩,⟨⟨(R u73 Z550 73),(R Z6060 u89 89),(R u73 Z550 73),(R u73 Z550 73)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7129,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u123 (R u115 Z3030 115) 123),(R (R Z7697 u89 89) u99 99),(R u123 (R u115 Z3030 115) 123),(R u123 (R u115 Z3030 115) 123)⟩,Z4930⟩,⟨⟨Z777,(R Z6476 u85 85),Z777,Z777⟩,⟨(R Z2025 u99 99),(R Z7294 u83 83),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3341,Z5141⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z6819 u85 85),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2273 112),(R Z7427 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3641,Z5331⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5743,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1560 96),Z7043,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2646,(R (R Z7604 u83 83) u99 99),Z2646,Z2646⟩,Z4760⟩,⟨⟨(R u5 Z620 5),(R Z6188 u85 85),(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R Z1866 u99 99),(R Z7177 u89 89),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7726 u89 89),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩,Z4996⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6588 u99 99) u119 119),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2071 112),(R Z7325 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3439,Z5189⟩,⟨⟨(R u96 Z1244 96),Z6841,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2333,Z7452,Z2333,Z2333⟩,Z3716,Z5397⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z5826,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,⟨(R u96 Z1606 96),(R Z7076 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2776,(R Z7645 u85 85),Z2776,Z2776⟩,Z4806⟩,⟨⟨(R u73 Z657 73),(R Z6308 u89 89),(R u73 Z657 73),(R u73 Z657 73)⟩,⟨Z1934,(R (R Z7227 u85 85) u89 89),Z1934,Z1934⟩,⟨(R Z3181 u58 58),(R (R Z7772 u99 99) u119 119),(R Z3181 u58 58),(R Z3181 u58 58)⟩,Z5057⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6719 u85 85),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z2167,(R Z7352 u89 89),Z2167,Z2167⟩,Z3496,Z5248⟩,⟨⟨(R (R Z1407 u83 83) u89 89),Z6894,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2360 48),Z7482,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3800,Z5537⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19557 ok19557)
