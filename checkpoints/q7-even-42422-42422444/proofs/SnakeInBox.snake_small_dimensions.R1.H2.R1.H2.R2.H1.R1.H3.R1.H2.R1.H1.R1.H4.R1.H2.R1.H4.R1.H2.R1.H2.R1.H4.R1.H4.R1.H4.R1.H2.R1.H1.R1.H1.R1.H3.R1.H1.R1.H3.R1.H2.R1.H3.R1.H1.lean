import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s26395 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8043564126041450856472) (lf 1138821) (lf 1138821)) (node (lf 401453) (lf 8043699252721969889338) (lf 401453) (lf 401453)) (node (lf 5436448841) (lf 1157555960211685458) (lf 5436448841) (lf 5436448841)) (lf 1990867)) (node (node (lf 43432789811215) (lf 9371864809538799108124) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058213) (lf 9150666042126304673878) (lf 12685058213) (lf 12685058213)) (node (lf 5973401685) (lf 945832893064855564) (lf 5973401685) (lf 5973401685)) (lf 69277487677498)) (node (node (lf 13745439023113) (lf 7379481348182792060968) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 891801246435426318) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 909817289648668694) (lf 6376087631) (lf 6376087631)) (lf 3490065)) (node (node (lf 122606218076303) (lf 9298239971626505338924) (lf 122606218076303) (lf 122606218076303)) (node (lf 57730333745161) (lf 17248321572) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108474212521) (lf 9224281854147646013476) (lf 128108474212521) (lf 128108474212521)) (lf 3375485))) (node (node (node (lf 319503) (lf 9298275989428408090648) (lf 319503) (lf 319503)) (node (lf 7449600047) (lf 9372026955618059157562) (lf 7449600047) (lf 7449600047)) (node (lf 5772050515) (lf 1126035157578367094) (lf 5772050515) (lf 5772050515)) (lf 139104664461525)) (node (node (lf 44533509398537) (lf 6862963501421172195358) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639143) (lf 2105377) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 8781541968785162420236) (lf 1794139) (lf 1794139)) (lf 8389615677)) (node (node (lf 49481915809819) (lf 8855355982071061905448) (lf 49481915809819) (lf 49481915809819)) (node (lf 8523341879) (lf 17248190484) (lf 8523341879) (lf 8523341879)) (node (lf 14966972575) (lf 16778215446) (lf 14966972575) (lf 14966972575)) (lf 3490079)) (node (node (lf 3489988645) (lf 9371864819434403758126) (lf 3489988645) (lf 3489988645)) (node (lf 129206509478091) (lf 1157533967026012198) (lf 129206509478091) (lf 129206509478091)) (node (lf 7583932461) (lf 111063962566726) (lf 7583932461) (lf 7583932461)) (lf 981891931620196380))) (node (node (node (lf 909811796654784651) (lf 9297870667660967264284) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 3288670225) (lf 9298276015816687157320) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632852) (lf 1107970178647539720) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69277286588470)) (node (node (lf 1728659) (lf 7379535385880762466334) (lf 1728659) (lf 1728659)) (node (lf 12416639145) (lf 141303216979976) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 111060204470286) (lf 122610245066955) (lf 122610245066955)) (lf 115457138711704186634747966)) (node (node (lf 8043618172539944263818) (lf 9297942734051098345516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516145) (lf 108860308766742) (lf 516145) (lf 516145)) (node (lf 2105565) (lf 91269800181786) (lf 2105565) (lf 2105565)) (lf 3522881)) (node (node (lf 1368103) (lf 9371765743541136310324) (lf 1368103) (lf 1368103)) (node (lf 5167996941) (lf 17248632906) (lf 5167996941) (lf 5167996941)) (node (lf 132507192090799) (lf 130857453863016) (lf 132507192090799) (lf 132507192090799)) (lf 6862891436130552741904))) (node (node (node (lf 112709673787525) (lf 9371765730346996776988) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936851) (lf 9372081008709192351820) (lf 16308936851) (lf 16308936851)) (node (lf 65426781003847) (lf 15570108424) (lf 65426781003847) (lf 65426781003847)) (lf 66528440393785)) (node (node (lf 117110136316053) (lf 8855364983772758523934) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845873339) (lf 1157540562351046668) (lf 16845873339) (lf 16845873339)) (node (lf 8389369947) (lf 115458653700116) (lf 8389369947) (lf 8389369947)) (lf 1056881)) (node (node (lf 8117288054694580748428) (lf 7822338316140471222316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2105521) (lf 10805788698) (lf 2105521) (lf 2105521)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445)) (lf 3440993)) (node (node (lf 89464347826477860678565896) (lf 9372026952319524274228) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405666967695) (lf 1157540566243360838) (lf 131405666967695) (lf 131405666967695)) (lf 7584161841) (lf 9298239956233342550032)))) (node (node (node (node (lf 1597579) (lf 9371765728147973521432) (lf 1597579) (lf 1597579)) (node (lf 368653) (lf 8043708259921224646714) (lf 368653) (lf 368653)) (node (lf 7583965201) (lf 1157559260223012968) (lf 7583965201) (lf 7583965201)) (lf 66528305913909)) (node (node (lf 113810124972175) (lf 8855401011470265925660) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154597) (lf 9372081014206750490710) (lf 16443154597) (lf 16443154597)) (node (lf 8120901705) (lf 91268860657676) (lf 8120901705) (lf 8120901705)) (lf 140204578660539)) (node (node (lf 84628054252200188107210760) (lf 8855256902879259574312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 1157540562485264398) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 11140382742) (lf 6376054815) (lf 6376054815)) (lf 3424537)) (node (node (lf 1318945) (lf 8043591159733843034158) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 1157552658589745188) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 108862791794726) (lf 136904835670185) (lf 136904835670185)) (lf 3473789))) (node (node (node (lf 581671) (lf 6420178592157042720796) (lf 581671) (lf 581671)) (node (lf 131403519221927) (lf 9298077857433082495048) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211795902611) (lf 78066802081800) (lf 118211795902611) (lf 118211795902611)) (lf 9298276040563618513108)) (node (node (lf 82209907429036952849055752) (lf 9297933719155262193694) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802505322663) (lf 141296639508488) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905947) (lf 9076707888363561631756) (lf 52232909905947) (lf 52232909905947)) (lf 139105067245789)) (node (node (lf 102814874558611) (lf 9150512894450206359592) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 1157540562887917588) (lf 12819325111) (lf 12819325111)) (node (lf 778273) (lf 1107994367903711254) (lf 778273) (lf 778273)) (lf 3359023)) (node (node (lf 125905692598437) (lf 9298086850338686091310) (lf 125905692598437) (lf 125905692598437)) (node (lf 129206375243915) (lf 1157540564095877158) (lf 129206375243915) (lf 129206375243915)) (node (lf 7516815404) (lf 134153707094086) (lf 7516815404) (lf 7516815404)) (lf 981891933633462330))) (node (node (node (lf 42334217707533) (lf 6862963500321660567580) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 9298086866831360507980) (lf 11879702673) (lf 11879702673)) (node (lf 121510330785941) (lf 909817289648668680) (lf 121510330785941) (lf 121510330785941)) (lf 140204444672215)) (node (node (lf 46732801155093) (lf 7896044219945569435678) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 1157503178955145228) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 134149948997646) (lf 138003407855819) (lf 138003407855819)) (lf 140204578889967)) (node (node (lf 15944730714125) (lf 9297969755648862617644) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 141302814277654) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 108861986488346) (lf 1777825) (lf 1777825)) (lf 3457359)) (node (node (lf 100617059377319) (lf 8855355988668131672116) (lf 100617059377319) (lf 100617059377319)) (node (lf 990906280989769868) (lf 17248698450) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773485263) (lf 137455463252086) (lf 140203773485263) (lf 140203773485263)) (lf 7526983229984559317008))) (node (node (node (lf 95118293049477) (lf 7822257242551085383708) (lf 95118293049477) (lf 95118293049477)) (node (lf 133053122248850) (lf 9150666037728258162766) (lf 133053122248850) (lf 133053122248850)) (node (lf 103367511432038939215151126) (lf 16778215432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113643749955258445145505848)) (node (node (lf 6641530511650192507012) (lf 8043744273325080887326) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001528610971) (lf 1157559254048997388) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369933) (lf 135249863294996) (lf 8389369933) (lf 8389369933)) (lf 2105585)) (node (node (lf 1302559) (lf 9298077842039919706156) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 891797397272313882) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 115459727441956) (lf 66528037642313) (lf 66528037642313)) (lf 3539297)) (node (node (lf 128104984289447) (lf 9150485880549023481910) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609439694991) (lf 1107994370789785670) (lf 122609439694991) (lf 122609439694991)) (lf 1153054011731607728) (lf 5829873772398985314328)))) (node (node (node (node (lf 11074117765) (lf 9298077831044803428376) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 8043744288718243676218) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448465) (lf 1099009158747635745) (lf 14027448465) (lf 14027448465)) (lf 65978550091828)) (node (node (lf 783713206245908618) (lf 9371927859933582409756) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322458773) (lf 9298276025712291807322) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384969) (lf 127552744914956) (lf 14564384969) (lf 14564384969)) (lf 9372081034555501002938)) (node (node (lf 118759605141657) (lf 8855274917277769089064) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091053) (lf 1098966829294845966) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 1044926379994693654) (lf 14967070935) (lf 14967070935)) (lf 3375389)) (node (node (lf 270353) (lf 9297996778346138517550) (lf 270353) (lf 270353)) (node (lf 127557846040777) (lf 1157560355171254308) (lf 127557846040777) (lf 127557846040777)) (node (lf 1117020815994978472) (lf 130853024677926) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 7379409283991684235292) (lf 40133852274697) (lf 40133852274697)) (node (lf 855780697969049742) (lf 8855392028460266979400) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8043744303020015894674) (lf 90162369576968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9298262528114529304756)) (node (node (lf 7674638256168252850316) (lf 8043564129339985739806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 17247158280) (lf 8120639543) (lf 8120639543)) (node (lf 50033349713947) (lf 9076870017950147264524) (lf 50033349713947) (lf 50033349713947)) (lf 1153060609606975676)) (node (node (lf 120409073885339) (lf 9298239969427482083368) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 141297579147286) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 1108000964973576214) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359035)) (node (node (lf 99517413499013) (lf 9298140893534214635566) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634058124478226456770) (lf 1157559255793827878) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69826572574767) (lf 130855440597066) (lf 69826572574767) (lf 69826572574767)) (lf 1135039060579942512))) (node (node (node (lf 86321394720907) (lf 6715398554930970476572) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879653521) (lf 8855401037858544992332) (lf 11879653521) (lf 11879653521)) (node (lf 9003002018649834406036) (lf 11140382728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 135805995245751)) (node (node (lf 99516071190675) (lf 9297996769550045495326) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 1157509776025010188) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 8560235084195285319694) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445881521099734106302)) (node (node (lf 51129237069837) (lf 7896044227642150830124) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105535) (lf 141303619682326) (lf 2105535) (lf 2105535)) (node (lf 1925349) (lf 130852219371546) (lf 1925349) (lf 1925349)) (lf 3424597)) (node (node (lf 1384489) (lf 8043735278220454035508) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 17248927854) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788374734) (lf 8781596046065551425610) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 7527046280379342618640))) (node (node (node (lf 6346382602072256233604) (lf 9150422815860589019164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638464533) (lf 9372081009808703979598) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 1108016358136594440) (lf 122609976631495) (lf 122609976631495)) (lf 9445854497302812229816)) (node (node (lf 7822230220957683957892) (lf 9371927861033094037534) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124077) (lf 88520215674894) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 747682203089190934) (lf 16980353243) (lf 16980353243)) (lf 3514795)) (node (node (lf 34636696870927) (lf 9371873825534146887724) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 1157552657918656538) (lf 118211393167559) (lf 118211393167559)) (node (lf 65978214719560) (lf 137449960325156) (lf 65978214719560) (lf 65978214719560)) (lf 3539313)) (node (node (lf 8560118009301034123428) (lf 8855419040162426601526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405532684431) (lf 945866983227408458) (lf 131405532684431) (lf 131405532684431)) (lf 16846332147) (lf 8043483061248158040088)))) (node (node (node (node (lf 188425) (lf 9371927857734559154200) (lf 188425) (lf 188425)) (node (lf 1433647) (lf 9298140900131284402234) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 1157562559160598638) (lf 14027399313) (lf 14027399313)) (lf 139104933028053)) (node (node (lf 927837191354310794) (lf 9372080982320913285148) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 65425170161703) (lf 9372081028500401651824) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 137448349712396) (lf 16711885013) (lf 16711885013)) (lf 2072701)) (node (node (lf 50029859676187) (lf 7896107275837910876200) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 1125988427059118094) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 15570108438) (lf 14967038159) (lf 14967038159)) (lf 3490077)) (node (node (lf 1319057) (lf 9150485876150976970798) (lf 1319057) (lf 1319057)) (node (lf 5235114059) (lf 11141390374) (lf 5235114059) (lf 5235114059)) (node (lf 16846250187) (lf 8781596026274342125606) (lf 16846250187) (lf 16846250187)) (lf 3506559))) (node (node (node (lf 13624254603) (lf 7895918118056491204636) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 8855419050058031251528) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 137447140933640) (lf 1744981) (lf 1744981)) (lf 69827109511223)) (node (node (lf 1220755) (lf 8043591150937750011934) (lf 1220755) (lf 1220755)) (node (lf 3825541145) (lf 2105352) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 9002704740385986658318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 69827243729007)) (node (node (lf 120409073868939) (lf 9372080988917983051816) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325167) (lf 1318934) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 90170288537626) (lf 2105567) (lf 2105567)) (lf 3408193)) (node (node (lf 1026919682631073957) (lf 9372026949020989390894) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8634058124478159274122) (lf 13288128545) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69276749652014) (lf 130855977467986) (lf 69276749652014) (lf 69276749652014)) (lf 6346364587667236257808))) (node (node (node (lf 112710479093899) (lf 6862999529118679597084) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405011) (lf 9298239989218691383372) (lf 12282405011) (lf 12282405011)) (node (lf 1761367) (lf 1071947978161569800) (lf 1761367) (lf 1761367)) (lf 1144050111280234678)) (node (node (lf 117110136283283) (lf 8855355976573503766558) (lf 117110136283283) (lf 117110136283283)) (node (lf 67624193450011) (lf 10805673996) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224362949183415074970) (lf 91269397528596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105473)) (node (node (lf 85837127663781805736230924) (lf 9371783753541599313964) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 1157515274522755098) (lf 1515697) (lf 1515697)) (node (lf 1925315) (lf 9002902905366661087258) (lf 1925315) (lf 1925315)) (lf 3473755)) (node (node (lf 57727649128485) (lf 9150566944242804670516) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858300615) (lf 17248993398) (lf 114912858300615) (lf 114912858300615)) (lf 1144045712696787118) (lf 9298077826646756917264))) (node (node (node (lf 7527046286980775231620) (lf 7822338307344378200092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 9372026969911710318676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568621101266) (lf 9002650696090946486284) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 69827377979483)) (node (node (lf 47830836387863) (lf 9298275992726942973982) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 747686058359308302) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 1107970178647539734) (lf 14832803997) (lf 14832803997)) (lf 3375377)) (node (node (lf 52231030431767) (lf 8855419034664868462636) (lf 52231030431767) (lf 52231030431767)) (node (lf 117661570228418) (lf 1157562553523453978) (lf 117661570228418) (lf 117661570228418)) (node (lf 132506789388489) (lf 9076689887159191650340) (lf 132506789388489) (lf 132506789388489)) (lf 3449251)) (node (node (lf 376876) (lf 9372080996614564446262) (lf 376876) (lf 376876)) (node (lf 8781650092566125297806) (lf 1157555959674814538) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577880275) (lf 8043492068447412797464))))) (node (node (node (node (node (lf 1204357) (lf 7527082313574408159256) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 8855355991966666555450) (lf 3020201997) (lf 3020201997)) (node (lf 5436448785) (lf 1157560358258262098) (lf 5436448785) (lf 5436448785)) (lf 2007157)) (node (node (lf 43433863553039) (lf 8043708243428550230044) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058197) (lf 9298239994716249522262) (lf 12685058197) (lf 12685058197)) (node (lf 5973401625) (lf 7748326142271943819276) (lf 5973401625) (lf 5973401625)) (lf 140204713140459)) (node (node (lf 48929945346069) (lf 8855220874082240544808) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107373) (lf 1157533965415399438) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 945846087204503574) (lf 8523604059) (lf 8523604059)) (lf 3522833)) (node (node (lf 999903581619609754) (lf 9372026947921477763116) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12101532535098593321030) (lf 1157533966891794468) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136905372803273) (lf 8781596025174830497828) (lf 136905372803273) (lf 136905372803273)) (lf 3391869))) (node (node (node (lf 581647) (lf 9372080980121890029592) (lf 581647) (lf 581647)) (node (lf 7449468943) (lf 9298276008120105762874) (lf 7449468943) (lf 7449468943)) (node (lf 6040485971) (lf 1157562559697469558) (lf 6040485971) (lf 6040485971)) (lf 139104664461493)) (node (node (lf 82209907356971112272592904) (lf 7527046288075924013086) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16577405111) (lf 141303753916449) (lf 16577405111) (lf 16577405111)) (node (lf 51133398278219) (lf 9076689873965052117004) (lf 51133398278219) (lf 51133398278219)) (lf 8389566557)) (node (node (lf 87421711769747) (lf 9298077839840896450600) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 891801246838079508) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 909835981346619414) (lf 17114587295) (lf 17114587295)) (lf 3424553)) (node (node (lf 3490021413) (lf 8043708253324154880046) (lf 3490021413) (lf 3490021413)) (node (lf 113813212455051) (lf 909818394999078950) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389238829) (lf 115462009143366) (lf 8389238829) (lf 8389238829)) (lf 878304192522305566))) (node (node (node (lf 1155085) (lf 9371657643955939688476) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 9372062992111659581512) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230484) (lf 747687700647411720) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 65978684325942)) (node (node (lf 1220629) (lf 7527109338470707314718) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 141303619682312) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356819) (lf 115458251046926) (lf 138003676356819) (lf 138003676356819)) (lf 115457138711704186634616894)) (node (node (lf 8043618171440365453450) (lf 9371729710346070769708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1056831) (lf 141300532297750) (lf 1056831) (lf 1056831)) (node (lf 1810593) (lf 8560036932408750424090) (lf 1810593) (lf 1810593)) (lf 3547567)) (node (node (lf 30239724216359) (lf 8043618184630142189620) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 14093533217) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735759) (lf 134156391448686) (lf 140203907735759) (lf 140203907735759)) (lf 8043483056850111528976))) (node (node (node (lf 95118293082253) (lf 7379535384781250838556) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550856851) (lf 8855392031758801862734) (lf 12550856851) (lf 12550856851)) (node (lf 47834326425623) (lf 15972810760) (lf 47834326425623) (lf 47834326425623)) (lf 66528440295513)) (node (node (lf 117108525670533) (lf 9298086841542593069086) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001394393243) (lf 1044923633632083980) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869853) (lf 127553281785876) (lf 6241869853) (lf 6241869853)) (lf 2105599)) (node (node (lf 8117414157133615939732) (lf 8043699245025388494892) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105505) (lf 10335821850) (lf 2105505) (lf 2105505)) (node (lf 16443547813) (lf 8781397866791225835556) (lf 16443547813) (lf 16443547813)) (lf 3473761)) (node (node (lf 97318121824421) (lf 9372080995515052818484) (lf 97318121824421) (lf 97318121824421)) (node (lf 122609439695047) (lf 1157552660871446598) (lf 122609439695047) (lf 122609439695047)) (lf 111225898279995991730552880) (lf 9372026932528314974224)))) (node (node (node (node (lf 1597587) (lf 8043618169236979400728) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 8855364999165921312826) (lf 3020201997) (lf 3020201997)) (node (lf 14027448525) (lf 1157560359734657128) (lf 14027448525) (lf 14027448525)) (lf 68727329169461)) (node (node (lf 113811198713999) (lf 8855419025868775440412) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154581) (lf 9150666044325327929434) (lf 16443154581) (lf 16443154581)) (node (lf 5973286937) (lf 108861046964236) (lf 5973286937) (lf 5973286937)) (lf 138004481663163)) (node (node (lf 84628054252200188107194376) (lf 9150404808059149271080) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 1157552657113350158) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 891803990382395414) (lf 8523604047) (lf 8523604047)) (lf 3473689)) (node (node (lf 270367) (lf 7600896323561772761134) (lf 270367) (lf 270367)) (node (lf 1044953874766045382) (lf 1157555957124677668) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117024664621449416) (lf 111061815083046) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506557))) (node (node (node (lf 9666409167489918418952) (lf 6641539521041959993372) (lf 9666409167489918418952) (lf 9666409167489918418952)) (node (lf 105015105872015) (lf 8855365006862502707272) (lf 105015105872015) (lf 105015105872015)) (node (lf 133605361361107) (lf 693632409685573640) (lf 133605361361107) (lf 133605361361107)) (lf 9298276040563618513076)) (node (node (lf 97316511015053) (lf 9371720695450234617886) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107989974287311014) (lf 88520215609352) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232909840411) (lf 8781596011980690964492) (lf 52232909840411) (lf 52232909840411)) (lf 139105067245757)) (node (node (lf 120407060603027) (lf 8855401018067335692328) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 1157552657516003348) (lf 12819325103) (lf 12819325103)) (node (lf 761945) (lf 1126008766681628694) (lf 761945) (lf 761945)) (lf 3391797)) (node (node (lf 99517145063557) (lf 9371873826633658515502) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314800843) (lf 1157552658723962918) (lf 129207314800843) (lf 129207314800843)) (node (lf 8322121772) (lf 135253218738246) (lf 8322121772) (lf 8322121772)) (lf 1144026468625399884))) (node (node (node (lf 42334217805837) (lf 7527046286976412385308) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 8855392030659290234956) (lf 16174686383) (lf 16174686383)) (node (lf 134704470319253) (lf 945846087204503560) (lf 134704470319253) (lf 134704470319253)) (lf 140204444672183)) (node (node (lf 46732801187861) (lf 8043618172535514284062) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 1157506477490077708) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 135249460641806) (lf 120410684874907) (lf 120410684874907)) (lf 140204578824415)) (node (node (lf 33537051025429) (lf 7527091331768779194412) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 130852689133590) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 111061009776666) (lf 2105553) (lf 2105553)) (lf 3490127)) (node (node (lf 11678318759) (lf 9298077846437966217268) (lf 11678318759) (lf 11678318759)) (node (lf 120960239378572) (lf 15570575464) (lf 120960239378572) (lf 120960239378572)) (node (lf 140203773485231) (lf 7748542346939895201862) (lf 140203773485231) (lf 140203773485231)) (lf 8043492064049366286352))) (node (node (node (lf 112710479093893) (lf 7896044218846057807900) (lf 112710479093893) (lf 112710479093893)) (node (lf 133053390684306) (lf 9298239990318203011150) (lf 133053390684306) (lf 133053390684306)) (node (lf 103367511432038939215052822) (lf 909835981346619400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 113643749955257345633878072)) (node (node (lf 7822122132367603810436) (lf 8855419026968287068190) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16845856923) (lf 1157560353560641548) (lf 16845856923) (lf 16845856923)) (node (lf 8389369885) (lf 137448886583316) (lf 8389369885) (lf 8389369885)) (lf 3416479)) (node (node (lf 17044242358287) (lf 9371864818334892130348) (lf 17044242358287) (lf 17044242358287)) (node (lf 1728707) (lf 1157533966220705818) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 127554355527716) (lf 66528037642281) (lf 66528037642281)) (lf 3457393)) (node (node (lf 128105521160359) (lf 9371846809433940754486) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717199) (lf 1157560357452955718) (lf 131405532717199) (lf 131405532717199)) (lf 9445818464106941382832) (lf 6346382606463792283672)))) (node (node (node (node (lf 11074183301) (lf 9371864807339775852568) (lf 11074183301) (lf 11074183301)) (node (lf 103365905588388) (lf 8855401027962940342330) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027432137) (lf 1157559260625666158) (lf 14027432137) (lf 14027432137)) (lf 139104664576213)) (node (node (lf 927828394321764490) (lf 9150666010240467468316) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9002857885867424645268) (lf 9372081016405773746266) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885015) (lf 130851279847436) (lf 16711885015) (lf 16711885015)) (lf 9372081034554964132026)) (node (node (lf 972878685320454292) (lf 9150422822457658785832) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091037) (lf 1157559254183215118) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 13288128534) (lf 14967070927) (lf 14967070927)) (lf 3391773)) (node (node (lf 1319071) (lf 9371783754641110941742) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 1125990077601628196) (lf 1663051) (lf 1663051)) (node (lf 1117024664621220008) (lf 134151559610406) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 7526983236581629083676) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731410598) (lf 9150539933640156676168) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8929188018558074372242) (lf 180232) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9298276040562678857908)) (node (node (lf 936845490254913678) (lf 8855220868584682405918) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 3825639465) (lf 91270269943816) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694811) (lf 81373390077966) (lf 67626072694811) (lf 67626072694811)) (lf 1153060609606779068)) (node (node (lf 102815008776339) (lf 9372026945722454507560) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292319) (lf 141298250317846) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 1126015363751493654) (lf 1827037) (lf 1827037)) (lf 3391803)) (node (node (lf 125906229502117) (lf 9371927869829187059758) (lf 125906229502117) (lf 125906229502117)) (node (lf 8043708269824413548682) (lf 1157560355305472038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856700463) (lf 134153975529546) (lf 62129856700463) (lf 62129856700463)) (lf 1144046259834699888))) (node (node (node (lf 95117487743115) (lf 6862972507520915324956) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686377) (lf 8855419052257054507084) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070630109332) (lf 891803990382395400) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 140204310192311)) (node (node (lf 117108257235091) (lf 9371783745845017919518) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094124059) (lf 1157515273583230988) (lf 4094124059) (lf 4094124059)) (node (lf 8191345281055680184474) (lf 9932292116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445881521099733975230)) (node (node (lf 85835946946058649289785356) (lf 8043618180232095678508) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548465) (lf 141303753916438) (lf 1548465) (lf 1548465)) (node (lf 1990885) (lf 134150754304026) (lf 1990885) (lf 1990885)) (lf 3359063)) (node (node (lf 22542605918217) (lf 8855392017465150701620) (lf 22542605918217) (lf 22542605918217)) (node (lf 61029271330891) (lf 16375881844) (lf 61029271330891) (lf 61029271330891)) (node (lf 1144046262788374702) (lf 9076743951245441122378) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 7527082309176361648144))) (node (node (node (lf 7526974222789667537028) (lf 9297996768450533867548) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987297813) (lf 8043744303011894837332) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 78074720927756) (lf 135804116164807) (lf 135804116164807)) (lf 9445854497302006923448)) (node (node (lf 7822230220957885309060) (lf 9150666011339979096094) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124061) (lf 141296773808142) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 10334978070) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 52228882915343) (lf 8855392013067104190508) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350274) (lf 1157555956453589018) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 65978214719528) (lf 7453376408669798318116) (lf 65978214719528) (lf 65978214719528)) (lf 3375481)) (node (node (lf 1044936280432255142) (lf 9150666024534118629430) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 131406606491791) (lf 1157540566511796298) (lf 131406606491791) (lf 131406606491791)) (lf 16443662547) (lf 9297861658262689251352)))) (node (node (node (node (lf 319497) (lf 9150666008041444212760) (lf 319497) (lf 319497)) (node (lf 7449485359) (lf 9371927876426256826426) (lf 7449485359) (lf 7449485359)) (node (lf 16174948497) (lf 1157560360539963508) (lf 16174948497) (lf 16174948497)) (lf 139104933028021)) (node (node (lf 1187857) (lf 6862945487022662680606) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 9372081032898448162936) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 7453376395475658784780) (lf 14564368537) (lf 14564368537)) (lf 8389615733)) (node (node (lf 50031738724379) (lf 8855337967672552390696) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1157562552718147598) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 15972810774) (lf 17114587351) (lf 17114587351)) (lf 3522845)) (node (node (lf 1351717) (lf 9371846805035894243374) (lf 1351717) (lf 1351717)) (node (lf 6040420427) (lf 11141128230) (lf 6040420427) (lf 6040420427)) (node (lf 137454927306954) (lf 8781695105466144456742) (lf 137454927306954) (lf 137454927306954)) (lf 3539327))) (node (node (node (lf 10403045515) (lf 8043492070646436053020) (lf 10403045515) (lf 10403045515)) (node (lf 3288719377) (lf 9150566955237920948296) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369429) (lf 738675003700232200) (lf 48933972369429) (lf 48933972369429)) (lf 66528440148023)) (node (node (lf 14161191059) (lf 6863008537417445982238) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 108862456250376) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439179) (lf 90169483231246) (lf 121510733439179) (lf 121510733439179)) (lf 69826975227999)) (node (node (lf 6862900449933387776138) (lf 7527055302971760164908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 2105366) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 7453223280784909303834) (lf 1826977) (lf 1826977)) (lf 3440961)) (node (node (lf 1026915284316102788) (lf 9298276001523035996206) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1679437) (lf 13288874054) (lf 1679437) (lf 1679437)) (node (lf 61580100878382) (lf 134154512400466) (lf 61580100878382) (lf 61580100878382)) (lf 7526956208386795044880))) (node (node (node (lf 112711552835723) (lf 8043591149838238384156) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953269) (lf 9372026965513663807564) (lf 16308953269) (lf 16308953269)) (node (lf 65426915254355) (lf 13288128520) (lf 65426915254355) (lf 65426915254355)) (lf 2039929)) (node (node (lf 86321931657349) (lf 9298077834343338311710) (lf 86321931657349) (lf 86321931657349)) (node (lf 8254873627) (lf 17248124940) (lf 8254873627) (lf 8254873627)) (node (lf 9224371956382669815962) (lf 8560036929110215540756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056895)) (node (node (lf 86322065875085) (lf 9298059827641410191404) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515681) (lf 747682203089248282) (lf 1515681) (lf 1515681)) (node (lf 1990851) (lf 9003056027753991962650) (lf 1990851) (lf 1990851)) (lf 3490139)) (node (node (lf 57727112224777) (lf 9298140896832749518900) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300559) (lf 17249026170) (lf 114912858300559) (lf 114912858300559)) (lf 1974385) (lf 9371864802941729341456))) (node (node (node (lf 7527046286980976582788) (lf 8043699236229295472668) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622757) (lf 9298276022413756923988) (lf 12416622757) (lf 12416622757)) (node (lf 1108004270019068102) (lf 81373255860236) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 69827377979451)) (node (node (lf 3691192343) (lf 9372080983420424912926) (lf 3691192343) (lf 3691192343)) (node (lf 4094009373) (lf 1157516373229092878) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 747687700647411734) (lf 16980353229) (lf 16980353229)) (lf 3408145)) (node (node (lf 86441664369572614550798358) (lf 9298140892434703007788) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 1157516374705487908) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 7748542328248197529636) (lf 132506789388457) (lf 132506789388457)) (lf 3473785)) (node (node (lf 475180) (lf 8043681238323460374586) (lf 475180) (lf 475180)) (node (lf 8781650092566125265038) (lf 1157559258209747018) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023667) (lf 7527028270378879615000))))) (node (node (node (node (node (lf 1597573) (lf 7822230218754297856024) (lf 1597573) (lf 1597573)) (node (lf 368677) (lf 9298077849736501100602) (lf 368677) (lf 368677)) (node (lf 7583965257) (lf 1157562557281550418) (lf 7583965257) (lf 7583965257)) (lf 68727597867093)) (node (node (lf 43433863667727) (lf 8043735265026314502172) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443220149) (lf 9372026971011221946454) (lf 16443220149) (lf 16443220149)) (node (lf 8120901717) (lf 8559982881516640485388) (lf 8120901717) (lf 8120901717)) (lf 139105067032763)) (node (node (lf 48929945346057) (lf 9150368779262130241576) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107357) (lf 909815644944941070) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 1071946878649925654) (lf 6376087583) (lf 6376087583)) (lf 3375385)) (node (node (lf 8191210140627843104910) (lf 9298276000423524368428) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12101460473106039095304) (lf 1157536165915082788) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136905372803241) (lf 9076743930354720194596) (lf 136905372803241) (lf 136905372803241)) (lf 3416479))) (node (node (node (lf 319511) (lf 6198817663272125448220) (lf 319511) (lf 319511)) (node (lf 91277957943850287122137102) (lf 9372080998813587701818) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6040502355) (lf 9395339272) (lf 6040502355) (lf 6040502355)) (lf 139104664330421)) (node (node (lf 82209907429036952849072140) (lf 7600833264370896437278) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292327) (lf 141304022384673) (lf 12819292327) (lf 12819292327)) (node (lf 67626206978075) (lf 9224263826554996965388) (lf 67626206978075) (lf 67626206978075)) (lf 8389566525)) (node (node (lf 102815008792731) (lf 9371864816135868874792) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 909815645347594260) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 1044943972181000214) (lf 778329) (lf 778329)) (lf 3457321)) (node (node (lf 99517413531813) (lf 8855364992568851546158) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314784459) (lf 1157536166049300518) (lf 129207314784459) (lf 129207314784459)) (node (lf 8322416716) (lf 127556637229126) (lf 8322416716) (lf 8322416716)) (lf 981891931754414110))) (node (node (node (lf 24740957921293) (lf 6862945485923151052828) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 9372081006510169096264) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 11006148616) (lf 134704738771155) (lf 134704738771155)) (lf 69277219209270)) (node (node (lf 29139004497941) (lf 7600896314765679738910) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 137449758998536) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356811) (lf 127552879132686) (lf 138003676356811) (lf 138003676356811)) (lf 115457138711704186097745982)) (node (node (lf 8043618172539877081226) (lf 7527082324569524437036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466993) (lf 141300800765974) (lf 466993) (lf 466993)) (node (lf 1777873) (lf 8781397861293667696666) (lf 1777873) (lf 1777873)) (lf 3457353)) (node (node (lf 3154452519) (lf 8855274923874838855732) (lf 3154452519) (lf 3154452519)) (node (lf 121509793849485) (lf 14094180434) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 137454926381166) (lf 140203907735727) (lf 140203907735727)) (lf 6346391609265000529936))) (node (node (node (lf 112710479126669) (lf 7527109337371195686940) (lf 112710479126669) (lf 112710479126669)) (node (lf 102266796671122) (lf 8855419053356566134862) (lf 102266796671122) (lf 102266796671122)) (node (lf 65426781003799) (lf 16375513096) (lf 65426781003799) (lf 65426781003799)) (lf 66528440295481)) (node (node (lf 117110136348821) (lf 9371873817837565493278) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325083) (lf 1157552656979132428) (lf 12819325083) (lf 12819325083)) (node (lf 8389369941) (lf 130851816718356) (lf 8389369941) (lf 8389369941)) (lf 2105597)) (node (node (lf 8117414157133615939724) (lf 8855355984270085161004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 17248239642) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 134155989721252) (lf 108862657576996) (lf 134155989721252) (lf 134155989721252)) (lf 3490145)) (node (node (lf 101716168335525) (lf 8043618185729653817398) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532717255) (lf 1157555959406379078) (lf 131405532717255) (lf 131405532717255)) (lf 132507191877809) (lf 9298275985030361579536)))) (node (node (node (node (lf 106662426919044) (lf 7822338305145354944536) (lf 106662426919044) (lf 106662426919044)) (node (lf 97318390243469) (lf 9371873833230728282170) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 1126027460996972648) (lf 14027448521) (lf 14027448521)) (lf 68177774944340)) (node (node (lf 113811198697611) (lf 9150566931048665137180) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702591025317) (lf 9298239996915272777818) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 111060070252556) (lf 8120901657) (lf 8120901657)) (lf 9372081034555501134042)) (node (node (lf 101165808427156) (lf 7379535391378320605224) (lf 101165808427156) (lf 101165808427156)) (node (lf 16980091061) (lf 1071945231530573838) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 909818389160312854) (lf 6375989279) (lf 6375989279)) (lf 3490073)) (node (node (lf 270365) (lf 8043618181331607306286) (lf 270365) (lf 270365)) (node (lf 118761216090310) (lf 1098968476816801825) (lf 118761216090310) (lf 118761216090310)) (node (lf 1117024664621449384) (lf 115459861659686) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539325))) (node (node (node (lf 1677860873) (lf 6715326497336932417564) (lf 1677860873) (lf 1677860873)) (node (lf 131404458746023) (lf 9150512912042392404040) (lf 131404458746023) (lf 131404458746023)) (node (lf 133605361377491) (lf 9529573384) (lf 133605361377491) (lf 133605361377491)) (lf 9298276040563618382004)) (node (node (lf 114908697059469) (lf 6862972508620426952734) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655861) (lf 141297176444936) (lf 3825655861) (lf 3825655861)) (node (lf 67626341195803) (lf 9076743917160580661260) (lf 67626341195803) (lf 67626341195803)) (lf 139105067049149)) (node (node (lf 102814874558603) (lf 9150548923247225389096) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325087) (lf 1071945231933227028) (lf 12819325087) (lf 12819325087)) (node (lf 1056857) (lf 945866977925742614) (lf 1056857) (lf 1056857)) (lf 3424565)) (node (node (lf 125906229469349) (lf 8043735274921919152174) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410416439435) (lf 1071947981584711718) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 137452242026566) (lf 1957999) (lf 1957999)) (lf 981902379597906006))) (node (node (node (lf 41784394776589) (lf 8043555121041219354652) (lf 41784394776589) (lf 41784394776589)) (node (lf 11879686313) (lf 9298113888429124780108) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 1071946878649925640) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905775308983)) (node (node (lf 46182978224149) (lf 8855274911780210950174) (lf 46182978224149) (lf 46182978224149)) (node (lf 12416524441) (lf 141296639590412) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855771) (lf 137448483930126) (lf 138003407855771) (lf 138003407855771)) (lf 140204578824383)) (node (node (lf 51129237069845) (lf 9371765739143089799212) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564849) (lf 141303216979990) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 115459056353306) (lf 1712289) (lf 1712289)) (lf 3539279)) (node (node (lf 12215189671) (lf 9371864822732938641460) (lf 12215189671) (lf 12215189671)) (node (lf 1695823) (lf 17248878696) (lf 1695823) (lf 1695823)) (node (lf 131407411798191) (lf 9076743949046417866822) (lf 131407411798191) (lf 131407411798191)) (lf 8855193839290336739344))) (node (node (node (lf 112711552835717) (lf 8043618171436002656284) (lf 112711552835717) (lf 112711552835717)) (node (lf 133053390700690) (lf 9372026966613175435342) (lf 133053390700690) (lf 133053390700690)) (node (lf 119311441748167) (lf 1107996566926999560) (lf 119311441748167) (lf 119311441748167)) (lf 136905775554793)) (node (node (lf 7822230220957885309074) (lf 9150566932148176764958) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004373065261210) (lf 1157562552583929868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853205) (lf 8781695095570539806740) (lf 14832853205) (lf 14832853205)) (lf 3449251)) (node (node (lf 34636696870935) (lf 8855364991469339918380) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 1157536165243994138) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 130852890460196) (lf 62129453998121) (lf 62129453998121)) (lf 3482023)) (node (node (lf 128104984289445) (lf 9371864823832450269238) (lf 128104984289445) (lf 128104984289445)) (node (lf 131406606491847) (lf 1126008769299300422) (lf 131406606491847) (lf 131406606491847)) (lf 1153054011328954544) (lf 6862891440528599253016)))) (node (node (node (node (lf 90169886736517) (lf 7896134288639582126104) (lf 90169886736517) (lf 90169886736517)) (node (lf 103365905588364) (lf 8855419042361449857082) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432081) (lf 1157560360137310318) (lf 14027432081) (lf 14027432081)) (lf 139104664576181)) (node (node (lf 927837190414786698) (lf 9298239962830412316700) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1499191) (lf 9298276037806919712880) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 134149814779916) (lf 14564384921) (lf 14564384921)) (lf 9298289549712696230074)) (node (node (lf 1269787) (lf 7600959370658021179432) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1107974028549603342) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 13556596758) (lf 17114587355) (lf 17114587355)) (lf 3440925)) (node (node (lf 1319069) (lf 7600959373956556062766) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 1157562554194542628) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846282987) (lf 7748524314949199642662) (lf 16846282987) (lf 16846282987)) (lf 3441023))) (node (node (node (lf 9597722763) (lf 7600770212876601507868) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176731410574) (lf 8855401035659521736776) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8929206032956583854226) (lf 111055640641544) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2023543)) (node (node (lf 936845490254913676) (lf 9297942726354516951070) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3825639449) (lf 141298384551944) (lf 3825639449) (lf 3825639449)) (node (lf 67626072629275) (lf 9529638926) (lf 67626072629275) (lf 67626072629275)) (lf 1153060609204125884)) (node (node (lf 120407194820755) (lf 9298275998224501112872) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325175) (lf 91270269943830) (lf 17114325175) (lf 17114325175)) (node (lf 1827033) (lf 1071984262045827094) (lf 1827033) (lf 1827033)) (lf 3506491)) (node (node (lf 125906229436549) (lf 9150666020136072118318) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634004080183119200394) (lf 1125991177113255974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438094895) (lf 137452510462026) (lf 69826438094895) (lf 69826438094895)) (lf 1144052856904466556))) (node (node (node (lf 112709673787531) (lf 8043564128240474112028) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686353) (lf 9298140910026889052236) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269653364884) (lf 909818389160312840) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1144050661371822294)) (node (node (lf 99516339626131) (lf 8043681222930297585694) (lf 99516339626131) (lf 99516339626131)) (node (lf 67624059232283) (lf 1157516373094875148) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675162) (lf 84672327663636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881521099197104318)) (node (node (lf 85837127663781805736280084) (lf 8855274919476792344620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 137449758998550) (lf 1548449) (lf 1548449)) (node (lf 1876163) (lf 135250265948186) (lf 1876163) (lf 1876163)) (lf 3424599)) (node (node (lf 57727112241189) (lf 8043744285419708792884) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556239) (lf 17248977012) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317913600174) (lf 8781695129655400267858) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9371765723749927010320))) (node (node (node (lf 7527046280383705464964) (lf 9371783744745506291740) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363716799950966136868) (lf 9150666041026793046100) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9076798002144061571270) (lf 7305550241306580729868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854496202495295672)) (node (node (lf 2080579607) (lf 9298239963929923944478) (lf 2080579607) (lf 2080579607)) (node (lf 8389107771) (lf 1157509776159227918) (lf 8389107771) (lf 8389107771)) (node (lf 14832804045) (lf 891797393312530454) (lf 14832804045) (lf 14832804045)) (lf 3358983)) (node (node (lf 52231030431771) (lf 8043744281021662281772) (lf 52231030431771) (lf 52231030431771)) (node (lf 113263121064130) (lf 1157559254988521498) (lf 113263121064130) (lf 113263121064130)) (node (lf 61579698176040) (lf 7748524313849688014884) (lf 61579698176040) (lf 61579698176040)) (lf 3408249)) (node (node (lf 1044936280432255140) (lf 9372026953419035902006) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8781650092566125297862) (lf 1044946175029739594) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007283) (lf 6862900447727854010392)))) (node (node (node (node (lf 581641) (lf 9298239960631389061144) (lf 581641) (lf 581641)) (node (lf 3154436111) (lf 9150666026733141884986) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 1126034058066739316) (lf 1728595) (lf 1728595)) (lf 136905641205941)) (node (node (lf 9346855575561) (lf 8043537107742221467678) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437260579666835849238) (lf 88520216551438) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16711885001) (lf 7748524300655548481548) (lf 16711885001) (lf 16711885001)) (lf 68727732084797)) (node (node (lf 50031738740763) (lf 9298059825442386935848) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 141297176461332) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 16375513110) (lf 14967038111) (lf 14967038111)) (lf 3359007)) (node (node (lf 28590255439909) (lf 8855355985369596788782) (lf 28590255439909) (lf 28590255439909)) (node (lf 6040436811) (lf 17248337958) (lf 6040436811) (lf 6040436811)) (node (lf 8389533773) (lf 9003056034351061729318) (lf 8389533773) (lf 8389533773)) (lf 878288799225069596))) (node (node (node (lf 13624270987) (lf 8855148809891132719132) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 9298239987019668127816) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158293) (lf 10334978056) (lf 64327135158293) (lf 64327135158293)) (lf 69826975031351)) (node (node (lf 1269907) (lf 8043600158137004769310) (lf 1269907) (lf 1269907)) (node (lf 8120639513) (lf 141301337702408) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 91268994875406) (lf 138003542139091) (lf 138003542139091)) (lf 69826975227967)) (node (node (lf 8043492070650799079562) (lf 7600842279266732589100) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516157) (lf 108856349040662) (lf 516157) (lf 516157)) (node (lf 1810649) (lf 7748371185964799000602) (lf 1810649) (lf 1810649)) (lf 3473729)) (node (node (lf 1026919682362613892) (lf 9372062977818008420398) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436448843) (lf 13288611910) (lf 5436448843) (lf 5436448843)) (node (lf 140203907735787) (lf 135254024044626) (lf 140203907735787) (lf 140203907735787)) (lf 7895891089861657165840))) (node (node (node (lf 86321394720901) (lf 6863008536317934354460) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550840467) (lf 9298276018015710412876) (lf 12550840467) (lf 12550840467)) (node (lf 48934106587159) (lf 13556596744) (lf 48934106587159) (lf 48934106587159)) (lf 66528440393833)) (node (node (lf 117108525703317) (lf 9371864810638310735902) (lf 117108525703317) (lf 117108525703317)) (node (lf 11585104751533025091610) (lf 1157536164304470028) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869909) (lf 108861583835156) (lf 6241869909) (lf 6241869909)) (lf 1056893)) (node (node (lf 121506572230797) (lf 9371846803936382615596) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 1157516374034399258) (lf 2105529) (lf 2105529)) (node (lf 133056612303042) (lf 91270471270436) (lf 133056612303042) (lf 133056612303042)) (lf 3375457)) (node (node (lf 57728185999369) (lf 9150666023434607001652) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 1157536168196784198) (lf 131405666967751) (lf 131405666967751)) (lf 7584211049) (lf 8855364976076177129488))) (node (node (node (lf 1171471) (lf 8855355975473992138780) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 9372081013107238862932) (lf 12416622741) (lf 12416622741)) (node (lf 1108007568621101254) (lf 9395421196) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 68727731871803)) (node (node (lf 47832447000599) (lf 6420241649148895789096) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 10805690382) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 11006148630) (lf 14832738461) (lf 14832738461)) (lf 3440913)) (node (node (lf 86441664369572614550798350) (lf 9371927868729675431980) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729796874311) (lf 11006148641) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 8781559996377811468324) (lf 136904835899593) (lf 136904835899593)) (lf 3506553)) (node (node (lf 475182) (lf 8855337977568157040698) (lf 475182) (lf 475182)) (node (lf 7583965263) (lf 1157562556744679498) (lf 7583965263) (lf 7583965263)) (lf 16846315731) (lf 7527046284777389129752))))) (node (node (node (node (node (lf 1204363) (lf 8043591147639215128600) (lf 1204363) (lf 1204363)) (node (lf 499757) (lf 9371864826031473524794) (lf 499757) (lf 499757)) (node (lf 5436416017) (lf 1157555961688080488) (lf 5436416017) (lf 5436416017)) (lf 68727597867061)) (node (node (lf 113809185431691) (lf 8043744272225569259548) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148056213) (lf 9298276023513268551766) (lf 12148056213) (lf 12148056213)) (node (lf 5973385241) (lf 7305649320498383061004) (lf 5973385241) (lf 5973385241)) (lf 140204578857179)) (node (node (lf 84628054252200188107210772) (lf 7379517376979811090472) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 1157536164438687758) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 1107975676205760534) (lf 8523604055) (lf 8523604055)) (lf 3408153)) (node (node (lf 999903581619609742) (lf 9372080991117006307372) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107132035271) (lf 1157540563961659428) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 9224317882944665042980) (lf 132506789159081) (lf 132506789159081)) (lf 3441021))) (node (node (node (lf 581655) (lf 6346391615862070296604) (lf 581655) (lf 581655)) (node (lf 97318524477583) (lf 8855355999663247949896) (lf 97318524477583) (lf 97318524477583)) (node (lf 120410953392339) (lf 891789696731021320) (lf 120410953392339) (lf 120410953392339)) (lf 134705544077493)) (node (node (lf 82209907429036952849072136) (lf 8043555122140730982430) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577388711) (lf 137449759055994) (lf 16577388711) (lf 16577388711)) (node (lf 52232909905995) (lf 7748542315054057996300) (lf 52232909905995) (lf 52232909905995)) (lf 114852675792889672658288700)) (node (node (lf 120407194837147) (lf 8855364989270316662824) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 1157536164841340948) (lf 8523341855) (lf 8523341855)) (node (lf 778321) (lf 1071965570347876374) (lf 778321) (lf 778321)) (lf 3506473)) (node (node (lf 95119098552453) (lf 9150512897748741242926) (lf 95119098552453) (lf 95119098552453)) (node (lf 120410282221707) (lf 945847186716147745) (lf 120410282221707) (lf 120410282221707)) (node (lf 8322416684) (lf 130855172161606) (lf 8322416684) (lf 8322416684)) (lf 1144021519950659638))) (node (node (node (lf 42333143965709) (lf 8043537106642709839900) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 8855365009061525962828) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206611) (lf 891802890870751240) (lf 134705007206611) (lf 134705007206611)) (lf 136905775538391)) (node (node (lf 46731190542357) (lf 7822257243650597011486) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 141304022384648) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 130851414065166) (lf 122610245001371) (lf 122610245001371)) (lf 115457138711701987074490430)) (node (node (lf 1286173) (lf 8855247897879028072492) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 127554154201110) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 9002758790178584969242) (lf 2105561) (lf 2105561)) (lf 3359055)) (node (node (lf 29689901285415) (lf 7822338320538517733428) (lf 29689901285415) (lf 29689901285415)) (node (lf 120960239378634) (lf 14093918290) (lf 120960239378634) (lf 120960239378634)) (node (lf 132507191861423) (lf 135256305746036) (lf 132507191861423) (lf 132507191861423)) (lf 6862900443329807499280))) (node (node (node (lf 112711552868493) (lf 7600896313666168111132) (lf 112711552868493) (lf 112711552868493)) (node (lf 133053390700724) (lf 9371927887421373104206) (lf 133053390700724) (lf 133053390700724)) (node (lf 65426780905495) (lf 16509747208) (lf 65426780905495) (lf 65426780905495)) (lf 113643749955258445950812216)) (node (node (lf 117110136283269) (lf 8043735266125826129950) (lf 117110136283269) (lf 117110136283269)) (node (lf 16845889723) (lf 1157555955514064908) (lf 16845889723) (lf 16845889723)) (node (lf 6241820701) (lf 134150351650836) (lf 6241820701) (lf 6241820701)) (lf 2105593)) (node (node (lf 8117414157133615890572) (lf 9150503889449974857772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 891797393312587802) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 111061680865316) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 128104447402149) (lf 8855337975369133785142) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813078204559) (lf 1157559257941311558) (lf 113813078204559) (lf 113813078204559)) (lf 1153054011731804368) (lf 9372080975723843518480)))) (node (node (node (node (lf 10000375941) (lf 8855355973274968883224) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 8043735281518988918842) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 1157562558757945448) (lf 16174948559) (lf 16174948559)) (lf 68177774944308)) (node (node (lf 113811198828687) (lf 9298140883638609985564) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702859460773) (lf 9372026973210245202010) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564384981) (lf 115458116829196) (lf 14564384981) (lf 14564384981)) (lf 9372081034555501134010)) (node (node (lf 972878685320454292) (lf 8043618178033072422952) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12684992669) (lf 1157555955648282638) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 945847186716147734) (lf 8523603999) (lf 8523603999)) (lf 3522841)) (node (node (lf 270361) (lf 8855274920576303972398) (lf 270361) (lf 270361)) (node (lf 1044953874766045382) (lf 1157559255659610148) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1080992018976014504) (lf 127554489745446) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 6862900449926877265948) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384938639) (lf 9371873840927309676616) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 1098956382188716040) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9150688575524852891828)) (node (node (lf 114910844559503) (lf 7600842271570151194654) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655833) (lf 10804707336) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694859) (lf 9224317869750525509644) (lf 67626072694859) (lf 67626072694859)) (lf 139104664395965)) (node (node (lf 120407060603019) (lf 8855419032465845207080) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325179) (lf 1157559254585868308) (lf 17114325179) (lf 17114325179)) (node (lf 729121) (lf 1107996566926999574) (lf 729121) (lf 729121)) (lf 3359031)) (node (node (lf 125905424130181) (lf 8855419035764380090414) (lf 125905424130181) (lf 125905424130181)) (node (lf 129207314768011) (lf 1157555957258895398) (lf 129207314768011) (lf 129207314768011)) (node (lf 69826572574799) (lf 115462277578826) (lf 69826572574799) (lf 69826572574799)) (lf 1144031966183538774))) (node (node (node (lf 41784394874893) (lf 9297933718055750565916) (lf 41784394874893) (lf 41784394874893)) (node (lf 16174686381) (lf 9371900864724097204300) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217428) (lf 1107975676205760520) (lf 990910679573217428) (lf 990910679573217428)) (lf 140204310421719)) (node (node (lf 46182978256917) (lf 9150422816960100646942) (lf 46182978256917) (lf 46182978256917)) (node (lf 16711622825) (lf 725164211797442572) (lf 16711622825) (lf 16711622825)) (node (lf 138003407790235) (lf 8560181040999756775438) (lf 138003407790235) (lf 138003407790235)) (lf 9445881521099734106334)) (node (node (lf 33537051025421) (lf 7527109346167288709164) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564833) (lf 134151224066070) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 127553684439066) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391829)) (node (node (lf 12215238823) (lf 8855364995867386429492) (lf 12215238823) (lf 12215238823)) (node (lf 61028197556295) (lf 15973228654) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773255855) (lf 9224317901636362715206) (lf 140203773255855) (lf 140203773255855)) (lf 6862963493724590800912))) (node (node (node (lf 112711552966797) (lf 8855274910680699322396) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 9372062995410194464846) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1071984262045827080) (lf 135804250415303) (lf 135804250415303)) (lf 9445854497302812360888)) (node (node (lf 7822230218758660702340) (lf 9298140884738121613342) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094124085) (lf 1157506477624295438) (lf 4094124085) (lf 4094124085)) (node (lf 14832853197) (lf 738675003700232214) (lf 14832853197) (lf 14832853197)) (lf 3482023)) (node (node (lf 52228882915351) (lf 9298086849239174463532) (lf 52228882915351) (lf 52228882915351)) (node (lf 47284235075655) (lf 1157540563290570778) (lf 47284235075655) (lf 47284235075655)) (node (lf 66527500509225) (lf 135250937036836) (lf 66527500509225) (lf 66527500509225)) (lf 3506545)) (node (node (lf 828759099802173604) (lf 9371900852629469298742) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 122609439662223) (lf 1157562556476244038) (lf 122609439662223) (lf 122609439662223)) (lf 16577896691) (lf 7526974227183351070744)))) (node (node (node (node (lf 122889) (lf 8043744270026546003992) (lf 122889) (lf 122889)) (node (lf 846773498580074636) (lf 9150566947541339553850) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948553) (lf 1126030759531855982) (lf 16174948553) (lf 16174948553)) (lf 139104933028069)) (node (node (lf 927837191354318991) (lf 9372026939125384740892) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424767508519) (lf 9372063014101892137072) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368585) (lf 135249326424076) (lf 14564368585) (lf 14564368585)) (lf 9372076526007534436538)) (node (node (lf 32437673631771) (lf 7822320299542938452008) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 1157560353694859278) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 14093533206) (lf 14967070879) (lf 14967070879)) (lf 3473693)) (node (node (lf 1319065) (lf 8855337970971087274030) (lf 1319065) (lf 1319065)) (node (lf 49483258363979) (lf 11140382753) (lf 49483258363979) (lf 49483258363979)) (node (lf 16040943819) (lf 8560235097389424853030) (lf 16040943819) (lf 16040943819)) (lf 3473791))) (node (node (node (lf 10403029131) (lf 7822131141761518780444) (lf 10403029131) (lf 10403029131)) (node (lf 3288719405) (lf 9150548940839411433544) (lf 3288719405) (lf 3288719405)) (node (lf 8929206034056095482002) (lf 115454224023560) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 69827109511255)) (node (node (lf 10403094675) (lf 6862999530218191224862) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 270344) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961290) (lf 84671925010446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2089087)) (node (node (lf 120409073901723) (lf 9372062974519473537064) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 141298384551958) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 6125057707475405668378) (lf 1827025) (lf 1827025)) (lf 3375425)) (node (node (lf 810742502202318980) (lf 9298239972726016966702) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8634058123378647646346) (lf 1157562554328760358) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69276749652046) (lf 127557442535506) (lf 69276749652046) (lf 69276749652046)) (lf 5756068777307456864272))) (node (node (node (lf 95118293049483) (lf 8855220867485170778140) (lf 95118293049483) (lf 95118293049483)) (node (lf 12550856885) (lf 9150666036628746534988) (lf 12550856885) (lf 12550856885)) (node (lf 1098999269854716052) (lf 945847186716147720) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 1144050661371822262)) (node (node (lf 117108525670547) (lf 8043699237328807100446) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341787) (lf 9395511308) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956933029609626) (lf 8559982885914686996500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445881518900173848766)) (node (node (lf 85837127663781805736280076) (lf 9297996777246626889772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 141304022384662) (lf 2105533) (lf 2105533)) (node (lf 1990891) (lf 137449289236506) (lf 1990891) (lf 1990891)) (lf 3539287)) (node (node (lf 57727112241161) (lf 8855419039062914973748) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 16510099574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788145326) (lf 9003083080138081812562) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 8043618164838932889616))) (node (node (node (lf 7527046286980976582794) (lf 8043681221830785957916) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11363716799950966136852) (lf 9298239993616737894484) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 999917878962176198) (lf 8559928838321111941132) (lf 999917878962176198) (lf 999917878962176198)) (lf 2056315)) (node (node (lf 30238650343447) (lf 9372026940224896368670) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 1157515273717448718) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 1044919782924828694) (lf 16980353237) (lf 16980353237)) (lf 3383707)) (node (node (lf 34636696838159) (lf 9298122878036193493036) (lf 34636696838159) (lf 34636696838159)) (node (lf 117661167575234) (lf 1157560354500165658) (lf 117661167575234) (lf 117661167575234)) (node (lf 65977744687144) (lf 8781541981979301953572) (lf 65977744687144) (lf 65977744687144)) (lf 3424633)) (node (node (lf 3892690988) (lf 9372062982216054931510) (lf 3892690988) (lf 3892690988)) (node (lf 8191291231262545068174) (lf 1071967772794011722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846348531) (lf 7895918115857467949080)))) (node (node (node (node (lf 188431) (lf 9372026936926361485336) (lf 188431) (lf 188431)) (node (lf 7449468967) (lf 9298239979323086733370) (lf 7449468967) (lf 7449468967)) (node (lf 50033618231379) (lf 1157562559563251828) (lf 50033618231379) (lf 50033618231379)) (lf 136905641074869)) (node (node (lf 44531361882121) (lf 6420241643651337650206) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544570728470) (lf 88520619204628) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564270233) (lf 8560181039900245147660) (lf 14564270233) (lf 14564270233)) (lf 8389615709)) (node (node (lf 49481915793435) (lf 9371846801737359360040) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228309023) (lf 1157509776561881108) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 16509747222) (lf 17114587343) (lf 17114587343)) (lf 3408159)) (node (node (lf 2953117733) (lf 9298077843139431333934) (lf 2953117733) (lf 2953117733)) (node (lf 120410416455883) (lf 891803996489564198) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389533741) (lf 9003083055948826001446) (lf 8389533741) (lf 8389533741)) (lf 878304192388087836))) (node (node (node (lf 13624369291) (lf 9150296715071022415900) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 9372026963314640552008) (lf 3288702993) (lf 3288702993)) (node (lf 12544200349672429731860) (lf 891797393312530440) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 69277286588502)) (node (node (lf 14161240211) (lf 9371765731446508404766) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 141302814277640) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139083) (lf 108861181181966) (lf 138003542139083) (lf 138003542139083)) (lf 115457138711704186634747998)) (node (node (lf 8043618172539944263826) (lf 8855220876281263800364) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 516153) (lf 108862456250390) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 9224110711864247484442) (lf 1810641) (lf 1810641)) (lf 3506497)) (node (node (lf 1026919682631049348) (lf 9372080992216517935150) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6241755211) (lf 17248600134) (lf 6241755211) (lf 6241755211)) (node (lf 132507192090831) (lf 137453047332946) (lf 132507192090831) (lf 132507192090831)) (lf 5829873768000938803216))) (node (node (node (lf 95117487743109) (lf 8043600157037493141532) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308986037) (lf 9372062994310682837068) (lf 16308986037) (lf 16308986037)) (node (lf 65427317907539) (lf 14093533192) (lf 65427317907539) (lf 65427317907539)) (lf 66528440393817)) (node (node (lf 117108257235077) (lf 8043708244528061857822) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685107355) (lf 945844441829752844) (lf 12685107355) (lf 12685107355)) (node (lf 6241869901) (lf 111060607123476) (lf 6241869901) (lf 6241869901)) (lf 1056889)) (node (node (lf 103914386137229) (lf 7600977387255553949740) (lf 103914386137229) (lf 103914386137229)) (node (lf 1450145) (lf 10335035418) (lf 1450145) (lf 1450145)) (node (lf 16443580645) (lf 7305658340891777351716) (lf 16443580645) (lf 16443580645)) (lf 3408225)) (node (node (lf 89464347826477860678582280) (lf 9298239976024551850036) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912858267791) (lf 945864784204152902) (lf 114912858267791) (lf 114912858267791)) (lf 7584161873) (lf 9150666003643397701648))) (node (node (node (lf 25840603766799) (lf 9298077833243826683932) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443187381) (lf 8855419057754612645974) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568553951430) (lf 891789696731103244) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 69827243499579)) (node (node (lf 47832447049751) (lf 8855211866882985787432) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 17248141326) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 891802890870751254) (lf 6376087639) (lf 6376087639)) (lf 3457297)) (node (node (lf 86441664369572614550765582) (lf 9150666019036560490540) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259986953) (lf 11007172644) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 9076707901557701165092) (lf 136904835899561) (lf 136904835899561)) (lf 3539321)) (node (node (lf 1417261) (lf 9150485882748046737466) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 1071972167417741345) (lf 5436465169) (lf 5436465169)) (lf 2056435) (lf 9297933715856727310360))))))
set_option maxRecDepth 524288 in
private def p26395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3740c280d311ba05c45ba41238dce1b8c52f82b70dca298417c87a70022066c2a0836306ae05dc06180c51102058c01b81230dd61cac13a41238dce1b8c52f82b70dca298417c86e914b6090c0c887ab0db21ce41a38e67001a281c091831911b905de37386e314be123415b86e514c20be43748a5b0812090c0c887a70086066c36c853906c60d4413c872b0dd61bec3838739014a041c1a3807d02ee061c46e49eb8dc61ba452d86e510c229824b5c1a510c3167c4b548098ac21ba437381e70b191f56561801b17611e9e1ab83610dc61ba452d86e514c2167c10a896a8ed7031408988128e8b24942b5858d181118ce38987850e0d18b6377876a880b0d841ab821282f31db43a240d38c66154c31640678dd21b9437189f913ea380437186e913ea1b944fc80671d350346061845680cf1b8c37389f701a2202415e818f01a627ac24486e913ea10143d389c1008601bc03388610faa090c74c86fb0dfa1bfc37586ed0dde1c4c384873d0ec605e408449c18a9625362a083ca8f4f1b8c068880901a627ac0188e910fa9034674e86e313de15042a586e30dca27e437489f501a627ac2ce89ed0796010c1e380390dce27dc2b487a70a8e0d8c1ae859f129a019c036806f0faa218475082bd056e20244e0800d01a2043a74fc6e90dce157c2c540d38dc61ba44fa86e513f2034c74d48bf801e003206cc0390019034e37186e713ee1ba44fa86e513f21e9c2a585470a82167c74f894d1d221f541e383cb072200e4021806d00de159c4308ea113de034c45f86030c0e115c06c89c081a71b8c37389f70f4e151c1b1835d091a202408980d3001922fe37286e313f20bfc27586e913ea102412181910dce27dc36c8363117d3a8637286e313f20bfc27586e913ea102412181910dce27dc36c83630c0a121445fc66b0eea1ddc37586ed0e261bf43b08157014a14c408a817300fa061445f4e0b834a085a0bcc6e50dc627e436c853906c60d4427582ff0a62055c1a38179022a382a74fc6e30dce27dc2a3835d057a38ac4044e998086019c3ea81911d313a7637186e913ea1b944fc87a70a96151c2a0836306ba044c06f80d30b3e1674006894d13da016c1e54e9b8b3a27b274cc40901513a5e2f784789d2b12d45f94e938eea1e0e3c287829d23152c1b1836100ce02d2747c605090a13943358e8d88821d3c3ba4e8b8dce1ba42c6470f8de61c3a744c4eb05fe055a743c67d16f13a1627581589d0702f41764e8182c639fe05e800c9cfb15041b1835702ce02dc0b24e7b8bfe0bac05e826c9cf3154c6f74ded8ac617d46f64e778a96151c1c84e75817e39ce01d800c9ce309cc0d14e6f83fe07e2736c4f3025e0592735c5850ce9213e73582f505e2213a735c84905fa21ca734c36706f1394e29c86e31ca506161a885390309399e09681290019399629886c30f1e1d72731c195060a0ca41b24e618ac206f272fc2450429050601b800c827f0504003813e8bdb1ba420b85ec95b72b6456d83649cbb14e429d83649cb71ba42f64e598e720d1a72bc5dd0b7510c621884330bfa135a723ce47068d39561b3800c9ca70fdc1fd85970ba539462cd855c9c9f17dc32a4e4d8de61da2725c6ed0eed392629887130f0a1d7a21fc4dd09fe120420f8531087e1d7c3a7c7850e9d1d9637887650a61391e39b878f8f221e3a722cd87096236025bfcb8116fe0d92721c2e7054a39062ff826c9c7f162433a4b9397262e541b24e3d832e38ac2a383649c77056413c87151c731de43964e378bee1572086c197021938d636685d28937126c7154e33850e03a2718c2a506c938be27a84569c5b065c24f81109c57065c0884e298d921962398c7910e61389e2ca855c86e70d9c1b946c78db61b1a712c6dd09d60d1c0ac87391c471e143894e218dc2178c1a3876b0eda1cf270fc6dd0dc2169a70ec5630ab9386e05c800c9c331e443a947478f221d1a70bc291037d267e37486e50dc629c42d88a6a92271b946f3899e9223150429c80c1017a1352486c6e90dce244c4868569122138561e6839c9c1f1ba43738e0e84bb00a412e85950dca1b8c2ff868d09420704374836106a217442e983cd04620fac1f8839d17b9384e009800c9c231ba4373856d0ade27ca707c56d0ade2a02706c5951bbb1ba437185d084bb1b94371825d1bba17fc3464e0b830622fa700c59f1299377612e86e50dc638042a98ddc9c03150429c8e0109a60da412e8e098bfe1572703c0e701b303640064e0588b21092701c60b0845380612e86e50dc617f46eecddd0d1d37fe0148bdc9bfb03245974dfb87820e6a6fcc5470a82004c22b40cf8292033a6f9c3bb073537b637386e5051218aa6f5c3cf0739379e37486e51bda379a6eec2d11bba2f4212ec6e50dc6155c2cc825d0d2237ac25081c106a20d84119839b1be6087c5e84df7806a37d6060800c9be737b40fc4df18dce1b8c23986549bdf03041364ded8dd21b942d085a3136d37ae2a0853909a6155c2a88bf9043e07e40ff820504122e1456e80c1002209b40dd829503a2071a6f3c9410b3a24fa12ec2d11bba0b442ac855103fa07ec6f3821d03fe08245878ae7006a00440df825d001937a60a4804e9bcf37746f2c1fb040a2e2a6f1c0350019378623b86549bbf16842d18a8c9bbb087c0fe4ddb8a96151c6ecc3710715) (q (ReplayFast.packedGroup 6 0x17e37186e70dd22a5c4f7881f0022003c39c8603057a123436c836106ba1c0c0fa85670cd61ddc376873b0ee61bdc397855f02ee08dc47b8eb10382017c03380f7063e0a7239cc6e50dc61ba454c86e7152e151c2a0835d06ae1ce211bc6e90dc61ecc4fb89b9001a003c4fb86e30dd21ecc4dc800d002227bc40f86e515321b9c54b85470a820d741ab82370e7126e629c836306a202f40c142379d6e17d46f686030dc61b9c3748a9713de207c15e848d0db214e41b1836106ba0d44001870303ea159c33587750eee1bac37687130e76017c13681830dc61ba44f7881f031e010c3728a99022a0494744889680bf3ac437186e70dd22a5c4f7881f057a063c3728a990db2095c0e48a2113720bd418b8347047608dc3f1805f13051c0e4f786e90dce22043818e769d6f17d46f689ef0dce1b941b0835d0c56157c73b81f511013ad600780b7001918ce44b84eb018a3a4431981069d671cec1a349f786c600d44fb4eb19d6a1b8c37489ef103e1ecc29c836306a22cec7588eb3001a3adc75e80b90dd21b9c37286e313c23b0c2b18ec10c553b0e37286e30dd22a643738a970c0e15041b18357165e031405e8163112d3ade4f78b3b0dc61ba440f8eb11d661ecc75a800d1d7e1b9437186e915321b9c54b89e10c0e207c2a5854706c20d740f7893311023adc760862b0abe0e42760c6e90dc6151c29c835d06a217bc2f982ab08f23a9275fc6e90dc614e41b183511d7b096405e8067030603dc47b4ebb81ee019a75cc35d06ae02e41494eb797622e3c0e98ac29d6b1b8c37489ef103e1b9454c86e7152e151c2a0836106ba0d5c008800f03de220473b858d0abe1ce622b829314f21ce44f04eb38dca1b8c3748a990a8214e41ab8351006a00dc01c8afb04ba0bb426b8b1b144219f45474eb196761b8c37489ef103e1ecc2a585470a720d8c1b0835d06a201f40c388f701f203dc0b58a8500ce3acc758800d002207bc05988810fc60e34040837114d93ac601b8eb116b93ace37486e30a820d8c1ab8259017202f44f08163163e031444b4eb18dd21b8c1b0835100fa087411889b89d5f1ba4371854b1ca6175a756c18f021602a4755c7090ef21bf2754ca7901ca2782753c54b0a8e0d841ae81f3071e2202752ca8501fa019a751c5610b15038637286e30dd22a643738a970c0a181c53c80e113c11c461118bae8de31b9437186e915320bfc275818d0db2150429c831f1d46055c38887190dee1bc438e878b02f61a9c282867709ae2a3a751c31f0dc61b9c3748a9705621b9454c82ff09d61b642a0853902322a3c26b867704ba1a9c14e87811d431e443974e9f912e1f6e02c80570fb6018a724ce4902ad1c363b3870c9d3b2f642308bc89d372f4410f8b9c9d3300f40064e978dd21b8c11785d29d230bfc0ac4e85817610ca4e6cab9177e0dfc5e6491f8dd21b8c48f85691399247e37486e3123e28fa71dcdfd0eb9380638487790ec11bbe37786fe9bfb1e4438e4a5f821618cc0ac4a5b852a1912527c6e70dc617bc32a8459084127de01b8184806700cc50385470a960e340318ab9177e2f341bf89f6940f151c2a5838d1d3d27de37486e50dc629142ce8a3e806700cc2af89f691bb006459d48618dd21b94371886111ba2a624fbc6e70dca17d4145862a93eb12bc21249ef86c20d441ab835d1c7927b605a87e28067018c1b0835d06ae0d4471e803293d71ba437286e31532101443049cd8ade24ca4d0c563037900ce2a5854707220d9c37386e50a720d841ae803303ea0a442b180d30c560ddc2258e968067152c2a383910dce1b9437188810b3a2a6c5228823127215a4019491f8ad6247a31dc63b150925ae37386e50dc62a6c31d8a88924b1b9437186e915320d841ab821711bb16844c348618dd21b8c43048818dd21b9c2c986e3152e207c4998a3f0ade00ce0198abe90c316743edc5a31305035637386e501ae035406947ab8dd21b9c2a58547071a162a3b5c0f70c762d4a39cc6071bf91c0e2af858c8de71bcc381472d8c0e0314597406380c610144f5427586c20d740fa40638dc61b9453086e914b621846f6827503661e9c37386e314be1ba452d8063124a15ac00887ab0dca298439687390d36303c3b589a10fb6204e2ca8e088fb70d841a88233046a00d40e6825900191dae37386e314be1ba452d8063124a15ac10c876b0b2a301c10f81cb17551dae37187ab1c111d1616881fa8e731b9c13a81b30dd2018c2c6472d84ea06cc37386e314be1ba452d80630e8909d637386e314be1ba452d8063124a15ac3d380110dca29844e681bd0c0e158c2b08c0882ef1b9c37285470a8218ac06985f3089d018e3d380110dc61eac3738a5f0dca29842a3854106c60d5c03186030c0e18144e68a4f034a0374072816308a2048e01b8df481bb152c1b1836100f601e401a80b280c71e9c008804303361b9c3718a5f0dca29842a5854706c60d841ae80dd0fb602cc01a8063110201e427582ff034a273415b812301861daa091c18d1c75018e3d386e30dca29843748a5b00c6218206ec6e30dca29843748a5b12d61ba43718a5b0812090c0c887a70086066c3738a5f0dca298436c854706c60d744e682f9056e048c4098113018609e4395872d0dd61bb437d87390e2a02941a380dd1d0a220206ec07d0dce1b94371836302b6) (ReplayFast.packedGroup 6 0xd5c1ae8e3d103e0af4246854b06c6014405a87e30dca2a640c686d90a8e1814063805f0dd61c1c3ba810b0cd600c42b38391147d08de37186e901be00fc3d9800d08721b8c374836106a20d5c1ae8e3d103e152c1b18051016a1f8c06f8067151e132c04f8a3f006205ee2118abc828f151c29c837508ed027e37386e50a96151c2a08391089e1134073855f0c55019e06f803f0dca1b8c3748a9905fe051c3738a970db2151c29c836306c20d741ab83510942019c29285010a0a13fc53688f7150a061c1f3847708fa02fc2fc863502861c2471e881f1d4e0af42b386690cae1dd412b86eb13c21cac30380c504ed019e25080df007e051c03380bd0285019e25080df007e045406a814700a21ba437187b30a8e14e41b1835d06a202f409e818702f6043c04f881f018a278412b825f00ce03f454286e70dc6152c2a385410a72195c23e83e707960eca0bdc0df007e02f437186e900a21ecc2a58541001a004c1e5823681c300340098216813f014437486e30a8e0d8c1ae810f1596027c40f40df81aa014437486e50dc614e41b18351030623dc06f8a8f0232141456880e1103e03dc033809f018a27840bd8b790b32095c349417b8dca1b8c3748a990cfa095c510409f8dc61b9c3748a97057a12343728a9905fe13ac0c680510db2152c1b1836102aa1c4c37587070ebe042c298809f13d9038637186e906a214e41b1818311ee0464028854b0a8e15041ae80e081bf1b8c37480510a96151c2a0836306ba037c0bd881f01c3043c0708b75079600ca0bdc0df0dc61ba41a8853901aa0d8c0c188f70dca2a643738a970a8e150407c80f7150a019c0bd83a714f2109c26a84790b32194434743a78dce1b9421c8605018e2dd458f828b01a505ee06a86e30dd20d4429c8363030623dc07c86e7152e123406f84a10dca2a6417f84eb031a18cc53c8605018e055438a86ed084a1d4422040df8dc61ba41a8853906c6060c47b8357022e288406f8a7913de207c06384430cee0bb206fc6e30dd20d4429c8363030623dc08b8a210a8e0d74319881f021e1b8c37483510a7203541b1818311ee045c5108633103e05ac07080df02f600f41d38033162505ee0bd86e30dd21ecc00646338dc61ba41a8853901aa0d8c0c188f70dca2a643738a970db2151c2a0848d057a03e407b8a8500ce109c23c84d50c6a19dc319860704ae2782319c2ff09d61a9c749866682f71b8c37483510a7203541b1818311ee045c0bd8a2088871b9437186e915320bfc27586e7152e1b6430284850d4e1e1c3768751088505ee37486e30a8e0d8c1ae82630172019c087817a846f0d5c1b0821101b905ee07b881e81cb152c2a0836106ae00fc10a83c901bb2184031405f8dc61ba42a5836106c6014405a87e30e261b9454c84eb031a150406e805f1d21037637486e30a8e0d8c1ae80c3018e044c40f40d58dc61ba42a5836106c6014405a87e30a822b3402fc04707961e9a028c6e50dc61ba454c86e7152e010c4f7881f031e123415e805113c2037431980dd00be1b8c374823711ee27bc40f818f0f6615041b1835701aa058c08a80371cce1bc40068a210f0204ac18c86f7151e1c74282817a81ab037437286e30dd22a643738a9700a22784303805f0f66039400680d516a11bc637286e30dd22a643738a9700a2278430382f900be1ecc36c80371cce0034510812b151e138433e86a68c77063c27580c51d21039637286e30dd21f6c54c40dd8dd21b8c4f7881f046e23dc07c8a850dca2a6402889e100be3ac43d985470a721c2423c80c1001a00d401b8e9f028e03140748b1f02d62bba028c05f0dc61ba411b88f71d621b9c54b89ef103e0af424680430dca2a643d985470a8214e41b1835701ba0144384876b1bda17d431d800d006a00dc0728163112e13ac17f8a5f018e29e437880f901ee2a140338479084e095c54786911442046474346f18dc61ba41ab80510a820d8c02f87b313de207c75887090ed618ec006803702c6225c01c8603046e23dc02186f100ce095c5988117144118ee06082591d7e18ec033476b80be1b8c374823711ee27bc40f87b30ed6260c00682591d762d424c1c6e30dd208dc47b8035006e2c4c5ba816b16a11dae758870900a2037402f86e30dd208dc47b89ef103e1b9454c87b30dce2a5c2a3854106c60d5c3028a7908a20304006803702c6225c39c8117023228845478257084e019c3b58a848e732dc432e8b768e131b9c37182a7080717ec32b405181ba017c37186e70dd22a5c4f7881f057a12340c780430dca2a643d980c301720a1c39c800d006a039408587070e121bac37687130dfa3a4444b805700a201644c187e300c608fc20180a881cb1ba4371854b06c60d841ae81f5016624cc01787e281bb017c75886e30dce1ba454b89ef103e0af43d9854b0a820d741ab8567101227ac1498eb90186003401b80391d1229e40728405078e0372744c6e50dc61ba454c86e7152e1b642a085390c0a3a3c5ba8bfb083a12c42698a8e93d71b9c37285f50516157c3148eb11012017c37186e90f66152c2a38541089e0304006803913d60f1c03147258eda1c9252fc18f14bd1ce637286e30dd22a6427584e5112e039453c463b8dc61b9c3748a970a8e14e45a984790c751cbe2f986288e071de4384429d8a960d8c1b0808b0165))) (q (ReplayFast.packedGroup 6 0xd440c388fb00fe02044df8a7106e22a2438e80f904be2ac44fc802f0556072449c46ed80661b9437183630a8e15041ae83570526044c38c845713c6208c59780c914f911ae55c86e50dc629141b1854b0a8e0d841ae80b30fce00c4088882288532c4c585865d162d017e02f86e30dca152c1b0836301661f9c0c886ed0186054c1b685470a720d741a88111030e208c47d8031005e291449c846b06e229c4214808115e603dc4fc81c9046111ae37286e30dce2a6c24682bd00660d741a88a8901f214245a881070e0a1e443a9846b0c6a19744b58b4913f22024155405f8dca1b8c3738a9b06c6151c1ae81111046123415e805e8e3b17e438e405f80a21b8c372854b06c20d8c05987e70812090c37680c31d5a1b8c372854b06c20d8c05987e70dda004c02186e50dc61ed42a5854100be0f2c44c804714c11be615d81e08ddb1b9437183630a960d8437680b30fcd1bb637c80110dda2c82395c70903e51bfe2fc8df08ddb1b94371836306ba151c0898823006615043a886ec8df31b8c372836306ba151c0898823006615041ab81670df21bb644c80c70dd9054e0a986e30dca152c37486e70a8e0e3437f8a451d46273237fc54b0dca1b8c2a083cb124a298237ccacb155a027457741538dca1b8c1b1853906a2054c0c388fa82a71b9437187b50dfe003c0a980391c35054e37f80c30dca1b8c37c8899008601442a5836106c602cc3f3840904861ba42a0853907ee29c40408153160e045408c81171526289426b8b03079e1a2c2e88b0e8dff1b9437186f91132152c1b0836301661f9c37186e506c60d742a38113104600cc2a58541071a115c5228a7d0062031c55646f98dca1b8c3da872b0df2003403580690dfd1cae37286e30e5629142a5836106c602cc3f380b900661b9437183630a8e150429c835d06ae044c0b18823017e04ac018845108ee2a4c55e8a7d083e2a2237cc6e30dca014402b80590df2261a3a8c6e50dc61ed41b1854106ae030c0b1873b806e39fa02fc3630a820d5c73e805f02c91c6601986e50dc61b9c54d85470a820d741ab829308ae278c3048a7c8e2b2bdc37286e3080a08144c347018bf61952376c45714f910a637286e314e201444df85b30dca1b8c53886e9137e175c0418b0e81bb1d9c380409f8486102405240338e32152c2a3838d08521c6437286e30dce2a6c301836306ba00cc2a3811310460af438a85670db2123433587770ef21cec3b0818f0dda01441b080dd1d1600440bb81ef0bea1c24314809f0ea2097c4fc8257039228944df823d062e0d1c17982f1113201a44c3475180a21b9437186d906e2109c5388a9307fa140429884e309be22640358a6088531c6437286e30dce2a6c301836306ba00cc2a3811310460af438a85670db2123433587770ef21d840c786ed0f6a01442a083570ea203743b5837114e20ff42fa8629089e109c2148a93001a140401b853102c6138c44c476b8ea2037437186e50066151c37687b50dce152c2a085391cd217d4314855d089e03040068437007200dc01a84d70b2a0fe23a8c7190e57151c2a5838c8e3b1b9c37186548e331b9c38a86ed0dd2162a38ac6e30dca00cc3738a9b00a20d8c2a5854706ba044c1c88823148a15a438a46ff8dfe261a389c3630a8e0d74389471596562afc0808b488e27044c41146ff8dca1b8c02886f98b422982376c55f0dca1b8c3738a9b00a2152c2a38bcd0ad20e44522403380661b94371854b0a8e1bb41c789cd14891bb60198a068bdf17bc19ec55f0ab9054e0c880810a1a029437c86ff0f221db438e871702fa0cf40a9403381ba1bb401c80328e0f08145c446f78ac6385a019c0330de3152c2a083c68ddb0d9c06e86eb801e386a319c20516b1110e01b8eb484bf1b94371896b04be2a221d3c0b71c2509de3b3871884bf03f45a942378bea157206dc0db112221d408e884281b7036c4698119143508465b985dd16e103961b3855c81bb0d5c1b08ded0422270406e40e18dca1b8c2f8869081bf04745bc40db8236045c47840d585b607ea02fc0e50019014602f854b00a2253202fc6e30dd2152c1b0836300a202d43f180df0a820d5c02f889702ca39f40b387b300662b0c574809d1626035401d8933005e207c06d800c81bf0d5c028854106c61b8c374805f112e059c3728a990dce2a5c30286071d51035637186e90a960d841b18051016a1f8c06e83570a82017c44b816700661b9454c86e7152e037c4f0860715862ba404e8b130a8201441ab83630dc61ba402f889702ca00ec0b38e7d0f660d84070405f80a21b9437186e915321b9c54b854b06c60d841ae835706a2035405a8e3d0fc6207c02f8063008e2aa4080802f159624cc0198ae90c0e278443080df86c20d5c705405f8a82017c028854b0791019e5b683c115a1017e06f86e90dc6019c54784cf1222017a0bdc21501b9017e37486e301be017c53c836106a20d5c1ae8e3d00ce2a3c265803f0f661b9c2a38541046e154c0bd88810b1600340fa8013089d05ee37486e301be017c0338a8f099605ec37486e301be045402f8a79046e1b9c54b836106a20d5c1ae80d51c7a207c15e848d00ce2a3c26586e515320bfc275818d0db2151c29c810102aa1c4c37587751cee159c33586690c0e18d44f0847904b63a9202fc6e30dce1ba454b836106a2) (q (ReplayFast.packedGroup 6 0x634748475f8dce39aa3a1c6e71c7d19ae36f866a8cd31b7c3344157831a055a0aac18d02a905660c681588d871b6c36146c58db61b1235fc6db0d7d1b0636d86c08147064405146678dbe199a054c191015102960c880a48217063c0854107831e041a084c18f02111a9e36e86a68e371d0c38d475b8ece1d6a3a5c7670e951c863b387208e931db43a447558ef21d52399c7850e6500ae3c8802a8a631da4298475d8ec614c239fc7610a611cf63af85308deb1d7429843478e7e0d1a0bfc73d068d00ae37a802a82fb062c0be40a78322029a071c18b02fd01a603480e28a2b1b8c28a40f386d603ca02fc19700bd28de1818e5e8def004c37b409f8322027a51ac36b1d0928be0ca8e6c933f1ddc4cf40b5833202d2059c1990165058e0ca8162816306640584161832a05820b2c19502c90ed61b483b4830f064c0c341838326060a2f5c6e90bd517a637485e88bcf1ba42f3443386d610ca217c36b085d0dde1b3837686eb0d9c1ba443586d610d221bc36b086d0ec61b483b087730da41dc410f832e043a1d9c36907650ede1b483b68d6b1b9435a46758dce19d236bc6e30dad19ce37386728ce31b9c338466f8dce19ba36ac6e30da91b4e37186d28da31b8c36846cf8dc61b3a359c6e50d651ac637286b084bf065c12f47238ef21c8a516c6990d2928ae2ed83cd0ba91d061a385311c9a1d02512c46519f5288e32284250d6e12845054a21840a07e250dc1c3033d1cde39b8346941b0d1c3a187409417165434986990b4e281e2ed85d286f30d9c1f88378838b08140fc81c5033d28160ea89ff840a067a4fec4af073927e600f8b1a8e531e4439449ef958e005c58d49ed804e008c57949e18dce1b8c2a3853913c127ae34684a1073927a658b846715e5279e34d8c0893c7189c703845693c317ec6f048af915e22024dfc54b0a8e0e2a4d5c6e70dca290433c8a3a934f0d8c2a583610165268e2b5891c9333197432148918dd222444cc856f0ad628aa4ccc6e90dce29a42b68a2c915f22bc43a499589960ee24c3c6e50dc6132434648af8c7a22ba496c4cf04b9241e4838c1491f71b9c47d48918dd21b9c448490d899e1a32482c6e7125a2432481c35706a2097417649018ad6303a47dc8fb120624142b4890092331ba437289a50b3e26a2388c21d0e2121d637388751231260e10281fa920f2f942308c0090eb1b9c4838e0f10e924664838a370ad624624b5c96b1d2a2dba4b5c4b3095e2db24afc5410a72135c05f84d0929b2edc0128b56927f1ba43728051151a19ec50a493d89421092309c6e90dc6184a340c6b90d0124e62ce8062926f12d41ce493389661092497c6e90dce28e4545856f125d23ee37486e711f524b62b589fe924f3a744938bea925729bc4d385b114d124a610181fa924f2f842328b42920f1ba44834925889e18a248fc21903f924561e682190bad242e44086e90dce218433d890d143a15bc4fe48618dd21b9c372886092132f8c0138b48920f24ac7078a3491031b9c3718051123e22042b68a4291e323c45f749038ad615b44cc48fb936a240c2b7899691ef009c59b48f1804e2d5a472c5b103f923863bb86e90dc6282c2d88a0c915f1ba437388af1c22279c2b589e8915f1ba43738909121615a44834899931e19ec4db48978cf20e72448c927125215a448a48818dce1b8c48f893690eb15a44964861952a24c42b78a3c909319fc33e803290870b6c0fe48238d36197451147cf927e16bc49e476b929e212402387ce8e3b082456a41858dc625c42a583930a820f24374895f12da24f42d887b2810b0d8403e8351046a0e4c2a0853906ae0bb426b871d010a262c50482230ed502161c985410a72135c1b1807d030a0f543b588cb010a263238ec3930a8214e426b836300fa061437286e30ea6088c1ea871d135626a44d1867b01bd207e33c89568fcf280c2cf8a048fc70eec1cc47db9bfe2e923dac20915cd1ece1e08ae68f4f254c33d897a8f0f0f0457647778b6a16cc028476b96e612d460c475396e60b6c60c47518102020c458471d8dd21b8c47288e10b6222ba38cca5514a6167c4b1471580c61ba43728a470e2716bc4af859f149101564fb86e90dca26944708a6b00fe1f7402a8053148e168c4b64613932a28bc2d88a2a861f063406382b90215059e30986210ab9038e071830f02cd145628a86d68e0b0dac0a284370a3a061a376c41309de153a2f1c6e10bc511ae37282cb0c3619c20b3c19502cd03ce2fd80c1086d03b6079800301d9097e161805e82f714c471d817e82a7004c73041138be60dac05d844b0869044615e848d0a623804083405f892a043a019c1130066044402f80350dca1b8c3da8e1a80671b94371811100be00d43da8153113200cc006415386ae1b8c372854106c6044402f80350f6a3a02088c011001e1bb2019c0330dca1b8c2a3854108ae29f408880c70e25044e1b08357138205ea088c0330dca1b8c3738a9b06c6151c1ae8b2f0226208c0888a7d0c12278c12c89b913f22c7407b88fa822300cc2a385410182114202fc11100be1c52088c3630a8e0d7408886e30dca152c1b0836301661f9c02f85470a720d741a8882302a62ae4017893903de1c240c3847911f6097c03f89f9039226fa0a9c6e50dc6208c37186e50a960d841b1815308d602cc3f3853906ba) (ReplayFast.packedGroup 6 0xf4c1ce44e98bba0e142748201040e07761df81dc89d3088435e85b8870b17740fd81f90b4e16a418b821b09d20bd40eec3bd0e821d7433281790ae215cc0ee838498230f3c1b74a1b873216cc2d44239943608e2390c721068d286e0128a1a9493176424886cb08f1286e67e820503f607e41688a49043228fc35b8a1b0c89292610281f9043a11842328d1308b239a41f8801b18591d261eb87490eb91cce1ca8424847330446ae82050eda07ec0fc8e1f05a2086451f86b70c8a18fc1588295062e19dc0d1819f05de08e416e8a490e6535162c7858b059e33c624986708e671ccc72c4cb9802e3142608c46108b6117c6c48459159f39a41e68d5d040a0e741cc81fb03f2387c0d1819f09460ef45cb82ef062e08e41598740952712c46a0431d863a09b22f0c20907821784250839a851b08140d140e1822a19dc0708dc30cba0a3410386430c7e0a5419086c5039e1e4c10c873305ba07f2146c1f90b520a3410c85691526073a070c1150cee158c0704a2d9b4e10941ca836f06fe318a37bc4611b4d17860fd85ab05a228b22efc2e30eda35441be8399079a0dd4734841d0c6a107e24883910a6e11e21bec3670782344464942e388ca346a146c5e11c3e07e40fd85a90b56086418b85df05ea072c0e885770cba198c3328c110e81038607081ff051206fa070c5e103f207ec10c81cf052a16ac17a852880eb0ba41be859516b6107c3b68b6f043208b411781f903fa08241688d4519e2197417180751ab2008c65c407583fe158c52286f70012001414681bf03760a3c0e880750736128407086a906ca058c0cc8071159d0b8e2ca8cf10cba2dbc117822d16b60b8c6a34cf18c8633c414a81d10399351e6d4802319910b8e0ff85950ac62914004800500160a340df81bb051e074403a839b094203840a1819505c501d60ff83bb0b422b6c2ba8075139a06641b24d458b2a2dbc10c81f90eda295466d865d1aa629545ad8bd317aa34da6a1c4b11a91107e20f8a5b88ca118468942e385c6296a20fc46508b229541bb8e6906f60f341ce8399083e289468e4d3586620d92174c2e91a6a00646374b8d88721082503c2e104d50ba61be8a071656281c2ca8b6f045e36940118cc485c70b8c1744a5b8be2165434b86950d9a1aac1b2428d851a07944d04a07940e2e341e68e6908b22b8a503cd43140e082452d4d4388ca346269bce7b14da0a84152828106c90ba61748364940f0d9c5038d1180221cea571c76d1a9d281e5728ae3140d2e361ce8b7d8962353a3bac7750f061a9a5adc22916a3078c0e54b4384de06da503c5950bfe39ec53682a1054a157414081ad06ca08a40e5437d86fa281a511c20516a1281e58f8d6c8ed3281c31f437d96862c7c2ca8b5b171a288c100820716de086411781fd0ed20a5418a81cd03a233c43328663040e080421286df094e128c6b28b7d19761d041e8837d06dd33c631f85730d6e176c2d08bb794c217423b4c2d10c8a190c18d865d084a129c3b44b6f839e072c14a86450d6e17642e9840f16dd288e5ad8a22971b2d0c5ad876d163e165452d8bb7043207f45c68d3899b7190c14a81cd03a215dc2b9837b0b422f865308374971b081c100876d0cee2ab4294c6450c861b6c18d866505ba1cc439987370f2614a436247698cee191432187690db61b1433285f10f362e345064bb7839e072c14a86450d6e17642e983dd16df094c72d4a5b83f607e4168821914b52d6e2328b1f19f9296e51f81cf0d6e296a5a9c641140f15cc35b8a0696a3076c0cf4a2383f607e4168821914460a540e74b43963e35aa595c46108ca349258fc20514bd2c763b68a85873a1164542477983460b443bc4b07845e072a57bc3f106e928ae0fc83990b5208645154aef887a1082574c1cf15ab08640fc4ac386f629f61e683748d5317c4354869494bf067c0fc81d10432072a52ac59506ce2912156ca5f055a29546c88a7d0eda350253ec46114fa36222f0c5e1040216a253ec4590b2a0d9c52283771cd20dec1e6839d073212c420f8a251a8d295608a8a7d1586295453682950512190c32e8d9e95971d943cc4ac394fa2af62ca8a3895630dec1ba4a398bfe28e2556c2951cf52a6e16887689533362454bc0271a112a4e14a864295170a245364a898c7e15c435b85db0ba12a161e68e6894fb11946844a79887a1842538c209078216aa512c65d0c1a16742b842ad855a358c5128d3709621db41ce845908c20f347348d5e944b17fc2ca82eb1cf60a54512876894df39a4530c3cd0731297e1568d6114c229b46a18a5f0ed929b62ff82eb017a09aa530c289050e367466d843d0842297e2328d10948b17c470e4a43806e02dc0ad814294770f041cc4a3985d639ec18ec2950ed10ab633b820514760a540fc81fb1c3e28e43b68a431492068c18e82ad1489295673d8d44949339ec5ad4a4585de0b74398873703b2067a521ce7b1a8528e623084651a16116451c4a3b840a07e40fd821905a228ec3b68a231a8a17fc05e8784947f165450585d90942385251dc46108ca342c2328459040a07ec51cc1a305a209bc2ff826b017a39a46788995879a1e46258839c8f0b068c3bcc26f04d51db625884248ed3191421286b709421a5a382c0bf0e0904460c7811088630dac2184767831a38923b1c03f13290c3e243830e8ec3)))) (q (q (ReplayFast.packedGroup 6 0x389471d80111456309a71dc1bd037609ec18485ff1cbe0d942ae85430a9a06540cc8009078e01ca6f9c20903f131d66ff8d9a949306742b08e251491309e63a8017184d281e2ff8281140d01d603a82ac8e8b093c2f444a385121d12171c19d0432128c6eb82e3152f00a454b4b99955a1912171c2e3094608645128a48957b350c1ce4a49833a375c6cd44a385c6128c516cb991b451d2635284e10e81128e3a484a31b4e11843b68d5089471d2410c8abd149203860ce82e9145a0e641cd83cd094e128c07080010022369c0118cc7012a026c0268c92957b1d2437b4a49855a00a40128d268e9301d4156821d14921d243b680291a911d26230845b08be3524258839b073a0efc1de8bb9177a1d22524ca5b157928960128d1285c728941718db9033a08646f9821d0c6a29246614df39bae3632171c19d043228946eb8dff1b220874171437d881e0dd2171c63505c61db41be8399079a0dd47348389198e37cc6a8437d8eda0df46a84dff833a15847124cb786ce0f341f8839d1bfe12c465b4e2586ce204a6ebc1e7039528966eb8a251b71386e72386c4944b086431a8e1b038229245124e1b833a29542ca8d8d1b6e2d4c6dd4dd79bae177a3a2c1bf04d607fc3a245df8bbe06726ebc075055a087410c8dd71c363544171876c9c3b0a241344e1b8c6a292465b8b1d89622c726ebc21d0432067431a8e1b198e00ec1be8399079a0dd473480990922375a70dc367033a18d452a8a49145637fa524c59507e20dd45248e689bff31cc6648443196a36546594df3807602646ebc51d08f1375612985ec9b37314c685c0191a1536661e08c89197a365e0088de29b2b1194577404d841201326bac37b08b20dda558c3990b4216ea0cec19d1c1d28161b685dd0aea15cc1bd848906ea13a41e686bb0b6d16d61e685b51cd2116432247858cc62ac42b84239940a34220cec785033a08140fc821f0472297c6c6419d833a383a6aeccfd003e32ea03dc01919f901de03d800100ed356634a868f066a1452676c1c90b25334618686b498df0b143384c5987ba0e1c1ba419d963e0672628c3cd07ba0dc41ce83910942125c2174c2f818209aa5ffcd75003a312a5d3ce6906ee0f341bd83990b4215c25ccc0271a2d2d4e32e8a898396073c0e8829516a529be35b82950c8128fe2508df29457165410483c11455067651f819d087510fe2fe8387071210fc055843508e2111c2a74a3f833a3572224c0bb089210d22edc65d1511067611c819d0bb61e1610281fb01820b442fe87848d5317f41b58e268bb707146ca801d18ad130e14a826c887f12f4261854e87db0304219419d87da10fc11c85db033a07146c8419d833a1aa2502c01918a106762fe820503f607e41688219140a28fc35b8645052a070c0ce826f04cd2816168847108da17f42ca8a0506ea0f745cc8b9d0a9e12f434a84f71417030421a4a058bfa16541b383710baa15e42ae46a9840a36346ac8c5e8bb7176c35482051ab2281463746a99b36288c62c45db87da10fc3548375092216546ee820503f607e416882190baa17642ed85ed082e1b2c1af854f141617f425e8dff0d29282e248863508f11aa61f883dd0a32165410281fb03f20b4410c8a0b08da28fc35b86450c7e1aa410e829b19691aa66c7865d0d51282e10281f9047228921f6c205047239a41bb840d07da0ddc73483cd087e0e742508a0b1b3217f470b4a0b879a0e74250820503f208640fd82d106ce165450586b70c7e29bc2fe80ab085e1a5405d849702ce13dc22b4a6f87e20b4411c8c2f0cba334410e8d96887f081411c8459087e39a41bb840d07db0e2453781fb03f20b441f64a6f9b22356463143ed8b2a0fb41f88a250bfa29bc5cc8b9d0a9e12f421784f70d2929be10e8d5918591aa66c98b99173a153c25e86a8944b363410e8cc2887f116453784591cd20ddc1e6839d09420dec1de82051c3e116411c8dd71ce22e9c21f85fd085e10dc05d8439144a33b221fcdd517fe10fa5d3c60306f60d9c2ca83f1174e17f42b2855c974f081473883bd03f208e45d3821d140a33425d3cd97174e10fe21f8a249baf0f341ce84a1040a07ec16881f9047230bc6eb8d991c2f030421b4d99847236645028dd49baf17f42f88dd6985f0f341ce84a106ce08142ca83f11c36356410e8c2f0be21a5470b8cc29c37364c2f886951b1a385e0b3842e815717f421b4071815601c270ac1eb0395384e2ca8ace847308e47074e119862359266dc36d1c021af466d866309d1383e67e8cff80323112623ccff0032311a705c65d19b538060fc81fb04320b440e782950c8a1adc2da85b11c020e72618c027003a30c2700c4a10d2237fe34c85a68aeb17742ba4df18452367e0f481ca9b3b006468d4d6b802e32d266ccd53087a33520aec13d032a05742a74acf8be20cf2138c65b0b1908e658f8271047210ee00d8c448473081413881f9043e356411c8c6284e3357411c82051b2207e450d8a99040a07e45cb83c119120ef41df81fb05a2086c1108e1f0d7a2b3c3b68d4104e2336449e8a4284e310840d1843b04e20bbc3a04acf8d7a116422d8ace9ac717742dc839b03fa169435b84a105a21a6434846938b4a16e434c86b70d231a4c2ab86909ac3087c0fc85a10e6616ea6afc63d0b7135660e9819e9a8f088c0fc46bd894e) (q (ReplayFast.packedGroup 6 0x7fc0ce81bb037e07440e3829509860e6c6b184b107fa3902261c21f03f216846af8d608973087c0fc8ab1079a39a422c8ae3084a0e546b1445b89720f3c6a086bd09621db41cd845b172e2e6c2748d8e89732a4c1ce400580ea067425c8003000a00442ef821d0c1a0f3c26144b980ea08740ce84b9043e07e40ff8ab1079e184465f803b0c7e155473f461180ea087c0fc8ab1079a07f416881ff033a184431fc1bb03a22ab40e346118aa2154c734837508b21244308893d0d2d184631a85e18a3611e225cca9900ea08740ce836d06ce18342f084b903fe08240dd828f83a20a3c73f45e1833a15442a985e106ce3444644460d873202f46cc45df843e006c0fc82091849130e10e8d99073212e41048c8889731af40fc8e1f14360e545cb8d8f094f109422d84e88947147c1fa442f96922d1c1b242e985d2343c00c8c5687fb02e41448cf719ae36546ad428f822a00dc01d828f0bba15cc545865d18f10f7635387831cb10e162328420852f17742b886370b6d0a3e63b803b1909095622d8384847b01d435e838508b6380210ec3d50446038655881f880eb067412a8013002208742b380e100ea107433b8c9319ca08241e08de9047909ee0f381cc809f0824027425581c20a5c10e80e104aa067211ec20907820e641cd850103f216ac2d484e1047a0ff425c85e30c5a1d6212ac5611b22079c40481bb051e06f210ec0e100ea10740ce8677043a00440098ce5192608241e08a71009e07e40fd839907360bd42758149062e14041ee421d81c201d41b5819d04f607f40fd821904122f3c5e88c93018209540068d91006a0874663427b84f6038403a85fd033a0b4406084a3185e09b46e1826f052a1974321861108b210e421943dd85ba12e43ad873484f703846e042558396073c0f281e30182281c71840e180ea17f41b5819d0b2a03842b0855c81c3165403a819d04aa03840fe82d10bfa0dac2ae81b5185d038612a807501c207f41ee819d0b2a07e40fe82d104f628ac1b58a4506d63254060800d006a0084664427b83fe197413d84a1073616842d18573094e2da213dc65d04f50f760ce836b0b2a17f42ae8a4505a203045038e79185e0afc26186e30d9a0f7432e8d9317a62d6c1b2427b8bfa1a5c34a86b70d3218fc3068459087210ba116c4cd017e02aa070c0e100ea28ac0108a4281c301d40ce859504aa363c5ad81fd04f608b436680e10bb2103c72d427b979a2f2c2fe82d10182281c617827b06c9095603a819d0e9628ac2ef82550022006c61243dd818217f435b86410c7e0a5422c8def0d1202aa12ac36b0bbe08745158a790182003412a83dd006a00a464543dd805232fa12ac19d06d616542fe855d148a177c10e821904aa332432e83dd05a207ec5d384590ed2070c32142558b2a0fc42ec85d506ea1b2c36681830bda095404b45df945608642ca85fd06d606742ef80111912072c0d7855c8bbf06741b580c1001a281c2ef8a2b0432165437b8a4916b6072c54481e51c86197456d803519912926644803519791bde0ce85df0432165401186f714922d4c6d446f78b2a17f437b8cb887bb0f745378e7894f315dc0918c729493008c6c444a38ac60304251474b80ea1d2c0ce8a2b149200446484a49843a28ac521c36b192237dc662474b80ea06742fe859504320dac2ae8d8f03962dbc0d68459018230bc05584a10d120e741e685d88def072c5b786f708b231441bb46f78baa37541ba43dd8b2a17f42ec85d30d2e1a3c1ee84bd1cb60d4c35a412386d6048a2efc59506d629122bbc36b1ce90276184824506c901d604e80751b71027603a809d05d3006c0128c3685c70dd42488478813b165403a819d07260b8c2b08d8d1be2079c4048dd7045e08b471d8011191e317c66183c1013a0132171c07505c606740fc8d8d145a29546db82e91b75130e34b868f09e23342174ce0b0cba11645d342ad95c22b7c1b240e18b2a08b471a407585c601d40708297804a346a070c19d01c20a5c0088df319250a5e14b81e71b210a5e2b08c26851f0c245e78d911bae073412282bf1a6903860ce82ad0bbe07e40fe81ff0412369c14b80e10022324a070c2e9033a06ec0df81d101c2370c631865d06fe15da070c19d00460a3c663819d03c607942ef86f70eda2f3c5e88d5106ca08ac070429785a2067437b8553052e0a540e681ad04cd0c7632e8576852f154c2a88a9a80eb0a5c0148074853717c4312869480eb0a5c1718075033a07f416884610ac216542ff855d00160c7214bca49052e37fc51242998022322a14bca4905c6067433b84c3053607e40fe8a2b03fe080410382d10a520e6c25084b10c1e07440e3829505320a5c16e87311cf62d9a307cda5191636a46a480110cba290c0db8cdd04de29e2294c1ff0b4616846d28c8b1b52004432e85730c1e129e0e88b4285370b8c52484c303f207f401082070b2a0a6c1cc839b079a128425384b11cd211642ff82d10cee1a5c34a86b70d3219142d2829907fa0b741eb874b0e690a6e1038201145616542d08cb71cd20dd422c837b0eda19dc63a85290ae20a6c32e8d1c98eb1db451c8d4e96d3197430744c38b2a06742f88563148a00140058c2703a207f40e382d109852d9e5b38b690e6d309e73781ba949316540ce839300ea15845248c751be2079c404822f045a) (ReplayFast.packedGroup 6 0x5f403484d117b218dc23c8a7e80d3051c2d18a2b00a219e4374854106d602fc0c6812d026225e45ec863714fe184421a8069001906360a3869b1456014433c867b0cee1ba437386e5127e2f6431b8a13085a25b43148bd482fb1df43cc80510cee150429c86350cce0cfc15882b70d8e16b40be84d106d617e4728417d8dd224fc4f8825713ad051e51580510cee0dec37486e70dca1b8c36c85410a722a543d884890e56134454688490a0625ac50f81150b4a169c20084df0fc218d40be8895024a23d40a3870082fb063417d804b1c91051e36c854b0a72062c19387650dea1e646fe86c702fa16b403e83f9028d1f8637486e50a7201443738a950a8e2f6431b847915051cae37286e70dd228ac54a87b106f621842b3872b0fc215742f98bd90cba2f523f0c5570dca1ba451587b10aba159c1bd88610e5619dc2cd89cd0dca1b9c3748a9506f614e41b0835d06a207d46f6837507e217340c389a7085226dc47a807f0fc11cae1b0835d0e5528ae5e08a2b0ad217742cf869b0b3a28c4373854b0a820d841ab8ded04260f1c4b34a318cc6304a515cbc10ad21b9c372854b0a8228ac2d083c714b928b637486e307320e6c1e68849123e175a515c5dd17a2198e33189158dd21b8c0fc89150739286e0d28212940b151c29c85fd0bee11e24decb9d04ba2f6a4dacbb104ba307a49ac6e50dc627aa2b6c37b0dce1b94430856d0ad224d24cec2730341266e55f80191691265e5e4843d1641245e37486e71466245c2b58a3093172fec5f98aef164d261e0e4865692e31adc5ab496d8a8214e421384d092571b9c3728a910cf6285a482c5470a72030423c490386ae0d4474148fb8dd21b8c1b08351046608c41f585d091b717f44c347cf87ce1f3a44cc6e90dc60f942e847cf961e007c5a647859626008c5f3476983962eca3acc70917511d2e2a38541084e113239ac1fd0eee0e72399c6e90dca226237bc003036209aa366c7830e791af601d813b00ba024235bc019158d15662ac86e90dce1b8c4954693804a2eaa332c5af136d198e42481fa8c7f262c37486e30c7e264a320c809072118fe2d7898e8c27303c35c8c0a8c23151c29c860108f1183e04a80970c1b00ec0c145df8446087c57d4085810a2c6a274c6e90dc613a22dbc20314bd075e60386e903962ebc0eb825d1206246c3a989048b6b128416886908b5319745f545598eee1ba437386e3136a16bc4de45298b5e2672274c4c30f9e250a261c7770dd21b8c4b685b112e112e637486e30c261ddc4cb85af1335129e101819e83af2b0460381d7175d07560e581d503b72dec5c48b8b043e23ea0eac1db157e075455a41db83a6076c5d5445b8b9e1b5a1a2c2c50ce50c2e0c8875d0e7e1bbc38180a7068a042a0b0c16102ca0c2c077441f89da135a1fec1eb03990f4e12585e885d3236c08b887e852f125c2478372843b01d40ce821d0022177c11c42718bba16a210ec00500ea067410e827103f2082414b829980360094619429786d60a5a138c21d06d6087c1388a1b04120a5e5248df484e30dac0608d98849317f426680bf0869080632e8572800b01d40ce80050402079c6eb82190ac209240fc81ff04122ac40dd83cf053109260f381cd052a375c10c85610b5a08740fc81ff04122ac40dd83cd00220dd47348c73070e116411386430bd209c211ec0990126092405a420185d201d410081f915620f3c11e828f944a362211ec075040207e455883cd1cd211643b6823d04ab350400d8c3c847b01d40fc8ab103fa0b4425c420180ea087c11c41c784b206da002c1c700ea00146db8bc71786177410085bb1ac60f341e783d309d21e146d1420197862f1c51681dd8432073c0e5829503a216d45028398838f01d40028db7178e2f0c6c685dd043e16e42dd8d630d760f3c27486630ae6075c62f4005800a071c03a81dd04020e641cd83cf1a85080610086bd079e0e546d28bb9177a129a0eec1dd00ea08f455883cd1cd211643b682551ac6353a12acd4f16be2d8c66d423d8432072c0e781d1052a16d41cc85a1073a16dc25886db1a9e2d7c50241dd80ea1af40fc8e1f1436077410083cf072a36945dc82550849080655e839d004e12c467941dd80ea380422c8e6906ee0f341bd839d052e2df20e3c00500ea06740e3845b033a00140e3801100ea18d411e8a6d0356072c10c83fc838f01d410e819d038e107c10481dd15620f3c1478d631656333c05e8a390076156400641dd838e107c1038209040207fc03a821d033a086411081dd07320e6c1e683cf0eee128408a8cbf17762a2c175803b012a34dc128860e83bb07741e7828f951614a20eec5a10d7a16dc36d83bd077e072c0e781d1052a07742308c11004e190c2448d19003a199455b8740838f01d40e3828f03fa2ac416883cd1cd2116425cc7330736128434985af17310a3e0e3820906ce01d410e819d04320a3c0e5445b88b60e641e782990412286c0fc445b80220f0414c8381803a309211ec36d00ea07e470f8a1b0782324456b823c83bb16845de8da51772316c2ba838103b9107e03a8a5b1c010ff655883cd1cd2107c1ba41c780ea380422c84651cd20ddc1e6837b052e3462002c075033a001422d83fd038e00442ef43fd80ea087c0fc8ab1079e08240ce8563097214a46b18da4838f087c0fe82d103f2))) (q (q (ReplayFast.packedGroup 6 0x2282308c5510e021c140eb88db0a8e14e41b0835706a20bb410a86110ca20fac1f28af516062c6c564847d05b627a410489508ca30d5c1a882ed183230543a986508c230d841ab82150aa2236c1a887010e0a0bb437486e50dc61da438488fb0ba61ed430846fb8aa21c0438281d711b6154c2a3853906ae0d441db8007007a10dc17686fb07ca3abc397847c8df714e41a88183169a2dcc587816b0df51c1601f84cb076d0d8e2a585410aa6075c1cf80bf07960e8c2aa83630a720d440c38705027a01ac733470183ae1544374854b0e021cac3b1807d0e5e394a3b4c6e90dc61c2447d85d30ea51d8e0eb87110e561c04321855103ae0fac757872f8e1223ea395c7010a72075c1cf85530a8e11f470b4711969a0fac57940fd919222ec07e87f48e03075c2a888990f9d1bee60c86e50dc61d4c46588d10cf2234a0ebc55111b615541ab83510ec60bb437d853906a215442aa87630306154c1ae80c1185e39e40eb86ff05560dd42a88ddd0aaa152c2a3836106a20e442c081cb046a00f404983b5001a18ce03080b483af154446d85550ec603046ee81d70ea512e60ee82db0c65075e2a58547071a14e41a881830aa237742a5854106c20d5c25c83cb042a0ed401e823509d2075c21644b98aa237742aa836106ba0d5c1a88039076a0034008800f00c20a4c049855f046a273425c46fb8a720d442a885550ec6060c6ee854b0a820d8437d863f046a00f404983b5079601846fa46fb8aa2377446d841d169a306432184030ca3379437386e50ac615846098823180d190e0138be48c7f238431f461192aa255c2ce894e83af15446ee854b0a8e15840d6838b139a12e40eb421b84360f3c5df439394422e0a10dc5ad072608742a5853907ea17742b386030dd21b9c3728a6b14d2181c4e789bf112206b42b240b38dd21b942a5853906c20d5c1a883f9046a15642ee805114d6269444b821b0bbe1f8c52383bd077e0f042d184e9042602cc3ee80a50df6072c3c181a5139e181c17c86a6830b0d841ab8215030a2464104822315cd16d61b08357042a0f543da87d1010624ea201cc150dfe30021bfc6a50e810ac637286e3026212840fd82d110920ac21b7c215006a00446fa421d80d2159c37486e50a96151c2a0821d078e0e2c1b785a10b4628f21b7c6e90dca289c2cf8a2885fb1184210421d8dca051c371821d0cc607ec48a82d109420ac63488bda843b01a42a5853907ea2f442b3854b0a8e07e410c838f0971064631b836e828f2f740138b4480d31ba4371854b0a7201a40c881470b2a174c2e88219079a0fdc74b81db0fb5051e03481470a9614e41fa821d03222f042ac82190dd21b9c37285dd152a358c2d181f8843b01a45f2837f15810646158806980d206445ed41c38dce1b8c201419186f6087437486e30b2a174c1bb84591bba0f3410c81c303b606445f9421d97a2051c1bd85dd14fa395c2b9821903a2072c74d41c38bfa15b40a3837b05fa070c03a8bf88387177453e83771cae15cc22c821903a2190c0e581c3043a2e9217ec5fd0ada1bfc17e85dd182915b61b38e2685fb0d9c2fe86ff028e0dec2b9855d03a2165460a8a7d1cae086410f8768853b1c4458741db8dca1b8c0fe85b50739064637286e303fa16d4212414783b606440be814700d2253425086e50dc61a4414e82fd0dfe0bac12e8b5d09622ea217ec2eb04ba2ecc6f6865d13690a765d282eb04b9076e0be837b06ea01a42b481910ace0d841ae81f10ade1ba41ab821311fe07740be837b06a20a74119820503b50a7637486e306c20d441f885950462174a0eec36106ba0d5c1a88205172506460be856900a2051c28184890ade01a41bd85670dd21b642a5853906c20d741ab837503ba07d4109856d039623fc27082fd053a10b43e680430322101c11f873d0a621d943c186f30f321a9c052865d00fa1afc2d683f883bb051c250806903ba086437286e317b61a4416881fc83bb05f41bd8375079a0ddc22c80690a9614e41b083510396073c32883f903ba184400081ab0022004c05a8177012237e40c18249131623741cc83c11551194603486e90dc6174c2ca8bda8c2305f40e7837b06ea0f341bb8367028e128403486e50dc60fc40ee86910e1217361b08357120a095c00681bf0b5300d410a41dd86ce1b645fe8aa50b3630642ae80e10ca20774611442d840a0824569442b8a820d5c01a803b02c902362a585390b9a02341fc42b180d22fbc1bf8ac6831b16a45f3417d8ace27320a3c37b0ace2f041ce83cd06ea2732098c1f9073a24543bb8bd080d31ba437386e50a96150429c8677145601440a386790d3601a409883c714a613440be839b0e5e2fea0bec6e90a9615041e3853914a6134402886e70dc610ac4b6865502fa2942098c6e90dce152c2a083c714ad01a60a3869b14561ba437385a300d225fc1b08357042637b45ea4069828e28ac02886790cee150429c835706a201a408a84d705da24fa034ca2b028e0144034850b00a2225c5e04069828e2d94550848908021a7c36c873d00d2388c33b8a2b00a2051c33c869f0d4204c434d85410a72134402886e90dce1b943718bc117aa0f042f9862902ae25b432a888902fb18dc5ec41318dd2222c0ab83c1178101a60a3869f09121b6420087650d3628ac02886790cee1ba42a385410a72) (ReplayFast.packedGroup 6 0x6d60378bd081bf159c37486e50a96151c1c589cd147901be0378065179101be06f8551036a17740ea85a5077601bc1d1856305590e8e2a880df03aa06d42ee85a5077601bc03283a3055b10b401c83b709420ab21d1c6e50dce1ba454a85470a82113453b8bd50c12265c14389de80df01bc0da85dd042201420eac06f036a177402886b901be1a6c0ea8c1b0ac608861028b9083ab17740288679055906d603780df036a157c2b081d50d3608145c741d580de00cc35c8bd900ca27840da85530dc61b9c32a85510e12075411088fb06c700cc37486e50cca26a2110c5610dd21b9c1b0835d06e207bc2c941d5933e0f9c2ef41b580de0d841ae835706a206d430181210d72302c3848693085d06d606f8c090ac61c1a06fc0df036a01bc06f80330d36075206fc0651792037c110806f055a19e42d542ad8aa61b8c3738e050ca9088603785530dc61b9c06f865508b215441dd893d0cee1b941b0835706a20edc01f803905da08543d38849103d037e03780df03ae084635c8bd8840f302c2ee85a683af01442ce803281bf037c35c80330d3606d40eac55f17a906d602885dd1799048602880330bba279a06fc271181616ac2af869b183501be37186e50aa61544037868d17b501be03780de823f177432e8a7481bf037c25080650aa6154437286e30a8214e426a868f125a047c5d482d100ca15541b0835d06ae0d440fe81fb0432088c104820516120ab45c3803d0022073c131800c823f0b445ec811f0ac610940fd8465040a2cca08fc2d10b5a06d408f8b7104222dd439c82010ae207441bd86e50dce1ba454a84251c0611644ee8257115d047e21281fd084607ec090811f08ca117c111822109ce081c10480e30e3e388c0ac843d17a906d62b081fb02d308145c0406f81be1284032806f180a308c212846516ad037e25080650aa61b9c371865508b2037c2128c0481bf1b9c37185530caa01942a885470a720d44496806f08ee060c38488fb166e007c57d83e7011f00f404c406f8aa6154437286e3121901ae232842480cb15442a58541011e05a4032803f099602fc382813d06c60f2c035857680cb06d403280df11ca154446d806501be0754478835106ae0bb4047816903ae1b8c1b080330b3a167c34d806312b20e7c109821500de158c06d8b7483ab037c2a888db036a075c37f83e70c22088c0fe40df8aa2236c1a8835705da023c0da85ad03ae154c37286e306c20d746178e7901be1bfc1f382ab046a18440e58223035a084c25c8943128219ec5ab816b16f1037e2a9855111b60d441ab82ed185e09bc0da80650bba23c416d8b710ac212e40d18b5880cb023c0b481b503ae154446d835706a2019417680df073e07541d183fb05b62cc40138b6a87f705a4032855111b623c41d1c55111b60d441ab82ed00a206d42d681d706c21bfc1f382350c22088c39989ee83ab014437486e70dca152c2a3836106ae287c50e8a030b46255410981a90ac615840d989c50c0e307c60486b91216306c37f838a81bf05a403280df0182075206fc55111b60d441ab816900ca0bb402881b50b5a075c37483610dfe0f9c11a861104461ccc4c780df135d07562a984350aa2236c1a8835705da06d42d681d70aaa152c2a385410a720fec01e89e3185d01960eb85510aa6152c2a385410a7200fc26580bf0e0a04f41b1843707ce11f438483cb11f60194048408f836a16b40eb85530aa21ba42a585470a8214e41b0835d06a2189c1d186430ca2061c0c1808f07ce132c05f87050aee10d44e0800f00220e3422b855f03ea27340ea891a8ca3075c2a888db0dd21b9447a865109960d8c47583e70cf223c2328c6e90dca23d41ab835105da2de433d88cc8c870e8c31381b50b5a154446d86e506c20d5c2d885dd0c8619445bc82110abe15845ba821316b21a6c10288a88ca30e8c0da85b10bba190c0eb85510aa61b942a585470a8214e401f84cb017e1c1409e8363086e0f9c23e8709079623ec03788b50b3e227a321c1b50b5a075c2aa85530aa2152c2a385410a720d841ae8351030e060c04783e7099602fc3828577086a2704221806d0022115c1c6855f171207d410281d511f90e8e31381b50b5a075c2aa85530dc6152c2a385410a720d4402880330b3a167c031839f0746190c0c3818307ce02fc2bb84351382110c0368457071a157c4e6895c8c870144019859d00c6167c371836106ae22ac109821500de158410880bf0279189e2a888db0aa61b8c29c836106ae0d4408a818305da190c02880330b3e189c45546438aa2236c1a88357022a0bb429c8183036a1ba437286430ca223d4466867b11e119462d8884311e1190e2a888db06a20d5c08a82ed0a72060c0da85ad03ae0d8437f83e7046a184411188ad05b627ba1b1c55106c61c12308cb1b162e1ae402880330bba1a6c585855f162506d60eb86110e2206d41f383eb0c85189e10981b3185d184603e81b5836a075c37d83ad0aa21c043828555018200342a0836106ae003c00889a702c6084c03b41b583ae1bec1d685510e021c1446d85550aa6151c29c835d06ae0d4430882ed0ca20f943958769018230bc23e84331c0e003431381b505251cae1b083570a9601f4058854102ca007c1b08357042a2b34104876a8ca30d841ab821506a20bb429c8183169a2dcc3da816b0ea6)) (q (ReplayFast.packedGroup 6 0x1e2c35386050c0e086c24480b501be1f4c0bc8945008a027a244c21d06ce381a10dc54b0a820f245e086e901be086c4b0445f89d614e41a88183022a006c10e83670086055c13b878b0d4e180c3028607088614e41a88183030e00ec37485470a820d741ab86f11372100400884570526271c2ce89d28803395410e439782022b1a0acc4eb02b10ac62a58541078e018a0eac6e50dc61334175869080c7075c03141b58dd21b940da896312f616744bc41b583fe1ba43728ddf03a9006e37386e900ca06d42c6836106ba006c0f78b1f1701006e0da88091572006c5ce41b5872e2f0437486e50a9615041b08357078e06d406f821500c619e44b48a59073216bc51687b4836b0e5c5e084b5095e06d400882b0836b0d841ae81f513360e5c250806500d21ba43728e77036a26ac33c89a314790e5e5e0821d073a0f3473b8374843b019410e839712110fee47b8ba0872f01943d543838dd21b944d483990b3a269214ec5df05390aee1048aea84eb07444ff41dd80ca17dc2b64141840a2ba203cca19022e223a032c065028201e437185510dd21b942a981dd0d1e2ff42e9821903fa07e416d8209040a2db456e827517090776371855105a21ba403c81af923e174a0a0c5510dc61ba403c85d1079a0e640a085510dc61ba403c85d1079a154c2e98219126a06bc0ee81f8835f0d5c1b081410426154437486e300f217441e686e70dca06bc2af81d7179a2e0444b82051cee26044c2856912b506d61b0835d1cee07d444041af82821b8c2a886e900f217441e6893706ae0d8410981b50aaa1b941ae81d716ca2e045ea889708860814590829304e625220a0c1b5002206bc2a886e30dd201e42e883cd0aa624d45ed81b502821b940eb889705762a342d08662857706d425a84af05632d940918bc8828301942aa85410a72257c0a084d684eb00442aa873a8437167c52542118232228a0eac6e90dca1c620dac0df035f1b8c2a886e9176e01e206fc36106ba0d5c1a883c115b501e62a5854701be01e42c0839080f3019403c8bc0835b152c29c836106a20fe411a84e880f301e42b0835d06ae0d841a88b7f040a0ac20a3c0630dd22594098c5af073101e603c8563028d01e65e6807917a1035e37386e514ba167c4b3407997aa037c0a381ad0a9601942a083c7035e06a42aa86e90dce1b942a3853906c20d741ab83510bba086c1ba83f902f20f040988adb13be2a5401a8609001a01e453b80d708ad05e637486e70dca296452b86071391051e13a80df828e2f4410880330b62037c07081d4828f084406f814706da01942a986e90dce1b94371854b0a822a545358931057606d431a865506e228f443084890cd21dec0bc8383078e29621c1c401070506d637286e90422037c53586e7152a00cc0a381b5072e157c5ec86371506376c4308bcc872f1b9437386e9152a00cc2b28bd90b2618dc1b88a828423037c0a381b517a2154c37486e703aa0fec2b285930422014422f8bd90d720e5c5ed445f8dd21b9c37185470a82195437f8371089a29a453182ad8c0a2f52108c54b00ca15041e385530dce1b8c1b083570b3a084432a837104261c52108c59d0a9601942a083c700c608445ed85530aa21b9437182ac87f70fec06f81d50b3a0e621fdc3fb03aa037c1cb43fb80a2037c0a38bd107f610961088bda87f7157c5e6854100ca14e437f84d10aa61b8c373865500a20fec33c8bda87f71ba45328371125d0e5e37186e50aa615444f542ad8d1a12841cb40df81be152c1e681470a8e074e1c8837481bf152c0328541078e051c0da8bd10abe074c15683cd06c20d741ab835116fe152c0328541078e037c2a985510dca1b8c5ea869b17b639a43a5868c81bf1ba41b0835701be292c2d1821312e50e8e725873e81bf2f5406f860b0b46068a0e9c6e90dca00cc2d7893117022ae40e98b1f17390ab62d78938828f0194156814687271ba437283a2855b06d45e882ad0eee0f3c1c943a3806616bc4c042ad836a0d5c1b0821300ca152c29c83f517a2150415684c3133e168c1e38714855b03845e841b580ca06d45e041d580ca2f020dac56117a22f342b180650dd21b9c37285410a7217740da8bd5043604c454a865d17b21bfc0ea8bc917b613442578a8c8263158c5ea85530aa21b9437185a30d362f6c34684a10261075637186e50aa2154c34684a10dce195437f8459084a2f220dac5dd0a9601942a083c70ac2158c37486e70a8e01bc52b89210ade289c1c58bd50dd21b9c52b85470a82197406f844d02fb1bfc5ec40df8dd21b9c52b8605149501be37486e70dca2964491856b14b901962a8806f01be0d5c1b082130ac206a42a380650aa61ba4371854b0a722f4444c85d107d60e2c0be8475124e21d40b4c9ed17c5037e037855101be22645e840df977e01bc2a886e90dc6037c2e98bd081bf01942a9817d1d3a037c56a859f0dd214e42a380650aa615440be84750b46294402886e50dc606d42e883eb073e1a3453f80230cf22c6a06fc06f00ca154437486e301be07540b485d283ab278437285470a7211d4483897682d32b5406fc0df02d215845e6417d8dce1b8c2a385391bc1037e2a886e90dc6037c0da85d10ba60f340be41918172058a0bec55111f6159c2a58547071605f401985530dce1b943718a41032215ac5ec89871239) (ReplayFast.packedGroup 6 0x1042008055017a0d841ab82150a9615041e4821d17821b9c37286e30a8e14e42698691036a098c2ff865708f204a473484b1079a04aa02ac21d06ce37d2020c05700d20ac410e806500aa01bc020803b134e019c2fe856d03220232033c2b11782019c0468a611c1902361b08357042a152c29c835107f208d40468ac9161e08240d6408d8a9615041e48bc10b6a0612033c36106ae08542a58541079208745e0853906a20f04564800515d607741fc8235030a05e43d9404186c20d5c10a854b0a820f2437286e300821a44250806703221ba4372808d0fce1ba437282e90b3e236408b887c811b253c42581171145019e5e080670735010602d804104ba0d841ab82150a9615041e48007178208741b380650a8e14e41a885ff0aba1a2c0da812d025e08cc046870908f205545bb806715a218e40ce82090b9a252a0aac41d06c20d5c10a854b0a820f240aa819102ed05561b08357042a152c2a083c917821ba437281550362168c2d0839514d506c637486e50e26236408c887c825f0d841ab82150a9615041e481b5043a2f0409781b109621bfc3ac41b186c20d5c10a854b0a820f240da836106ae08542a58541079208741b38065032205dc216871d0b9a073a0c8c0df178105de108884a825f152c2a083c917822dcc0338163073104b61b08357042a152c2a083c9036a08745e086e70dc639a40558655079a04a4258812b80ce0e62094cbc1000a300a037c06f0177006c5768bc10f0e150429c84d716f2152c1e4836106ae0d4410a82ed036a0824059811d129d015602b801b006a015402d89f88167209c453811b1141016e10e80651c49015601a80371782087402d808500aa05da042c05b04ba08742a5853907f239a42a3841d08f21c2400f8afa80b7152c29c83f9003602145e04055806e097402a4059884e134a02ac03506c20d4411a854b0a720fe401b806905622f0402c805b080a02ec05980550b620e0a059cbc101662bec4048b0a81772f04374877707aa16bc0b18af51166215c1ca81170e6901661b08351046a152c29c83f90a8213a402c83c702f101661b08351046a152c29c83f9178224644cf85a30731015e03482b1043a01942a585410a720d841ab8351016202ec215812d145e04bc02c805709a610742fe856d07f208d4094815509d205e40958afe82f31ddc6f3816282ab2f040bb821c825b10ac03482b11782087403286e50dc615041b0835706a21a44096816500b2015c2ff81b50ada08d409484b102aa0e540b1817780ea100a0b1c6e90eee14a20aac54b0a720fe457f816b114a04ae372816b00aa167c471412986c20d4411a854b0a720fe45e08af516e60f54111891909d102ee058821d06ce1b9437180bb0d2200342a083570252064205dc21d06ce150429c8357001a04ac0b180bb09a504963c88ba88163006c35b406f80362f042a5854106c20d5c01b803b042a0f24058878715da2c6c10488a30fa202041cc40698dca1b8c29c8351030601a409281270d22032a034c1550a720d440c181870076006c034840102662f6a034c01b17b6152c2a083c700d214e41a88183030e00ec10e836717821b94037800f074e05e406f842d12d101be2a3835d021e152c2a083c700d214e41a8818300ca1ba437386e506c2082c40881d5002202d43ec8177139606c40d589690b1a01bc0228ae482ef019437285470a8209bc0628177165e115c3048a4c83ab29b403286e70dca151c2a0835d06ae0a4c2f881d51249082e2a3835d021e2f0437486e506c20d5c06f8b2100222ae4080881d0b42084c3ff415580d214e41a88183043a0d9c5e086e50a96151c2a0835d078e21fc06f8443021e2c843f98101157101a629c83510306061c01d806905fe26e40aa840100362f6c03286e70dca151c2a0820a80d314e41a88183030e00ec03286e70dca151c2a08069137210040aa80cb041717c4315862901ce07542274179843a0d9c1b08357001e0e9c10b41558a720d440c186e50dc6032c0aa8125024e1a420aac0cb0a720d440c389b9030600ec20086f1055a2f04374836106ae05540bc800f01be085c43e859f109505e65e0815506ba0d5c0abc29314d905560088df901be21e2065c01b17b501a61a8836106ba0d5c71e84eb0a720d440c18115030e00ec00d8bc100ca1ba4373854b0a820d841ab845f079201a430286a70f1609dc0aa8157018e032c1e0880f1006167c3fe8217034a06c4200858d0ff604cc48040698a720d440c1818700fa00ec22f81790a9615041e48bc100ca151c034817701be115c4e3872d101901a6105853906a2060c0c3807d0076117c0bc821b09d6045400d821d06ce019437486e70a96151c2a08aed02ae04cc13b800d0f1606ac353858d0c060e44572845700d2245a10dc21b0a720d440c18187007608741b389b90019086e5e083c1043a019437486e70a96151c0d5858d07222f82099c6e50dc604d40998690841714e41a88183030e01f401d845f02f2152c2a083c909d60454158801b17820d841ab821704361a9c3c0878b0e6209dc0aa81570782082c175842d129e0c6c16e420b97820f0400d8b9504160e5c3fe421b8dd20d741ab86030c0e0a4c10d89470b46272210dc59d0b3e25120bcc54b0a820f242758115003608741b38bc106c20d5c06183a702aa085c38b82770dde))))) (q (q (q (ReplayFast.packedGroup 6 0x19346374103892619ca073c52b0a5a14bc33d831b07b90386167874281bf0adc30386668197146c06540d7812e025428e83330c19032e19a86530da502ee2fa828504cd02c62e085e8813b396c2f4808d8d661654045cacf0d6902262b081b880db1854186855d0b2a1aca034c4ef09ea10d200dc01b0139019e00d843e80cb006c0ae405580361bb2028c01b1cc500ce00d854e80470d9400dc01b004616641b480651c11008e00d80550aae0144011806511321eaa011c0550aae006c02888990bea37741f5878500aa155c00d8051113217ec2fa897100ce212416886e90dc6174c10c8ddd0dce1b9434d803300d2008c0c68a95125607e42d0839f03fe035a011c0550aae006c02888990c0225c434d85390a8e17ec23a85f51bba0fac37386e5004610a458b8b0908c22a1a034c055003601442ab8ddd07d622640b4406780aa155c37486e3035e014602a85f512e201a4019806700a2019437486e700da167c090858d03a207e410f8bb11012067c5c7406d80d200cc34d897080d301542fd842517a1019e34d8c1280c701e4477405b823221ca02bc991132619e44c6405580aa006c03283690aba165c5e8405580360da4032855d12e2015442480570cf201442cf801b00c60e841d4805b06c20d5c0348ded00cd01a64b8836106ae048440480678426130c0fb405b80c616b400d836906c20d5c1a8823309d218fc10a806d1206003202bc97100aa21242d6801b06c20d4402b805b046601a41d0891303fe07da02dc97100661ae43848bd880af25c401986b900aa212425085ad00361ba437285470a72087c2d88223133e287c48180570e122c5c1f38beb08fa2a0c21b8e9c80af006c14e83e707f501562d6897100360da403286e90dca0d841a8855d00ae016c384823300aa37b40338069075626c42d88a8c80d3267c1b1406792e21a6c3ea40558b5a0d841a8805b0e1208cc032801b06d215741ab821300aa13a41028b33004a2dea02dc97100ca006c1b4855d00ae1ae41b0835700b6084c11080550986019c33d81f680cf1b941c9896e80b725c402b86b90b5a006c1b486e90dca0d841a88ded18361a6c02d8a8d12220ebc1d5899f06c608cc4048207001a004415d405b8b5a006c372836106a217742d885af0c26202411989a9075626c202bc5ad00361b8c1b0835706a2014401980630b3e0e841d28a6712fa1ddc10989b31bda08cc404812080ab006c1d083ab0369014e2508e048037006c59d4041887a108a00dc01b043a0d9c5e086e90dce1b9436c85470a8214e41b0835d06ae010402b81d7077a0efc03380b101122a1c54a85a1130a08541098011011623e40c5805308020154091844308f2043c31a8069010a121c0818a7b1652293c22840538082022437386e5011623e410e80b100ce2a1c1b0835700ae1ba454a85a1130a08540328a050ada0d4401a805300b608d43f28b0f00fe26ea045c0b10dca1b9c020808906c20d5c02b86e9152a16844c282150426004429c8351030627dc09984008113010402b854706ba38ac0348ab9031e08741b386e70082019c37480570b3a2a041b083570b4625fc10a821300222f041df83c1077a075c00d86d90202041404488f30a1e0c9c04287650a6218d43cc871b120a1b143b0800d00b610ac4494089843a0d9c37380410dd2015c2ce836106ae168c4bf82150a720d440c184431641021628783271cc901a637486e70dca01a2033c01b00ce2f6a034c81b0b3a2082033c067178201a40024075864e1b12034c057043a1164734804100ca1b9c372854b0a720d841ab85fd0ada0fe4034859d0b42261410982150182004401a840080d3015c0eb80670c7a18d410e845906ee010437486e70dca152c2a3836106ba0d5c1a88a9513e6168c155897f0c82084a033c45900360874034845d02fa30140338c0280d3006c22c8069043a39a402b81d70a0e2f041df83c1077a010437386e50db2152c29c87650eba1e6437786bf0d8616b41a08327064a0fe403e80a500ea16744dd808b0fc901d637486e711e602243ef4069954a2a8c033c6e70dc6393a02bc54b0a820f1c02b40558dce1b9437185470a8214e4502805509a611e434882630cad0156003805480b716b4020854b0a720d841a883f9046a156202bc0410dd21b9c52b80b100c62f040988bc1043a2f4403a81dd17b10106020801b17820d741ab805700b61c24065806701be26f4007801102ad019e02d87090562087406581dd06c20d44119854b0a820f1c5e08bd11d36058c070405b80d2010400d86b7178217fc03380df0022016a033c065043a15b42a58541078e2f04033819d00ca08742b680011782152c1b08011016a0234048809304320f340ed406797820d841ab8c1500ce004410a82bb028d019e5e0836106ae084c110814680af08746f685f500ae1bfc065805b978206745ec405780ca1b9c37285470a8218a431580e7089d01060208401018202f403480570082019c092821d17821b9437185470a8214e402d84d30d22098c0e18479025202ec7348085039e0f3404587e300e5049600d84011206257c09f8b790182006c6028bc1043a04ac22c812482571db45e04125932a39a205dc21d0a72151c23c8e69079a2f0412e812516b901be43d88d7022e2802033c05700821004034806712be240c09f80ba80cf) (q (ReplayFast.packedGroup 6 0xd0c08c87c108120ffc43785c310cd108e185848d057a150c1aa86770d66016c36e84ad094a06640c481950a9a0d7c05187650ace1df472d86670d3a1d041d181190f82090c43743a38332064c3e3824311990b562a183550cee1acc02d830b0a760d3c36a86d30c6a0e8c16a440b83260654467811910e1016e0c9819500b50e8e0cc81950686046419187c110a610242e2886e868706640c987c708120ffc46685c311890c2e0c98195032e1fb408c87f485ab0cfc1a184ad094a062424687650efa0c2a031c6770a760d3c02b86d30c6a150c1aa86b30332064c0c4854d06be065c0318e5b08460b5446587d71432202c50b8a150dba0bfc15e848d04860e8c379870f141a05c40b682d9813e052408342d58332064c0c482d505b2038c08b88ed11de1f2c20588ea884706640c48195032e21b4447888d0f861fc444582d505b2102e36e82bd091a090c50683a38efe0c2e34d866680c719dc29d834f00ae1b4c31a86d50a860d543598193032a159c03182d505b20c2c1d1888d022e23b21d1c0e30c6a06640c481950dbe0af424686690ee61dec3bf8ea10c5a28341d180a30816045c286850902de1f0c4418887053e08ec2e7865310a1102e2d6819903261f2c1b1823b11d6171445843a38b5a06640c98383022e1f2c1b183ff11d6170c46f43838b5a06640ca87c306c60ffc44585c311050c2e2a183550cee1acc0c9819505761a7c44742bb822e13ac47740e3832606540cb87f9022e1fc2051c6df057a12341d1866880c716b40cc8193031206540cb88cb0fae2864436880b142e1b7427582bd091a19a43bd877d0c5a0d8c50a85c3141214341ff876480af150c1aa86770d6606640c98189032a15341af819701b61b6c03182bb11961f5c50c886d1016143c27580e3070608fc121824104761e9c50a890f00ae1d1472d85850b0e171c50b89fb14121234018840701021d7418586ef0292028a1c1c19510da150c1aa86770d66286427582ff0326232c2878327032e202c0cc87d70db606242a6835f070628343cd877f0d8e18d42058a151cb6159c2118a170b0627ec203848b0e81108e2a183550cee1acc50c81971016123434d866a881706245068771032e202c0cc87d70a920d6c20483630e82159c2468673142d0e0e0c988cb0a1e0c9c0cb880b03321f5c36d854906b6062415c82af057a0ad448789e5142e270c1678a1508120e0c33983dd0c6a193450786c71422120456543838ace16242f189fb0ede122c3b242cf8a9a0d7c2c28e5a81c7150c1aa86770d66064c0ca80db00c60aec4368a1905fe232c287832703321f5c36d854d06be16b42f48a150b62090c2048057032e202c0cc87d70326232c0c4835f069e08cc11a807d01c627940e4890f005e0ae40bfc0a70dde05fa071c0f7055e1c8407140638326065433f867b00c50aee0c981950cf2016e02d88d0830b0a9c2fd85950d92195c15d82690016073c0e6855d04520b3c2058a4503090aee2fd82a70b2a1b241c186571cf638a4165842305761a341738511039a102c30e855d06d20dac26981cf0a8608a401144238d920a9c2fd86570c360734205c2a70bf61b2432b8e29092619d42ca82bb05ce0e0c0c7857f0ebe07a42ae85d1004639741b483670a9a0fda15dc2a70bf6195c249826704da37bc34786970016186c20581cd0aba15fc15d438385c20e0c186826685bf02f416f826a84230efc108440b8a2211da202c4850c0a199a201c4f302c910063698e130dad0fee28e818287bb0b2c30f8674877f0ddc2068e6882c70edc20583b8825b01dc27783c681570ca40df8163134101a620585fd00d217f4055812d08690ef62cb83b8875706640ca83550a9a150c1af83c700ee0eac10943af846602421d5c199032a004403943a98d9217421d3c28913410e960cc8193073f0f9c04943978e063aca1cac2ff0d4d0e4e555801915e10e462fa8268870717fc170868e86fb0b1c15f81cc82a70a1c0a9405989da144402c436585be008a1b1c2430812178a1b0c2bd091a042475580a686bb11fc29a847a86af01fc19180e286a30b0412381c903e50cbe15e8666830f148c0c343098aae0ba60e781cd04d209b41958247058e0a1401142dd892e123c1bb42c388e239a215dc6590cae11bc33a42618aa609840df420f841a083c01142b7866a146c32986d6856300f41f383b4855b39a42ea85d70b2a032a14ec5ed06fa396a12ec3751cd212441c842218b2e0fac1da421f881e179a10ec1cd06620afc00d421b8d621ad429984f10dae1a5a108c39106ed082e27886b2835706ac0e54207858607320fbc1e7058a07320eec33902f9076e34886970be21ad20ebc51f066a1b4a0eac32f0da5070e2e881b58bb2092c72d41b186ea39a402ac51100a906be20a80b4835b1b34353419f891e11f20c8c4170bd5063e11781ce831b06ec18481bc8317195c32c84930ce90616167857f03e905f628f845a82f316240fa41778a26146421b41698d12032a02ac49100a9058e160815482bb0cb40c341578a42148c2ec409b879a026c04a4155849a0c0c011414783ce164209bc013032a065c05c8e32826706640c98197102a1ef404087f682631804219412f882e179a096c48f02571464019412989920eda092c5ff04d5048e1968517026e060a090c28904cd043e2ff8268820b) (ReplayFast.packedGroup 6 0x180c0cd829282f30ae4120802f032606541aa835f008601140a480b30216085c385819b0e4a1be207ec2b9048200bc1a380fd01ba05e20bfc19903261f2c0c4854d06be17a42e1827911be025c45883ff0ea20c5c54e817e81ff038c15c81990326045c3e58241005e0bcc0c4854d06be1b6c18d80fd141a0d1c0a4879b01ba02a429384090d8a23ac2d685e8819f064c031811703321f2c3d280e300ae06240ca83550a8603fc067833f055e0af415a88bd11da22e416788eb08120bc406d83190c6a193447485070d861e643b282bb0687186c35a43198326065408b87a505e2036c0cc87cb08120bcc2a4835b031211ac3398c6f057623bc34885670c06308435387890f1618b43b286bb06c50bc62a4853b06b60d3c3258673080231ba067c2d7019d09e62a6835f0b8a17a2067c063022e03fc0cc81930f96015c0c4819506aa15342a1835f019e08ec12188b111d602c42f4823f0b5a171c2e288d511be036c0ed84070a161acc36282bb1595033e031811701fe06640c987cb05e6038c02b85490312283475983470f1a1c0c06e822511aa033c45c827911da0384301861b05760b5635388ee84f3018c08b8193019e22e407181990f96062407f82f31d661c0c1a380dd044a235411f88eb141a1e341aa854304f21ad4312829f11cd033e0c48063022e03fc1798eb30e06038c06280cf02150a7e063802d021509e603182f3022e015c0c9819506aa0d7c15d88ef0d4e181c2cf88b9143602ca11fc54d06be161c72d42258062101c0bec10b02f3052405440ff83261b8436f88eb059e23b2067c0630326045c0718199005a1f2a031c0e306b606640c98189032a0d542a1835f032e20ec3e1831900c6223c35a8603019e186c30c885b01da221417782b50192121c54f80fd108e0b3c44582431d661c0c71c810b04f200c40cd817910ed03f60178241072e042a067c54306aa0654031888f0d661ad42f8819310760c643d080e30a9a0d7c44682bd091a033c72d888b01fa1a0c07f82ef10b6188c2ae40ff832a06643e18243091a0af436f86030312283439b83470efe37f439480dd0cd60cbc2b4887701fe06540c9883b0a92153428685091106376444340ff8a760d3c31a86d70b5a06540cc87c30486064c41d80ff10aa07e40be82091106020404f40ff86ae01fc012822481fb06540cc87c306be1534031888f01c6223415e848d019e396c44582430dbe150c1aa86b50c06064c41d831900ae062406d850f05a628343cd877f0d8a177433540cf832a223436f854306aa1acc35a8603032620ec18c81990f861e840c4854d06be159c709855f0cd617a43bf888b0486283417882ef109a216c50d858c80df14ec1a786830bde1002031c193032a20ec18c81990f86038c2a6869905ea018c44682bd091a03f4348806f0ace033c11f823b0486213442a888b0b8a1d12067c6990d22123415e86dd032a06643e18193107614ec0c4834f141a1cdc3bf874d0ee21ca433486350dae16b41c18e211116170c2e2888310aa143404083d700520892037c699057a123407e86910dba06540cc87c30a7606242a6835f069e396c4458243081228341a3877f01ba1c3403786691c4218d42d686d680df1a64348819506be153472d888b0ad221dc3c6877f03321f0c204848d057a1b740c9883b00ae06242ce806f01fe1a9c29886050c0e05cc0b7809f019e041a07fc48d0a9214ec2a68543069e1a8c19786350dae0f1c1e5838b00720f941de40fd8dba06540cc87c3032620ec02b853b031215341af834f01fa1b4c06d850f01fe159c72d888b0486177470d40ff8326065441d850f0dba06643e1818901fe222c1218409141a1d043bf86a30cd503fe0c981951076143c36e81990f8606242a6835f0bd216b436287950f321e6c7258a0d0cd608ec35188550eca171c1ff888281fb1b740ca81990f86015c0c981890a9a18d407e85670cd21dcc3bf878f141a08fc11d8243109a215444587450b8a16b436080da81fb18d402b86dd032a06643e18549032606242a6854306be396c606888b0bba090c506879b0efe1b04333840501b6180c442844d01e717ec060826d0ca603ca031c2f50dba1a640c9819510760c640cc87c301c6015c2a4835b031215341af80630d22036c07e8e5b0ce619d4606888b0c6a180c2ee82430d821e4c3cd8783141a1a9c15a84e510b6187c44240fd80ae06540cc87c3158a00c401788770b12211a050c02f1589018e34c85490a760d6c1a780630dae1b4c33885950be21a52031c2f50dba064c0ca883b063206643e180e300ae06242a6835f0c6a192c42f80f7055e2d5436485e91116090c39b8ea1053d015e29d834f0cee015c36980630c96192405082db0326065c2a183550cee1acc0cc8189032a15341af88cb0fae2864436880b1422279436e84eb05fe03fc2418509055e0c7c34d8b4f0cda396c50a824308121d02050c6770a760d3c36986350daa150c1aa86b3032606240cb84a5096612b416a830b00b61b740508119068603f446484830e7e1d5423440a18dba064c0cc8189032a20bc3e0885d10d603dc157831f090611a43ab8e190d421c3c39b86f50142042216ac193032a108a031c0570a860d5433b86b30326065403182d50847047408d867d10810b5633b853b069e1b4c31a86d50332065420582d50846))) (q (q (ReplayFast.packedGroup 6 0x150c1ca88d10d6a186430d88c7116e0ad414f407580c60c2c0cc8193031206541aa8543032e046428287c100fe036c36d808110de102403c86b30d6a076c301859900ea102c30c861b10d2216407684dd090e032439e8b250e9e12c422040758a860d5403c86b300fe076c2cc819500c604642a68085032a018c08c808110de14140c9807f01b61b6c0cc87c108120c2c246805703121d943cc88e500e9021626f83c710c901e60428199032a018c08c87c1010221bc2048243032601fc06d86db00f2141418580570312016c34884e1182e177460680c708160af424687410eca1a943be866a818f06640ca87c1158a00c401788630b122112042c199032a018c08c87c1010221bc2048243032601fc06d86db00f2141418580570a920d6c0c483550a8616b436287970f3218b42f1856701421acc02d84e10eca123420580850ce902861aa85430b2a076a042c6030f261e0c3cc8189032a1384353876505f2121c42c861f10d102060c9819500fe036c36d80790332018c08c87c10f3e141418580570a9a0d7c2f48e5b0b5a159c04686c500b61a443ca87990f361384725808108160b3c0508844810306640ca87c103120af4246866b0eca1a941ff8a0d10ce08ec2e3885280ff01e40cc819500c604643e0879f0a0a015c2a4835b032606242a6835f010221bc2f48e5b04f2170c2de808d10a6219c04b80c700b608ec03f83ff16321b743648e13162a19c4588840b0cbe19841bf4081832a018c08c879f0616015c2a4853b06b60d3c040808501c6102c178885d01ee2d5436480fe81c706640ca81190f82214c20486e10a0a0c2c0c4848d01c61bd46fe80f506ad038e0ca83550a86138443981070d6502160318119032a01e429d834f0109020603c8063023214ec0ca834f0102021636b86d50c6a021420580e309c221cc083c683018d038e031830b091a0af40cc819502321f0420482430dc201e4282818906aa150c1af80a30e821d942b5877d108a199c30186b500b6213c17c8a1b10b1021629d834f0dae06640ca81190f82102412186e10f3e1414185835b03120d542a1835f05e205e442e886b01ee0abc2418b4b0bba10bc33686b5169e1d2402d40818332065408c87c108121b843cf8505061606242d685cb0b9e219c04080c7010a102c178817910ba21ac07b848302f502162468084818f06543cf83550a86138426e887310d2022e0b386b4810b06640ca87c10812090c3708549031215343b286f50ede1d1c2f183d70ace15a41b6838f10c501e60cc819500c604643e0879f0616064c1a0832702e205b4191831f01b6214c42e827905e221bc2058409005a0d82031c193032a018c46580c7142a01e4193832301b609e44c64079832a018c436819311961ea42a6835f018e28542f48e5b011a01e417f84eb0b5a065c4058085142e123415e808b03321f5c02b818901c6036c28786c50f321e6c3b28a0d07fe08ec50485c71319038e2a6835f0bd206643eb81931196062413c85c3131a282411d850d07fe1d0203ac50f00e9033e3ba866a811b0d542a1808c818f065c031880b010a285c24682bd0116065443681990fae064c465818906aa150c1af82430812031c03c86b30d6a038c06782f705f6052c0a789c312a63ab40178a1b121d038e3d48197101606643eb819311960654193817102da0c8c18f80db06c226344f2806f005e0d4448740cf819e10241218741068e05340a880dd0e1a027c0b58106819f090c06740c78486123415e82ff018e033e0ba817302de0d1c06e870d05b1031e17f84eb0812090c24682bd0e8214c40b8816d0de6027c0a48110810b022c03187a9032e202c0ca886d03321f5c0c988cb00ae15241ad818906aa150c0bf80c705720abc15a890f13ca270c16782f1142a036c204850f019e1ad433880e100f218d44fd84eb09160212067c19710160654436819311960624301861f0c36283c03c84e7090e06b2045c0630f52064c4658057032a0d542a6854306be1b8436d86dd154e285406d80790d06022c72d40c780c60aec0bf80cf032e202c0ca886d03321f5c0c988cb00ae15241ad818906aa150c1af83471cb23acc06e870d01fa1e0c39189fb018e243c017830f141e038c35a867500f2159c2c181e1142a066c204859f0152254c0218216818f018c15d817f019e06643eb8057059e031c2048a1485771ea40c988cb032a0c9c18f80db05e227920bfc19500c621b40c988cb06aa150c17b82ff13860d0c03c40c7832e202c0ca886d03321f5c0c988cb0a9206241a38e590e1a1e0c07e89fb01c2038c50784e7090e031c3a0816f020d03f638680dd09160892071c6030c3201e427586a6819f06643eb82410486243c1678a1480c7015c0cc8193031206540718063022e0bcc3d287cb019e1494296852b090e120c245848d11ce23a446a88ed01fa05e406d817f057628341208243113a08fc47542bb8a92064c15c82b5113a22e430f80e082ff15241ad81930f361e3436186350ce2180c30c82d482f3152429d835b069e192407fc673080219c207ec1930f4a065418a831b117a0bc406d40cf8326018c08b81990f961e9417980e300ae0d6c0c4819506aa033c44e802f04820ae407f80db02fe23ac370840901fa0c5445e82f111da15ac0bc8ead0152030c06286fd1172392c391866b0df2) (ReplayFast.packedGroup 6 0x1b843ce81970fd214ec0c4834f056a01d436b863500f21cfc3a08e4b062a037c41682f1107d01e60ca81930f3a065c3f48483091a20e40bc883e80eb018c02d811d0326065c0ca811b0fd20ad42a183550d6a210417a84e100da06643df8031107a102412186e100ae062406d86910636305c60e83470e8216742d7860b0eb6120c2108399096d01be036819500c6016c08e81990326046c3df8031107a102412186e10f3a065c3f480570312180c037884109c20bd4353878b0eca121c241848d106e20e441f861f02f220ac06d82b501cd01be036819500c6016c08e81990326046c3df8031107a102412186e10f3a065c3f4818906aa150c35985f100de186c3128623107e20dc2ae82bd091a1374341876501b60c6c169834680df150c1aa86b300da0654031805b023a06640c9811b0f7e00c441e82430dc2065c3f48057031215341af834f10560bbc15a806f01b6076c18d8599068e283406e879b0d8a16c4414823500fa027c02183c9042a20cc02480b280df06540c9882b0a860d5435985f103321efc204879d032e1fa429d8189069e1b5c34186350aba059c30b883701da20fc26e80c901461774596406d80c6016c08e81950326046c3ce853b06aa150c1a784ff0a0612ac25485011072036c41a806d0dae1b54329864f019e16642ae86950d6a188c133406d832a018c02d811b023a064c3ce83550a8601bc17a82ef108220ac35a862300d901be02d8063023a046c0c981950a06036c28088350b9e20a418b85ad032e1fa43ce84ff107205e441f82bd03321efc018883d0812090c02b81891c4215a4418837101c6032c5f681cf00522ed2018c06300b6046c08e8193032a15341af85e90062140c28080db0b8620d2018c06300b6047408d807500de064c0ca879d0a9a0d7c2f48e5b011a210417a84e10dba06643df81970fd2015c2a4835b03121d94298878b0e4e1c3c353860300f220c4018807f107e19c456286c90d2101fe3018193032e06543f485490a860af4302810b01a220da03cc60300ea064c0ca879d0a9a0d7c2f48e5b011a21042b381990f7e065c3f4835b06aa020411f883f104a0af4303802f04821be4415810b0336030c14940758326065c0ca87e9091612344188081107d01be02d819300c6047408d81950f3a15341af85e91cb6023442082f50dba16b40cc87bf032e1fa402b81890a4e0ffc2038835106202142e3808101b620a441f831b04760af470d405b80c6015c0cc8193031206541aa854d0a860d7c18580750f4620bc3e3806f00f2102c15e807f0a4e10241ff88cd118a17a404285c7013a16b406d88ad00b60c9411d82ff1c3501fe031830b00f2102c24682bd00de064c0ca8075105e138c0cc87c700ae06242a6835f00fe036c28187650a621e64379870f010617a42d686c50682089406288c1005e08fc44d408380c60c2c03c840b091a06240c9819500ea20bc271806f00fe036c28180f680ff01bc031830b00f2102c2468193032a01d441784e3031201fc29886f303321f1c07e88c501fe09e4456823b0106031c05240ff832601d40378063061601e4205848d032a20bc271818900fe03de29882bd033203dc3e340fd80de018c1858079081612340c9819500ea20bc271818900fe14c415e81990f8e021407bc3a3005a031638786f302f901fe03180790816064c0ca8075105e138c3d1830b00ae14ec1aa854306be0d3c27f84ab0952140446488c5010a233403f80c50b9203dc07186b30da6303402d859f0c9e15ac059855d113606a410940e38d92038a07bc19306e20f94460856917e9038e2a4853b08f903162468193032a20bc3d1853b06aa150c1a786d70daa18d432780cf0b321a542ae86b50c46180c31088b7065e231c0628e8c819f14ec2a683f508e62fc203fc0750326018c28088c5010a0e8c27f88c9061601e4205848d057a06643e38195105e1e8c29d83550a9a150c1a7856700fe1b5c36a86350c9e19a43be80fd11820dc425185990bde1ad434a407f8ace01d41d18193119a018c18580790816123415e8195105e138c0cc87c70f46015c2d6808d06c6016c3b782ff01ba09dc06786030c0e16742cf88b7118601fc05940858a9a0d7c2e185e880f301bc0c980750f46018c0ca808501c601e427f8503119205e406d406f832601d43d18057032a0d542a6854306be1b8436d86dd154e233406d88d11cb601bc35a40e3832601d40ca882f0f46018c185854906b6121c241848b118e2324460817901b602041d180c701c619cc33a83dd0c9a186445b88bb00b60be406282b506421d9a071c0810746064c466808503321f1c1af834f0ace162444d802f057202a437e80dd0e461dbc0ef85e3038216b42d882331159031e0c981990f8e0654417854d0a86010c02383cb118502062a6835f010102160c981990f8e15341af8409080e233446080818b06396a03cc0630326065403a882f09c606643e3830b031215341af87650e7a14c43c58e230de61c3c03c88cd1cb60b3c2c1889b1182090415c822480f3018c0c9819500ea20bc27181990f8e0c2c02b83550a9a150c12180790c061ad402d859d0b3e230c059807f116e18ec02183ca80ff064c0ca882f05fe06643e3835b06aa01fc02181590152030c0178293034a226a03fc54d0a860f2a03cc19303321f1c0ca882f06aa)) (q (ReplayFast.packedGroup 6 0x36d219dcdbf096a36ba19bcd571a9a12bc6a5432f865e34fc69e84af1a750cbe72284b5096635ea088c601141503860708110865b0a242b181b885df17ec153865885c70b8c1ae413b817a04ec199826c83b702440ed809485670bbc15940e38c02038a193c5fb0bfe1b42159c2b30e6d0c96055826a864717cc21a40a583ce15840dc80a51bad04462478110820f1654083432189da123c2888032846f157c11b41bd802206f215cc40d05710c7e00186bc80b70da402d42af86d20aba0f8c1f11aa501a62cc806881cf17e40734187807e061a067c49f019d0c6e1b38de2853b00e4068427984f22c1c129829c863309341888214862f14dc0ac431587960eca187c4170e8908762b0821c86170da474c40a3807a028a0c3c599030d0bfe00e8c38837b06f40df81e5041d0aa6154822b039d0bee2c882530bd10be62cb85e8847f08fc67a42f7879e1e4217ac51b0d9d0bce29d854908f20842178c01918810b662578a8513e90b5636b868c85a7146c36a42cf89660b2616d868085870f9c734417d87e22c1c0be82790b0e0dd215ec0bd19f10aee00c801f18550ae629f8537082613541d942b5803231b2146c00303ce0a32158c3870bd10abe2cc8e08843b375c0f381bd043a06ea14fc4fb07950a360de8259039909e61f8822f055a063a06dc59901b503462cb80d080b7166402d4179817a33d20acc17902b2178213bcac30ae909861f783df0065090e2a880070145001620e8004834b0f542dd412183a206940e540db8242131425f80da84830f3472b423f803230fa0bec37907e208bc0c78b0702fa035a090c3b902420eda051c08d014508ee0038379045e063c1f8809d0131028e15883e7014508c60608d16844b02e466941e18182078210dc0bd1a95085e05881590bca17b20fac4630ed907c62b18d3883c302e467041df804e32020edc5210305070e6dd855f1b6d06d667e85631a3906c610c8df2835b0cb40c141a58432395a0c4c01f1a2d061e26783b882ff02f4679417d84a205d20bdc205026105e62a881c282eb072c0e782c103e903360808273087a03320b9cc6b0032348a0b8c43d18c905be68b816d8032317a0b5c2730519059e0138d3282b3154436481b5016105460a5814f9a26053600c8c5a829700740138c32828f0cdc0c1413f84363562098c2a715d104ae15081ce820b041465f41298a26107a06dc03901b600cc1ec83b482430f8c06d411d859619d2082c01d0209046e16484951c55036e1e180da82330f8c16141178652042a02bc11700ae20ac08d88b880af047402b411790b2270c08c88b682230ee40b1812a82170cac0e741098a6614d422b41078d921a3207fc43301fe10da082c027185103fe276845681fb11b41c4837681cf030407340f787a6164a076c0b901cf0a9c13440e3818209a2070c4ed09ea0eda06fc3e51cd1028e0d883b880d3132405180690771037622a853d08a5036e1e2803281a30f941ba8e69076a01541dc40cf892a0dca063c0e9093603c2062c32906c9019601b80648157158c05540c38b2a38da059c6011c2d02c62ca83a88153000c13040a7807a0e7a052c2450161028e2cc8128814315840a3409f8bea048204ec33307f5023601e83a481170cec0c34085893a0382041c49302090206060813080ff18046f740798c0230ba03ac4f70d6501be26d853309b101b62fa862e80c70914118405b8bfa157202bc11710b5010e1f583bc80631ae4322402f8a9a150c1e3402d805a064c0ca813f16c100b62a4835b0332064c0c4819506aa150c0cb805700c6016c08e811b0fd21efc018883d0dc2090c204806d005e16b401680db01420c6c35986c510821e4c3cb878f09c20bd43c1862d0dea1a9c2f1848d0c06159c33a883e805b00bc2d6806d032a018c02d811d0332064c08d87bf006220f420486e10f3a06241aa854300f200b41b1876f0eca138426e8841106e1acc35a868302cd00b6031805b023a046c03c802f00da06540cc81930f7e00c441e840904861b840cb87e900ae15241ad818906aa150c1af8567005a18d436486b31082138417a859f0e7a1cfc3b280b30f06392c35386030cea20fc15e856b01be0d1c412882b062a069441682a703e100b62b38079032a06640c987bf0812090c370879d032e1fa42a4853b06b60d542a1834f0da619cc2ca883f057a00b4021806f09c21374420808b106d01be03c81950332064c3df840904861b840c4875d0dde007c053402d832a06640c987bf032e00b43f44043832a06640c987bf032e1fa40c4854d0a86042438587030dde1cfc05484df00860f2c419402f80da0654031805b023a06640c9811b0f7e00c441e840904861b843ce81970fd2015c2a4835b06aa15342a1806f0d6a210427082f5005e036c348831b182e16742d785dd106620d460680750906122c2468839106220fc338857d0c8e0f1c1d0855c80eb064c0cb81950fd215240c486f50e821e3c15782bd0d8620b441f863518dd00be0ca806300b604740c9811b00ea20ac2a183550d6a2104270806d03321efc018883d0812090c37081970fd214ec0c4854d06be0d3c36b86d500f217dc34a875d0b321bbc2ce859f106602cc1e4821300860694054802f104901d602d819300c6047408d81950a860d5435a884105ea138403681990f7e00c441e84090486) (ReplayFast.packedGroup 6 0x57c063405181da0884143826b04d2031c194830500a202a40db81cb041a397a076c28701d905160e7801b031501c601a8070827f030400640a98556078c011408b869a0a940f9407382da08c200dc01b05a2247a00dc339044202a4193801b031a0a041448023048e089c0e3826d054e1b5c28a86d103ba0bbc09f808b0a360abc0dd8e6900020514039823504520916679823d803230f211acccb1982001466142298452007c68a4229803e0f443c88d16838f09641ad418d84ce09ac0e481c681530ce4110822900460a040c68339044208a40118281045e173c0548267019639a411940a9867208841148023050208642a982350392099473780a8846b088411480230502086473781b88467052c039418d845e173c03c86c90d96052c1718e6900e7344c00f8cbe80370ce4110824500460c440398a3700360c9c37b8267054e072428a86d1031a154434a422185420dca09fc551027d071e00181c6833309f407682a706c609b40cc81ce843b11cc10ac437086639a41df851309da0b7401940ab807202aa109c49d0ce1080e2c882b10b1907e610181f88423095c12d8d5881d713f40754195897e1a1c01984170ba1057604881950131050e09e815d0285074e2ea81d30ba103862a984cb01c210da0b0c16101d503862a98551099600fc0708434841f132421a41ff85ce1a5c19a826c83a70ce43694009801201da0dec32900950036006837e836717cc2258a348323094c2c38190835313d42098032834f08141048c8683330c0419580228217042c02541978aa235120cac41106a1064e21386308013002471341698a2e147405941558bba16e2094c433025210da032c01300c904e62cc80a28163103420b80b0801b00341924137801a0ba2099c00d068d038600680e081eb003419040db801a06f2068c00d0439031600682608157003406d4069801a01a2046c00d053901de00680d080e700341074067801a031202ac00d00a9019600680aa80c70034184404b801a055200dc00d003501260068066806700340194023801a008a021c03d0085011e01d8181047900be1e78936801b01cc017800c808b1804225828b0c61003659c806300ca2ce40cc8195032e003403b808d15b203d40228049008e012c3dc4049833206540cb80450fd601243db408d8332065403b8ad902660232022c195032e1fbc0cc81970ffa01143dd41338332064c0ca8133106601143e441338332064c0ca804b00921efa092c03d044102360cc8193032a228c41380470f8901ce1c98065967202340138bba80c7007c57e4037817a39ca016c3d50f21005e10180d4801b00dc00681ff0261003600b836b001a084c1aa835f06dd005e29d8549006e11e4006821303fe06640ca835506be018c1bc8e69005a005c1e6800700060a3410a807307760e645fb827117e9018e006803706aa0d7c2d4838a805b0d541af83671b2e0852006c2130a9214ec1aa854d06be01941b3800d08f239a41fc801710260e5410a40178ac20bca006c01700ca003401b835f069e072c11a8213026e15242a68543074a00b47128a550ac2115c12e8111079a12841ce801f1609003630080c1006e01941b382130a7615340d381a903ce003403183f904b901960328aaf003a2cfa032c213026e01942a4853b08fa15341fb802715762c045f48b2317be0404232813280cb084c09b85490a8614ec23e80810166049422b860101820dac109856305120cec2ae8065001904961aa835f00220852031c00900c61572032c1390d1600b2031c53b06aa150c1af8595042a0d0c1c74037806e018c5cf80271669018e01b8029004a2cfa01bc19903260d541af834f042a00dc01a8397075d00de1aa835f042a0eac01b802d0466084c03181a90249018e1a78063006e00b41198065024b38941cf8b0c80cb084c1aa835f042a00441d3800700ca00dc01685ff026e15242a685430aa215840d981d308ae084472d8269024a174c3298169086a2f5c0028bc480cb0d541af821517460e8c01a8021160900b629d83550a860d3c016403786aa0d7c05e83a9042a084c2a4853b0332064c0ca854d002200dc18d807300ca28fc58243a9817a084c2a4853b0332064c0ca83550a9a0d7c0108ba3042a004401b8073147e01921d2c35506be085401b83aa873f00845d643978332064c1f88092872b14ec2a184d1071d074e10983670a9214ec2a6855d0746158401a83f903a508ce1aa835f046616a41cf402d85da135c0164233872a0d7c1a785ad046606640c98091072d0e8e1aa835f0756085200bcaaf002e2bc21cfc395072d041e2fb8106872f2bc40128af887270e4c00b801f155d0e5600b802115650e3e01685490a76064c1aa854d069e0bb405e806484270d541af8212871714ec0cc81930a9a0244049822f07e90e0e2fd826886ff17d470e437383ca07321b6c51908f101b6144856300d90d960598111091e146423e4363854e0d6a1b0c6b10d6a12f427b811081ff11f407f41038ce6040c24c843286b7073412381ce86af089c0e542ef8dae145428d80b2823b17ec32b82ef09260472076c5fb01d90d4612880b4868f123c27b8032868700dc01c84d686830b8409243258bea0a24192433f888e0c8a174c5f500160ba2151c22716a109f6151827d04d10cee2fa826a866f0cdc19d84b10966)))) (q (q (ReplayFast.packedGroup 6 0x3c627a83ca81df000403b40cf87ca061c2cb80ef01e2033c0558165080613f41d8423183c6079401142258b6e32ba10fc31d1aea266210dc55f0bea018c6f882a1054a008c124826b060e18c2103c28b067501a6060806882ef00842a98176835b05a40d641558d7205520c5c49901010146009805081d303bc07482dd031507be23884470065034e0108553086a157c135825b01a50786124810e83af17fc13686950d22165415b412f81820d241a982e1025e1a442ca82ee836b03041b0830d0681062623089328197032c0eb8e6882070a0c16f40d38182180421980e301a60b14326810282db0b941344159807602620a2c2c1058e038a0a0c2c103dd04361a6810c81b30da406c410f8682043c1508022825f17fc136869504d60c3415f8022822b0fa401941018032313a012c0250032310a02fc10100bd043612881da82030b3410340c9839e073410c81d104ee395a041c12f043e0dd2016c01f1a4d008606081450042020c65c810c8043020c08680c9005a05040c480b903c2008410d8d1b02fe0f9468a84b1008206d4080817b1a3d040600289fd1a4103261e6802d8106043400f802c80af0dd47348491062e0b8c0588158805b00b40b68326805b00b40bf814b022900b610d82308043020c086810101920084016805682db0c2468a402d8282020c086816d043600b468a82410611086e04181c3803e04320b6c08304460432010c083021a008411c4145810600840864141810608ca07bc14b003e344a041c14b0106053a06ac0d51a35020e05e808281ab0064631408381ee020c0bf8b1d0461020e04181410386051405c81e1018203540b68d551a9a36540f8416d818203dc58e816c828b08842b18553054e05120e1c0d51c1d0506041856700af02e402b40d581aa020e041823881ab02f40a8823b01aa35440608d4d02fe03dc0bd81411aaa0a5423280050062355a06ac0f70182066c0e1817b1b7a08140ce80d51b7d070e07b84b102f6070c10280d51a4201ac6e441c381ee00140c6cd1f02430064633408381060484012817e824303dc0a58025022b2c7468940f782a2090c68a826102a2090c08a8d4b024201f46d880b900ae03046d781e101ee02e46d880570aa615442ee82050282169c06a82a704c61a646ac8db481ef0c842b180f7087a36ca08ac15104860452090c1510486048408ac115043504860a882430476362c0128d14821b089465a4101803e08c207cc2051a8d03de210845906ee39a41bd83cd024215d2066c20904e1020e012823080af052c18a856100ae032408a80831aca35b411d8d5c81070c542af81e1010605ac68e40838106078418a855f019a09cc19240cd862a157c19280c9022a107418a855f01ba015c0f0899d087a07440e682590542007c0a8810d100a0404631823b185903260bf80bd0479015e02b817f00ae032418a855f03c202f40608d4d1aa6033461e40c9862a158405e8d3880af0c542b0805719fa015c18a855f1a3a05ac0f04057862a158467f83150abe078402b8219039607444ce8324810703040b6405782820c5400f85ad0abe078402b8083199203041538cc31b2a332a041c3150abe05441f783df019200cc1c48377010603da064c3150abe078412182a1021a0a9415380c1022a0b5412c853d031a11e42c081cb044e032418a855f01820a9c13182a10046097c19b806f038609cc40380f91171070e0e184651b8d097e2a9855104bd032608a81e10aa6154406082a704c60a8406e80230192097e3568d5881930cdc037881713aa032453940f787be0fbc121855f04b204540f085530aa20dc412f82b701820a9c13180dd08f214f42698697066e03dc4d688010192262207bc1c901ed015e18a8151022a001c1ba8e69061215f404e822500ae0262112c0191859015e19885ad056e0c542af8259022a154c2a8822701820a9c13182e30a221a5c19b8057038601ac6e3405783c209cc08a809d0aa6154406082a704c60a8406e82e30046144402b869706260cdc19489da83c3052c66e822503c2337c121832a83c3052c66e80bd19aa2c740f0432b803e32ca194c9d90c0a2742193c14b1a250c9600c8c64864332ec1218d66862b346400c8c608623007c661430986ea15440038e69077201541da42fb85f6162a180c4bb00650bce315863109320d12172c1c704d90b56199818283df091c0e481ee828702fc0a140a9858202a2023c537008d0476153811c81170d2c045413b85ca04ea148c4130c65083e2fe820e80cb0a44032428d8ac20a320dec2c10379096e183825a81c302fc07041a9892e06a20ffc5ff03fe0b52174c0b105c50ac6248841900650a6e00e8c7083bb2e3431840e781ce0a9c0ee427f8a2211f429e84d6849309fc142802281e713341248a6d05d639ec312829b0d220cd42ca80f305dd0a762cc84c9076109f601e807684e30f041384143899600fc38283b30aae0f8c1ec8435086e050c24784f90065051e04981470129099668e8d17087a334a130c0251b15096e342820a81eb0ec407a8e6884a707740714235807e130429b8533062908a626085370a6602cc28c8314841b0dfc1a2806c83e709a40eec07f038f0c0408b835b038d01a601e8068838f0df401141938be61a140c941b787b60ed20c6c37706da0dd20c5c4f90899057e145839081db) (q (ReplayFast.packedGroup 6 0x4661ba82b904b9045e0d48cfa822735a4083cd711ade0b3c69c40b38222067c05940fd899610d421b848f08fa146411a40f5989a006468240f19892006468040eb8412351a022c113008903962db8c98818b312c00c8d02814b16dc6474039807600cc734809303020b8a019c107031a0a6405780c10066180401c80fd0ac2085407281170a7e08e42b0822103ce375c151811b0ce2163411580230502029201cc0c50072036668a80c980323172062c0af018200cc30080c5047208840b682a300ce0a940e240c5848a00cc06480af01820d9c6cb80c501ab348463e80cb896a37ea062c0af01820d9c6cb81f1096a0312064c0af018208e450382211c860a8c01140c5873600641e08c248093315400c8d0c806706a411c803300921804060821508b205b414a80cb01e20354062803101e903160188c68809f18042af8447050a18c2024c0af0c02030410a81170a7e04cc23880fd06ce012425e80c5030e075c09782d105ce03240278359028a03641f88af7102616542bc891f0ba903660ff8551040503260b682a101b20d5c01140b19886006467d4033807200cc11c80c10c0202bc058827902da116414a80c901821804057816d016209e406a829508b200c40f8403f844e04340e540338182180401f8d191a1202c4019816d08b20a540f0403381821804057816d006602c201fc019033a317201cc0af02320f9c058803f04ba14fc01c403381d600cc0a341f38ef207ea067c2f5019e39a2070c2b51a5d00fe0608601007d032668d80311a4100fe070803f09960854072843508e20e8406440f984261632027c2ab009d020605980f9010107c600c8c6883df0a84152810f00460c3410841e9849a072a0f0cd1f133234720e9c2a1054a2d6c03381c580460a0413541b3839e072c14a81d1043d0046008800c815f070c0d9408b83ce022a022c0af0089036616080d8821b091c086405181720142099c5330265043e721810e833302e40cc40f3817a03ca089c0c1022506d61b58df482bf02e40af41978172081a08bc46d022d045663480f580323482078c0c1022a03f407a80b10c0203c40da8196836f12d4164413389e204cc0884197836e0dc40cb85c719d9065e1b881cb032e15ec2df80e4832f065c2e941b786ea06dc2bc858701ca17040e541b7855a17440e485510b1906d63388c6f07f906ce6b58c328353071421d419b833a34a20b2cb1d01dd045e2388164809303ac0248116832711842318d1e81e708b426680f305d606d40eb4113822606cc05782070516064a062c5fd018906561708022808b03040228113040e0c1c10541878ce231bc165826881af00d445f40d3844e367a035c4af00d5031625e8448815f0a2c22580d2806711c42368033018a089c05780d682eb04340ba41859a9205ae0138cf281df03bc58f825481e3316407880fd018202c40f7821a81e317cc078416580660e1c08b4163801e0c6a0b0c3cf13f9052601a86ea822f045c1bb41479c8607820a1c5fb054e05b209fc2490675046e0f38289027e0cb403c8011146e375a08bc0c506e9045630081f2820f11cc05840f98212107a04fc2a5022e027a045c2890ac617d41bf82f3011602a4183826a81eb17e410e40f18abe0392077cc3b003233ba075c4bd067d037e1db8163053d036601181e90555031623680c4819f147c36740c983520dd2061cda919ba05ac6b2406d830a318c61982a7039e0734073821918be01b45108c6103ce3112036c567083a009c62d806d079a39a412e853705c60a9c064406d804e316c2ee8e570192086414a82a70396319c0e8838508ca0804018857308723194634865b00da3114061813901f230b2061c00518b901d6183807480a70f6c08a403f807e132c02983b28163180406082148157125c2488080811b00cc2498499086101de12884150c65016e2ee8c9e80af004406c405387ce050a01cc03d028e0ac41ba401f807a06da004c03900120f9413e8053077a00fc06f845900b6007c4998056803f007c666405b9a4224cc679405380a6037a02bc2bb19e5014e0298038809f0a4c13440398072013a02ac4c10601013e68b8057007300241f2859700aa0ed41d88039098212ec1ba80df092211cc027841703a5015606f83e506ea11c402a81a90221015e13e8310801300241b485970be2157402d83e51c26015a02dc08d00ee0f9410780f1053900262cb83e500ee023406f800902ca083c1ba849118b2013c25f83b109f614cc0838478809f00cc1e58511076100261f2837501be124403b80ab0012083c717829c80130f941ba80090162085c0cd80df08b2023403b80ab030e165c02d837506f6033c06180ef009e03d40a480eb19cd03d66a785db03e103be64a8aef18f503ae2ed8ce2819f36f46748aef1b8d030e6dd85db1b6d016e1f2837501be12442cb83bb00b60ec2058c5650011016e26284bf016200ca004c3e50b2e0024061805b0761030e1f2837501be12442cb84c50329016e04683e506ea104c1e5805b06d2030c06f84910a6611e203bc00700ed02ae1f280ab0b2e0dd41d884bf098a037c2488033053a02c60588478815703bc06c80ab07ca061c07780df01e2046c075816081570d0407780cf07ca0a5c05580df06ea165c078829d076203d426282e881e30dd420980f082cb0f942cb8c5901ea) (ReplayFast.packedGroup 6 0x6c04d804108ca008405c80bd000633642104041804205fa00dc02100960304005801b017a0bc415e40218006026c05c8021013e334c68e8041096212cc06c82af1a41027e04f804b0182002c00d8120813f026c232842112661db404d80b90042036404f82af19d5027e00c817080070304025800b013e000a025c2990471000e060800b00060e9c0f18021051206fc2fa801b0442034406d802300960c6417980ba813703040b7401b81360a9c00d40b3806603da058c1f70b19029e54b80a580660a3a051c1af012502760198c530066342a04dc2210bf60a9c1c181cd04ce000c010810b037d01be2b0806f0062092c0d540958a8a19c4050401b84f60a2408e801b039d022614481e7051a375c0448011146e0cea042ccf1031619c2040c5f306fe0a2416f811b054e010a03ec2e705c208c203dc033020901de00780ae80e700ec04a4071817e03f2037c56103da06ec127803080870a2419d837f0ac617d417980750d6614f410640298052010a033c2f90b1d018e031803304fe0202031c111021200fa027c03301fd01360658c7e808f00046f983c11476086404d804c808700cc512403f806602ca017c6af009d00ae01983648017002c057402586d617cc19e40079862001c6bb401780ce0c7a007c01701e9002e007800b02fa00942fb802b02f60664017402b804a05ec015403998ca006468e402b8016003c09c817d005600fc6b380b702c900ae0a18025963e003c00581391ace06746b7400b801600945ff820502623734007802b033a372a015c0470071009601c800b17fe0094013817b1a610096023800f004e0674696400b9c2205ec0058dab001600e405e8e11001e01f40e080250056119409980ef0eda3682015c1791a4a2cf45a082051306288c4ff81a305ae00ac0ec82b2804b18d400580390172008400782af004a119402180c2804b066c691400b801e00e4005802110260092023c021055e003a012c00f0072008415780bd01de3844023817b01c212c40124047801e008415780bd01de118400e876d004e30d2021c0d3004217fc023822b0492018c0e682a10085018e2ff81c903d606541334047804217fc0e78e15054a0964021c0230d56077201cc00f1c2217fc03640259bd60a6a007c02500e6003a017c0071b05009603b802f004a03bc58e80d8805f009403b82c308b204544998244804b02f40074017845e063c02183eb0b2e023c09a815705a9003e0318047004a003c0b1817d002e00e40778143019e01bc11282db005e16dc65580a3195900e60238025002e03bc037800f02fa361c6c18d7b0286033c0518d84802f01c4007c02500f6011c077808500c6003c117818f160e074409582a50072005c2538c9c802f011c012807b01de0214031800f045e063c58381d102560a9401c84a703bd003e058814300de005c06b855b02da0d7415082a50da2003c04e8dca801f035c00782db096a1ea412b82ed060a031a04ecdd11ba634b435c84670f5d005e16d8017013900be4948ca6802f005c653802f195502160128bfe80f70094023806317fe0da406b80b100f60b6c042809d92523272042c5b703bd01c60318163008e00f41f382c306ea046415c80d3016a029c04a822b07f500e601a800f021a008c14180ec804b011c031802502c600e4077807101ca2c7400b8c8c80e3011c0128165004a00e40be8047013a35f2012c143008e018c012806f00e203bc052818f160e0d7419b8085019236ac68984650f5a052406240c98286064c3d68149002e062464b40c585b612cc50881bd034e25d2052c06f02860cdc06280a51b42369c0db8daa814b050c0648149014903261ae80f108c61eb2062cdad1b6a0bdc6e240a58286029400b818902c232c2052c2db031224a46544071808e00940778d671aca07d467e40258286011c0318369061600f43758025010a01c40c284b305b624a46498681192d01c6023830b004a044c6b64047808e018c03880a51ad1011e0a1806300e2031402383cd0072045407c89fd019103e64fe8d1481eb009418540f19a2a058468d40c59c22018c03880c50432053c0fc8380818b053c03881cb03a2129c1c04085810a36b2038c03b0886003c0ad855b027605b408182a10046089c0f480708163059c6e740a3896a0b6c35c893703fa0f342d9821906ea2a3c0c881ca80c72c7c03b817d007f001c07a4039807200fa02fc06300be04da042c02705fd01ee2db8c8280ef2c7c7084063846e017c031406d840a07ca02fc2a505420176033813e806303e42c74025807a0fac1178125012a01dc0e54007986204bc6b4843b004a16b400380b100f601b2012c02501e200942d68007006204042d6819d000d00c668080051a0d00962d68e11000e04e46ae4007818a001c0128117000f001c7088165000e384405e8143019e33f408080bd028611946b884af0d7227f401883cd01f639a4171805f0a222062023ce69008e0b8a003cd5d1c22017404e8d67000e041c1f383750146155c16182a7055207341698657023219b4042409d828600fc6c08d7f01de0cbc164403f82860c2c05182c307ce00f42ab837502da124404e8479007e029c2888291076501760788039817a050c01d8367006e0b0c1f383750072124423c84c70302011c02e813c828b06746bc413380420aba097c033188d))) (q (q (ReplayFast.packedGroup 5 0x13c01f8149020601d426b801f807a0f6c051801e805700b401985e9008e164a003c033005a0294150804d015e034c152801b0aa20324300802303a20504018802b05be040c13781a1000d00ae0e8803306d602bc03a803502ee00ac1fa83ad02ba05244ff8006806b025c04c803506a100c6300853f0a6e013c01f810309ae01d41ed808e803702140118601005a006c0a0803105f6162c027840f0836040c0434031806602ac1c6840d083214dc307401b8062006c2c8404d805a00cc2b081e7011200c404280a1082e011e055838c805b00cc11980330c0200b41b58035016e1bac0368006805b00cc05380e70296011c03d802d193e328402d8ca304460554652804d034a326a016c14b008e01ec02c80330059016602380eb00f5011e0a580331b4e052c01980471b4a36b46458069019a3682023c0a702960dac02c805d006e052c0198da1008e322a02ec0a701ce052c0198dab1a9206dc6d0405981ce1804019803d00e208a402c84a11b560b246a4405981ce00fa026c069015d012604680be808b05a4091803e804f009c0248045014d01260798299006602046cd80f301022a5a022c0af045e04ac583818f004e0dac01b803b008a039c152805d049a094400a807301220f8401581270259009e02c8299012a009c02480b5160d009e026816b009a025402c856306d61aa405b802701a902d6073808a809b02d404a80590ac600cc1b586a9016e08fc0a6804d1a5502d6019817280b302bc02c80a6813b2a5c04e408d806609fc0154087812e01d60b4818280b30dac0678e130abe01142f98033031e039c58380d3045e0a9405c82490196111c03a81ad0c5616140468015036a021c04b802b00b202fa043c087016a175c29b81d4811b00d40ed8099015a0fcc04640cf819e00d40538b0703a200cc0688d65094e322a068c02719fa129c63e40cf819e029454b80cf960e08bc0ba40b987da09fc05c404f8a6e1514027401b882e17a2001c01b00050256019823280b7016c650406780ce15840f38031061e02543a240678ac2019c0fb830f0141000e00180e88103000c040401180060042021c0030085013e001804e80bf000c02f405d80060172065c003027d01b6001806c8193000c0f740c78006074a062c003028d030e00181428117000c045408d80060232060c003021d02fe0018128817b000c1bf40bb80060cea006c003001902e60018322816f000c6cb40b180060c2a04fc003140d026e0018e4280df000c2f984450c5e124c219406783ca02c202bc00300ad01960f3806e80831544033401b803638aa010c19702be0194022800a803738b424a83768007) (ReplayFast.packedGroup 4 0x1c00782530542039c1b580af160e08bc01b81d1002a011403c826f029600cc0d08d64802b00ec0ac809107c2094400b8350801f094c152800701ce01d403b80af160e08bc007801b002a00d200dc6010091003e003836b1026003c0578b0703a201dc01380e70aca37c4060826f00360684618401b834200cc0a28d72801f001c0738601003601e402880b300f6003c583802700fa018a00dc253054a001c0738033050202a45838232802b14fc29b84d7007d001e00a807f01c6071c0034015802a001e54b8006802b00b401980e7054a0a8402680af01a6008c01880790182011400d855f004a0084017806f0b3602c401e8053002a024c04780ad03920e34020401b805a039c0188079008a180415282a1009a02bc069802305be03040038c31010a006c13a8551005a02bc06980e70c020dac015853f0a6e013c01f84d70292007a018c2a5054200b4073804d015e034c01180071862180413782850506021402781a103a200aa00dc0e7054200b402680af01a60a9400d4007800e094c0524007814a039c05282a5054200b402680af01a6008c003855f004a008402f8249005e031403a806f0b3602c401e8053002a024c056806100aa0eca003c0a505420214152802d009a02bc06980230c020dac00d85510192001c015853f0a6e)) (q (ReplayFast.packedGroup 3 0x364061818d000e004406180010296053c02b80130006037400485ad01060884337800d18f63254648843d023d00360a5814f00220c54000800d0071004e0038dbb1b6e36f4647800d836206ca004c00900ee318a004c00d00123672008c0070026079c04480c302a6004468f82651a2e3454033800905fa053a009c0890186004403381e7160e070a008c0c30442079c2b0827b03720a9414080650045003e04f82a30442026c011400d803a053a000c2890176003400085f5017a00442b180c30116022419682f30606096c021859901bd000e003800b0442008400982870005001e014809d000e1804129800f018e) (ReplayFast.packedGroup 1 0x53208e400080070015000602580010186000c0048c67186600140358c688013000c0578151001e000400c82d91a41000e003816e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26395 : (runProg 6 (evenMask 217) (s26395,get4 s26395 0) p26395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h54 h57 h68 h75 h85 h89 h98 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s26395 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4974,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5720,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u48 Z2041 48),Z6640,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z309,Z5164,Z309,Z309⟩,⟨(R u89 Z1338 89),Z5857,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2243 48),(R Z6925 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z567,Z5330,Z567,Z567⟩,⟨(R u96 Z1546 96),Z6134,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R Z7312 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3397⟩,⟨⟨Z765,Z5504,Z765,Z765⟩,⟨Z1838,(R (R Z6364 u34 34) u98 98),Z1838,Z1838⟩,⟨Z2670,Z7545,Z2670,Z2670⟩,Z3873⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5054,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u21 Z1163 21),Z5749,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6710,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z2989⟩,⟨⟨Z372,Z5211,Z372,Z372⟩,⟨(R u89 Z1388 89),(R (R Z5914 u34 34) u98 98),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2295,Z7005,Z2295,Z2295⟩,(R u54 Z3167 54)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5386,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1579 32),(R (R Z6196 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7361 u34 34) u75 75) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3465⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5558,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1900,Z6416,Z1900,Z1900⟩,⟨(R u54 Z2750 54),(R (R Z7733 u34 34) u98 98),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4172⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5071,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1218 32),Z5786,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2159,(R Z6791 u68 68),Z2159,Z2159⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5258,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1444 96),(R Z6016 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2332,(R (R Z7129 u34 34) u98 98),Z2332,Z2332⟩,Z3233⟩,⟨⟨Z668,Z5429,Z668,Z668⟩,⟨(R u32 Z1629 32),(R Z6259 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2479 112),(R (R Z7413 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩,⟨⟨Z936,Z5597,Z936,Z936⟩,⟨(R u54 Z1934 54),(R (R Z6540 u34 34) u98 98),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2817,(R (R Z7755 u34 34) u98 98),Z2817,Z2817⟩,Z4757⟩⟩,⟨⟨⟨Z286,Z5137,Z286,Z286⟩,⟨(R u89 Z1290 89),Z5816,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2203,(R (R (R Z6842 u34 34) u68 68) u98 98),Z2203,Z2203⟩,Z3056⟩,⟨⟨Z501,Z5288,Z501,Z501⟩,⟨(R u89 Z1499 89),Z6076,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2351 48),(R (R Z7250 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z719,Z5474,Z719,Z719⟩,⟨(R u96 Z1656 96),(R (R Z6310 u34 34) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2552 113),Z7495,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩,⟨⟨Z1015,Z5649,Z1015,Z1015⟩,⟨Z2013,Z6576,Z2013,Z2013⟩,(R u54 Z2853 54),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5001,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5727,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u48 Z2050 48),Z6664,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2962⟩,⟨⟨Z335,Z5179,Z335,Z335⟩,⟨(R u89 Z1342 89),Z5862,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2259 48),(R (R Z6961 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3147⟩,⟨⟨Z590,Z5359,Z590,Z590⟩,⟨(R u96 Z1556 96),Z6144,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7322 u34 34) u75 75) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3434⟩,⟨⟨Z777,Z5516,Z777,Z777⟩,⟨Z1852,Z6380,Z1852,Z1852⟩,⟨Z2674,(R (R Z7588 u34 34) u98 98),Z2674,Z2674⟩,Z3877⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5059,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1181,Z5759,Z1181,Z1181⟩,⟨Z2113,(R (R Z6732 u68 68) u75 75),Z2113,Z2113⟩,Z2993⟩,⟨⟨Z379,Z5220,Z379,Z379⟩,⟨Z1404,(R Z5956 u68 68),Z1404,Z1404⟩,⟨Z2308,Z7014,Z2308,Z2308⟩,Z3190⟩,⟨⟨Z650,Z5394,Z650,Z650⟩,⟨(R u96 Z1599 96),Z6208,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2460 48),(R Z7368 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3536⟩,⟨⟨Z922,Z5564,Z922,Z922⟩,⟨Z1907,Z6424,Z1907,Z1907⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R Z7738 u34 34) u98 98),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4536⟩⟩,⟨⟨⟨Z263,Z5091,Z263,Z263⟩,⟨(R u96 Z1235 96),Z5794,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2169,(R Z6798 u68 68),Z2169,Z2169⟩,Z3031⟩,⟨⟨Z475,Z5262,Z475,Z475⟩,⟨(R u96 Z1451 96),Z6032,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2338,(R (R Z7134 u34 34) u98 98),Z2338,Z2338⟩,Z3248⟩,⟨⟨Z676,Z5441,Z676,Z676⟩,⟨(R u96 Z1643 96),(R Z6272 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),(R (R Z7444 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3684⟩,⟨⟨Z967,Z5621,Z967,Z967⟩,⟨(R Z1974 u118 118),(R (R Z6544 u34 34) u98 98),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2827,(R (R Z7768 u34 34) u98 98),Z2827,Z2827⟩,Z4775⟩⟩,⟨⟨⟨Z290,Z5141,Z290,Z290⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5832,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2212,(R (R (R Z6847 u34 34) u68 68) u98 98),Z2212,Z2212⟩,Z3077⟩,⟨⟨Z506,Z5298,Z506,Z506⟩,⟨Z1508,Z6092,Z1508,Z1508⟩,⟨(R u48 Z2362 48),(R (R Z7255 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z724,Z5479,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6315,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R Z7524 u34 34) u98 98),Z2645,Z2645⟩,Z3764⟩,⟨⟨Z1022,Z5669,Z1022,Z1022⟩,⟨Z2018,Z6594,Z2018,Z2018⟩,(R Z2890 u118 118),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5027,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u85 85),Z5738,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2065 112),Z6689,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨(R Z347 u67 67),Z5186,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1353,Z5866,Z1353,Z1353⟩,⟨(R u112 Z2273 112),(R (R Z6995 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3154⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5369,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1560 96),Z6158,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R Z7326 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3451⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5540,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1870 u68 68) u98 98),Z6396,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R Z2678 u115 115),(R (R Z7593 u34 34) u98 98),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3881⟩⟩,⟨⟨⟨Z159,Z5063,Z159,Z159⟩,⟨(R Z1195 u85 85),Z5770,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2131,(R (R Z6765 u68 68) u75 75),Z2131,Z2131⟩,Z2997⟩,⟨⟨Z403,Z5230,Z403,Z403⟩,⟨(R u32 Z1420 32),(R (R Z5968 u68 68) u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2313,Z7032,Z2313,Z2313⟩,(R Z3206 u118 118)⟩,⟨⟨Z654,Z5413,Z654,Z654⟩,⟨(R u96 Z1603 96),(R Z6236 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),(R Z7381 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3589⟩,⟨⟨Z926,Z5579,Z926,Z926⟩,⟨Z1918,Z6440,Z1918,Z1918⟩,⟨Z2796,(R (R Z7744 u34 34) u98 98),Z2796,Z2796⟩,Z4716⟩⟩,⟨⟨⟨Z275,Z5103,Z275,Z275⟩,⟨(R u96 Z1244 96),Z5803,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2185,(R (R (R Z6808 u34 34) u68 68) u98 98),Z2185,Z2185⟩,Z3041⟩,⟨⟨Z488,Z5266,Z488,Z488⟩,⟨Z1466,Z6044,Z1466,Z1466⟩,⟨Z2342,Z7152,Z2342,Z2342⟩,Z3259⟩,⟨⟨Z680,Z5458,Z680,Z680⟩,⟨(R u96 Z1647 96),(R Z6284 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2507 113),(R (R Z7449 u34 34) u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3710⟩,⟨⟨Z989,Z5633,Z989,Z989⟩,⟨Z1990,(R (R Z6556 u34 34) u98 98),Z1990,Z1990⟩,⟨(R Z2834 u115 115),Z7799,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4804⟩⟩,⟨⟨⟨Z294,Z5145,Z294,Z294⟩,⟨Z1321,Z5837,Z1321,Z1321⟩,⟨Z2226,(R Z6879 u68 68),Z2226,Z2226⟩,Z3101⟩,⟨⟨Z510,Z5306,Z510,Z510⟩,⟨(R u32 Z1521 32),(R Z6106 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2377 112),(R Z7294 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3337⟩,⟨⟨Z738,Z5487,Z738,Z738⟩,⟨Z1796,Z6328,Z1796,Z1796⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7530 u34 34) u98 98),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3832⟩,⟨⟨Z1037,Z5698,Z1037,Z1037⟩,⟨Z2022,Z6602,Z2022,Z2022⟩,(R u113 Z2924 113),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5050,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1148,Z5745,Z1148,Z1148⟩,⟨(R u112 Z2074 112),Z6700,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2984⟩,⟨⟨(R Z352 u67 67),Z5192,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1378,Z5871,Z1378,Z1378⟩,⟨(R u112 Z2280 112),(R (R Z7000 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3158⟩,⟨⟨Z622,Z5376,Z622,Z622⟩,⟨(R u32 Z1575 32),Z6166,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7356 u34 34) u75 75) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5548,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6410 u34 34) u98 98),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2724 113),Z7614,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5067,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1206 32),Z5779,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2136,(R (R Z6778 u68 68) u75 75),Z2136,Z2136⟩,Z3006⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z5242,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u32 Z1430 32),(R (R (R Z5992 u34 34) u68 68) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2318,Z7079,Z2318,Z2318⟩,Z3222⟩,⟨⟨Z664,Z5417,Z664,Z664⟩,⟨(R u96 Z1607 96),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),(R (R Z7401 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩,⟨⟨(R Z931 u81 81),Z5583,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1923,(R (R Z6533 u34 34) u98 98),Z1923,Z1923⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7750 u34 34) u98 98),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4736⟩⟩,⟨⟨⟨Z282,Z5116,Z282,Z282⟩,⟨(R u89 Z1283 89),Z5812,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2189,(R Z6814 u68 68),Z2189,Z2189⟩,(R Z3051 u115 115)⟩,⟨⟨Z495,Z5281,Z495,Z495⟩,⟨Z1482,(R (R Z6062 u34 34) u98 98),Z1482,Z1482⟩,⟨Z2346,(R (R Z7217 u34 34) u98 98),Z2346,Z2346⟩,Z3264⟩,⟨⟨Z697,Z5463,Z697,Z697⟩,⟨(R u96 Z1652 96),Z6296,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2516 113),Z7458,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3738⟩,⟨⟨Z1002,Z5644,Z1002,Z1002⟩,⟨Z2004,(R (R Z6564 u34 34) u98 98),Z2004,Z2004⟩,(R Z2839 u115 115),Z4874⟩⟩,⟨⟨⟨Z298,Z5158,Z298,Z298⟩,⟨Z1333,Z5849,Z1333,Z1333⟩,⟨(R Z2238 u75 75),Z6898,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3108⟩,⟨⟨Z519,Z5310,Z519,Z519⟩,⟨(R u32 Z1532 32),Z6118,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2387 112),(R Z7305 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3392⟩,⟨⟨Z743,Z5499,Z743,Z743⟩,⟨(R (R Z1817 u67 67) u115 115),Z6348,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2666,Z7537,Z2666,Z2666⟩,Z3861⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5707,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2027,Z6616,Z2027,Z2027⟩,(R u113 Z2933 113),Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1101 21),Z5721,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2045 48),Z6648,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2946⟩,⟨⟨Z310,Z5167,Z310,Z310⟩,⟨(R u89 Z1339 89),Z5858,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u48 Z2249 48),Z6939,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3133⟩,⟨⟨Z569,Z5336,Z569,Z569⟩,⟨(R u96 Z1547 96),Z6136,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),(R Z7313 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3399⟩,⟨⟨(R Z773 u75 75),Z5505,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1839 u34 34),Z6368,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2671,Z7548,Z2671,Z2671⟩,Z3874⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5056,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u21 Z1164 21),Z5750,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6712,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z2990⟩,⟨⟨Z375,Z5213,Z375,Z375⟩,⟨(R u89 Z1390 89),Z5946,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2300,Z7007,Z2300,Z2300⟩,(R u54 Z3175 54)⟩,⟨⟨Z645,Z5388,Z645,Z645⟩,⟨(R u32 Z1580 32),Z6198,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2437 112),(R Z7362 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3510⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5561,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1901,Z6418,Z1901,Z1901⟩,⟨(R u54 Z2754 54),(R (R Z7734 u34 34) u98 98),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4212⟩⟩,⟨⟨⟨Z247,Z5072,Z247,Z247⟩,⟨(R u32 Z1221 32),Z5787,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2162 u34 34),(R Z6793 u68 68),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z459,Z5259,Z459,Z459⟩,⟨(R u96 Z1445 96),(R Z6020 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2333,(R (R Z7130 u34 34) u98 98),Z2333,Z2333⟩,Z3234⟩,⟨⟨Z669,Z5430,Z669,Z669⟩,⟨(R u32 Z1631 32),(R Z6260 u75 75),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2480 112),Z7417,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩,⟨⟨Z941,Z5603,Z941,Z941⟩,⟨Z1954,(R (R Z6541 u34 34) u98 98),Z1954,Z1954⟩,⟨Z2821,(R (R Z7763 u34 34) u98 98),Z2821,Z2821⟩,Z4763⟩⟩,⟨⟨⟨Z287,Z5138,Z287,Z287⟩,⟨(R u89 Z1292 89),Z5819,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2204,(R (R (R Z6844 u34 34) u68 68) u98 98),Z2204,Z2204⟩,Z3060⟩,⟨⟨Z503,Z5290,Z503,Z503⟩,⟨Z1502,Z6078,Z1502,Z1502⟩,⟨(R u48 Z2352 48),(R (R Z7251 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z720,Z5476,Z720,Z720⟩,⟨(R u96 Z1657 96),(R (R Z6311 u34 34) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2557 113),Z7497,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩,⟨⟨Z1016,Z5652,Z1016,Z1016⟩,⟨Z2014,Z6580,Z2014,Z2014⟩,Z2865,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5007,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u54 Z1114 54),Z5728,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u112 Z2058 112),Z6668,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2965⟩,⟨⟨Z336,Z5183,Z336,Z336⟩,⟨(R u89 Z1343 89),Z5863,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u48 Z2260 48),(R (R Z6992 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3151⟩,⟨⟨Z591,Z5360,Z591,Z591⟩,⟨(R u96 Z1557 96),Z6148,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),(R Z7323 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3436⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5534,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1865 u98 98),Z6388,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2675 u115 115),(R (R Z7589 u34 34) u98 98),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3878⟩⟩,⟨⟨⟨(R u3 Z113 3),Z5060,(R u3 Z113 3),(R u3 Z113 3)⟩,⟨Z1191,Z5764,Z1191,Z1191⟩,⟨Z2115,(R Z6733 u68 68),Z2115,Z2115⟩,Z2994⟩,⟨⟨Z382,Z5221,Z382,Z382⟩,⟨(R Z1411 u75 75),(R Z5958 u68 68),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2310,Z7018,Z2310,Z2310⟩,Z3191⟩,⟨⟨Z651,Z5404,Z651,Z651⟩,⟨(R u96 Z1600 96),Z6212,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2461 48),(R Z7369 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3564⟩,⟨⟨Z923,Z5565,Z923,Z923⟩,⟨Z1911,Z6428,Z1911,Z1911⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R Z7739 u34 34) u98 98),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4620⟩⟩,⟨⟨⟨Z267,Z5093,Z267,Z267⟩,⟨(R u96 Z1236 96),Z5798,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2172,(R Z6799 u68 68),Z2172,Z2172⟩,Z3032⟩,⟨⟨Z478,Z5263,Z478,Z478⟩,⟨(R u96 Z1452 96),Z6036,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2339,(R (R Z7135 u34 34) u98 98),Z2339,Z2339⟩,Z3251⟩,⟨⟨Z677,Z5445,Z677,Z677⟩,⟨(R u96 Z1644 96),(R Z6278 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),(R (R Z7445 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3686⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5623,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z6546 u34 34) u98 98),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2828,Z7769,Z2828,Z2828⟩,Z4779⟩⟩,⟨⟨⟨Z291,Z5142,Z291,Z291⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5833,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2214,(R Z6848 u68 68),Z2214,Z2214⟩,Z3078⟩,⟨⟨Z507,Z5303,Z507,Z507⟩,⟨(R u89 Z1511 89),Z6096,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2364 48),(R (R Z7256 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3331⟩,⟨⟨Z735,Z5480,Z735,Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6316,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2646,(R (R Z7525 u34 34) u98 98),Z2646,Z2646⟩,Z3829⟩,⟨⟨Z1024,Z5671,Z1024,Z1024⟩,⟨Z2019,Z6596,Z2019,Z2019⟩,Z2891,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5028,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5739,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u112 Z2067 112),Z6692,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2978⟩,⟨⟨(R Z348 u67 67),Z5187,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1359,Z5868,Z1359,Z1359⟩,⟨(R u112 Z2274 112),(R (R Z6997 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3155⟩,⟨⟨(R Z617 u68 68),Z5370,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1561 96),Z6160,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5541,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,Z6398,Z1871,Z1871⟩,⟨(R Z2679 u115 115),(R (R Z7594 u34 34) u98 98),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3882⟩⟩,⟨⟨⟨Z161,Z5064,Z161,Z161⟩,⟨(R Z1196 u85 85),Z5771,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2133,(R (R (R (R Z6769 u34 34) u68 68) u75 75) u98 98),Z2133,Z2133⟩,Z2998⟩,⟨⟨(R Z404 u68 68),Z5231,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1424 32),(R Z5978 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2314,(R (R Z7043 u34 34) u98 98),Z2314,Z2314⟩,(R Z3208 u118 118)⟩,⟨⟨Z656,Z5414,Z656,Z656⟩,⟨(R u96 Z1604 96),(R Z6240 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),(R Z7382 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3591⟩,⟨⟨Z927,Z5580,Z927,Z927⟩,⟨Z1919,Z6444,Z1919,Z1919⟩,⟨Z2797,(R (R Z7745 u34 34) u98 98),Z2797,Z2797⟩,Z4720⟩⟩,⟨⟨⟨Z276,Z5104,Z276,Z276⟩,⟨(R u96 Z1245 96),Z5807,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2186 u98 98),(R Z6809 u68 68),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3044⟩,⟨⟨Z489,Z5267,Z489,Z489⟩,⟨(R u21 Z1474 21),Z6048,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2343,(R (R (R Z7178 u34 34) u75 75) u98 98),Z2343,Z2343⟩,Z3260⟩,⟨⟨Z692,Z5459,Z692,Z692⟩,⟨(R u96 Z1649 96),(R Z6288 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2508 113),(R (R Z7450 u34 34) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩,⟨⟨Z992,Z5634,Z992,Z992⟩,⟨Z1991,(R (R Z6558 u34 34) u98 98),Z1991,Z1991⟩,⟨(R Z2835 u115 115),Z7801,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4829⟩⟩,⟨⟨⟨Z295,Z5146,Z295,Z295⟩,⟨Z1327,Z5838,Z1327,Z1327⟩,⟨Z2229,(R (R Z6891 u34 34) u98 98),Z2229,Z2229⟩,Z3103⟩,⟨⟨Z511,Z5307,Z511,Z511⟩,⟨(R u32 Z1522 32),(R Z6108 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7297 u34 34) u75 75) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3339⟩,⟨⟨Z739,Z5490,Z739,Z739⟩,⟨(R Z1812 u115 115),Z6336,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7531,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3858⟩,⟨⟨(R Z1040 u68 68),Z5702,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2023,Z6604,Z2023,Z2023⟩,(R u113 Z2927 113),Z4919⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5051,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u21 Z1152 21),Z5746,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u112 Z2076 112),Z6704,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2985⟩,⟨⟨Z353,Z5197,Z353,Z353⟩,⟨Z1380,Z5872,Z1380,Z1380⟩,⟨(R u112 Z2281 112),Z7001,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u54 Z3163 54)⟩,⟨⟨Z628,Z5378,Z628,Z628⟩,⟨(R u32 Z1576 32),Z6168,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7358 u34 34) u75 75) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3458⟩,⟨⟨Z883,Z5550,Z883,Z883⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6411 u34 34) u98 98),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2731 u85 85) u118 118),Z7619,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5068,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1209 32),Z5780,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2140,(R Z6779 u68 68),Z2140,Z2140⟩,Z3009⟩,⟨⟨(R u65 Z441 65),Z5247,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1431 32),(R Z5994 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2326,(R (R Z7085 u34 34) u98 98),Z2326,Z2326⟩,Z3228⟩,⟨⟨Z665,Z5422,Z665,Z665⟩,⟨(R u96 Z1608 96),(R (R (R Z6256 u34 34) u75 75) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),Z7403,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩,⟨⟨(R Z932 u81 81),Z5584,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1924,(R (R Z6534 u34 34) u98 98),Z1924,Z1924⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7751 u34 34) u98 98),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4742⟩⟩,⟨⟨⟨Z283,Z5122,Z283,Z283⟩,⟨(R u89 Z1284 89),Z5813,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2192,(R (R (R Z6839 u34 34) u68 68) u98 98),Z2192,Z2192⟩,Z3052⟩,⟨⟨Z496,Z5283,Z496,Z496⟩,⟨(R u21 Z1486 21),(R (R Z6064 u34 34) u98 98),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2347,Z7221,Z2347,Z2347⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z702,Z5471,Z702,Z702⟩,⟨(R u96 Z1653 96),Z6297,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2518 113),Z7476,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3739⟩,⟨⟨Z1005,Z5645,Z1005,Z1005⟩,⟨Z2007,(R (R Z6568 u34 34) u98 98),Z2007,Z2007⟩,Z2840,Z4875⟩⟩,⟨⟨⟨Z299,Z5160,Z299,Z299⟩,⟨(R u89 Z1335 89),Z5850,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2239 u75 75),(R (R Z6907 u34 34) u98 98),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3109⟩,⟨⟨(R u3 Z520 3),Z5312,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1533 32),Z6120,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2388 112),(R Z7307 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3393⟩,⟨⟨Z747,Z5501,Z747,Z747⟩,⟨Z1818,Z6352,Z1818,Z1818⟩,⟨Z2667,Z7539,Z2667,Z2667⟩,Z3862⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5712,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2028,Z6620,Z2028,Z2028⟩,(R u113 (R u89 Z2934 89) 113),Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4984,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5723,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u48 Z2047 48),Z6652,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2958⟩,⟨⟨Z320,Z5173,Z320,Z320⟩,⟨(R u89 Z1340 89),Z5859,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2254 48),Z6940,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3141⟩,⟨⟨Z574,Z5337,Z574,Z574⟩,⟨(R u96 Z1548 96),Z6138,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),(R Z7316 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3432⟩,⟨⟨Z774,Z5506,Z774,Z774⟩,⟨(R Z1840 u34 34),Z6372,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2672,Z7550,Z2672,Z2672⟩,Z3875⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5057,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1173,Z5752,Z1173,Z1173⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R Z6721 u34 34) u68 68) u98 98),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z2991⟩,⟨⟨Z377,Z5214,Z377,Z377⟩,⟨(R u89 Z1397 89),Z5950,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2305,Z7008,Z2305,Z2305⟩,(R u54 Z3176 54)⟩,⟨⟨Z647,Z5389,Z647,Z647⟩,⟨(R u32 Z1581 32),Z6202,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R Z7364 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3512⟩,⟨⟨Z920,Z5562,Z920,Z920⟩,⟨Z1905,Z6420,Z1905,Z1905⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R Z7735 u34 34) u98 98),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4236⟩⟩,⟨⟨⟨Z261,Z5077,Z261,Z261⟩,⟨(R u96 Z1229 96),Z5788,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,(R (R (R Z6796 u34 34) u68 68) u98 98),Z2165,Z2165⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z471,Z5260,Z471,Z471⟩,⟨(R u96 Z1446 96),(R Z6026 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2335,(R (R Z7131 u34 34) u98 98),Z2335,Z2335⟩,Z3235⟩,⟨⟨Z670,Z5434,Z670,Z670⟩,⟨(R u32 Z1636 32),(R Z6264 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2481 112),Z7419,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩,⟨⟨(R u3 Z942 3),Z5604,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1959,(R (R Z6542 u34 34) u98 98),Z1959,Z1959⟩,⟨Z2822,(R (R Z7765 u34 34) u98 98),Z2822,Z2822⟩,Z4769⟩⟩,⟨⟨⟨Z288,Z5139,Z288,Z288⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5828,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2205,(R (R (R Z6845 u34 34) u68 68) u98 98),Z2205,Z2205⟩,Z3061⟩,⟨⟨Z504,Z5291,Z504,Z504⟩,⟨(R u89 Z1504 89),Z6080,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2360 48),(R (R Z7253 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z721,Z5477,Z721,Z721⟩,⟨(R u96 Z1658 96),(R (R Z6312 u34 34) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R Z7522 u34 34) u98 98),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3762⟩,⟨⟨Z1017,Z5658,Z1017,Z1017⟩,⟨Z2015,Z6588,Z2015,Z2015⟩,Z2876,Z4901⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5022,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1133,Z5731,Z1133,Z1133⟩,⟨(R u112 Z2061 112),Z6670,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z342,Z5184,Z342,Z342⟩,⟨Z1348,Z5864,Z1348,Z1348⟩,⟨(R u48 Z2261 48),(R (R Z6993 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3152⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5363,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1558 96),Z6154,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R Z7324 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5537,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6389,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R Z2676 u115 115),(R (R Z7590 u34 34) u98 98),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3879⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5061,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1192,Z5765,Z1192,Z1192⟩,⟨Z2121,(R (R (R Z6738 u34 34) u68 68) u98 98),Z2121,Z2121⟩,Z2995⟩,⟨⟨Z383,Z5224,Z383,Z383⟩,⟨(R u32 Z1414 32),(R Z5964 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2311,Z7020,Z2311,Z2311⟩,Z3194⟩,⟨⟨Z652,Z5405,Z652,Z652⟩,⟨(R u96 Z1601 96),Z6218,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2466 48),(R Z7370 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3566⟩,⟨⟨Z924,Z5567,Z924,Z924⟩,⟨Z1912,Z6434,Z1912,Z1912⟩,⟨Z2787,(R (R Z7740 u34 34) u98 98),Z2787,Z2787⟩,Z4676⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5097,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1238 96),Z5800,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2183 u98 98),(R Z6802 u68 68),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3035⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5264,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1456 96),(R Z6040 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2340,(R (R Z7136 u34 34) u98 98),Z2340,Z2340⟩,Z3252⟩,⟨⟨Z678,Z5453,Z678,Z678⟩,⟨(R u96 Z1645 96),(R Z6280 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),(R (R Z7446 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3688⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5624,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1977,(R (R Z6548 u34 34) u98 98),Z1977,Z1977⟩,⟨Z2829,Z7780,Z2829,Z2829⟩,Z4795⟩⟩,⟨⟨⟨Z292,Z5143,Z292,Z292⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5834,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2217,(R Z6861 u68 68),Z2217,Z2217⟩,Z3080⟩,⟨⟨Z508,Z5304,Z508,Z508⟩,⟨(R Z1516 u85 85),Z6100,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2375 112),Z7279,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3333⟩,⟨⟨Z736,Z5484,Z736,Z736⟩,⟨Z1765,Z6320,Z1765,Z1765⟩,⟨Z2647,(R (R Z7527 u34 34) u98 98),Z2647,Z2647⟩,Z3830⟩,⟨⟨Z1028,Z5679,Z1028,Z1028⟩,⟨Z2020,Z6598,Z2020,Z2020⟩,(R Z2892 u118 118),Z4910⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u98 98),Z5030,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5743,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2071 112),Z6696,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2979⟩,⟨⟨(R Z349 u67 67),Z5188,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1360,Z5869,Z1360,Z1360⟩,⟨(R u112 Z2275 112),(R (R Z6998 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3156⟩,⟨⟨Z618,Z5374,Z618,Z618⟩,⟨(R u32 Z1573 32),Z6162,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3454⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5543,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1873,Z6400,Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z7598,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5065,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u85 85),Z5775,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2134,(R (R Z6771 u68 68) u75 75),Z2134,Z2134⟩,Z2999⟩,⟨⟨(R Z405 u68 68),Z5233,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1425 32),(R Z5980 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2315,(R (R (R Z7058 u34 34) u75 75) u98 98),Z2315,Z2315⟩,(R Z3210 u118 118)⟩,⟨⟨Z657,Z5415,Z657,Z657⟩,⟨(R u96 Z1605 96),(R Z6242 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2473 112),(R Z7384 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3595⟩,⟨⟨Z929,Z5581,Z929,Z929⟩,⟨Z1920,Z6446,Z1920,Z1920⟩,⟨Z2807,(R (R Z7747 u34 34) u98 98),Z2807,Z2807⟩,Z4732⟩⟩,⟨⟨⟨Z277,Z5110,Z277,Z277⟩,⟨(R u96 Z1247 96),Z5809,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2187 u98 98),(R Z6810 u68 68),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R Z3046 u115 115)⟩,⟨⟨Z491,Z5272,Z491,Z491⟩,⟨Z1476,Z6052,Z1476,Z1476⟩,⟨Z2344,(R (R Z7192 u34 34) u98 98),Z2344,Z2344⟩,Z3261⟩,⟨⟨Z694,Z5460,Z694,Z694⟩,⟨(R u96 Z1650 96),(R Z6290 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2509 113),(R (R Z7451 u34 34) u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩,⟨⟨Z993,Z5638,Z993,Z993⟩,⟨Z1993,(R (R Z6560 u34 34) u98 98),Z1993,Z1993⟩,⟨(R Z2836 u115 115),Z7819,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4848⟩⟩,⟨⟨⟨Z296,Z5147,Z296,Z296⟩,⟨(R Z1329 u25 25),Z5847,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2236,Z6892,Z2236,Z2236⟩,Z3104⟩,⟨⟨(R u3 Z517 3),Z5308,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1523 32),Z6112,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2385 112),(R Z7298 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3340⟩,⟨⟨Z740,Z5494,Z740,Z740⟩,⟨(R (R Z1814 u67 67) u115 115),Z6340,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7532,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3859⟩,⟨⟨(R Z1041 u68 68),Z5704,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2024,Z6606,Z2024,Z2024⟩,(R u113 (R u89 Z2928 89) 113),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5052,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u21 Z1160 21),Z5747,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2083,Z6706,Z2083,Z2083⟩,Z2987⟩,⟨⟨Z354,Z5203,Z354,Z354⟩,⟨(R Z1381 u25 25),Z5883,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2285 112),Z7002,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3165⟩,⟨⟨Z634,Z5380,Z634,Z634⟩,⟨(R u32 Z1577 32),(R Z6172 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7359 u34 34) u75 75) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3460⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5555,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6412 u34 34) u98 98),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u54 Z2748 54),Z7620,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5069,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1210 32),Z5784,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2146,(R (R (R Z6783 u34 34) u68 68) u98 98),Z2146,Z2146⟩,Z3018⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5253,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1432 32),(R Z6004 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2327,(R (R Z7097 u34 34) u98 98),Z2327,Z2327⟩,Z3229⟩,⟨⟨Z666,Z5423,Z666,Z666⟩,⟨(R u32 Z1627 32),(R Z6257 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2477 112),Z7404,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩,⟨⟨(R Z933 u81 81),Z5585,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u54 Z1927 54),(R (R Z6535 u34 34) u98 98),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2815,(R (R Z7752 u34 34) u98 98),Z2815,Z2815⟩,Z4745⟩⟩,⟨⟨⟨Z284,Z5127,Z284,Z284⟩,⟨(R u89 Z1286 89),Z5814,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2193,(R (R (R Z6840 u34 34) u68 68) u98 98),Z2193,Z2193⟩,Z3054⟩,⟨⟨Z498,Z5284,Z498,Z498⟩,⟨(R Z1489 u25 25),Z6072,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2349 48),(R (R Z7248 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z706,Z5472,Z706,Z706⟩,⟨(R u96 Z1654 96),Z6300,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R Z7491 u34 34) u98 98),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3758⟩,⟨⟨Z1009,Z5647,Z1009,Z1009⟩,⟨Z2009,Z6572,Z2009,Z2009⟩,(R u54 Z2841 54),Z4879⟩⟩,⟨⟨⟨Z300,Z5161,Z300,Z300⟩,⟨(R u89 Z1336 89),Z5852,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R Z2240 u75 75),(R (R (R Z6922 u34 34) u75 75) u98 98),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3115⟩,⟨⟨Z522,Z5313,Z522,Z522⟩,⟨(R u32 Z1534 32),(R (R Z6130 u34 34) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z7310 u34 34) u75 75) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3394⟩,⟨⟨Z748,Z5502,Z748,Z748⟩,⟨Z1824,(R (R Z6361 u34 34) u98 98),Z1824,Z1824⟩,⟨Z2668,Z7542,Z2668,Z2668⟩,Z3863⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5713,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u48 Z2038 48),Z6628,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2936 113),Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4986,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5724,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u48 Z2048 48),Z6660,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2959⟩,⟨⟨Z330,Z5178,Z330,Z330⟩,⟨(R u89 Z1341 89),Z5860,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2255 48),Z6950,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3143⟩,⟨⟨Z588,Z5353,Z588,Z588⟩,⟨(R u96 Z1549 96),Z6140,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),(R Z7318 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3433⟩,⟨⟨(R Z775 u75 75),Z5508,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1850,Z6376,Z1850,Z1850⟩,⟨Z2673,Z7551,Z2673,Z2673⟩,Z3876⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5058,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1180,Z5757,Z1180,Z1180⟩,⟨Z2110,(R Z6722 u68 68),Z2110,Z2110⟩,Z2992⟩,⟨⟨Z378,Z5217,Z378,Z378⟩,⟨(R u89 Z1401 89),Z5951,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2306,Z7009,Z2306,Z2306⟩,Z3181⟩,⟨⟨Z648,Z5393,Z648,Z648⟩,⟨(R u32 Z1582 32),Z6204,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2458 48),(R Z7366 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3514⟩,⟨⟨Z921,Z5563,Z921,Z921⟩,⟨Z1906,Z6421,Z1906,Z1906⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R Z7737 u34 34) u98 98),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4512⟩⟩,⟨⟨⟨Z262,Z5083,Z262,Z262⟩,⟨(R u96 Z1232 96),Z5792,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2168,(R Z6797 u68 68),Z2168,Z2168⟩,Z3028⟩,⟨⟨Z472,Z5261,Z472,Z472⟩,⟨(R u96 Z1450 96),(R Z6028 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2336,(R (R Z7133 u34 34) u98 98),Z2336,Z2336⟩,Z3236⟩,⟨⟨Z671,Z5439,Z671,Z671⟩,⟨(R u32 Z1642 32),(R Z6270 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),Z7420,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3680⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5618,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z6543 u34 34) u98 98),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2823,(R (R Z7766 u34 34) u98 98),Z2823,Z2823⟩,Z4773⟩⟩,⟨⟨⟨Z289,Z5140,Z289,Z289⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5831,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2209,(R (R (R Z6846 u34 34) u68 68) u98 98),Z2209,Z2209⟩,Z3075⟩,⟨⟨Z505,Z5293,Z505,Z505⟩,⟨(R u89 Z1505 89),Z6088,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2361 48),(R (R Z7254 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z723,Z5478,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6313,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R (R Z7523 u34 34) u98 98),Z2628,Z2628⟩,Z3763⟩,⟨⟨Z1019,Z5668,Z1019,Z1019⟩,⟨Z2016,Z6592,Z2016,Z2016⟩,(R Z2887 u118 118),Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5025,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z5733,Z1138,Z1138⟩,⟨(R u112 Z2064 112),Z6672,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z346,Z5185,Z346,Z346⟩,⟨Z1351,Z5865,Z1351,Z1351⟩,⟨(R u112 Z2269 112),(R (R Z6994 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3153⟩,⟨⟨(R Z614 u75 75),Z5368,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1559 96),Z6156,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R Z7325 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3439⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5538,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1869 u68 68),Z6392,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2677 u115 115),(R (R Z7591 u34 34) u98 98),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3880⟩⟩,⟨⟨⟨Z158,Z5062,Z158,Z158⟩,⟨Z1193,Z5767,Z1193,Z1193⟩,⟨Z2130,(R Z6745 u68 68),Z2130,Z2130⟩,Z2996⟩,⟨⟨Z389,Z5227,Z389,Z389⟩,⟨(R u32 Z1419 32),(R (R Z5966 u68 68) u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2312,Z7021,Z2312,Z2312⟩,Z3203⟩,⟨⟨Z653,Z5408,Z653,Z653⟩,⟨(R u96 Z1602 96),Z6224,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2467 48),(R Z7375 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3572⟩,⟨⟨Z925,Z5577,Z925,Z925⟩,⟨Z1917,Z6436,Z1917,Z1917⟩,⟨Z2795,(R (R Z7741 u34 34) u98 98),Z2795,Z2795⟩,Z4692⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5100,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1242 96),Z5801,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2184 u98 98),(R Z6804 u68 68),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3037⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5265,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1457 96),Z6042,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2341,Z7139,Z2341,Z2341⟩,Z3258⟩,⟨⟨Z679,Z5455,Z679,Z679⟩,⟨(R u96 Z1646 96),(R Z6282 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),(R (R Z7447 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3708⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5628,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1989,(R (R Z6554 u34 34) u98 98),Z1989,Z1989⟩,⟨Z2833,Z7781,Z2833,Z2833⟩,Z4802⟩⟩,⟨⟨⟨Z293,Z5144,Z293,Z293⟩,⟨Z1307,Z5836,Z1307,Z1307⟩,⟨Z2223,(R Z6870 u68 68),Z2223,Z2223⟩,Z3100⟩,⟨⟨Z509,Z5305,Z509,Z509⟩,⟨(R u32 Z1520 32),Z6104,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2376 112),(R Z7293 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3335⟩,⟨⟨Z737,Z5486,Z737,Z737⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6324,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2648,(R (R Z7529 u34 34) u98 98),Z2648,Z2648⟩,Z3831⟩,⟨⟨(R Z1036 u68 68),Z5692,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2021,Z6600,Z2021,Z2021⟩,(R u113 Z2921 113),Z4912⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5042,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1147 u118 118),Z5744,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2073 112),Z6698,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2983⟩,⟨⟨(R Z351 u67 67),Z5189,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1369,Z5870,Z1369,Z1369⟩,⟨(R u112 Z2279 112),(R (R Z6999 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3157⟩,⟨⟨Z621,Z5375,Z621,Z621⟩,⟨(R u32 Z1574 32),Z6164,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7355 u34 34) u75 75) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3455⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5547,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6409 u34 34) u98 98),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2719 113),Z7612,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5066,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1203 32),Z5776,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2135,(R (R Z6772 u68 68) u75 75),Z2135,Z2135⟩,Z3005⟩,⟨⟨(R u65 Z437 65),Z5236,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1426 32),(R (R (R Z5989 u34 34) u68 68) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2316,(R (R Z7072 u34 34) u98 98),Z2316,Z2316⟩,Z3211⟩,⟨⟨Z660,Z5416,Z660,Z660⟩,⟨(R u96 Z1606 96),(R Z6244 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),Z7398,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3614⟩,⟨⟨(R Z930 u81 81),Z5582,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1922,Z6448,Z1922,Z1922⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7748 u34 34) u98 98),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4733⟩⟩,⟨⟨⟨Z281,Z5111,Z281,Z281⟩,⟨(R u89 Z1281 89),Z5811,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2188 u98 98),(R Z6811 u68 68),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R Z3047 u115 115)⟩,⟨⟨Z492,Z5280,Z492,Z492⟩,⟨(R u21 Z1480 21),(R (R Z6061 u34 34) u98 98),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2345,Z7196,Z2345,Z2345⟩,Z3262⟩,⟨⟨Z695,Z5462,Z695,Z695⟩,⟨(R u96 Z1651 96),(R Z6292 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2515 113),(R (R Z7452 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3724⟩,⟨⟨Z999,Z5643,Z999,Z999⟩,⟨Z2002,(R (R Z6562 u34 34) u98 98),Z2002,Z2002⟩,⟨(R Z2838 u115 115),Z7827,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4854⟩⟩,⟨⟨⟨Z297,Z5152,Z297,Z297⟩,⟨(R Z1330 u25 25),Z5848,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2237 u75 75),Z6895,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3105⟩,⟨⟨Z518,Z5309,Z518,Z518⟩,⟨(R u32 Z1531 32),Z6116,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2386 112),(R Z7301 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3341⟩,⟨⟨Z741,Z5497,Z741,Z741⟩,⟨(R (R Z1815 u67 67) u115 115),Z6344,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7535,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3860⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5706,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z2025,Z6614,Z2025,Z2025⟩,(R u113 Z2930 113),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5053,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u21 Z1161 21),Z5748,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2084,Z6708,Z2084,Z2084⟩,Z2988⟩,⟨⟨Z366,Z5208,Z366,Z366⟩,⟨(R Z1383 u25 25),Z5887,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2286 112),Z7003,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u54 Z3166 54)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5381,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1578 32),Z6176,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7360 u34 34) u75 75) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3462⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5557,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1899,Z6414,Z1899,Z1899⟩,⟨(R u54 Z2749 54),Z7627,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5070,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1215 32),Z5785,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2158 u34 34),(R Z6784 u68 68),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨(R u65 Z450 65),Z5257,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),(R Z6008 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2329,(R (R Z7128 u34 34) u98 98),Z2329,Z2329⟩,Z3232⟩,⟨⟨Z667,Z5427,Z667,Z667⟩,⟨(R u32 Z1628 32),(R Z6258 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),Z7410,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩,⟨⟨(R Z934 u81 81),Z5586,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u54 Z1932 54),(R (R Z6536 u34 34) u98 98),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2816,(R (R Z7753 u34 34) u98 98),Z2816,Z2816⟩,Z4751⟩⟩,⟨⟨⟨Z285,Z5133,Z285,Z285⟩,⟨(R u89 Z1287 89),Z5815,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2201,(R (R (R Z6841 u34 34) u68 68) u98 98),Z2201,Z2201⟩,Z3055⟩,⟨⟨Z500,Z5287,Z500,Z500⟩,⟨(R u89 Z1498 89),Z6074,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2350 48),(R (R Z7249 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z714,Z5473,Z714,Z714⟩,⟨(R u96 Z1655 96),(R (R Z6309 u34 34) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2550 113),Z7492,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩,⟨⟨Z1014,Z5648,Z1014,Z1014⟩,⟨Z2010,Z6574,Z2010,Z2010⟩,(R u54 Z2852 54),Z4898⟩⟩,⟨⟨⟨Z308,Z5163,Z308,Z308⟩,⟨(R u89 Z1337 89),Z5853,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2241 u75 75),(R Z6923 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3121⟩,⟨⟨Z531,Z5323,Z531,Z531⟩,⟨(R u32 Z1535 32),(R (R Z6132 u34 34) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R Z7311 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3395⟩,⟨⟨Z749,Z5503,Z749,Z749⟩,⟨Z1828,(R (R Z6362 u34 34) u98 98),Z1828,Z1828⟩,⟨Z2669,Z7544,Z2669,Z2669⟩,Z3864⟩,⟨⟨Z1095,Z5714,Z1095,Z1095⟩,⟨(R u48 Z2039 48),Z6637,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u113 (R u89 Z2937 89) 113),Z4964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26395 ok26395)
