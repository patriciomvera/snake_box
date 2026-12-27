import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s32636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020102025499227619388) (lf 8560226083593100328986) (lf 57349)) (node (lf 7084274890716363292816) (lf 86870747414558) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12416622745) (lf 8264952079822667284510) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 130853897093228) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 8781650071668893925418) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 900825487919087680) (lf 97318121824421) (lf 97318121824421)) (node (lf 139100905971869) (lf 9371783753541599313964) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407277777063) (lf 1044913185854963724) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5838725143) (lf 3375413) (lf 5838725143) (lf 5838725143)) (node (lf 61026184060967) (lf 810734804009386014) (lf 61026184060967) (lf 61026184060967)) (node (lf 127008023109831) (lf 9298276029010826690656) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194605) (lf 891816085010481164) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805813403) (lf 3408249) (lf 10805813403) (lf 10805813403)) (node (lf 8855301943827497320616) (lf 1144050654458658936) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080987069898621072) (lf 1153019920428040206) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111830139851395718072385586) (lf 693635713723482132) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1335443) (lf 141304358756543) (lf 792721502595579936) (lf 1335443)) (node (lf 29139809902627) (lf 1008898684836642856) (lf 29139809902627) (lf 29139809902627)) (node (lf 105016045559979) (lf 9371720700947792756776) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585337444088922144) (lf 1044909887320064008) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 6420178585566483398790) (lf 3293453) (lf 891816087560699964) (lf 6420178585566483398790)) (node (lf 8560118009301034107016) (lf 1135017066589290568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12953575599) (lf 9298239971626505338924) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243881) (lf 1153002877057400844) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 18143619751945) (lf 3408193) (lf 18143619751945) (lf 18143619751945)) (node (lf 131403519221903) (lf 1116985076229275688) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399367) (lf 806234502379896840) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485231) (lf 1071971067906097164) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 105014166282395) (lf 94567664803884) (lf 105014166282395) (lf 105014166282395)) (node (lf 31339638464533) (lf 9371720692151699734552) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 1044933530176258074) (lf 14967038151) (lf 14967038151)) (node (lf 8121131109) (lf 8191120062033862934548) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1006706695) (lf 70927023743073) (lf 6494019616045590200356) (lf 1006706695)) (node (lf 125906229502117) (lf 837765197531136046) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311931) (lf 1035920280117739560) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821409) (lf 6272631650169745866760) (lf 17248821409) (lf 17248821409))) (node (node (lf 936845489248256136) (lf 3162395) (lf 999913473734066256) (lf 936845489248256136)) (node (lf 1417261) (lf 1144031962425442390) (lf 1417261) (lf 1417261)) (node (lf 96716463925156082222497824) (lf 9298023803242437673012) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108807751488355205487591464) (lf 999887084514967564) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 101715631349897) (lf 3490133) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416622125) (lf 864790094165835828) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925327) (lf 98418102239244) (lf 1925327) (lf 1925327)) (node (lf 62129856913457) (lf 8559955861018387841038) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8191210140077751713934) (lf 756688309610414104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9002839869819446395028) (lf 6346436651858344083484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159665246360) (lf 936847140192911402) (lf 123159665246360) (lf 123159665246360)) (node (lf 2040055) (lf 999880488385232916) (lf 2040055) (lf 2040055)))) (node (node (node (lf 22541666164743) (lf 141304358969585) (lf 9445669804630327558180) (lf 22541666164743)) (node (lf 15503581351) (lf 1026919680415924276) (lf 15503581351) (lf 15503581351)) (node (lf 106115557187765) (lf 9372080988917983051816) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789605) (lf 8560226073697495678984) (lf 15369789605) (lf 15369789605))) (node (node (lf 46731190542357) (lf 3424553) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926672416781) (lf 1135043454868357240) (lf 59926672416781) (lf 59926672416781)) (node (lf 9445602264933595545760) (lf 9298239982621621616704) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803273) (lf 846770192460890124) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 8043618172539944263818) (lf 3309929) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106114751783081) (lf 1080973871396290632) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040845519) (lf 135805658841100) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363537) (lf 792711606990929934) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88521357631641) (lf 783712106397941788) (lf 88521357631641) (lf 88521357631641)) (node (lf 2023615) (lf 9371756723147742019612) (lf 2023615) (lf 2023615)) (node (lf 16980385949) (lf 1112511167710609488) (lf 16980385949) (lf 16980385949)) (node (lf 16712016057) (lf 6936741468317866606618) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 286727) (lf 17249050869) (lf 1044919783193903130) (lf 286727)) (node (lf 8265006124671624741008) (lf 1080950781316562974) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16711688377) (lf 8855446048566051340318) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 140746079264876) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1269899) (lf 3514795) (lf 8191246178216592326704) (lf 1269899)) (node (lf 97318121808009) (lf 1026926277485690944) (lf 97318121808009) (lf 97318121808009)) (node (lf 9298023808194401697948) (lf 8486403088396713525292) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870068535266394310) (lf 693635708220506124) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268893319) (lf 3408183) (lf 10268893319) (lf 10268893319)) (node (lf 61026049777679) (lf 1008893187614048286) (lf 61026049777679) (lf 61026049777679)) (node (lf 1035945575462789254) (lf 9150621013826612281444) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826438291503) (lf 103361341259788) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914654638229) (lf 3506553) (lf 103914654638229) (lf 103914654638229)) (node (lf 8855301943827363070096) (lf 6641530511643681980440) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14430134419) (lf 846775146168942612) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 6936696429023057936404) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1409359877) (lf 9445881521099734106302) (lf 7674737335355692335136) (lf 1409359877)) (node (lf 55528894341157) (lf 1116985075893731368) (lf 55528894341157) (lf 55528894341157)) (node (lf 138001394393243) (lf 8264952085320225423400) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248821471) (lf 5460875831733246869512) (lf 17248821471) (lf 17248821471))) (node (node (lf 7600842271574514024582) (lf 3260687) (lf 1071960072790048828) (lf 7600842271574514024582)) (node (lf 1342104577880981547) (lf 125353654517844) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12819325087) (lf 9372080991117006307372) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642341) (lf 891797393312530444) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10330428900450345598984) (lf 3211591) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 131404458746027) (lf 837764098355052588) (lf 131404458746027) (lf 131404458746027)) (node (lf 13490512009) (lf 1112516660436992008) (lf 13490512009) (lf 13490512009)) (node (lf 9372026984762366017710) (lf 1071978764487606284) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122606352326799) (lf 109960827592776) (lf 122606352326799) (lf 122606352326799)) (node (lf 93091568007182266614972436) (lf 8265006119719660945432) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 1044933530578911264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 7674638249566820237332) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4764917767) (lf 70926889590881) (lf 6936768495413189017636) (lf 4764917767)) (node (lf 8412490009117514285188) (lf 1008901983371526190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064438813) (lf 9298167911833444024360) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345375905) (lf 738665112927502344) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1543675923) (lf 3293467) (lf 1071971067906326608) (lf 1543675923)) (node (lf 59926672416811) (lf 1117015862219309152) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197744801) (lf 8855446060660679245876) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608659657) (lf 1153009474127265804) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (node (lf 35737416605737) (lf 1116991673299042356) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925259) (lf 108863664209932) (lf 1925259) (lf 1925259)) (node (lf 70926084186217) (lf 6272613639069771235342) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 53328528793629) (lf 864774700667502616) (lf 53328528793629) (lf 53328528793629)) (node (lf 516119) (lf 6862963500321660567580) (lf 516119) (lf 516119)) (node (lf 136354475868312) (lf 1153019922307088426) (lf 136354475868312) (lf 136354475868312)) (node (lf 2039929) (lf 1153002877058121748) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740205152082650513412) (lf 141304224686273) (lf 1071946878650515492) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 1135006071473012788) (lf 26940786663433) (lf 26940786663433)) (node (lf 139100906021045) (lf 9150368781461153497132) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443547813) (lf 1071931485487726600) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980732527781374738436) (lf 3244331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 59927477723149) (lf 756688309945958424) (lf 59927477723149) (lf 59927477723149)) (node (lf 1867976) (lf 9372081002112122585152) (lf 1867976) (lf 1867976)) (node (lf 9150666052579048063176) (lf 1044928579017981964) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 18143888236565) (lf 3342701) (lf 18143888236565) (lf 18143888236565)) (node (lf 132504104607919) (lf 1144031962760986710) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 806229005224329230) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 891790798793261070) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 106113677910169) (lf 85771235786780) (lf 106113677910169) (lf 106113677910169)) (node (lf 9076653869361316282518) (lf 8265105201110486532124) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16913219740) (lf 114357196128336) (lf 16913219740) (lf 16913219740)) (node (lf 1702429936701104186) (lf 8781415875692177211418) (lf 1702429936701104186) (lf 1702429936701104186))))) (node (node (node (node (lf 1138821) (lf 1153060609606975676) (lf 7305649331493499338784) (lf 1138821)) (node (lf 2886000675) (lf 774711504212951080) (lf 2886000675) (lf 2886000675)) (node (lf 9150449853405299277976) (lf 6641602578033813061672) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918370892693662) (lf 720650709317550088) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1171471) (lf 3227913) (lf 8560226095687728234544) (lf 1171471)) (node (lf 128104447385737) (lf 1135012668542779456) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592303) (lf 9150593961442522431532) (lf 4362592303) (lf 4362592303)) (node (lf 9076870067985174806694) (lf 792714901499052044) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671546503) (lf 3522871) (lf 10671546503) (lf 10671546503)) (node (lf 97318524510375) (lf 783718703803252776) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120453641) (lf 9372063014101892137072) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584177088541540398) (lf 999907975236206604) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 846764701413228692) (lf 3342715) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 417827) (lf 9150287705672744402968) (lf 417827) (lf 417827)) (node (lf 186924762046484) (lf 1044916485397217300) (lf 186924762046484) (lf 186924762046484)) (node (lf 2056403) (lf 720657311487754260) (lf 2056403) (lf 2056403)))) (node (node (node (lf 2483200005) (lf 2105473) (lf 936836690671697952) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 864785695783780396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9224227824150620029098) (lf 9150449844055423057960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321377) (lf 6051198663690790535176) (lf 15101321377) (lf 15101321377))) (node (node (lf 114909770817679) (lf 3195157) (lf 936857581392625734) (lf 114909770817679)) (node (lf 129204361732267) (lf 138547794247764) (lf 129204361732267) (lf 129204361732267)) (node (lf 17114325151) (lf 9150449847353957941294) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 1071941381091704844) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 88520954929289) (lf 3490121) (lf 88520954929289) (lf 88520954929289)) (node (lf 7010555477762724118670) (lf 1035922481959714860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1908937) (lf 98416222961676) (lf 1908937) (lf 1908937)) (node (lf 9372022478413690945710) (lf 1153049056546455564) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606218076303) (lf 125353990381668) (lf 122606218076303) (lf 122606218076303)) (node (lf 134702859493557) (lf 9372026936926361485336) (lf 134702859493557) (lf 134702859493557)) (node (lf 16711868617) (lf 806241101328810020) (lf 16711868617) (lf 16711868617)) (node (lf 16712114357) (lf 8560136008302017871892) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 13355786375) (lf 70926889394241) (lf 792723701618835492) (lf 13355786375)) (node (lf 1368103) (lf 1135002772938129454) (lf 1368103) (lf 1368103)) (node (lf 68723839311925) (lf 9150611973642008690728) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772459235) (lf 8191147077034557440008) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161191059) (lf 3277089) (lf 8781695136252470034526) (lf 14161191059)) (node (lf 33538124898317) (lf 1117018061242564708) (lf 33538124898317) (lf 33538124898317)) (node (lf 141300197728433) (lf 9298023806540972556346) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835915977) (lf 891802890870751244) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1270046982769180699) (lf 3318163) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 11216124826914795126824) (lf 1008911879311720512) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 892941) (lf 114357195898892) (lf 892941) (lf 892941)) (node (lf 62129722499121) (lf 720654012952870926) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 35736342732825) (lf 1026904287253135384) (lf 35736342732825) (lf 35736342732825)) (node (lf 1515687) (lf 9371720694350722990108) (lf 1515687) (lf 1515687)) (node (lf 1794203) (lf 1071955129416925232) (lf 1794203) (lf 1794203)) (node (lf 13872496543863466164280) (lf 7674566195271317061658) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 92918464454791) (lf 9482770504547611443392) (lf 7674638261661448142890) (lf 92918464454791)) (node (lf 57727112224777) (lf 102263910203450) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557138605) (lf 7379508371979579588652) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029942616135) (lf 720654007852449804) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 810733705035423890) (lf 3359023) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 103915728511141) (lf 1080947483117223960) (lf 103915728511141) (lf 103915728511141)) (node (lf 1867908) (lf 8855473093253559795784) (lf 1867908) (lf 1867908)) (node (lf 9150666052578913616040) (lf 846773490995822604) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 33537051025429) (lf 3285391) (lf 33537051025429) (lf 33537051025429)) (node (lf 106114751766673) (lf 1080989264559079524) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353737) (lf 806241099852414990) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731804336) (lf 1152999578523238414) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 88521223381137) (lf 1116978478823964700) (lf 88521223381137) (lf 88521223381137)) (node (lf 8120639541) (lf 6346436652957855711262) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 1153057308252569680) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 8560081968405024210970) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1204359) (lf 141304358985967) (lf 8191120068630932701216) (lf 1204359)) (node (lf 15235063971) (lf 864783496760524840) (lf 15235063971) (lf 15235063971)) (node (lf 67623924883483) (lf 8264916056523206393896) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332689952801) (lf 846751500762972168) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1215997190170861574) (lf 3178765) (lf 8781650074967428808752) (lf 1215997190170861574)) (node (lf 8560118009301034123428) (lf 1008916277022687304) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8523341883) (lf 8855473077860397006892) (lf 8523341883) (lf 8523341883)) (node (lf 57731273498697) (lf 999880487445102604) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1253401) (lf 3309885) (lf 1253401) (lf 1253401)) (node (lf 97318524477583) (lf 963862688898400296) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399367) (lf 98415417589768) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735783) (lf 1153030364848504844) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 52229017165847) (lf 83572548526104) (lf 52229017165847) (lf 52229017165847)) (node (lf 1466531) (lf 7084306412609045069848) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 806234503587856410) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1728691) (lf 8560027921910960783380) (lf 1728691) (lf 1728691)))) (node (node (node (lf 11074183301) (lf 70927023841345) (lf 999887085454999584) (lf 11074183301)) (node (lf 95119098552453) (lf 1116987274916986924) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548349) (lf 8412616109902717845544) (lf 1548349) (lf 1548349)) (node (lf 2105569) (lf 6272586614173472079880) (lf 2105569) (lf 2105569))) (node (node (lf 114910844559497) (lf 3408153) (lf 1071965570348187718) (lf 114910844559497)) (node (lf 8633859947400709554314) (lf 1035945571368353878) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 70922862567473) (lf 9372026949020989390894) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129453998121) (lf 792721498568917004) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 101715631349909) (lf 3293521) (lf 101715631349909) (lf 101715631349909)) (node (lf 8781505959783715618958) (lf 1144008873016803372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399305) (lf 135800423710732) (lf 14027399305) (lf 14027399305)) (node (lf 62129856946257) (lf 5682263785514463297550) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191075032088930599054) (lf 138548129915004) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 134702859460757) (lf 7895918118056491204636) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101141145) (lf 98417297424420) (lf 15101141145) (lf 15101141145)) (node (lf 1135043461982748852) (lf 936830093601931284) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 13355901063) (lf 70926084087873) (lf 891802893421166628) (lf 13355901063)) (node (lf 6912598055) (lf 900818890849321012) (lf 6912598055) (lf 6912598055)) (node (lf 68723570810925) (lf 9150666016837537234984) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 846751503984590856) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3227941) (lf 1071984262045859944) (lf 1220629)) (node (lf 26941055082509) (lf 1135033559263707238) (lf 26941055082509) (lf 26941055082509)) (node (lf 141300197695649) (lf 9298167925027583557696) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789388457) (lf 90167201529868) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 102815008776339) (lf 3490145) (lf 102815008776339) (lf 102815008776339)) (node (lf 97318524526761) (lf 1135012668878323776) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448463) (lf 127555362160652) (lf 14027448463) (lf 14027448463)) (node (lf 70926083956785) (lf 8191120058735328051214) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10625756950164884652056) (lf 1134990678310223896) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1466535) (lf 7896017197248293535772) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 1044943977214443590) (lf 14698569883) (lf 14698569883)) (node (lf 16712114409) (lf 6493992588950267789338) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 8191246174918057443370) (lf 110512261177481)) (node (lf 89464347790445215167578120) (lf 1080966174479351866) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 139101174472877) (lf 9371756731943835041836) (lf 139101174472877) (lf 139101174472877)) (node (lf 108203214782563847118569510) (lf 846754799297871884) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1237015) (lf 3178801) (lf 1237015) (lf 1237015)) (node (lf 103365905588388) (lf 85771571331100) (lf 103365905588388) (lf 103365905588388)) (node (lf 1468229558448218118) (lf 8855473106447699329120) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15772442795) (lf 1044931877552914444) (lf 15772442795) (lf 15772442795))) (node (node (lf 33537319477261) (lf 3359091) (lf 33537319477261) (lf 33537319477261)) (node (lf 132504104607913) (lf 1117024658647875696) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670280) (lf 999897533097164814) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1153054011328954544) (lf 6936669407425293664276) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 123708011454621) (lf 783713205909569566) (lf 123708011454621) (lf 123708011454621)) (node (lf 8120639529) (lf 7084324430306089467934) (lf 8120639529) (lf 8120639529)) (node (lf 1576312652513853470) (lf 1112519964743286878) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 16846250171) (lf 7674737332057157451802) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 155653) (lf 17249050875) (lf 936833392136814618) (lf 155653)) (node (lf 8264866511433774596240) (lf 963857191004717086) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 16711622837) (lf 8486313008707584557086) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 135805658841196) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 7379454317793767399558) (lf 3416479) (lf 1071950177185398826) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 105562445086784) (lf 128104447402149) (lf 128104447402149)) (node (lf 139100905906333) (lf 8855301941074556616748) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608413863) (lf 78072573444108) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 84023517438318590189256710) (lf 3391797) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 61026184060943) (lf 837756401773658142) (lf 61026184060943) (lf 61026184060943)) (node (lf 1035945575865450695) (lf 9372063005305799114848) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13429788193594314358828) (lf 936852081955274764) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 103914386186389) (lf 3424633) (lf 103914386186389) (lf 103914386186389)) (node (lf 8855234388183685070992) (lf 1144052853481914492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 738671710735466516) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 6051252713483388846100) (lf 2056437) (lf 2056437)))) (node (node (node (lf 729663413244969092) (lf 140204578824415) (lf 8191201133424225517600) (lf 729663413244969092)) (node (lf 29140078370853) (lf 1026913083346157608) (lf 29140078370853) (lf 29140078370853)) (node (lf 105016045559963) (lf 7379481348182792060968) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585337444088807456) (lf 74774038544392) (lf 1585337444088807456) (lf 1585337444088807456))) (node (node (lf 7600770206283894702214) (lf 3162383) (lf 936852083834486844) (lf 7600770206283894702214)) (node (lf 1400875) (lf 1144024265844047944) (lf 1400875) (lf 1400875)) (node (lf 12953575583) (lf 9372026947921477763116) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755017) (lf 720660604922314764) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 31337759285257) (lf 3440961) (lf 31337759285257) (lf 31337759285257)) (node (lf 96218744414351) (lf 1144006673993547816) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035271) (lf 806237800914829320) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 1153035862406725644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357582479) (lf 98965711314996) (lf 88521357582479) (lf 88521357582479)) (node (lf 33538661720085) (lf 8412526029114077249560) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038103) (lf 806234503990509600) (lf 14967038103) (lf 14967038103)) (node (lf 8121131093) (lf 8560054943508725055508) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1543577607) (lf 70927023743041) (lf 6936741473815424745508) (lf 1543577607)) (node (lf 125905692565637) (lf 864786795295408174) (lf 125905692565637) (lf 125905692565637)) (node (lf 33539064504365) (lf 1144006672785244200) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821457) (lf 6493992579054663139336) (lf 17248821457) (lf 17248821457))) (node (node (lf 936845490254913678) (lf 3195163) (lf 8781650092559614853200) (lf 936845490254913678)) (node (lf 26941055131685) (lf 1026943869671735392) (lf 26941055131685) (lf 26941055131685)) (node (lf 96718788228421268288241696) (lf 8265042163909842763828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205353373736) (lf 1044923081459761164) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10805780617) (lf 3359063) (lf 10805780617) (lf 10805780617)) (node (lf 35737416622121) (lf 1008905282241953844) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695883) (lf 135801497583628) (lf 1695883) (lf 1695883)) (node (lf 70926084202577) (lf 666610817424326670) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1318945) (lf 783709907374686232) (lf 1318945) (lf 1318945)) (node (lf 9002857884217955877012) (lf 6641584557038233780252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354475983000) (lf 1044933531249999914) (lf 136354475983000) (lf 136354475983000)) (node (lf 2089207) (lf 1044916484659019796) (lf 2089207) (lf 2089207)))) (node (node (node (lf 40134926082057) (lf 141304358772929) (lf 999889284478255140) (lf 40134926082057)) (node (lf 15503515783) (lf 1035926879670681652) (lf 15503515783) (lf 15503515783)) (node (lf 106115557187741) (lf 7084333445201925619756) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443580645) (lf 936823496532164616) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801155093) (lf 3457321) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538124849165) (lf 1144050654123114616) (lf 33538124849165) (lf 33538124849165)) (node (lf 9445602264933595480224) (lf 9372026958916594040896) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136905372803241) (lf 891806189405683724) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 8043618171440365453450) (lf 3195245) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97318524493969) (lf 1144024266179592264) (lf 97318524493969) (lf 97318524493969)) (node (lf 14966972559) (lf 140749501890572) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363505) (lf 8560136005003482988558) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88521357631633) (lf 810733704162213916) (lf 88521357631633) (lf 88521357631633)) (node (lf 1368215) (lf 7084387479601361141788) (lf 1368215) (lf 1368215)) (node (lf 16913268954) (lf 1112516665268830288) (lf 16913268954) (lf 16913268954)) (node (lf 9445854497302812360888) (lf 7305676349792728727578) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 286739) (lf 141304224719037) (lf 1071941381092376602) (lf 286739)) (node (lf 8265006124671490523280) (lf 1116979578335592478) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12416524441) (lf 9371954882630858309662) (lf 12416524441) (lf 12416524441)) (node (lf 8265145767599913156766) (lf 639585914816921608) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1400971) (lf 3383707) (lf 891809490490933296) (lf 1400971)) (node (lf 128104984289445) (lf 1035933476740448320) (lf 128104984289445) (lf 128104984289445)) (node (lf 9298023808194401632412) (lf 8412724198492798189612) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266394278) (lf 720657306387382284) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14429659287) (lf 3424567) (lf 14429659287) (lf 14429659287)) (node (lf 91277957943850287122169894) (lf 1080950781652107294) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1035945575865442438) (lf 9150666049822886068324) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1648386740367253606) (lf 1071960072789655564) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 10805813397) (lf 3539321) (lf 10805813397) (lf 10805813397)) (node (lf 1466419) (lf 6862891440528599253016) (lf 1466419) (lf 1466419)) (node (lf 119861130453138) (lf 936847138716516372) (lf 119861130453138) (lf 119861130453138)) (node (lf 2056439) (lf 7674566191972782178324) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 9445881521099733975230) (lf 8560181050895361425440) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 1134999474403246120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911211163) (lf 7379562412976084877352) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 639585921125171208) (lf 15101321377) (lf 15101321377))) (node (node (lf 88520417992841) (lf 3293455) (lf 1153024867290677308) (lf 88520417992841)) (node (lf 1342104577746755618) (lf 126453166162004) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 17114325179) (lf 9150422825756193669166) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227529) (lf 936833390257324044) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10330428900450345582600) (lf 3227975) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 131403384971407) (lf 864785696119324716) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712329) (lf 98415418376200) (lf 1712329) (lf 1712329)) (node (lf 8855513644349823500462) (lf 1153043558988234764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122608365609119) (lf 9664815188) (lf 122608365609119) (lf 122608365609119)) (node (lf 93091568025196665124454420) (lf 9298023787849274884120) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101255881) (lf 98417028988960) (lf 15101255881) (lf 15101255881)) (node (lf 7852433461) (lf 8191147083631627206676) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9597689991) (lf 70926889590849) (lf 7305703376888051138596) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 1035923581135798318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570860077) (lf 9371954888128416448552) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 7674611221371986198536) (lf 1859683) (lf 1859683))) (node (node (lf 1812111379) (lf 3326235) (lf 1153035862406955088) (lf 1812111379)) (node (lf 33538124898341) (lf 1135030260728823904) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115557171377) (lf 9150593965840568942644) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608659625) (lf 765702099425329164) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 32437673631771) (lf 3162463) (lf 32437673631771) (lf 32437673631771)) (node (lf 62125695672361) (lf 864793392700719162) (lf 62125695672361) (lf 62125695672361)) (node (lf 128657491869834) (lf 108859637678092) (lf 128657491869834) (lf 128657491869834)) (node (lf 62129722695761) (lf 7305631307199385174030) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 35736342749209) (lf 83572212531224) (lf 35736342749209) (lf 35736342749209)) (node (lf 93696104730989123072213014) (lf 7084324429206577840156) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1827035) (lf 891811144321777712) (lf 1827035) (lf 1827035)) (node (lf 13872528070710259515496) (lf 6272613645666841002010) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 79791760605869319544422404) (lf 9482770506747171700960) (lf 1153011673151143972) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 1144013270727770164) (lf 57727112241161) (lf 57727112241161)) (node (lf 103916399599773) (lf 9371729710346070769708) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099005867797004452) (lf 1152996279988355080) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 99516339658901) (lf 3260715) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390292645) (lf 774702708455473176) (lf 97318390292645) (lf 97318390292645)) (node (lf 1638532) (lf 9371954905720602493000) (lf 1638532) (lf 1638532)) (node (lf 9150666052579048063144) (lf 93465736462348) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 18143888236557) (lf 3162479) (lf 18143888236557) (lf 18143888236557)) (node (lf 132503030849681) (lf 1080987065535823968) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192777) (lf 806232303759261710) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789224625) (lf 936826795067047950) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 106113677910161) (lf 1008892087766876188) (lf 106113677910161) (lf 106113677910161)) (node (lf 1515577) (lf 9371909845535072895004) (lf 1515577) (lf 1515577)) (node (lf 16913268892) (lf 135803645558864) (lf 16913268892) (lf 16913268892)) (node (lf 17114833147) (lf 7305703371390492999706) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 7674584212968361459744) (lf 1204357)) (node (lf 6644129827) (lf 783718703467708456) (lf 6644129827) (lf 6644129827)) (node (lf 1531963) (lf 7084324435803647606824) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 738665108095467528) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 148436083138566) (lf 3260681) (lf 936845486764720176) (lf 148436083138566)) (node (lf 128105521225897) (lf 1144019867797536832) (lf 128105521225897) (lf 128105521225897)) (node (lf 4362592287) (lf 8486529189186280128556) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 846758097832804364) (lf 1908841) (lf 1908841))) (node (node (lf 14429708439) (lf 3359035) (lf 14429708439) (lf 14429708439)) (node (lf 105015240155307) (lf 810740301567524904) (lf 105015240155307) (lf 105015240155307)) (node (lf 57729259986953) (lf 9372081028500401651824) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090855) (lf 1044943972181000204) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (node (lf 417811) (lf 6420178589958019465240) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 98416223682580) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 6936714443421567451156) (lf 2056371) (lf 2056371)))) (node (node (node (lf 10000343173) (lf 70927023841401) (lf 8781587015776552484896) (lf 10000343173)) (node (lf 88255274414894044227608580) (lf 94567328809004) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9224227824150620029082) (lf 9371810772940340330536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025113761) (lf 8191020976244990836744) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 114910844559503) (lf 3227925) (lf 8781587036667273412678) (lf 114910844559503)) (node (lf 102815948431523) (lf 139647305891924) (lf 102815948431523) (lf 102815948431523)) (node (lf 1581121) (lf 9371810776238875213870) (lf 1581121) (lf 1581121)) (node (lf 57731139051561) (lf 1153006175592333324) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10805780631) (lf 3178833) (lf 10805780631) (lf 10805780631)) (node (lf 8781505959783715651750) (lf 1080958478233501740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1646729) (lf 98416625664012) (lf 1646729) (lf 1646729)) (node (lf 1974385) (lf 130849266565132) (lf 1974385) (lf 1974385))) (node (node (lf 122606218043535) (lf 126453502009446) (lf 122606218043535) (lf 122606218043535)) (node (lf 101716973625493) (lf 6198817663272125448220) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430052505) (lf 846775147242684452) (lf 14430052505) (lf 14430052505)) (node (lf 16980549861) (lf 846758101054357524) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 10134610055) (lf 70926621089889) (lf 846766897147379748) (lf 10134610055)) (node (lf 2751782947) (lf 1144009972192886830) (lf 2751782947) (lf 2751782947)) (node (lf 35738221912093) (lf 8855473075661373751336) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 792708308456046600) (lf 15772475619) (lf 15772475619))) (node (node (lf 10403111059) (lf 3326241) (lf 1071978764487721054) (lf 10403111059)) (node (lf 59927477723179) (lf 1135032459752079460) (lf 59927477723179) (lf 59927477723179)) (node (lf 141300197728417) (lf 8486511185782886891584) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608430249) (lf 936838887815544844) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1270046982634954770) (lf 3342687) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 11216124835161333678124) (lf 1035933477075992640) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027448519) (lf 135803645329420) (lf 14027448519) (lf 14027448519)) (node (lf 70926084153425) (lf 9445453619753585475598) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 53330676293661) (lf 1035911486507892760) (lf 53330676293661) (lf 53330676293661)) (node (lf 1515671) (lf 6862999529118679597084) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 103366106382396) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259417144) (lf 8191075029336124031002) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 110511187370119) (lf 9482761497348356702400) (lf 792727000153718826) (lf 110511187370119)) (node (lf 57728186064937) (lf 963872584167505978) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115557138589) (lf 8855247897879028072492) (lf 106115557138589) (lf 106115557138589)) (node (lf 57731273252903) (lf 738668406630367244) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 810731505810817156) (lf 3408175) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 96768634470564) (lf 1143997877900525592) (lf 96768634470564) (lf 96768634470564)) (node (lf 1630279) (lf 9150620998433449492552) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 891809487940616204) (lf 16040943843) (lf 16040943843))) (node (node (lf 33537051025421) (lf 3309935) (lf 33537051025421) (lf 33537051025421)) (node (lf 132504104607917) (lf 1144039659342381156) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085524113) (lf 846775145766289422) (lf 123709085524113) (lf 123709085524113)) (node (lf 1085498367650955440) (lf 5903651739295679725588) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 106113677893785) (lf 1134992877333479452) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362543145) (lf 6641584558137745408030) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 1044957171353976926) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816747) (lf 792718204060696602) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335431) (lf 141304358985951) (lf 8560054950105794822176) (lf 1335431)) (node (lf 11476983971) (lf 900812293779554344) (lf 11476983971) (lf 11476983971)) (node (lf 94902964506261946789871642) (lf 8412490009113151242280) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 70925010329633) (lf 891787497707765768) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 87420906365063) (lf 3195149) (lf 1044931877821808688) (lf 87420906365063)) (node (lf 8560081976655523119240) (lf 1035937874786959432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4228243487) (lf 9150620983040286703660) (lf 4228243487) (lf 4228243487)) (node (lf 57731273498665) (lf 1044916484389896204) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 18143619768341) (lf 3326269) (lf 18143619768341) (lf 18143619768341)) (node (lf 131403519221927) (lf 1026913083681701928) (lf 131403519221927) (lf 131403519221927)) (node (lf 1646791) (lf 74774776741896) (lf 1646791) (lf 1646791)) (node (lf 132507192058031) (lf 999913472794427404) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52229017165839) (lf 85771571781660) (lf 52229017165839) (lf 52229017165839)) (node (lf 1466515) (lf 7379454317788934766616) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 846775146571595802) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056518695862450) (lf 738671709997269012) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1220741) (lf 70927023808625) (lf 1044923081728786464) (lf 1220741)) (node (lf 125905692598437) (lf 1135001673426501676) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026805) (lf 8486403086197690269736) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843361) (lf 7674539163777948139528) (lf 1843361) (lf 1843361))) (node (node (lf 114910844690577) (lf 3424537) (lf 1153030364848816198) (lf 114910844690577)) (node (lf 8633913991695816810634) (lf 1080981567642140758) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 70922862567457) (lf 9298276001523035996206) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500509225) (lf 846764694902669324) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10805780629) (lf 3342673) (lf 10805780629) (lf 10805780629)) (node (lf 8781505959233624260750) (lf 864786795630952494) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 98417296834572) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856946225) (lf 5903624714399380570126) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140627843104918) (lf 139647641542782) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6936804533563976614036) (lf 8264852999531353325596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950489) (lf 1153019921904435236) (lf 16711950489) (lf 16711950489)) (node (lf 991351) (lf 8781587009179482718228) (lf 991351) (lf 991351)))) (node (node (node (lf 13356032135) (lf 141304359002361) (lf 9445624768634053771300) (lf 13356032135)) (node (lf 11745435815) (lf 98965375320116) (lf 11745435815) (lf 11745435815)) (node (lf 95509714830349899919622172) (lf 9372026945722454507560) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 59930430971941) (lf 7674737322161552801800) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 29138736029715) (lf 3309861) (lf 1153049056546488424) (lf 29138736029715)) (node (lf 59926672416805) (lf 1117024658312331376) (lf 59926672416805) (lf 59926672416805)) (node (lf 141300197630113) (lf 9371954901322555981888) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899593) (lf 1071946878649925644) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 120409073901723) (lf 3514795) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751783085) (lf 1144019868133081152) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 12013371404) (lf 14966972615) (lf 14966972615)) (node (lf 141303419363561) (lf 765690009226657806) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10625756967207516225564) (lf 1143997877564981272) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1466519) (lf 8264952078723155656732) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 108863664521286) (lf 16846119067) (lf 16846119067)) (node (lf 16712114361) (lf 7674584209669826576410) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 6198790635083801870468) (lf 3227907) (lf 936842188229836842) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 1116994971498381370) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 139101174472861) (lf 7084387488397454164012) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777123) (lf 891790796242665484) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1677910035) (lf 3211569) (lf 1677910035) (lf 1677910035)) (node (lf 1433647) (lf 1080949682140479516) (lf 1433647) (lf 1433647)) (node (lf 12027736550504451858438) (lf 9150666047623862812768) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16846250155) (lf 96764271394828) (lf 16846250155) (lf 16846250155))) (node (node (lf 33537050976269) (lf 3391859) (lf 33537050976269) (lf 33537050976269)) (node (lf 132503030800529) (lf 1135039057157390448) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008921229322158224) (lf 1044933529370951694) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958563) (lf 7674539170375017906196) (lf 958563) (lf 958563))) (node (node (lf 106113677861009) (lf 810734803673841694) (lf 106113677861009) (lf 106113677861009)) (node (lf 8120639513) (lf 6641611579735509680158) (lf 8120639513) (lf 8120639513)) (node (lf 1576329145255452702) (lf 127555362193512) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 16846119099) (lf 8191246166121964421146) (lf 16846119099) (lf 16846119099)))))) (node (node (node (node (node (lf 286725) (lf 141304224768189) (lf 999883786920116250) (lf 286725)) (node (lf 8265006124671624773784) (lf 1008893187278503966) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953526441) (lf 9371756724247253647390) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612319) (lf 140746079174707) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 7379454317793767399556) (lf 3449251) (lf 1153014971686027306) (lf 7379454317793767399556)) (node (lf 128104984289447) (lf 963875882702389312) (lf 128104984289447) (lf 128104984289447)) (node (lf 7084401006900703232156) (lf 9298023798844391161900) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143526599) (lf 1071934784021839884) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893331) (lf 3506485) (lf 10268893331) (lf 10268893331)) (node (lf 61027123585067) (lf 86871082958878) (lf 61027123585067) (lf 61027123585067)) (node (lf 963883583378350214) (lf 9372081019704308629600) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1957999) (lf 999902477677985804) (lf 1957999) (lf 1957999))) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (node (lf 8855301943827497320592) (lf 6198808653873847435288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 806237801720135700) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 6272613642368306118676) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1089541) (lf 140203773386943) (lf 8560136014899087638560) (lf 1089541)) (node (lf 55528357437477) (lf 1035920282600914984) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399583387) (lf 9297942731852075089960) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 1071931485486940168) (lf 1843423) (lf 1843423))) (node (node (lf 7600842263877932630150) (lf 3211535) (lf 999902478617788476) (lf 7600842263877932630150)) (node (lf 32438747504683) (lf 117657073008724) (lf 32438747504683) (lf 32438747504683)) (node (lf 17114341567) (lf 9298276000423524368428) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 738675003700232204) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10330428900450345598996) (lf 3547567) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 131403384971431) (lf 783720902826508332) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614601) (lf 936847137911209992) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773255855) (lf 1044957166320730124) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 122606352326807) (lf 102264246198330) (lf 122606352326807) (lf 122606352326807)) (node (lf 93091568025198314593337380) (lf 9150395792063801491480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 806237802525442080) (lf 14430036119) (lf 14430036119)) (node (lf 8121131061) (lf 765693307761541140) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 4764803079) (lf 70927023611969) (lf 7674611236765148987428) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 95666840436782) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064504349) (lf 8855446054063609479208) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101206689) (lf 6936714436824497684488) (lf 15101206689) (lf 15101206689))) (node (node (lf 936845490254913672) (lf 3244315) (lf 1044949470007853136) (lf 936845490254913672)) (node (lf 33538393350187) (lf 1035951068926492768) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691323553) (lf 8855337974269622157364) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789404901) (lf 87968178241548) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12416458905) (lf 3408215) (lf 12416458905) (lf 12416458905)) (node (lf 62125695688745) (lf 1026919680751468596) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925339) (lf 103366105989132) (lf 1925339) (lf 1925339)) (node (lf 70926084202545) (lf 6272586617472006963214) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 18144022470681) (lf 810731505138958360) (lf 18144022470681) (lf 18144022470681)) (node (lf 466967) (lf 7379454319987958022172) (lf 466967) (lf 466967)) (node (lf 136353804779672) (lf 98417700077610) (lf 136353804779672) (lf 136353804779672)) (node (lf 2023655) (lf 9445777882225291624468) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9740061028098481635332) (lf 141304224751857) (lf 8781650068370359042084) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 1080962875944468532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139101174472891) (lf 8486285994806401679404) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705812644005) (lf 999873891315466248) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 59927477723173) (lf 1144052853146370172) (lf 59927477723173) (lf 59927477723173)) (node (lf 9445602264933327044768) (lf 9298276011418640646208) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789159081) (lf 936842186350477324) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 8043618172539877081226) (lf 3244397) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 132503030849705) (lf 131951059927124) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040714383) (lf 140754065293324) (lf 16040714383) (lf 16040714383)) (node (lf 132507191877809) (lf 846754802519474190) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 106113677910173) (lf 837755301926486044) (lf 106113677910173) (lf 106113677910173)) (node (lf 2023591) (lf 837755298235498524) (lf 2023591) (lf 2023591)) (node (lf 15034171548) (lf 114356457701427) (lf 15034171548) (lf 15034171548)) (node (lf 2056315) (lf 8560054946807259938842) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1161947396767268868) (lf 17249050813) (lf 1153006175593005082) (lf 1161947396767268868)) (node (lf 1335331) (lf 1134993976845107230) (lf 1335331) (lf 1335331)) (node (lf 16711622825) (lf 8855473070163815612446) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194654) (lf 666607512983797768) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 3020136461) (lf 3178761) (lf 8781541988576371720240) (lf 3020136461)) (node (lf 101716168319113) (lf 1080969473014235200) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564735) (lf 8486511174787770613804) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 738671705165299724) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10671546515) (lf 3473719) (lf 10671546515) (lf 10671546515)) (node (lf 91277957943850287122137102) (lf 1144001176435408926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646665) (lf 9150666050922397696102) (lf 1646665) (lf 1646665)) (node (lf 1648379043718676526) (lf 1153024867290284044) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (node (lf 434227) (lf 7084252369413516525592) (lf 434227) (lf 434227)) (node (lf 186924762046546) (lf 1112503467102568468) (lf 186924762046546) (lf 186924762046546)) (node (lf 2023603) (lf 8191075026037589147668) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1409392645) (lf 9445881518900173848766) (lf 891800694397911072) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 1144006673658003496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 138001260044443) (lf 8265006128515753967656) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101321425) (lf 5682263782215928414216) (lf 15101321425) (lf 15101321425))) (node (node (lf 114908697059465) (lf 3326223) (lf 8191291226307494019142) (lf 114908697059465)) (node (lf 96218878664867) (lf 131950724382804) (lf 96218878664867) (lf 96218878664867)) (node (lf 12819226783) (lf 8265006131814288850990) (lf 12819226783) (lf 12819226783)) (node (lf 62129454227497) (lf 1044919782924828684) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 88520954929301) (lf 3293511) (lf 88520954929301) (lf 88520954929301)) (node (lf 131403384938639) (lf 94567664353324) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638077641) (lf 98415820259340) (lf 15638077641) (lf 15638077641)) (node (lf 9372026984762365821102) (lf 127550597431308) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421577519247) (lf 117657408987222) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916265447589) (lf 8855446045267516456984) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950551) (lf 135800424333344) (lf 16711950551) (lf 16711950551)) (node (lf 16980582645) (lf 792714905525813268) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 10134560903) (lf 70926889525345) (lf 7674638258362913259556) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 1080959577409585198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221977645) (lf 8486529186987256873000) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913040483) (lf 765686710691774472) (lf 6913040483) (lf 6913040483))) (node (node (lf 10134659219) (lf 3178785) (lf 9445804936808404729936) (lf 10134659219)) (node (lf 24741897609229) (lf 1144037459983581280) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115557171361) (lf 9372026952319524274228) (lf 106115557171361) (lf 106115557171361)) (node (lf 136905372803303) (lf 792723697592205324) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10404224882845128286226) (lf 3211615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 62126769446953) (lf 1008908580776837178) (lf 62126769446953) (lf 62126769446953)) (node (lf 893009) (lf 114354578415628) (lf 893009) (lf 893009)) (node (lf 62129722695729) (lf 8191075022739054264334) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 53328528793625) (lf 963853892469833752) (lf 53328528793625) (lf 53328528793625)) (node (lf 1515699) (lf 774704903452196892) (lf 1515699) (lf 1515699)) (node (lf 1794259) (lf 1044933531652653104) (lf 1794259) (lf 1794259)) (node (lf 113643749955258445950943288) (lf 6493974574551758274586) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 9740205152083657170950) (lf 9482770506747171569856) (lf 9445804912619148918820) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 864793392365174842) (lf 26940786647049) (lf 26940786647049)) (node (lf 139100906021037) (lf 6862999537914772619308) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 666610811518697484) (lf 1892455) (lf 1892455))) (node (node (lf 6641530511650192507012) (lf 3309867) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915728511147) (lf 810731505474502680) (lf 103915728511147) (lf 103915728511147)) (node (lf 15302459524) (lf 8486529204579442917448) (lf 15302459524) (lf 15302459524)) (node (lf 9150634525732254580904) (lf 1071950177184858124) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 33537319477275) (lf 3211631) (lf 33537319477275) (lf 33537319477275)) (node (lf 106114751766697) (lf 1117015862554853472) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513271053890756680) (lf 806234502782550030) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419117745) (lf 1044913186124136462) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 123705863954577) (lf 1035913685531148316) (lf 123705863954577) (lf 123705863954577)) (node (lf 3825639465) (lf 9371954881531346681884) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 1071971072536854608) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 7674638252865355120666) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1335429) (lf 70927023726687) (lf 738678307067035680) (lf 1335429)) (node (lf 11208532131) (lf 810740301231980584) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399019) (lf 7379472340983537303592) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 765686706262343688) (lf 1843297) (lf 1843297))) (node (node (lf 148437156880390) (lf 3293449) (lf 8560289146082511536176) (lf 148437156880390)) (node (lf 128104984289417) (lf 109960491597896) (lf 128104984289417) (lf 128104984289417)) (node (lf 4228341807) (lf 9150611975841031946284) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243941) (lf 891794094777597964) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14429642887) (lf 3391803) (lf 14429642887) (lf 14429642887)) (node (lf 97318524510351) (lf 864783497096069160) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874249) (lf 9372081032898448162936) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735787) (lf 108858899480588) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18144022454287) (lf 3416479) (lf 18144022454287) (lf 18144022454287)) (node (lf 1482931) (lf 6346436649659320827928) (lf 1482931) (lf 1482931)) (node (lf 52232641470535) (lf 135799619026964) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795)))) (node (node (node (lf 11074084997) (lf 70927023841393) (lf 9445669802431304302624) (lf 11074084997)) (node (lf 125905424130211) (lf 1008900883859898412) (lf 125905424130211) (lf 125905424130211)) (node (lf 9224218816401005428890) (lf 900812290088566824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490593) (lf 8559955857719852957704) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 97317584773257) (lf 3227927) (lf 9445669823322025230406) (lf 97317584773257)) (node (lf 129205167055019) (lf 1008923973604081750) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738356162593) (lf 9150620984139798331438) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642313) (lf 738678302235164684) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268893321) (lf 3244369) (lf 10268893321) (lf 10268893321)) (node (lf 8781442908838841073806) (lf 1116987275252531244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638012041) (lf 135800021008396) (lf 15638012041) (lf 15638012041)) (node (lf 62129856946281) (lf 140746079174668) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122608365592719) (lf 131951060148336) (lf 122608365592719) (lf 122608365592719)) (node (lf 134702591025317) (lf 6641539521041959993372) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711868569) (lf 936847139790258212) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 7674737328758622568468) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11208351879) (lf 70926621089857) (lf 7674737337554715590692) (lf 11208351879)) (node (lf 3154452519) (lf 837768496066019380) (lf 3154452519) (lf 3154452519)) (node (lf 68723839311917) (lf 9150620980841263448104) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 8781442887394336833544) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161240211) (lf 3178789) (lf 1153043558988349534) (lf 14161240211)) (node (lf 59926403964941) (lf 1080990363735162982) (lf 59926403964941) (lf 59926403964941)) (node (lf 106115288670369) (lf 8855446067257749012544) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905372803301) (lf 999889283538255884) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1270046982769172498) (lf 3375457) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 11216124835161333678120) (lf 1080969473349779520) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14966989007) (lf 122057803939852) (lf 14966989007) (lf 14966989007)) (node (lf 70926084153393) (lf 6493992582353198022670) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 53330676293657) (lf 1080947482781679640) (lf 53330676293657) (lf 53330676293657)) (node (lf 2023609) (lf 7084360458003596869660) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 135802303381564) (lf 16846151899) (lf 16846151899)) (node (lf 141303956283625) (lf 8560009910810986151962) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 110511187370117) (lf 3162371) (lf 846770195682263082) (lf 110511187370117)) (node (lf 57727649128457) (lf 1008908580441292858) (lf 57727649128457) (lf 57727649128457)) (node (lf 139101174472885) (lf 9150395803058917769260) (lf 139101174472885) (lf 139101174472885)) (node (lf 61029808136231) (lf 765690004797243404) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 810733704834072708) (lf 3440943) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103365905588394) (lf 711654512695427100) (lf 103365905588394) (lf 103365905588394)) (node (lf 56630687899719) (lf 9150666034429723279432) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846282987) (lf 936845484885409804) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143888187405) (lf 3342703) (lf 18143888187405) (lf 18143888187405)) (node (lf 132503030833297) (lf 1080990364070707302) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178546321) (lf 891811142040076302) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731607728) (lf 6051225691885624573972) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 106113677893777) (lf 1144000076588236828) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362543129) (lf 7379454321087469649950) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 122057804054622) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 8781442897289941483546) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 1204363) (lf 141304358887647) (lf 765699904831307808) (lf 1204363)) (node (lf 15235113123) (lf 92368305553448) (lf 15235113123) (lf 15235113123)) (node (lf 94905178124558541550665770) (lf 8855211866882985787432) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010214945) (lf 936823494652559368) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 96217938927759) (lf 3244301) (lf 1071953475720282160) (lf 96217938927759)) (node (lf 8560118005452542083208) (lf 1080973871060746312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8523341855) (lf 9371981911925203976236) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642343) (lf 81371108376588) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13745439023113) (lf 3350935) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015240155279) (lf 1035920282936459304) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638012103) (lf 806222407751811080) (lf 15638012103) (lf 15638012103)) (node (lf 140203907735727) (lf 1044949469739221004) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52228882915343) (lf 86871083409438) (lf 52228882915343) (lf 52228882915343)) (node (lf 1482805) (lf 8855193843688383250456) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 936847139119169562) (lf 14967038163) (lf 14967038163)) (node (lf 2007157) (lf 6494019607249497178132) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1351813) (lf 70927023808609) (lf 1071944679627259936) (lf 1351813)) (node (lf 125906229469349) (lf 1144008872681259052) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222026797) (lf 8855337967672552390696) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821457) (lf 693629116653715464) (lf 17248821457) (lf 17248821457))) (node (node (lf 792721505079378056) (lf 3473689) (lf 9445804931310846591046) (lf 792721505079378056)) (node (lf 8633913990596238000266) (lf 1117010364661170262) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 35737953509409) (lf 7084387492795500675124) (lf 35737953509409) (lf 35737953509409)) (node (lf 108807751488355205487820872) (lf 891800691847462924) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10268876937) (lf 3375445) (lf 10268876937) (lf 10268876937)) (node (lf 1450033) (lf 1080959577745129518) (lf 1450033) (lf 1450033)) (node (lf 15638012041) (lf 98417699536908) (lf 15638012041) (lf 15638012041)) (node (lf 70926084202601) (lf 6051198666989325418510) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8191210140627843104910) (lf 702645114081869848) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9002857885867424759972) (lf 9297870667660967264284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711753881) (lf 806241101731463210) (lf 16711753881) (lf 16711753881)) (node (lf 974951) (lf 9445669795834234535956) (lf 974951) (lf 974951)))) (node (node (node (lf 7305658333200028598407) (lf 141304359002353) (lf 936838889694953508) (lf 7305658333200028598407)) (node (lf 15503532199) (lf 963869285632622644) (lf 15503532199) (lf 15503532199)) (node (lf 95509714816837451367415836) (lf 9298275998224501112872) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638241507) (lf 891787500258377736) (lf 15638241507) (lf 15638241507))) (node (node (lf 46732801122323) (lf 3375401) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538393350157) (lf 1135039056821846128) (lf 33538393350157) (lf 33538393350157)) (node (lf 7121298999747529801888) (lf 9150620994035402981440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835899561) (lf 1153011673150554124) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6862900449933387776138) (lf 3359079) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97318524526737) (lf 1008916277358231624) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714439) (lf 16576774156) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074449) (lf 9445498655749859262478) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10625756967207516225560) (lf 711654512359882780) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564839) (lf 8412526031313100505116) (lf 1564839) (lf 1564839)) (node (lf 16980386011) (lf 1112519963132674118) (lf 16980386011) (lf 16980386011)) (node (lf 17249018089) (lf 738675008532152346) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 7379382255801213173892) (lf 3260675) (lf 8560289142783976652842) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 1135009370007896122) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 103915996946589) (lf 8486340038001930223660) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608643271) (lf 936826793187459084) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2080579607) (lf 3244337) (lf 2080579607) (lf 2080579607)) (node (lf 26941189349391) (lf 756691608480841758) (lf 26941189349391) (lf 26941189349391)) (node (lf 1468229559387742214) (lf 9298240000213807661152) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1126030764498763946) (lf 1071953475719790604) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 88521223397525) (lf 3252619) (lf 88521223397525) (lf 88521223397525)) (node (lf 132504104607889) (lf 1144046256412147824) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360086160) (lf 98415821029390) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1007699) (lf 8191048004439824875540) (lf 1007699) (lf 1007699))) (node (node (lf 123708011454617) (lf 837756401438113822) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953526453) (lf 8855220868584682405918) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932668993566) (lf 1071984266676387944) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 2072701) (lf 8560181047596826542106) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155655) (lf 16980598973) (lf 8781650062872800903194) (lf 155655)) (node (lf 8265006124671624773776) (lf 1035914785042776094) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953526425) (lf 8855301933377975222302) (lf 12953526425) (lf 12953526425)) (node (lf 140202699579551) (lf 140749501890668) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1171595) (lf 3482023) (lf 846773494217146416) (lf 1171595)) (node (lf 101716705222821) (lf 1008911878976176192) (lf 101716705222821) (lf 101716705222821)) (node (lf 9298023808194401697964) (lf 9371810775139363586092) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 1152999578522468364) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10671562903) (lf 3359031) (lf 10671562903) (lf 10671562903)) (node (lf 61026049810447) (lf 963857191340261406) (lf 61026049810447) (lf 61026049810447)) (node (lf 1035941177416278150) (lf 8855473108646722584676) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856897071) (lf 1044938474622779404) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12684861595) (lf 3473785) (lf 12684861595) (lf 12684861595)) (node (lf 8855301943827497287824) (lf 6420169582758764707864) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14698602707) (lf 792714906264010772) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 6493974571253223391252) (lf 2007251) (lf 2007251)))) (node (node (node (lf 872488965) (lf 9445881521099734106334) (lf 846764698124124192) (lf 872488965)) (node (lf 55528894308389) (lf 1080956278874701864) (lf 55528894308389) (lf 55528894308389)) (node (lf 138001394393259) (lf 7379508369780556333096) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101321425) (lf 1152996279987568648) (lf 15101321425) (lf 15101321425))) (node (node (lf 7600842271574581174410) (lf 3244303) (lf 1044938474891575356) (lf 7600842271574581174410)) (node (lf 1342097980676988962) (lf 123154631229524) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 12819325103) (lf 9372062976718496792620) (lf 12819325103) (lf 12819325103)) (node (lf 57731273269289) (lf 792718200033984524) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10330428896601853558792) (lf 3162439) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015105904783) (lf 810742500590780460) (lf 105015105904783) (lf 105015105904783)) (node (lf 15638012103) (lf 1044933528968298504) (lf 15638012103) (lf 15638012103)) (node (lf 9372026984762366017742) (lf 122053039210508) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014166282383) (lf 105562781081664) (lf 105014166282383) (lf 105014166282383)) (node (lf 93091568025198314593337364) (lf 9371756720948718764056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631495) (lf 936847139521822752) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 7305703368091958116372) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4764852231) (lf 70926889590897) (lf 765702103854563364) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 963865987097739310) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 68723570860085) (lf 9150593959243499175976) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821409) (lf 7674584199774221926408) (lf 17248821409) (lf 17248821409))) (node (node (lf 1204243) (lf 3277083) (lf 8781695128555888640080) (lf 1204243)) (node (lf 26941055131661) (lf 1080987065200279648) (lf 26941055131661) (lf 26941055131661)) (node (lf 141300197744817) (lf 8412724202890844700724) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835916005) (lf 1071944679626637324) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6789122479188201341064) (lf 3424599) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446959) (lf 1080962876280012852) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794187) (lf 108856349188108) (lf 1794187) (lf 1794187)) (node (lf 62129856716849) (lf 693632415188598798) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 35736342749213) (lf 837753102903230488) (lf 35736342749213) (lf 35736342749213)) (node (lf 417815) (lf 6641602571436743295004) (lf 417815) (lf 417815)) (node (lf 1117015867253129368) (lf 1071955129014272042) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023639) (lf 1071938082557493268) (lf 2023639) (lf 2023639)))) (node (node (node (lf 9740205143286557491204) (lf 141304224751809) (lf 1044925280752042020) (lf 9740205143286557491204)) (node (lf 1384489) (lf 1116991672963498036) (lf 1384489) (lf 1384489)) (node (lf 103916399665309) (lf 8855220876281263800364) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638241445) (lf 1044909887589253128) (lf 15638241445) (lf 15638241445))) (node (node (lf 83417800140907063963435012) (lf 3195179) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 59926403915789) (lf 702645114417414168) (lf 59926403915789) (lf 59926403915789)) (node (lf 9445602263833815416992) (lf 9372062987713613070400) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835670185) (lf 999892582073188364) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (node (lf 106114751783057) (lf 1008923973939626070) (lf 106114751783057) (lf 106114751783057)) (node (lf 8781650092566125265038) (lf 806225706689396750) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419314385) (lf 8560181040999756775438) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88521357598865) (lf 864776899690758172) (lf 88521357598865) (lf 88521357598865)) (node (lf 2023575) (lf 8855301932278463594524) (lf 2023575) (lf 2023575)) (node (lf 138553499271324) (lf 114361222660176) (lf 138553499271324) (lf 138553499271324)) (node (lf 8389615675) (lf 765696606296424474) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1106053) (lf 16980549821) (lf 6272631663363885400096) (lf 1106053)) (node (lf 2885984291) (lf 1144001176099864606) (lf 2885984291) (lf 2885984291)) (node (lf 16711622809) (lf 9372026940224896368670) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161129118) (lf 693629111150673928) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1206988891270258692) (lf 3211529) (lf 8191291214212866113584) (lf 1206988891270258692)) (node (lf 128105521160357) (lf 1116998270033264704) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362592315) (lf 8855446056262632734764) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266164902) (lf 765693303332175884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14429642899) (lf 3506487) (lf 14429642899) (lf 14429642899)) (node (lf 91277957943849737030778894) (lf 774711504548495400) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 57729796874311) (lf 9298276037806919712880) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648386740367253550) (lf 936857579513495564) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (node (lf 483379) (lf 8412417942723020161048) (lf 483379) (lf 483379)) (node (lf 1531287650685304852) (lf 1044933529773604884) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056419) (lf 8560009907512451268628) (lf 2056419) (lf 2056419)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 8191291205416773091360) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 783720902490964012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7010609527555859234970) (lf 8855301938875533361192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821471) (lf 5903624711100845686792) (lf 17248821471) (lf 17248821471))) (node (node (lf 97317584773263) (lf 3178773) (lf 8560226107782356140102) (lf 97317584773263)) (node (lf 102816082665643) (lf 136348770959444) (lf 102816082665643) (lf 102816082665643)) (node (lf 17114325167) (lf 8486367060699206123566) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738633) (lf 84669643309068) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268893333) (lf 3342663) (lf 10268893333) (lf 10268893333)) (node (lf 131404458745999) (lf 1008900884195442732) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399305) (lf 135799215603724) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762097385646) (lf 1071984262045827084) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 105014032031887) (lf 123154967126112) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916265447573) (lf 9371954879332323426328) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101255833) (lf 806237802793877540) (lf 15101255833) (lf 15101255833)) (node (lf 16712114405) (lf 7305757411287486660628) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11208302727) (lf 70926889525313) (lf 8191147092427720228900) (lf 11208302727)) (node (lf 8412526040113757855876) (lf 1116988374428614702) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221977629) (lf 8855464068462118993960) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 7674638242969750470664) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403094675) (lf 3211553) (lf 1044957166589247582) (lf 10403094675)) (node (lf 59926403964965) (lf 1080989264223535204) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115557105825) (lf 8855301948771138011194) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789404841) (lf 846766893925957644) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1270031589472165906) (lf 3277151) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11215908654132681343016) (lf 1080966174814896186) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 663565) (lf 114361222430732) (lf 663565) (lf 663565)) (node (lf 70926084186161) (lf 8560009904213916385294) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 53330676293663) (lf 1008889888743620632) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564857) (lf 8855211860285916020764) (lf 1564857) (lf 1564857)) (node (lf 2056411) (lf 98418102730800) (lf 2056411) (lf 2056411)) (node (lf 13872528070710259515448) (lf 6936696432321592819738) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 9740205152083657170948) (lf 9482770506746634698944) (lf 6936768498711723900970) (lf 9740205152083657170948)) (node (lf 57727649128485) (lf 900822189384204346) (lf 57727649128485) (lf 57727649128485)) (node (lf 139100906021021) (lf 7084360466799689891884) (lf 139100906021021) (lf 139100906021021)) (node (lf 57731273482311) (lf 693632409685573644) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 702645114753925252) (lf 3326251) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103915460059301) (lf 837753103238774808) (lf 103915460059301) (lf 103915460059301)) (node (lf 15302459524) (lf 9150611991234194735176) (lf 15302459524) (lf 15302459524)) (node (lf 9150666052579047833768) (lf 1153014971685486604) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 15944730714125) (lf 3260783) (lf 15944730714125) (lf 15944730714125)) (node (lf 132503030833321) (lf 1144037460319125600) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 806237801317482510) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731804368) (lf 1071934784022609934) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 123708011454623) (lf 1080949681804935196) (lf 123708011454623) (lf 123708011454623)) (node (lf 3825639449) (lf 9372026939125384740892) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 1112519963803762768) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599003) (lf 8191147086930162090010) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1138823) (lf 69827243532351) (lf 6494019613846566944800) (lf 1138823)) (node (lf 11476967587) (lf 837761898996252712) (lf 11476967587) (lf 11476967587)) (node (lf 33539064422427) (lf 774711500521963560) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010329681) (lf 792708304429219848) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 148437157003279) (lf 3326217) (lf 999895881548021808) (lf 148437157003279)) (node (lf 6789194545579406164104) (lf 963880280748900424) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4228341791) (lf 9371972904725949218860) (lf 4228341791) (lf 4228341791)) (node (lf 66527500755045) (lf 936830091722391564) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7895918115861830975622) (lf 3178813) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131403519221931) (lf 900812294115098664) (lf 131403519221931) (lf 131403519221931)) (node (lf 1477237857751474246) (lf 74770213339144) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 132507192090799) (lf 1071965570347876364) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 52229017165851) (lf 3383707) (lf 52229017165851) (lf 52229017165851)) (node (lf 1532083) (lf 6641584554839210524696) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 806232304564568090) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 8191093040436098662420) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1122437) (lf 70927023841377) (lf 8560289137286418513952) (lf 1122437)) (node (lf 99517413531813) (lf 1080958477897957420) (lf 99517413531813) (lf 99517413531813)) (node (lf 9224227823600260169882) (lf 8265042157312772997160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843409) (lf 666607518889443336) (lf 1843409) (lf 1843409))) (node (node (lf 114909770817673) (lf 3375385) (lf 8781650087062056714310) (lf 114909770817673)) (node (lf 6862972516324592599178) (lf 1026938372113596502) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738221944865) (lf 9371981913024715604014) (lf 35738221944865) (lf 35738221944865)) (node (lf 66528037642281) (lf 765699900402040844) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 88520954912905) (lf 3260753) (lf 88520954912905) (lf 88520954912905)) (node (lf 8781505959783715651726) (lf 1135001673762045996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15638077641) (lf 98417028366348) (lf 15638077641) (lf 15638077641)) (node (lf 70926084202605) (lf 1153052355081388044) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7010483411371519295630) (lf 136349106659448) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103915996881045) (lf 7084261378811794538524) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950537) (lf 1044933530847346724) (lf 16711950537) (lf 16711950537)) (node (lf 16443547829) (lf 891794097328144404) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355835527) (lf 70926620958785) (lf 8191246171619522560036) (lf 13355835527)) (node (lf 6912548903) (lf 864790093830291508) (lf 6912548903) (lf 6912548903)) (node (lf 33538661785629) (lf 9371981909726180720680) (lf 33538661785629) (lf 33538661785629)) (node (lf 1053968771944571042) (lf 7674692286165279014920) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 7748434236364146507923) (lf 3195173) (lf 9445804944504986124382) (lf 7748434236364146507923)) (node (lf 33538393350181) (lf 1117019160754192486) (lf 33538393350181) (lf 33538393350181)) (node (lf 141300197695665) (lf 9150593972437638709312) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789388489) (lf 1044925280483049484) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 102815008792731) (lf 3440993) (lf 102815008792731) (lf 102815008792731)) (node (lf 11216124835161333661736) (lf 1116998270368809024) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16040730831) (lf 135804584968204) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 738668411462385678) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10625612834976808796184) (lf 1116976279800709144) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1564851) (lf 810733700471226396) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 1112503470458011718) (lf 14967070875) (lf 14967070875)) (node (lf 17249018101) (lf 720660610022637594) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 92919001391241) (lf 3195139) (lf 7674737340853250474026) (lf 92919001391241)) (node (lf 89464347826477860678582308) (lf 1035930178205564986) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557073053) (lf 9297969755648862617644) (lf 106115557073053) (lf 106115557073053)) (node (lf 108203214782563847118798886) (lf 792711602964119564) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 810733705035423876) (lf 3457327) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 103365704237220) (lf 810733704497758236) (lf 103365704237220) (lf 103365704237220)) (node (lf 1468220762355195910) (lf 1144046255204073556) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040943787) (lf 999895880608120844) (lf 16040943787) (lf 16040943787))) (node (node (lf 33537319477269) (lf 3482023) (lf 33537319477269) (lf 33537319477269)) (node (lf 106114751733905) (lf 1144040758854008934) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353681) (lf 936847138313863182) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464106941382832) (lf 6272586620770541846548) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 123705863938193) (lf 756691608145297438) (lf 123705863938193) (lf 123705863938193)) (node (lf 3825541145) (lf 6641602572536254922782) (lf 3825541145) (lf 3825541145)) (node (lf 1576329145255452758) (lf 1071978769118249054) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17114816699) (lf 846761399589240858) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1335435) (lf 141304358887615) (lf 7674638256163890004000) (lf 1335435)) (node (lf 1351717) (lf 963862688562855976) (lf 1351717) (lf 1351717)) (node (lf 94905178124558541550665754) (lf 9150359772062875484200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401457250336) (lf 999873890375270408) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 113811198828687) (lf 3260685) (lf 1153018270220910640) (lf 113811198828687)) (node (lf 8560118009301034123400) (lf 1117002668079775816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953575611) (lf 9150666019036560490540) (lf 12953575611) (lf 12953575611)) (node (lf 62129454243913) (lf 1071938082556772364) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 18143619768329) (lf 3375425) (lf 18143619768329) (lf 18143619768329)) (node (lf 131404458762415) (lf 1080956279210246184) (lf 131404458762415) (lf 131404458762415)) (node (lf 13490512009) (lf 666607519627640840) (lf 13490512009) (lf 13490512009)) (node (lf 140203773485287) (lf 114356457701388) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 88521357615247) (lf 92368641548328) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538930286613) (lf 9371702677753190219800) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134471) (lf 999897533902471194) (lf 14430134471) (lf 14430134471)) (node (lf 8389599349) (lf 7674611227969055965204) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1105927) (lf 70927023808577) (lf 1153009474127888416) (lf 1105927)) (node (lf 125905424130181) (lf 810743599766863918) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738222026781) (lf 9150485872852442087464) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101206689) (lf 720650714417987592) (lf 15101206689) (lf 15101206689))) (node (node (lf 936836693155233928) (lf 3490073) (lf 8560289163674697580624) (lf 936836693155233928)) (node (lf 8633913991695749628042) (lf 1135024763170685014) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 70922862469153) (lf 9297996781644673400884) (lf 70922862469153) (lf 70922862469153)) (node (lf 108807456308923179341512744) (lf 936836688792256524) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12416393365) (lf 3391829) (lf 12416393365) (lf 12416393365)) (node (lf 26941189365801) (lf 837768496401563700) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794255) (lf 135801094881292) (lf 1794255) (lf 1794255)) (node (lf 62129856913489) (lf 7305577264003856629774) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140627843072142) (lf 711652313336627224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9002857885867424759956) (lf 9371657643955939688476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354475983048) (lf 846775147645337642) (lf 136354475983048) (lf 136354475983048)) (node (lf 974935) (lf 8560289130689348747284) (lf 974935) (lf 974935)))) (node (node (node (lf 1122313) (lf 141304359002305) (lf 8781587017975575740452) (lf 1122313)) (node (lf 15503515811) (lf 1008905281906409524) (lf 15503515811) (lf 15503515811)) (node (lf 95509714830349899516968988) (lf 9372062974519473537064) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108474425509) (lf 8781541966586139164680) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 29139004497941) (lf 3408169) (lf 29139004497941) (lf 29139004497941)) (node (lf 59927477755949) (lf 1144046256076603504) (lf 59927477755949) (lf 59927477755949)) (node (lf 9445602264933595545776) (lf 9150666030031676768320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474212521) (lf 792726996127137804) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 8043492070650799079562) (lf 3457383) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 132503030849709) (lf 1035937875122503752) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893165199) (lf 130853897093132) (lf 13893165199) (lf 13893165199)) (node (lf 132507192074417) (lf 7674638246268285353998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10625756967207516209176) (lf 756690508633669660) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564823) (lf 9150395794262824747036) (lf 1564823) (lf 1564823)) (node (lf 16980336797) (lf 999913478498795600) (lf 16980336797) (lf 16980336797)) (node (lf 17249018041) (lf 6494019610548032061466) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 7379454313395251101828) (lf 3293443) (lf 999892583013138474) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 1144016569262653498) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 139100905971885) (lf 9297996777246626889772) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777095) (lf 999877188910170124) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5838675991) (lf 3309873) (lf 5838675991) (lf 5838675991)) (node (lf 61026184060971) (lf 774706006990356510) (lf 61026184060971) (lf 61026184060971)) (node (lf 127008023060679) (lf 9372026976508780085344) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 1153018270220419084) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 103914654638235) (lf 3375481) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084346957107568115856) (lf 1135043455203901560) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1080987069898670224) (lf 1071955127135223822) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811059) (lf 8559982885914686996500) (lf 811059) (lf 811059))) (node (node (lf 123708011454609) (lf 864777999202385950) (lf 123708011454609) (lf 123708011454609)) (node (lf 12416622761) (lf 7896017198347805163550) (lf 12416622761) (lf 12416622761)) (node (lf 1576329145188270110) (lf 1153049059969204328) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 70926889492541) (lf 8191291202118238208026) (lf 70926889492541) (lf 70926889492541)))))))
set_option maxRecDepth 524288 in
private def p32636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a7c29e86d715a226dc1ba837d017e28e454781c3044a0fcc248827711c2221449184c10872115421e8ae1229e29ea8bcc607038145de56485470a862a3c8a188510f862b843f58827105212c430551758a1a45c600884eaa2b30e5c3e187f70f3511c613d90dd00224564238516d951208945184ad5872a0ef2238c33d144e0954238808700be26d405f81c300222ab427587d90fc21f0434985b70da216f42d88ac715aa275455d87bd01fe45b4445894321d617b42f885ef14122b7c258882ca2db0fdc45b88dd024a09dc06c80e3043e29948abc395078111c65138255067a1a4c00b801108e245b42dd9156a2db0cf400b801122da45c403f80b522e7106c2a380890bc617940c8848308f60e028b8c547010e26d48b780bea2db289c12a80170022455e4ea808107ee09f44718887117a26d45568087017e070c094812b01fa038450481e313dd11c634985b70da216f42d88ac715aa27545568abb0f7a0fdc2c280ff04fa2374471888b110e250c45e85990c3604a213dd0dd22ae151c043916d0a6e09ec02f847114522a7c4db80630aee02f44eb916f83e21792238c53708e1439e5158a1910a22882837c9cf13b221444e446ed9352018c4cc427ba2da14dc13d84718daa0cda20dc017002204f4040427b88e245b429b8693011628a43768a4f04aa09ec51c833f083645bc7cec8df20e60b9c76f48df859a0b3c77d441b9452293c51c833f04aa022c044801f0022087c1228279072a237444588f11226106c46f82a514f610bc8a790e5093e2b845718839151d237e04590731dbe1186174906e883728e452783b7083627c4240846708e62b8453d8a8f0fce43b220dc439072a28e4527816708362b8446f8a8f08c229ec24a82a519571f9c20ec38f0839237e57080890966124441c848b15c61fdc873441b8872293c045847508d22a3c6558a7b071e0a9420d8edf02de3e7213dc08b05ea0bcc21c821f0482299c1c683ed04f6237c4418903074a1eac5574471a2da1b343628a4f22e211c45648577136d45c65688a29003e00441248a39044a0cfc8b7c08b2083414476682d5208111c6045801f00220bd4179824b08e211fc547885115c1456636a86e109d943768ac90dd22ae1d748b6d16922da459c4db516d810e005c00889b7018245ae29e8080a2d31b543708336a2cf021c06081430185455e2a18087002e004456d915722ce020403f85bb028615e406151678a86021c4da9165817a03048b0c6450af1455e043853d0a6e03044da50dda2b21c142a38543010e0c7c3af8a2715b61f048ab805f21ba2a7403189d5136a16d42dd83670af22b1c54680bf108a21440f38adf15ba182c3f5882aa1bb0cf434986d10db616f456a8acf13aa1ef412b83f721ba26d44ae835d111628dc46e822504ed455e3af8a27067a1c143499157153a1b4436d85bd15aa2b3c4ea87bd04ae0fdc86e827d12ba265c46e51578f821d7c513831f067a1c1434985490a86455c363872715aa1ef412b89b506ce2a341f9827d11ba238c445888712ba22f433c84f5157616b42da8ac713aa21440ea8add02521fac07e882b0c0e28228aec84515194566045808700220cd48ae850d22b2458456d91638d8e13b28b0c36b0d9a26da8aec08b010e0cd48ae836b136e1b844d4515d8116021c19a8adb153a1f042db8ac722ba2a341b389b4a2b3022c0438335067a1a4c8ab9159144e2b6c56a82570f821ef44da8367151a0fcc8ae8ac70b7616b44ea8aad1576018c07f84f50b0a09f42cd88dd22bf265c4a1515d90a2211456e8adf095e456e3f58828a2b30dac36a89b69c83022c7098e4105aa39228abc50d066f00442764335866a0f7419b51558c7604ec0c5820aa2a7022c10b82b8842b085413251518ba2057a1ddc3950775453e1cb87f1086930ce3c7866a89cf0e5c21744e389ce0f3c2714c31986630b441e8c30a29b336c67f88551a05343e66f8d0f107234428a5c18b0bc9218e43184a510554526205829e898f135c26383e892c316842824881910225828a3c405053e45161ee84de861b0c341e588f5130a242a8a1cae3159221145475141880a102c10448f792ee23da150c25d0d1d0a6e14d83d1054144fe08381050c16151c011513d810e029289dc6a30d76289289cc261226f193c345513594361a9454d51338a26444a898c98d11c9239e18b872a90f321e447382a6a25f0654896c047012544ae3d9879aa25300ac1388068a24f220447648db92a2236a892c5d30f35448e87a82a6a243263c473511f8082025288ec04722370c0c04a5119812a43d687a88e6a22f15642be51158bae152a889c04500d1444617f82a6a21f101c27249458f0225144ca897a924f2634493510d91ae263c447510b87962404884c997120d441e09081d8a20b23944c68898a207011c04a51018aae15f287fc89921fb263445150fb911a43e64c688c0a1ef230c87ac98f114943ce44e88d992fa2362878c559014943be2a0857a92b3256c4ac50ed891e0e3c152843d083943ae2c28598a1d3158439750e78f8612ac21b882905461c1418550e589561fdc219423f8aca02a211ac235047e008a356c7c30e46098434846958d2a34343568c548d2b1a5434d8c58a1c7097434550e18b52042c2e450df85260a141f44cab891e124465550dd8c9a19da3e5c7bb0f95) (ReplayFast.packedGroup 6 0x1fac3f183cf105509e6043862d0c6202fa112c7c110b2213450c8a2b081204d63d687e280ff089403f8a2904f216d409a899e8b6b1f042dd85b5144221644268a1914561ab625287eb0d5a20aa09ac73304f245ec3ec8087026a02fc060863b144221644268a191456133c18dc7eb102109e60438a2d1082210c5108a190b7604d44cf81ff0c6e02fa03fc22522fa01fc13c8ae31082210c5648a8f136e021c00881ff017e14f42754279810e007400882790dda1b444d98843150e16ec2db89c9026a2a0c54080bf00c618c40f681f713fe0c6c4f349b3810e00740088acd0b7616dc09a89db15662a8c05f80630c6207b40fb8a0f01de38cc4fa46ed90b2210454946d1934e210c4dd427984f216ec2de86d1137621044d746d18e66459c0fd916306ce45ca13cc08b0112021c09a82790da202fc0fa81eb06ce0dc426281ff099e139c36d884113d628145248a350dda29d236dc08b011227d45078a53147a1bb453f46d1933226ec4208835135e26e42db89a900c617841a5c9ab13320074008899b01de38bc070863103de38a44ce4279810e007400880c1137626644208835135e26e42db89ab1352018c13c84e30c6207bc0fc899d13360c6e0778e3284f3007c008847508f209144d189a104460d2c721407fa2fa08942a380871c5a129413c807f026a0c6c06089b7135e1f8442684df137211ec2f2431b863601fc09a82791c5a12948be82250116022436886db099e139c53d89b703ea07ac1b3837113e2282c5278a390ddb052c22482a51fc11b6e043841a8da304d425287330a92151c043801f003a1f843ec86d10db616c432b858b0dda21344d984e1017e403c3e185470a86022c044808721ba182c0db83db07c61e6c411833a936712942a38543003a005c4d98e3903ca182c08b91849c73151c2f249b38f8615242a1801f002e1cac132882d105245ac4d6c79307d11bb625287c30e6615242a385430dda26bc0f583670c161cac41648bd87ee09f409488e312ee22f218dc07f026a09e471684a522fa08942e4831b1532273c03189ad0dda022c04484cf09ce29d44d781f503d60d9c1b889eb140a292451a814b054a38e24d6c087018226ba376c087017e26ba18dc7e1026a12940458089010e213418d87f70fd62764550913f14fa018c8c68e3b1c96105c72b84cf0ad702fc4dc431b909a1f8409a84a50f861ccc2a48543010e20ac41491910e560c6c2b589a906ce030218dc5490a861ccc395801712c21bb48c6836706360fa42d1916b230626a40318e5b136613d44d6518d810e007c00884df018226644dc89a908ea11e403189a3048a26841118e46a2d7007400b85a322d51bb6045808707b2349419883670dd945ae0d28116a01f0e0c23c89b8826b005c008916a80ff09e471684a5044a1ccc0448087002e00442039199232a04d40a1807f036e1394270837106ce464c8c68ac9109a403a8c9c7c30a92150c415882d0f26464c395500f8116007c0088a0b1472293c570847508f61194533824513e229ec11181c9054a403a8ccc4a50f8616f42d98ac90d5a213441587eb15c146568be8e2d22c609e425287c3044a26dc2da86ad10561fac4d7884d1371458e04381fb017d44fe426856b15411ab62a385430112021c00f80170022182c89f81e9036d09e671684a522fa08943998543010e005c8b185b903fa101c2dd85af0dde1bc428284e5157a2abc327833d0d5a293c12a8279083702fc4db42798f7e1f0c3498089010e017c20d8135036e282c080827911ba222c4a190eb0bda20ac416879323271a041f4427984fa09e41f6821f14ce463e3db9156a2c7005c008916b1c5a45f411287330c4a458a8c1c087017e26628b1c087230602fc2528089037a26dc3f085ad22c6139427090dd08ee0e0a8c1c1ff0c6207bc0fc89b722c7007400885b701de26644d489ab133a266c0318e3381c238a2716d183230218ec8b14e298112021c7148e33033a38b28c2c7c3095e20ac416879306360fa28c0c017002214f40a18080a2c708948c087eb22fe460c3e1917d0e6615242a18011231e46148c99163104d464e2a385430022464c2589198a32746043f587c30e6615242a188290e561b448c8c6c7066d46168c087eb0f8612bc414882b0e460c6c8c287e10a8e150c008835d2322464c42c91952333182c8cbc5b109d546564e78a35003e007400881a503c60fa44f58395072e114c1228a5f01da121411180df1f25464e3ec87e10a92151c00f801d00222a1c51889c923261b6c2d882490cae2a248b6858b0dfe36e43cd51939516150c00b8507150215ac0318d251cb60fa427a85a3150946462a3854303ce16d4305518f810e03048c2518d8a8e150c0448087002e004429e8081026a16d48c5c1b70c15437625787c310561e4c86e5183a2fa08948c19185136e462600891878b6e13aa8c2c9a710b226ba8c1c087017e14f48b85181a30221644268a90a3032a1c4278acaa2ff2a3c42c8ac8a2fb0894399917b8a8645a629b8470a1bb0224043801d002e12bc41681bd0636045c1f44e2f81c209ee0448e2d1c5e05ac70642258a8609ec11285370ed611c631b8578844b09ec86e85490a86004423882250ebe2b6c8b1c72b0da2458a470c889117d11c652791691499089613d833d0d26022c044808708e228a456d825522ea)) (q (ReplayFast.packedGroup 6 0xfd43f184998f5e13c21fac1ed07da0e7411287bf0b261f0403f85470a860224043801d00220f341e783d308121f6c20791710b6e03cc1fa864b15062a1c4e487ab01c603fc4808a6d09322a4c4a287eb105617b430590eb036e250c0e1888b116e04924a2c5470bc512663df85930a8e150c40985ef093218241e48fbe9203022c04484370fe21fdc54888371525192e2c9801d0a8e162c008839d01e60f4c1e783cd0f7e29bc07f8945154e16143d580e30c961e3c4808a750fe245645658839159924063d583ed071a1efc0448087091e10ec1e483a71e823dfc480888b128643ac2f6819d03822812325c3ed071a022c04484370f3629d4325848f08760f241d38fa31efe240420c8979911625e43c0494581fe0f4c1e883cf079a0fb43df8593011602240ea8859108a251451f843714522ab4559871914b928a60ea80ff0f7e1eac0718125145222dc415888b0bda250c8754a3f81fe1efc3c78a3f0d1a161407184f3024a166c8af88b6928b211400e85470b160fb4539878f147e1eac0718a9522b2251251fca3f0fd62aca54ac85103aa0fb41c687ab01c6049451488b70fd6222c56c8a7d120e095c54d4a738a8621142a383ed0116022421b8a950c1620ac5394a9590a20e740448087036e2a5453e8a3f1372123c21d87ab01c6078c1e484891f612a56408864d8a8e1932537c5470a8602240438a9487eb08942c9854722e216dc20787db08120f4c1e781ed07da1f0403f85430112021c00b8a6f0a162a5c1fa8a95a0de273c42289db0fd620ac30581b7102219360c685e487eb0f441e783cd07da0e343df808b011203fc54a8aa707ea193451f884502522acc45b87eb111610dc4838a711537123c1e54a979506272454ac5850f56038c07f81271172220c49f858e94df45c41e887c100fe29bc52c4a7395661eac0718a2894df146c52a4a5d87a20f3c414878f0d15296600884f094ab193c3464a478e321a3a508c99512051b463fb882a8c9b0f4c1e78089010e070c0e581b714010fd612b82551556291434783f50e462ab44218ab287930fb41c6827104d6442c1d443c79116241c1e542258022461c03f87c10da21f8c11283c9078e100c207840907d60f3c0f691710b622a9452e8a85139a2ad43d580e31422214442c884503aa10ec55f8abb15820e9c3f589031052220c38e89210c9928fe5588851150526ce534885114ad1b462a387ad0f621b4452e85ad0bc51b463d786d10b620cda368c7ad03da151c2f187af156e089c552801f0f620044125801d002e16ec2db80f3139a020454b80e300c638c2326c6d1148d08960f6864d081e10241f583cf079a1f040458089044a272c5528a830b6216b454a8aa700c62164428884503aa2ab45588ab302521fac45d843710522214538871d1246123c21d8a450da30d0c260464d8806103c20483eb079e0f343e0808b0112271452b8a5d0b6216b452c8a5f00c62164428884503aa29945348a6b02521fac45b84371052222c52a871d0e32241c1c7848f147e298c12a87bd0795089600e80110806103c079840903da01fc00f80170f5608943de86d101c6364432685b10b5a020468f806304e209d45408a991352360c6c38859048a0dd454e464d871a0fac1e983cf0112021c5428a1108760e9c4818883117204940e181cb036e280a112c40907a20f3c0f6807f0116021c32689b3150a28441128255148e0cec38d87231576210c56049b38022465a4a2c851108a28a43f88ae48c9b193400e80110806103c07983d3079e02240438945038226ca514c38d108a075453f8125087622fc1d3888912091b462078409079e1f044e489d3139a16b44e7906f10b221144ea89db0fd61c64414464d803a0044201840f01e610241e783cd0116022412b86d1044a1934508c3cf079a022c0448a73086e1fdc3f88ac110722afa4d9c0170022274c55c8a0701c616c40408a9b00c638a24a2c011128a465c55c4945803a0044201840f01e610241e783cd0116022412b86d1044a2514326c5ad0c9a271c83787f1086d1936071864c928b0f4c1e783cd0a8e150c0458089010e29cc21b87f70c12184c31881b68c9b103c1e783cd0116022400b80110b6216b4040864d153229bc42284370fee2a8a368c40f0812005c0088a85139216c407180811502193603186a71c6908963d5838d081e0fac008848f08760f2c483888b12020e9c0719197139907b603f808b011228a43e08225144e07b4510864d1432439c42287ad145a1f8c3f583cd079e0fac2078403105620a421b89c1142a17b438e8719142e07541c68a13144a123c3de82590da2287c3038a1d13ee038c07e81250796442445b46d18f7a03fc1e5890f111225248758a1c8c9b07b45108225144e1f040458089003e005c20487e30f061e243ce87af0f5a1ec45118a2b143a285441b838d145a12944158829086e17b438e8719142e289413287e70f7a19341f480f90b46287c2c2894521d507b61128a27002e00442dd85ad0b6e27040408a1d143e03fc0f6899e87eb098438d868e83db021c2bb80bf0182070c0ff81ed03ee0cf41ba8a1913ee277c50883f5092616d60708453024a130445d8985124508963e080170022089451085bb0b6e267c04082790b6a286420487e30f061eb44318a2b106a28b22dac7c1109e210c5158a2d0f5a) (ReplayFast.packedGroup 6 0xf44198427984f220b255bc089010e180c0dc4437811602241cb87f7086d2a860ff8998940703fc07e8a02952b29344238a5094e7022c1b982f494df021c02f8063154226e42ba80c0945303fc07e8abf07ea2832511ca9310ae2b3250ac98513052846226822493a31f0c34986a50d622a2c54489cf8e32193c34583dd10512716045808706d22a6a132c01f002e1c6438e8264936329f44238a788ef71f443bd867693430df44dc47c9958e20ec566426b80fe151c00e80110bca178c135818f031603cc3da87c909c60ff427084a513422b3441d8ac706fa26ba4d0c853107a2b7c428c37d13751f2655a8851156a0c6c566441b90a620f456f8373147909ae03f87c90b86151c2f185e5011209ac20d8191136207d44e288531342022c50882f4938b151c2f285e3083628a451a49b181162ad40de8a35159a2a1c1fa885514e608220dec08b003e004442b81bd14621ed43d9824b05ed106e23d8483083509ae03f87c90b86151c2f185e50112007c00882c104d60644537843908f611bc1228ab51362215c52b8a8314322724549822301c60fd47c181cd13fd26c6160801f002209143e485c30b921eec5108aa7139e2b3453a8a5f150e1e8c1fa8223044a038c2478533140a390407e83c884d7151c2f2826b107a26c455a49a58f6a2482135c0890a8e178c045864d229e070c2f287bb134a288455389cf159a29d41fc87a307ea0e3c50280fd092e27145438349087a130448f89231116221448388bb13060f2c094826b0fa127162a385e5136307d44d748e191c226224d2c0890116453c160801f0022215c4d287830fd628b44ed8a9314fe24840fa8245152a29ac22189b087870e541e149b19f2626ac07189a2934b0224045914f10221ed43d98ab703ea26944e089c5138e2b2c4e849a58582007c0088245134a285c50a8a1d1446110c07182291f2526964d889a3134a2b2e3588ac18886089255bc2c1003e00441228a83143227245368a5722da038c2218f92956b20f441f8a86954b15d43bc4a9b8e3a0cd2217c08b01120e5c2174a9584460c6c5354a73958e0dd417a4a2981160bd41b889ae84fb09f43e888e312ee261a508c3731369250e51b837d134124861ca83fd077d06f60de883d10a3215c18d8a928f53115c22189e4883f11d423f841b9462215c51a43f382960fb61528fca844b0fe43dd838d0f4a088c0f6c7d1074a28444c041bd9092215c548407f83da08941f98a6707da01fc0de841f08362b244eb8a670a8e022400f801d00222abc07985e301c6064423d8483151e28e412281d504463e0a20dc9d714ce0e340448087003a004431b86250bc206e45708aaf01e6282c3d480e3032203f421c83a70836240a20fc41f0a8e00442f185918b7213aa20fc1ed044a0fcc533807f037a0fb41c68089010e17845648aaf0f56107c21c847b08de120c547914314f628e4247822306920e944818883124213040e78a0b020e12c40db441f844a01fc2f08ac903da0fcc53381bd011602240c8914f027e29ec20f843b08862a3c51c84e309c20dcc2528adb10822b8a20fc225011201fc0f683f314ce06f40c880d9155e1eac1f6838d074e241444489410b2106f60de81f1136d06f64eb81bd01c62aba0dec63b159206f45708851152a2a3a0dec9d7031a18ec0e183ed071a022c044914f155e170c53d87ab083e282c07e81251172220c48183a70752110c10f82f7147101fe1f98547037a01fc467c63b0bc906f600e801101e901fe11283f303da01fc0de88ce9227128c0db41bd93e2299c2a38089010e007c0088aaf0bca28a407286250372282c0e281c713ae2a3c4db85b901860dc454f837d1472091456d82230d723e620dcc1b907be06f2467c22513e20fcc533807f0116233c7c78e8b1f0a28a47c58f910ea60b5456d89b714720dd43bc48cf81ca2aba356c7c30d591f9e44d898f119d11f63d984f088cf07ec4db441f83ca450c1fac4b107e90fce54d822514e627c48ba8a9f072a07b403f854707e618ec0c685e30f6a0efc1fe8aa487e72abc0448087032229bc21c847d0902119c23985b90b56189451c8ae114f62a3c4eb8abd06920e3c3f383f3091e20e43df80ff15c62ad450581cb0982247c491888b110a241c489894311760f2c20f90eb025209ac0ce8f4e956b022404384b103792a6e1128a7313e245d454f8aaf03da021c06c80eb13ae0fdc0c7818b153616ac31b85e1157a2b842c280ff0f4e163c49f841b910622e4093805f08352a6e2a3808b0112178c3da914f14f62a6c552c31b22852a6e56485470a86022c04483fd09c212942518ae30c1e282c2f981cd20463f4c20b9018952b07d44db4a73844a45d454f8547003a00440b38a7301de16e42f24a7382ce08948ba8a9f155e01fc2a380870bca17a431b863b0b72275c0708a73152a3a5c7458e9b0ea607444db8adb151e2a5e1be80c2952b022c0b581731f0a3e2423f8a3905aa3e42539c0891ee63a240e88179151e11d47bc4a6f8a8e02240c884810bc528fe2a381670bd128a62a389b38c6e1792217c49f085d0fd60448087022645e2112c07f0c960fd411285930f82151c2a18089010e462452f8a590f5e1f8c1e783d30812295c4d9884514d61fac408882b0c9a462a480c7c10f5e29541e887e28c971f043d884030fc50fd63e0807f0022))) (q (q (ReplayFast.packedGroup 6 0x28b40448087003e00440f781f903220714312847714d606e41228a3d141e088c13e8f3d03363e5a0f7c5470bd1071604481f908e60642094c07f01fe03e4135801d002204a4572884b108e2a4c56f81c501de07e4239885109c5071600e801101e504ae1128a3c825301fc07c826b003a004441d883f10662b7454880f3003a004407781f908e62684271412793b220cc4ed40f981fe09ac03f826501f2276c41d89d5010e2a8431b8a97133103e613582650bc203fc03f87bb07f603e409383c10252070c0ff81ef13461e944cf899b1376267406f849d01fa0f2409288e10fa104a61328127078203e402f826b0bc203fc03f8089010e04a431b8625017e06e44d180df07da2672094c05f010e27d441d89ef133615dc05f412784d6007400885e101dd03e6135801d00221784077826b04ca01fc1fd8331025617840448087078204a409380f901fa071448989dc838b02240438017002209ec3128081037216ac501412984d6099403f83fb066204ac2f08089010e04a431281b882530fec09489e301c627a2094c0df13f603f40e281288257070c0fc81ef025604a406c80fd0782277406f89fa866301fc1fd826501fe09ac3dd8017002222e445f88831112240c49f898906621e8c3e8841d067e07e40ff807b06950cfe3d183fb003a00442f080ef07820e9c19f441d90761adc516433f8f46289c532833f01c616ac2c7858515750e9e00e801101de0224043862503720e9c4f1838b13f50fb60e2827c874f1ccc1c680e3074e10e421784e314e61ea44a1433184ca03fc135807f06622acc41d8aad0bc2021c00e8017002203bc4f483c114b6037c31b827b152e01ea1e0c39508ea0ff43da83be866309ac1988264867f1adc35d8a9c866307fc4d5426584d618ec07f826b00fe0224043801d002218942f081b901de040441f89db13ea2acc1988a0e8203007400880ef0112021c0dc89e7150627241c589fe81ff09ac03f801d00221f0c07f87eb020218ec31285e1156e218c0778265067e279c54189c90717071413f433f803a0044077885513aa27bc5568331839609fe070827c84cb27fc42a8a08820318ec0fb81010f3a1e843d187a5156e1fac3e1808b0112007400886250bc220ac0778aa91506272c50089e914b60f3c1eb84ab095e072c1e08a71148a09040a583ed146504060fb8ab70fd61f0c044801d002218942f0882b104e03bc24684ab095e1c641328101139226fc4e189c7137a274c1a1814b038e1a947e6875f1fa9040608089ff13f2281c50089dd06861a940e880e11f0e1d7c7c741018202072c0e289e6820303f413e8331071e09fc08080e115050cc64f280e114e109fe07e808b01120e3c080843f0296038406f8fcf1f96291452d847f054a28ca080c3f90f7627844f682550d4a040213ec089010e3cec7c6819d1ee5099600e801101de02244e08a19142e27dc4ef8a1d0396052c0708f7283ef1fac3e1862510c504061e587d1120e265c4bf40ff8f8609ac03f87bb01fe129421b863b0c6e189455b8863105a1e443c987e50e0a07dc4e2871904ca09f43cf827f138226fc4e189d3138e0fe412a84950d4a0e3c3e8897f1116241c4ae83cb0cf203e408084f30b52273213fc7bb067e27dc4fc8a0713fa09fc12a84950d4a0e3c445833112ba03e4501867909e616a219fc7bb01fa0cfc50b8a4114ee09fc12a849b0d4a222c198895d0efe19da19fc0fd07f61eec1c784970662284c51282590796241c484890f1116220c444897f12f625243e8913b143616ac50e8a1f0b0a1e04337859a86630fec3dd827f1116241c1e5825704aa292a13fc3fb0f76007400b893d12fe1f4435d86a5226a16ac5558117157216142c783e901c60ff4531427d8f7628ac4ec8a2904fe29f45068ad907f20e3c24b86a50796241c486888b110e25fc4af877a83ef09ac03f8087136207dc13e805f0ad509f656e89b900fe2afc35b826b066209541a2827d0f462a520fbc38f157e0fe43dd8087108e275450480fd092e26d419880c304aa0dc41e58a371212112c1528883122a107207fc07f01fe07dc4258847151907de56e8855152103fe135807f010e28fc56580ff145627645148a9107f20d2419f838b00be29bc4dc857706d602fc5288ab103ee12442da89f2871709fc1fc8a290f861eec09488bd116e22ec34986a50d62222c4428ad915a6241c4918719071644e4528433f8386072c55b8a0c84ff022c043825104ae095456c8a5104f31c64257833a81ff09ac03f87bb0116021c425879f143227241fc82790fa2262444488bf01fe09fc19e833f1536290a07fc08700be018c4d38a810aee16ac05f8a83150a070c0fb80ff024a03844f3427f87f21eec3e88987110e238c3e1827d04fe094412b916d15161b1438c913684f328643e1869313a21aec35286b10f1e2a045458a890ae21c6489c868b0eee1a241bf83dd0a5209e213ec3f90f7609f251fc07f147e26e442589a692ef25dc4714ae18116021c1af8a9a87170224248825509820f2c21c838b071e439453e4a3f84d601fc043857706ea030c06081c303ee017c8c087770e321c7451f8a2b13b228a45288ad915220d0c12a86a5117928fe4258a3f13cd2b2e518884b14752afe5158847144d2a56558884715590cc604381ff06622a542bb8a968663022c043836709ca) (ReplayFast.packedGroup 6 0x168c1a0827b80fe08f4128826501be0cec00f8543090a1de40c783a70b9215d413d43a7881616cc0a380770af50e9603f80df06970dec13d433180fe08f41288089010e0fd40db81070b850c2e03f833b069507b64f5885713cd037e19d807f047a007c21c808b0112021c56480df04a22a3c3f58279149e07b4132826b0662282c1fa84b1036e0f4c1f1810713ae171c0ea830b14720db61b7834b8ef214e414f433180fe08f456480df151e073c0f680870116094413c8a4f003e0cc451c8341890638e2198c08b06820a9480b837b136d0c2e1528a8f0682124412887c307ea12c48bb8abd10561c1438c87bf0bda2b5c12c830b11e223cc47a888b1106221448f8915128e130487683c50efa16620f6c64d003d037e03f823d003e10141bc846508f211ec23a8a7b147227c41a580df06622b8c56485470a86022c27284a30942183c5058a4f0be60724152901881bf299c4f88405003a00444eb80ed01be0db40f684a309c90db65718ac90a8e150c044860f141617cc0a58f7c869708f453389f106f210140458089010e09e42528a4f09ca0a941a5846713ae037c7bb814b141607b60f589b681f303e43dd83f103d90cc60fd833086770cec03f4331866226da1a5c01d002204ec076433b8db2004437284ec84f312bc38e825b067508f63e0840d0f5a1b8c3f1401f80fe007c1ca83ff0f6a0ef411e8a5884d729ec536885714e9007e03f8011003e08963e0840d0f5a1f8c09ec6e709d504ae41581ef01ff12bc395401f80fe04f4114840504d6007c564884101fe2b8a00fc26b00fe04f41148405003e00441128279094a137c1b6824d025509ae03f813d0452101400f801115b6089425284df06da04ac1a5824c845308a45638adb10ae2a32114d17f04d6214c543412b827a0224045914f00fe08a41a58279159221040958ae284f301fc2a485470a86089413588530f861fac13c8a86869701fc2a485470a862b1c56d8857044a2a343e187eb04f3179420284a51052137c270836103e61cac2e485c304ba1b2c27f8a5484530d2c13c885310ae08a4546840509be1294112427994f6299c5688a3904f22b6a114c34b011609ac4298a6514f22b3c5468a3704520d842219043054a29321a5ca7514be2b1c5618a3504f308a422186ff20a509ae42a8857158d04f6044808b229e01fc00f801104d61fac13c813d06ca0dbc1a4824d074a0e9c42b8a7514be2b0c51a834b14910e9e008801f049a022c5368a5714862a2451882a50452110c82143a58022007c126808b14f6299c5278a8f15a228e41a5c2a5087608a482143498f66204209ec5470bca09ac03f8279027a0d2c1a485c90b861b941fa8aa504110d260f883488697021c05e8349936e09ee4d78857134d04f6044801d002209ec0c8813d01e509ee0a185c90b8601e41fa820884f31014252837909bd09ae03f825106f2138c71c81f30b921b948a385390ef109461a59142844b1f24429883d15bd06f6376915d15bd04ae56d917f080a03fe25284df06ee26da07cca5f10ae295a03fc07f0f7603e407f826b04f6094442b8279025628641fc82250692295c3d287d11302220c4818e390f4a215c044808b229e29b41c78a1907f2064406c81bd04460ea21a4c547072a1ed420083a7077d0896135807f01fe04ac12888571432214c54682790a8e089452b825789021792112c43907f21eec045838d0f4a08943e88a311302220c48183a5043e0bcc1ba89a6825709e403f825104f609ac07f80f90a8e0f241a4883d145a095c535843908f204aa13cc07f04a2215c41e885304f609ac07f80f9010e09e41e48a2d0d762a8c2958533017e0cc21e4c407094a38e423d84e084af022c044914f04ad09e61a58a8d14321fac4e84257907a214c045801f0022101c27184e1094a12845168adf14d629fc20d8a5314e6110c11182a5048a410a128c27b04d603fc07c807f003e0044510825104ae2b3441d8ac7079209e434986a50d622b14561864f0f6619ac122847914e50f2607f80f904d609442a38349874e0f0213cca2114be09e42178a7314ea2b0451a4279887211e41128a3484af101c35684a50b66138454c843908f211d435d8a35044a297a128c07f01fe28841fc826b01f21eec045834b150e1fac42a8ac704a209e41a4841d0fa2261c44388e304ee087c12b8a5f142228d41798375135d095e10f85470802095c1d3c0eb0bc909ee13580ff01f201fc13d834b074e28845438855158e0f2420ec7a3154d0fb613b83cb221223721e4c3490fd609e41fc81c30f76022c04487d1130626bc44281f103ce248c4f58a050926130421c843f229e29d21a4c343069229245708a3484f31f0c34986a50d622b144e78ac284af1ed48ab42518116021c128825704aa2b1413c8a48874f01fc13d8857134e03e407f854722dd0d2e55a8a22867f29ac0728ab2866326bc41e89ba84f703e40f980ff1c7109ae07f894484cb12ac21b41ef8f861fac41341c5838e269a094c08904fa04a474c816b1ef904a604480870336065c79c4127932a24fa07fc0f90b7245c207cc07f04d603fc07c81270252099441f8833152207bc5158089010e007c00881f903220714312847714d206e45588a3b048a038c506822304fa3dd40ca8f3c84cb049c572884b15262acc13280e301c229ac0e289f484cb)) (q (ReplayFast.packedGroup 6 0xb8446048e3911e226e4c7889a91bb08ec14d48d3807a13b2463c027110d230616082db05923b3c2c88ee08993022426448bf872e439245ec5cb0bc9184604586108ad7067c2b548bb8fea0d2a45ccc5d189220f463048b7864e0fa2019c04b006601ea459c81f065e1cb2219c397095210ca458c78f0dea1a3439848af96b62d4441e8b5691470e5c21940e9918203a44c688ae912312dc1a9488b8df61e6a444c66709e1221e13a9132910b1bdc39646e786561bdc373488382da3aaa431c97111252186074888f00df263c458406d80de0004036477f8a5a1dfa428c89112fa23f2415c03b0321202e258834a900b1d742bc47e592fa22ca3e4ca1512ad1efe10b824a8f531be42a547818df61be43cd477f8ece15e23bdc1d70eef23044c688cc84ff172c13f471d923a234a37fc54b0ddb1bd4379879a8dcf0afc00d80a88637172c2cd831b0c1d1b96044854a8dc718fc2bd46db843a0afa369c8250c1d1b463f884308d5b085c12246ab882e116a33fc40709b903ce1d980f28cf31074104433b8c920cea33bc97111a119be472898d11f1184637b854a8c1b1f7443846018b96183a2dac04b0189166e2e58599903a18a4307459186561bdc8a94583811215ae06791508a93021c02580ab0145150e37b82be8993033c2eb815e89831f1c3e18612893b1f1c3e18608892f0f643cb868a8927009c034448d92e2231a233c21705f110de3b1872c885f2014405879a883f0bc41bf441d899213641f4441b87360e6401143f58cfe0fce28e8506879321cc38e886c878b254447f43c18352182a1dec03b09d50ea60d181a707d10e9e01b84ec874b25444b3438b8c2214fc306436d8a82151430543618f8612ac368434b8f8620aa1a0c46d0fe2204219fc0370a6613ba19dc7610afd0cde049833180ce0c2e451898d11190a961e983cf038109fe31585e684fb07fc0fa85e684f7227413cc06904d725f44484265931e258a00bc831002d0976342850684a321842e342298dc61f0420687e2844b06740a741fd87be13920fbc1f909c506f612887e300fe1b8c0de8ac6839707d427141c792a223b415441c5a1f222620a5c04709f2024c09ec92b12fa229a00fceff0aa2427a00bc01f0c7645d400b801f027a15c42bb89a8827b01fc00b801f010e04f40e281c70c4a022404381b90bc2052a0e2c5490a8607120e3c01f0c4a021c03f8017027a02240dc899d003e1784043807f002e04f48ba801d0022266c4d589a90b7203bc13f89988297052c4cd41c5880a0de427284a509421de43ba86cf0e61052e0e2899c827b0dec061412984ba1a3200bc017003e0074008863b0c4a17844f7813d0112021c0dc8a09155a004409480e10b22275209ec59101dd04ae7bd854f1d11040600e801101bf04ec077401781be007c0fb807f01be101400f85e10a86022c044801d002e0044095813502020e543da84750782453c1de80ef046e16e42d781fd0a0a138c270881106c20a041f084a30f1e1a3436d883b04d504062f081010112021c00e801101ea18ec31281b9027a20ec19f8129141d04f6044808703722abc5338a0b01ca04a2095c07f0022296436f84ea820327c441d89f481bf040406f807f002204ac09e8a8e8257040406f801f10762a4c3128a83038e2a142c2801d0a8e162c3d187bb0d2604ac11287b514ae0fc43e8814b1301071e3d187eb0f861eec34985af0c02272441581ef02560fec1ef867f0fa216a44c085830297220c49f858c8203037c00f807f002204d4547883b152611f43f587c300220404312882b02560f5c1ee81c709d9040631285b90c76178408041358f8204d206fc01f00fe215406f87c30fd608a409a814b0b72189441584b114161f0c09a89d7155e0074008863b0bc227c4077838a82971f0c114813504f2097431d814a838f150c00b864f14aa1e6c2cf8504829709e454f826514f61fac3e18543003a005c0088ab71416052c4b08505105607bc2d7859f07ae1a1455789d70f36072c3da8a6701e6038c13e414b8112295456886ab0bc227c40e3814b1fa909e609586310c02180c1354135881a04d2135c0170a86141c0448087153e2b5c55e8a0b0d3e13d48158ffd032a3d9a114c26b0d9608a2135c3370da608a6312812b8fd61f0c2a48543025508963f587c3105607bc1eb867b0f35037e421885500fe00441128ae2803f01fc06f801f045210343e087ad0fc61b9c19b82578f821b743f141c9859a417200fc1c9003d08f63ac874f0e8a43220f6c7c10269037e00f80df039311ec71c40f98a7213aa06fc0df067601fc11e801f0116021c008825104f209941358257079e0f7425881c901f212141b782f306da08ec27640f980fe007c06f833b010e022c11e825104f20994135825707ba12c40e481ed01f20f7c1e78483069609ec18585be83db1f0c2a385430e32291c0f785a10c150726240841f03da0724102820706620dec8a441c9811602241a08a87148627fc15281c902963f2a1a0c08b0112215c5028a49038e0fca198c1430409095e03f823d04a21fac3e180df003e151c41487190662095c07cc23d04a20994135838f0872022c0c6848506de0bcc10f823b068203e43d087a514c10d061a0885715121a5c545434195861a5c5624331874a151c03f801f047a09443f587c31056150c198860b04ae) (ReplayFast.packedGroup 6 0x10041df48b7864622da538c1b3036a0fa24a1c4ad128529be0c280cf02c529b62b1854a94d7058c3fc843094d3172c2f145a78b4e162a533c3e90fc21bc2532c14714c70f3c0dd4a61832e053a52fc6390bc50886110887494bb0c5415c40f3827e03ca52dc05300aa0fa2481c1af1205296606789a30bd2295e0b181af0da129564d0866112ba23fc04385630c4a152c2f187ed1372034452147778eee07624ecc9d9029d294e00d824a94a31bb44e94a4f827e04bc1f44a4da1ea025a525ca4513230764061c677115102060c2899080fb00d403e80810512030a524c05b07d1291e0ca8092948b066c0494a438b3a162a124c21705d609224e9c08913a5290610e8656947f09c48994a3d8242019a51dc25b066528e617e8094946f449c43f40db841e0b0c11580db10f514263418508946b0c4415c4a33833a025a2a4c1a90ac61522518c0ab0aca02941d48548933b15944ce4a2d8f6e0f0a515c0cb02de0892514c2cd137d289e04485d10a9526fe10789be944b0cac15f4a23807603ba510c9c10616019250fc0d10b15287629f88ce81ef04f488140f181ee004c0784a1b8b9e17444514a198bb21e6a50bc0af132a0c8405281a703460ea486f84d5070d28560b789d6912f225c49740df8076037a509c19d0125284601b84ea941f14cc03e49fb805e083c04791052221279617e89fb114a226c89089e5011d283644c808e94171f743238872941314342744a07a1fe023a502c87310e2280e3f5882e940344f40f180a893ff12ac3fb882e93fb193c34549fb85fa440a4fcc307223d27de17d835093eb157c02b80af13e127ce2af805713e30c5489e49ef8146014c1f449ed807a13c24f5c5630c1d27a625388a28a3f00dc28f84ea93cf249c44649e5800a0a9a4f1c81d0c11278632388ec93bf1fec21949dd821a044401149dba1fa024a4ecc48d1152024a4ebc0cb029d275610782a693a7158488a49d191461b6a4e7c65909e127362d0850293970ae415d820d082621ec46281529393174446749c7911a249c27b49c58286020a4e1c4db040d2706020911a937f0c1c15349bd89b61d8c1c349bb8d0a195a0bec17d132126e633086690f351b1e3d786c70c9e19aa4dbc53109d126d60658152936319c427c49af89f226ae38689a9927e24b24d3c035051201ea4d1c0cf02bd268601d84f0933b02bc190913c933714741de41398082024a096c12d02720fa24ccc55d0a09265605783210aca029a4c9c55f00ae02a24c8c0cf01dd263e2e685cf0cc21e6a233c6f707ee119c15d498d833a08940038092930b0c0c387497d8c56172c2b0860e92e3015c1fa496b8abe015c0514961a1fa02524adc08b00a2251a4a8c5650dcd0fb601383ec8637158418d41bd906206f2458c78b1161252e3e390e091830b7c460491d85d625c2042c53d01090cee2ab833a91671594459477f8c861dfa373c08b0dcd1b4e2b086d291bf0b0c46f47d38f8629723e7c55b12c11eee3dd87ce8fa31eec3e947cd8f761f321d5c7bb0fa10e361c683aa8ad705f42b546d1872e1b42468c56511a11ea604587a887eb15741fa459b8ac2166a1e5c9850795246e48e891a91df247447748cb923a232a456c91d115921de4c7887691af263c46b494192b62502498c95b126124ae4ca8992922b265448a491992a22462081c97d020521ee4be887a921725f44954875931a21d2484c98d12d522d64c6894a8fd326443f443cb92160f2a43ec9090795040e45a8102801b21f4006487790ee003243fc87f001921ee43d800c90eb21d400641298f8a04a24cbc7c322b5095e206825692031b1c48049838f8a29524c0c08922a125fe3e2913885431f141504161811205820aec08902b9058e044816282cb02240b242bd81160af215bc08b056d028604380a0847f021c11f40a9810e02a2413c7c3104d10d61cb8434905f1f0c41748298f8620a2218c39708610aee04582ba857f022c15f42b981160ae20afc08902bd1f8e3e087e2905b1f0c41640d78736035a1dfc395077d1a363e2868c8d231f1434846898f8a1a224bdc7c521c51a2e3e2868a8d1f1f1434740a7810e029a051c087014525ce04390f08b531f1c2d440a58aca029236dc08b0db5125e3c6849680ff20c403f4971811602bc18a819f014e15048a9496f8e1e17ec4b7894f92e2253a4b3c2eb22a5258e33e879a92bf0a2c124495d807a19a427849578aba152a47fc5cf11fd252628d83bc928f00d410b80228ad7021c2b5491f85d6247a4a2c53f0bc9250e18c83e8927f25444b949258cba198c3cd491f810e0c5410b82b722a6150437d8433014d244e40a870e9223158c2e583c18c560f02110c22101cd243e2b283210e55150e01b853309d5013e2a18f02809b013402745438aa2428a262c4c5063e0e1a027c04f07d10fde045854287db124c03383f707d91af633886bc921b15842e5862b0c15225e0338295923a225a042c143052a020e041800f0109241e01e84ea865b022c37b83170571093e0228492848f093c00a8246814b021c02a832d0149240e0d683e891ff17343cd48f5a1ca234427384350dea22ca441c8f502f2220a47acebf02e63f42479d127119123c61e58925122123b63ee85c89187263c46148d186562212431c86311a1101620284dc8db71be436d48e58de21bbc32786909183)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc45b2846705f63efc870804f1ebe423c7f6909305d228ca870c5cb0ba214fc2a285cf022206340c586e70bbe01e43d78af116ca119c17d854f1f7d2d9645f8cef10d92bc626d876310e50fbe13783a3046504965a38af116ca2c2c5bc83ef01c603f40924ced99da33bc10450dd83ca33b4867c3c908cd01e683780789f333c6c7558f991d2d28ce5198f87114a000c44d808ea0df1f1c3e085c2a02f00b47e642438082011c70d42399d063a747938f991d5d01e629f85450ba2173c088818d03161b9c03c906f057a23d418b82f90472090c19285cd1372150c53f8fa29f9f043c011423980f223d418b8111031a151483782bd05f2177c0c59017047200f41254f938b963e4c7e74239847213c2837c399043a23fa824c217006a092a80bc921077e100c1e44d918aa23f0247ac9dd1f0501e629f85450ba2173c088818d03161b9c2ef85cd0b960e5c67688bf114633bc43783df07c20f3c19482090ec21d8c47f83bf0e62030410e864f0d0a0ae42d482f900f21702373c32b14023644007801b00ae012c02a82b907ee0e5c45f88a311ea1cc41e7875b13060be4346829f04961e141df41118b9e174429f81110656277480c86e713be405c7c150238a9a3c9a7e6ca1502de123444f808e93bb151429f87c50f861cc248fcfcd1de1217e3df8a9f05d20b9c82447bf8f7e421c17190508f7f0b7416c905285670b5c76c411190be17442e58547123e408c08884a905660ab64ee81c08223408c48f885f202e17442e585470f7e07041f38111021a3e0c1568022a047217c2e885cb0a8a40644ef82bd05760e6410e832903820f9c7bed01711fd247e2e8885f0a8a005448f82bd2032277a48fc01510be17447be82ed062e247a7becf7d203320342f55017901217aa7c7cead1f1e032c74d500f895a12a41fb47bf87c212b47c14079806a01e43df4cf384ea09bc7244a9f85c20b6c16f8ece8f4b1e9454f46b58d6e1a84679469f8d3e1ad435c8c549f7f3a9c73b8e9101963efa7c7ce9b1d5a3c1c7408f8f1e493ff62a2853f1fab1f143e187269fa700ac7e8c04100d13f3e7e78fd11466229445588c3078a28ac1a98fac9fa3153c7b54fcf8a9e43027e6c2e51d993f2e02c850681db00e40764fbf9dee3a447c78ef09f47151c1ed805d80ba106a42fc85f0bd53e660658f869f2717442e58f9320123fcc3ab90029f273e4c7cc80cb1f463efc0b88f871ec21d5c7b54fbfa10e1d5c0274fa3a12e1d5c8604f999f5a1d5c7dc4f939f86433c8538f6d01963e3e0b88f8794663e1687b82249f070fdc36d839911fd3dfe391871b10d5217e10285d10b9e134c67784db0a8a14fc404886710be21a43938f7f0b851b263648982956b00e407880ef072a2ad208bc013001e045a7bfc7c50b9a172c2a2854709fe0f6c08a810f11fe087415e80231efb00f417c44ff8b5213fc2e446e7840a33bc3734f798aae1d842bc4f77903a10da7bac1930c153dce02b87ce9ecf15140ad82be9e8315642bd4f3b902a17ea0e3c1c711913ce6205829c9e0706044c04eff808e13da72bc04509ed392e2b2913c9c8710940b147a18f421f2a720c5d702c11fbe3f687ef0a9538e6007801b049938d619781a7014d38ce37b89669c6318fc2bf43ab8f4a0eaa677c49f114507e60fc847309c1238602b855f227904963d1812511c21eea676c157086530e66768c3f18761a5c61c4ced99de1ac43528cec99df33cc34d8cee8fd71fac1a54e2f8aa6148c27484eb0d8a003c2834e2d8b9615842a5495f807a085c333895e9c5319c435f4d91862a022c37b8565133a26542a5801b033e247a6c3c81d21d1360e2a78f08923f277c1fb46bf8d7e2204496491d923a247a68fc63b0302178c45f853f0e61318617582170a8a17442e79153057a0c4c4514c5d896220ba1b6c36d0c1212c44144a939526268a624c4a90da12d4605781a90411285e3af8a169593172c5644ae5830217442f24ae385f6440a570c5450bc92b7e02984c695bb18a44f14a3d805228f256dc4130ba2058a56cc14502660fa24f1c56113c5276e4ed888c95af1f043754ad38ac606a40514889807a2222568c20f10ed2b3e456893a959b0a5449d4acb841e08ba562cac51e12153c0274ac7958e2672564c5630c152b1e02a8abe958b15340274ac3943e1bb2560c1a9132927ae0d489ea957f02bc4ca832107521354143837e957b0d4404b8abba1fa23e255cc4ad037d2ade2eb81be94d729ac2a544c983621322120c7b70481289637b8a24956309c45584ab5819a0fa2559c7f111452ac6015865b147e1256886822e861b12541864aaf8c9e1e6a4c5c5d50df6152a478c8f113152ab62d285049557192c2e14aa987c606fa120c24115a92a9e29884ea954b157437f4aa38606025a4e9c6f713a50a9e17e82a69543014429487ce953f0fc43e64a9d860e440a4ecc195008e032c4ec4a9b914a230c0a74a998a4e1f3a530c0cb14c12a5e3fb84ab10512a560c9814e952712a40b14a91860e44644df4a8f916a17e2431c86303b12a3632c82309517083c167912322052a2602280290a2626c44f38a3c950f1c34542c93f11552a0e0148041147a223487e8a469503065409c4a7f8a3613aa53ec667049529ee48588c4801b12340064a798c4a178a53bc7b30cd5250e0518943227929d62c5879a94e7) (ReplayFast.packedGroup 6 0x9562a790cb0176179484f85cb0ba243548068173033a2edc5d9834314650756504806680eb04243d981d500ea13c20eac7b309d10426407880921561ecc3d681090bc20752129c54f219507562e4833f1cd627b4298849320d609c486d4109901e202485587b501e23f24084817b1e69042640487b511ea1ecc0848b8517122e3c11389dc821320243da80f11f92203c8558ae703aa070c12988f50f6a1ecc40487ad0f061e1c5eb8bdd17be2f0c1fd86b108ae436c4c4863b12b22f6c2e185c90c42149c2f681090b5207ac1ef8bb5069617cc5f041d5901e202485587b50f6640fc0ea80f11f9205dc12a8b8902420cfc7354255901e2024855903f0f6a07540788fc902ee094c47a87b30f5a1e0c3ce83a3073e41ac123845b1cd604845c28b8f17221ac43e6845d130e2e344bb84b704ee427c12a835d170d11761b884e288b742ac0788fc9074641ac01a90490496008422d85d102c6057c254843088b74214855900d086a105c5f280e31715075640488f5101e1ed43d987ad0ffa17844ae906b03aa26847e441d582ce42ac1d181d50dd6228479a8919128e117a0ead0ab074640fc0ea8b97174a2e8c35889b721b507560ea81211852332c6638e6b0d62172429e90da87f304840eb425390123cd447a880f101242ac3da87b30ffa1eec4a389db1f9200b43ea808f0bc2228444c891921f2094c73583f9207e116c22f83a320d600d4529807a88b712dc84f845b074641ac01a8a53134d116e57681d516850fe67358181201a032c1fc84b3152a08221fcc45f08b60e8c20b906b20924212129c8090f6a203c85587bb0f6623d44a389db1f9200b4047889921f2228448c889d0faa381470487ad0ffa1e74575903f030240340658af110f62bdc5898b4915da2d1422f845d07f21ac412987cd023a123c4784af79012203c57390aa95e301040228f7121762a544b54aeb90121ed440790ab13b63f240908aed15cf0e8c4eec95d20d5276e3d989a0928f0b04171824720d523d640788090f6642ac47a89471cd5256e21e8b40928f099c24948f58f660cfa3eacae715ee038c57c47bb82ce05ec0788fc88f4705c40658224892727b44d084f10dd613a48358fc9004a228444e850d07463cd446d826b09260b8c004822a8eb7067409c46eb93da2684278906b1f92009479a86e782f61ad6171808e8b7b18dc2df857b0aaa154c4a545478ab2028a22bc7a30f75114e258882c889f26e44f6444988a6115c2248cbc888b113c21f8bc708762f2a21fc44f087e1114637412585d2049229ac6b5187e1a7461d44998082276c0344489872a0e6c07a444f979231b42278c7a88c30b4416e810520e508e61cb8395047111060828ef105a63b7a21bc7bf1df508de0c6848a82630b9c16a9042824b0b441719046822304446428c77087631fa088c11118f6111c6374111888211446364109929616a42d981130409041616a846080e701cc11b40798212041401140738912202409285df067601cc2e685cf0ba2172c2a2853f00f213c40888c6113720f9c1f08ffd13ba1d84434832b0182070410341258a8a1d6c0928ffd11fd01e640485cf0ba2151429f8015007a01e43e281311f060ae445f843705f104c618b832905f2228c15e41118cd60874327807980f21c9c39588bf022101e63b1885d05f21cc415e8329114501ce03c85cd0ba2151c09b8131006e035c27884eb00e614d44a38023043a08dc404866a846f0cec11b80790b9e17442f58af116ca07cc867448980f2050c3c4839711ea0c5c1cc8545057a126428d8907091113660c5803b01e912663c4839711ea0cac18b83990a8a0af41ec8fa3007a122619d82f8881f154468c433180820cc404a42378f821f5c03c840f0ba2151429f81330b7a08dc47f833b07921b6c45f872d10ca0cec36d85450bd6347c32784e887930c9419483e88677063480c4239831a134c4068488846f1f5c3ee80790b7a1e5c483866b09d1049632e867b1481044615e831705f101e62e88545022206342ef8079024a1d8419d80bb03ea21cc43787af117e257417c8fed057904960928551024a3d7c19e80790a7e15142e885cf022206340c586e70bbe08dc17d83291146257417c87bf057a005427887b70f5e198c1e484b303ea3e4c5968aeb164e038c7c04237824a3d7c19e80790f0a14fc2a285d10b9e04440c6818b0dce177c2e68467117e228c6768b650e620f7c1ee80c10faa1a3406b895b0f7e3f32092cf5f067a01e429f85450ba2173c088818d03161b9c2ef81670b96049411c82fb08ce1f5c5b241259ebe0cf403c853f0a8a17442e78111031a062c37385df0b9604944ae82f9153e08dc23382b916ca005424c423785f60c941948f8f11460af400a84f10f5e0f247bf81f509b22cc459a82990d4a2c3a092c33d02ce070c418875b0faa21cc5b290dd03ea136423382fb1efe3e643a881250f6e0eec3758217046e0af27cccf991cf9251e2a389469ebf14fc2a285d10b9e04440c6818b0dce177c2e58fbf1ebe136c18b876310de22fc1fb8fed802a13c27e6c18b0ba2172c2a8854f1ed6400c7dc90c1033a405a4c6d0f921fa26327afd0e3009e3bd47af8fa9211e3fb4849802d033a0ba47e650e38a9e43862a68efa926f123449b4fbf80f214fc2a285d10b9e04440c6818b0dce177c0b385cb0f5e)) (q (ReplayFast.packedGroup 6 0x442e1cd839702c50a3600c80a280f70a3403d5109819e060c01c9105876e03d250cc5db143127a615e89e90571440e010815c9c6b158c0d480a698ff19c44d543ad875a091a4f7c3a913dd261e3e3811307d123de47b898695af1f1456b49bf902a2df21f7c03107dd112618389be887f112421f49fb858e27ea4c2c73b1309277631a8c7e8d3f009c4ee446188721182082c2e1020914d634f853482630ba409840738c8201ca48ec0af123907e61fe81f897071594308433b8c820cea4afc2eb12bd0fc601d8aa687570fc41d54b818aca38d2521c5d314852be62b181b5095e02a256ac0ad15f111d623a8ad494831be452042578f5e095a43acb8116b6212c5c1439190ea2234034438f871e0e4416882aaa203041c0df50f1897e0d4a292c0b70a4943b639d870ca1d719142c050e9862e292207fc0ff0e4d14962a985250dc5262e045898a92f7193c365897aa1cf18ac2f24085816a0212872c12101cd160e0c28582874f14bc1d350dd8c7a15e21c9c393072221d2867c6371e8129e62e58a78a17717440c385e8834305fc21181a102b942ae176842106260ada851c4ad0665427e3388b74a11f236447445dd8bba152a842c04114892a6602b8a98900b155c4024a6182d22982839c6f7057541260328009045d410e02b879ca07f14b47fe4f0da15615447864ffd8cce234a7f6c76522013f36395872909621bd4301834a9f7f19642744fa38ba206044674f998a562c5a7c9c5190af1277e0ad89de9f1f3dd40344f838b4217027bfc52b07793dd644690fd14713dc60b388ce971f144c4d84a4b85b2023a458c19b1495228e45888a28e5f15545c746d1894e1b42394c72f0a821ca2392c5a30c151c8639087250a9538ce18b8e329ebf044c0e04e6b82ce1792725c2cd059e3cd256ac3fd0f6b1ed456a4e4385ce0b548224e09831a347a702c4af1059293689882a8937f29344df4d1f901a179a676c011003a03ba1dfc403077d332e20187b115a9331e3b28e30990b09ac03249e5858e279263fc8210356183a63dd11d18ef011c09e89b088ef11dc2714097812e2aec1a94c6f841e4442636c5d11c852e464048b9098c3203c3cd4bdd8ba2061c5ee4c3f84da0b641ab46e18dc222ba021c04300c930a602b802297cb169434383e897bf02c47a04bdd884a05825ebc20f0555282616b8a08979727041818bb297932c4c1fb4bc385fa28e45d9cabb06a12e9640a8b8c97471bb471649cb8dee272a5cbc67105fe26aa5c8c8030f352e3e319857a93af05a44eb43bb88020eea43cc20f06a221e447d45f780ae17da4e6c55b13992e3638780948b0b16842c24b8b88560ada5c4c41705552e1e02389b0970b0c844704b658642392a578c19b102a2bc4522470f915624fc3874b498a2619c427c8b45925a24fc3854a3f805628fa4d5c9ab09f1092601a824892eb23bc4ba40518aa6149402885069687193c34449778aa625da5a0c9e700d52cc615b8b2d8042058a589c3610e612be6025897295ef291430d881503362bc6454894f0bf52bae02285132266279c4d8496f9192449c15543ff87fe0eea388c0a3227a064c17d896e8bef157c49c8933127e22d42fd85f70326164c054850b05f619b43884ae7860e0cc254ac19b093109762b2805704b9294e3ab856c9493109415d4a338a820ae2504c4b706ad0956316825493bb05e404749db8a3213a24d3c92721fa011c77f80930b263dd24c6c5530c6e25de290857a89f3011427c4959842e0ada4a3c0a30412014c02a841c92332b6410448f58d8a25fa478c51909d51f5605d85808f9b03542c5479d8a361f3a310c4cb050e0e22186c30d0555142602d850888bb0164524439f88ba0e7a03bc0770816051a29ec5530aaa16a219fc1b102c9075629e81d500ea1ecc40787ad0c420cfc3ce89ed09d200a428d85310a9e3b6478a8f2d008a1d4c51f888d04d6249c49a84f70ada164c30e86170b863b1479381f10f77172c467479d867e00a44f684e90a56428c82e8f1f0a3614c4171817b2162431404788e3147d0cfe3ce833f0ae6398a3cec33f0dd7153c71146218f6628222dec17b02ea409a2c2c5cb0ab6182229ec7b30a7a16122c7c173131914f6274852b0a9e14f22c2c7b313423a722b9c52b09d114f64d08fb889c3252c2df44939342064222ec4bb08b9123e2c2858e83ab1ecc19f81d488bb12e4810439fa04e12fc84341d58f6a07543d9880f0c760e7a22dcacd0ad90e7e2f080f113da13a42b9839f07f73ee42a78e9c873f0ac41cf817502ee3c221cfc3fb0a9e3c24711839f1db10fee8518e6320ba0e7e09083a317110ac6818854f1d8907563d981d484ef015c2af850484a7101c27041d58b7213a2084c277219501d603a88091e6a153c31b90ca80eb202479a880904a620243d6880f0f661ed447a810900ea07543c3852b0b7909562aa857a83ab39ac08c90ab1e6a251c0138255207e05e40478899113e19dc0ea85cb0ba24354806898d032e3dc40eb81d9096e186484f80b3219507568558f35207e05e47358027128e023c44e826b04ee432c1588f7100820752158cf35004e42ac4a38179011e227c33b889d04d6021c0598559213e12dc0eb8193141201b4033826d007e41ac054824705ea0ac42a542778a9e3cd212acf352156251c0f881fb03ce09547b880b104a5) (ReplayFast.packedGroup 6 0x2e9e2a18ba18aa238725cfc61d0e8615b2111cba1173e088c5d34bd78d3e238c51e48e98196105c43d88e917ad48c6015827115d548be02287dd0ed216fc2e48593023213f4032866d04ce1bba5a0c6710e6a144c138865b0d7e13e248dc513008a09c45a089b088bf117c48d8702966317440c38b30a22f02cc88b49c585d62712916c8c313ad1b0644086c092a7254c530522b806e106a914c6510dfa1e0c33549538306232c4a952278aa23c72912c65b1925488e3c88810a44300c40bb83a301cd25be0b88417041e0b2c4b789b4a43f0e8c118521d859e2b2a8f3c6710e6a1c32479c2d323cd0536479814ca43736546c983e89a6b34d469983e89a7f34fc69e83e8a43300d48f945fb918625342fd4c939926306c3528c94a42f14e486752159c02380c1f44201833e0802909c16b02ea3e026e1cdc5059a36e26d6cdab1b5a0fa26dbcdc3059a36da908c551218931864038c608393390c0e4907a935b0bb415c41318f1626b2092c131024933d606880ee99e314d467a8cf10d4a30f28e2d1c51fee05e47eb520f808228f2092c12520ea0b3482945bd8b7a3e440bc8fb2a41b172c4ab520b850e0a041f44b8b86262e2a904c6f71c59481e231816498e330541138c70845714dc2c040618456001c03080e69663109459852058ed647b27c9c5531f25480e0a9800b05552e261078b88a1cf172c0c590e69f0718c47c1520184360afa8ffc637128a11c245ec627117947f623480f4a3f70bec1338380a3f3205462d4f3b833a3cea8fbc19b2259451e8a3804ea3eb1f143e086eea3e70e541cc8244a3df158c0d880a2a39f1db48e748e78dee239a56bc05309462b5a636c18718d947b62a991ee8707437c1c14b2d84e22b2a524c42514920adc2a28b2c95af2b5c8f651f189960e1a533d0df14cd474629b91d09893160c5378c490bf147be2908470a3db092c1fec39507f947ae18b83f6910b0c5c44251e9865a006c11f4b5196a20cb210ac05504291bc63b486f0a3cf105c155800b0299117e3ff84bb08bd2db60838146915f204c457883f108a2db28f2c2bf05ed34a68bb908f159508060bf820096a30c841fb88d105da1fdc2194ad3872e0e6415f43ad85e20eb2539c0af1c6a0c7431881a923422b4c02a856315b227bc26a8b50937f1cdc4df441f899e107a4e2c0af123a133c18a837e816b02d44e247b78f6e29ca4e2c2891389197e32f8d28a3c7162c00c85049a5319f4520424985120922693cd291a4e0fa28cac0cb23294786140831106fd331e05d8cc6866f010419b51df8f861ca2663c557198d46be31d91aea33304ec0c591992381477617582bca1d714dc8754be585e2013a437c7c10f8621c240fc55d10e621bc3ef881f08ba14145f28506a3b711743e746498eda02ec32451d994320592324c6490b01475e29d858092af16842ad860a8de31f74378431f863e207c394480b92ae1cb471685cf1015475631e8f78a3a7015c28251d18ece473e321858091db190c47640ed876e03b252cc1850ba229628e6c6370bc517e60c285f891170afc36d888a94d3189c53451cb873a09128e4c80d22bd293620b8a4c946318ac300407b809602ac03d8a30a38f063c2f544c9830a13228e2c17302d6409a80cc18f2031470e3ee864710e1470631d85eaa37f04ec31d818b0bd6081423a80f08c0f06042e88606a37b1f84208519f8276467a079c03901e546ee13a8aeaa373240c4c941dd8c3612fc0ee50f18e9e43c28dbc32b047d46d6130868ea36717440b241178b46045a8d8c1b1032146be0c685eaa35b0b6482c43fd87fa0fa28d5c61d0ad946a63f085c6a08f0b641639046a34f05ac0b78f90a34b015c2af850711c2098485151a38ac606a405446798c8e19e21d9c3b301e146863e387c30715467e0c580eea33b04ec0c483b701e10fce2af83f29e07067c7814141901a21ca03dc035028201ea8cdc7c10b8d46663da80f0a32f12e481a477b832e1dec53051958826054a8c9c4a5105946462c98e56a31b20245d1518b82da105c88a518982e226d232bc0d11485086610c8656a30f105c0a851859012178a8c1c19302a1460625b8b2aa2ff186479347318aca1f0c3e2832b0dee1cc28bec1c70299427e1e8833282370e541cc824a82071cfc84f40c987ba06ea024c0c90092046c2cb8102a2f71594195913c91230b7c4484159821a05628bcc18f0bc945de16789d4a1b31d1c3ab90d8a2eb044c0dd44a7894e0cca8b9c021048945c61978992a247157c891428d8ac606c414681649237246c4b4516f8242298446488c522db236c824c26b2091076e25f861b03b545ae0c391678c7240622fcc5d10bd10856340821481d304845308169019603a20c1c1970bf103b6067818301d9428e4b590a311c1458e0c38160a2bf061c2f5515d884a06ea0acc4a902b206ea8adc4bf06ad45662f585e5101e23fa537c5d114dd454625d81daa28f05e40bd8f8aa287021c0258035083544fe18e80a709460e1289dc39507320932822c2d105c6411289cc23f003205924a1c055128544de18e80a6a26b02bc02b896b0346250a891c7c50f8e015c2854607833e05821c4c0af063a069c050413789aa0a4c1c44033826e00ca301c6030c0e170a52bc7c50a15268e0678a57134538e61238e3906f60d9489e43ad850e0eb288ac19702a1))) (q (q (ReplayFast.packedGroup 6 0x18e468f4b118ab215fa1a3cb1f162a0d1c58848ef919623bc901524d87320e5c17582b6a497015c2af8506a493062c09d80f0a48f43d44ea4f8f84da01047c7424b87320e5401c824aa48b0c1c6de4c29810e0e641cd8c28a487060433251eb85f60bf418191ea80c30024030415d872e0e6c0cf817f02b948ae1d18c10a223444417f866f8cde0d4290fc18d09092ba60908ae8849b00f4126521987320e5c512521187ee34fa8f5c399072e37141fb8e00a3a7153c6ad4b319a5a065459851759ab60b1c6e2514f90c606da6e3cdc705fe0c0c6b74d9b905e21aa2dac565047e16d40534d89872e05d40b58d8914de366a6e3cd7f05fa371a88ac26d05862c3a885c3d907ae0e641cb82b7057a1bdc19c4d978a2228f255dcabb112125ee2a7897a99330e5c1cd91b298fb0bb415e4b9d8062487a5a2c399072e47aa598c193072e0e6c6968d33033605942eb8d54956f0f5c1ed83970736057455b910a94fb0e641ca8a7c951f0a2490c4a5982ce05bc3328d9692f715346ad428d8bae0a32431c1870ccb174488543b5810e012c91542238a9a000c11183b48913218c03642239292088a211c80d009d0a5614a896a8447153411144158a3a3ff214ac36b1325088e14a85431742000c11183b58aa23c3a111c12104461c142a185511e3a1cd478e80570abe29fc28d803d09d2474c2838ed312f6169432789fd04e219ac1e887af028e17245ce86390edd088e2a18ba104460a562a88e96844715440908222848f076454788cc844722241118ed2839314c44db865d0cc613ac00981c8839b0c540a9c2ed166103ce2cf87cc80cf0ed433282468007019c2a780030845019e0018ec50006153475f4003800648f403340dd8a8648e2033c54300062e84731400381e6153c07980dd082a000c2a6803b031e12246ae8f2d14b248c476c40038a222b14001854d1ab635747758f2d062a1cfc22f923112163b6449a89670ada1bec30c9175089d000e2888045054631242a68f2d1d5e1cfc22f841702da24a4497890b11860a5449a815302a215b400181cd00cd1cf62a68ed88ceb19c422f873d060b20545a240f381ba03cc18284150076063c24485511bd6431452c923120b90c16079830501ba013c20a81790076009c02283bd134214342a8907b1bce37ac86283152462117c82e8929125e085c175896711860a5415b86fb00ce104c4dc81190cae02048609115200503ce78f80dd060a3b9407986748de3164c2c540f380760c546a78d53010e085c175896712be0adc2a286fb1e3a268420989b908be03442c5892909d6008c461805500a6195c07985b307d23c6c0778b8b02ce4454755430581ba0c1463e8c990aa2417491886f0993303741828c7d1e3e3b4c5a083f11e3931f663e85511bce37ac52c4c7d9aa6353c52cc3b7031e0ef44d080f10cc216e48ac430581ba013c18282d10d3e2264493845f0aa21bc61f890c4860b0c1478f86759da62d0478e841587e20372182c30501b90e3e14586670de10c1610f804f067a0e3c18283ed8a1a0ef21c7c04f054613cc3828d531a9e3c7c4ae89a105a6199c3308b4314b23c7447f8eab242219c439a8417193231f43b7914f14bd0c16022802705a21a7c4508899113a449c493826b071e117c27c80670f7a19d408f83ed060a105415451758cae3c9a5c7d1f305163562474c20f11d103762a18b8f22ea3afc70e8e9701ba2a2478e52118cb2117c49482651a9e354c16082f11e3e013c39a870312ba19843fe87ff11fe297c7915175971e48442a19174a48306c4054521181ba2e3c2119241151248421b6c5410c4a16741b651758aa2398a06ec88901b92e3e2a1854f179a2e3c8ba9238a45f03545215175a2ea153474e517595122e7e2a68f2c971f153c2a19239179a153c2a1854d171d17ee3ee8769028313440a040dd81ba17ec769855120b917ee2a185fb0a9e384a2fdc511008a150c2a78e8d1d6a04840148a8900ce3b5c2a685fa81bb2e9c06e8b9f179b153c5e64bd79d862d047624bcd8a9a3b125cfc5432462153c2a68f2d171f144402285fb151b28f474e45fb8a221c141358935173e14c44db84eb0cc619740098d5d1ab6072479a40dd81ba108c75f445f808a2e3a211c551206103765d3802b01ba3a5c090891b04463c721b1c0a906c6028a111c5311d2e353c6a987050a8626dc27586590cc6197478f801311fe072479187370442013c91b8f1b102a186c1188eab030e42ec0b189810bca31840f7842308da11a40d6858b21be16bc1114231832e17ec530422182ee0e8c17287ff08bd072647f86390ed21f742f185c90b7e200c085879b028e290c1e78407140903765d38a8d009e490491880dd05820b9c0e48de71bd6431418a8531136e198c32e8b3109d623fc009800f002a48dc85582b7135a109c2a0879b015245d42c540dd82ea0484918802b008a023c4508899113a236c13587e5147a0194286822109d2031c00580cb0cb208c406e921109d2023c44e826b1132249c5eb86630cba15446f38deb200623fc0c390bb02c60d045e64a8d808a2a349204bd78c7248ba546c2e30d3e22743f288a111b600ac09083a317ae4884286800b151a13a2920c5511f7148fe0098a42974f2e9c91ec5432477153c91cc54d1c4548de53c8a4318c12e9e5d392358a86398a919c197202d) (ReplayFast.packedGroup 6 0x15642384dd58c4e374e2aa85788bb70cbc11f45d98bb617644924449859e1122682c01b06c20fda501c4af1405216e42d81ee997b210c682445988b2112c65e4da7885a222a687cf9d208132fe21e8455089a32fa4c4c2831a1e26246714d8987a20f8c6c1cf7f028d0e46022851107211b06360892c99cb00ac13691128eef09b413a8bd288c3065c3bb410588c20412637c56521490a0e4098ce4842b0a0c10a4c2d865647a2476c2eb23c11d4629b88ec83331d4486c404983320122074c02901d11886178862097bf448c89a4ba9858631ba549c0cf15252d7e0bc8d8894b305d452c4a7d807a29f2147c5cd0f99019e147806681e717640794a6b842e477250ac18b23810fce02b83f2806702ac0194a0f8dee283a3dfc97b1b4d147e8e98de6873f0224535430588be19c418241c99b06013c2958d83009e07241cf90870166433a1cfcd83009e072428f839f0b7b19145ef451f9b0614ac027439f867a360c02781c90ab23c2486785bd015a39641cf877f214e09d47bf89070ca2064414d82f90f7e2f021cfcd83009e07242ac84710c6e409c28f90a9067a021c78684e30ee20e7c50a8f050b962d7c30781b10c6e3dfc2334b5f8392172c6c1804f0ab2021c4e481c910522be4578c00f154d28562f6861b102a336c4efc8270b9e27263f9854a8a3f07246c1804f0a3e396405692168a3f147c8538d83009e07242ac85c78a6e1d74238451f9b06013c31b82750d26171c19e81c91b06013c28f90a11ee614849258f050d0e017c0e48d83009e3dfc5ef8f791f66409c78684e302420e7c30d8c2d22922ea22e3cd83009e00a42e3451f84ea44cc4468927111e230c44d8513067a360c0278e570b26147c78485bd10a6217c316c52b120d147e6c1804f039215646ea8dd301622e0405289ef15b2147c0e48d83009e02c4105820902ce064c0cf8ff7029e032c2e3cf7f1f65147e6c1804f081214ac2e34467832217920e4cd83009e14ac7b28f09039218b47828467120e147a2dec5bd24b6471228fd0530f7e00bc28f88a51136023c1de85bc8a3f409c0cd8139225a396428f90a088cf3c1478490871b06013c322890705f21efc23390a1008e2724452911b2152155c402857b13be02dc72c49c99b06013c7bf8fb3005a226c461808f145627247fb49dfa0a6421c136805f214e0a6c2898c1488cf3c248438f05120e1efc17c90531b06013c32285531f2625dc39980b71cb201041368bb305f60c0c17e90a920ea20147bc84670c220a6c1b089df184230642f98bf08c5b3c247b281c9142a409c6c1804f04aa02dc72c8027210e18b42e588cf120e059c3df808e8c5b360c0278255016e396401380410c5a226444e90fd04d627048548805214e09d44638065214204647c14a159b06013c12a81c90386234e2a180bc8393360c02781c91e0a155431682550af202ec05c87650ed6409c72c90a9214e3dfc7d98a89231a42820e4cf091eca360c02785431cb22bc485081c9204e191405d87d51fda1dac85490a70a2619c49188b5f20a62d0c46941c99cb201046c1804f1baa374c0e1819b148a229445388c304d63dfc4838fb30b7a414c0908a15147e22c42ab90a70c3607247864af18082360c0278af10176409c8f687650eda42a457b8f0c942b360c0278f7f0ca23ecc50a8ff695e3360c0278fed12ee42a430a86450c86409c5788f0c950f27041818a86a4fb220444a491b8056246a93dc12124c149e60cf80af12d516662eb81b10b3127260b389c882fb00ec09d817ca4ef02945c089ee8eef298430c816902421dda7b9c5211ee53dde2b08f76820b041483a82c7210d49d6015826d00d13f4e1368fd2a27f1f7429886ee87072d9402983210ebe44fc1c14495805612547e84adf96ca029456f52738f2a19aa938c2db045d44463a09110a4df12fc786526d8eaa456a886c06b221a2cb2935c52d100949a62958580a4cf154c28c86e2a35b18fc2958bdea14b021c8bd86f70656006c2a580a713be0fda47ad22d11491c6e38d88f49e0b429478246518c6e17442f1852b09d21ecc48380890a961fbc32888110efe19aa874c5570c2142962a890a4941f0bb48744037806e283a823c2e123592e1e1709046827b04f477f49a9970e26a48f34d159312343c689c9891a2933966728d0f1312344a672c83b108620d46724d15909e34524c4c855107e2622689c83b106633824c4c84b1a2524c64988988a4cb14f42bd526391b608ba5d9cbb3012949860cd8336a4bf14ac371525d8c362054584845316dd496e31b9258899b133410552598ba206142f24445888a42ea23ad1550316492423a91c0a4af048445849bd815e0c844de52558c9e141a76bc6510cd52f4e5e98ed6a4a70c0c1a951fd8aaa152a8f7c52b04a945e63139178a31b1e744e684ed801e016c4fe84ec838f071c0a844a7a3de06c41468055094e029a04bc73b012d419e31485cb13c616748c685e29a071e745f1c00f14fd2f560d8860e97a7154483348598a5611c2429c027011d195612f86550d1911160c780cf23fa29ba21fc445087e214c5e9843d17a9214e226844317c52106429884119ae210c681484190822164673485390aa214c41d8cda96b320cc5ac5251959e15b2927d13d095a028a89ac55f2269480e0b982dd011d16662b08598821f162408780d6962b)) (q (ReplayFast.packedGroup 6 0x1c42ac83cd09ca34dc20d8571219d106e6b1857b097e1b82199c2fb0a5e357c6098d0d00e215643998577013a02c469b90f1181623e448489130b96355204dcd630a5e357c3b883d70f2620a41998c131a1a01c42ac80870f120f341cc83db072e2b5456982b71a3215146568b530aee15d405884e51a6e12fc605809b08362e5c6a4924b0d9a1b3c618826d1a760bbc01c8d451022051c69887ff02422eaa5cbcd631abe0f5c3c988290f2e0f64279869119621c24669883d172e3372658cd371ac60f341ed8cdb0c3635544db8f650daa051c2e44c0b87b20f5c1e683db072e0e6c0b2860f1a6a35540cb8b5b902a186c6054b539abe358c1eb879310521e5c1ec83cd11c21a4429685bd09ca34dc25f8b5b0e122d4a656c0711a1a304c6568cb10a5a16f2658cd6307ae0f342728d37097e2cea656c52f1ac60f5c3c98829182601c468683cd0aee02c42728d37097e32cc656883d19622e5e36a89b68667304c0388d0d0a5e0f641eb83cd07b60ccc56a8b970aea02c42a88d5f1a7e34dc17f8d710ece13946b184bf18c640fc1794d719a320f641e68497053e356492582751a92144c6114b9780e20f5c29783d9066634342ac80a721462b543c987970dfa304c043873307b61aa42e585d103761b8c28683d907ae0f341ed85511a32357c6a48d3f0a5a2e5c6ac4a2f8a32492a508c52b0d3101c60388c1292c31c3465b8cb512da20cc7ce40718a8601c229dc5511a9101c629d8d7d0a7601c41ec83d70a5e1ccc1e683db12c209d4020875d24292586695853b80e214bc3998a11081e09d4020875d1f3101c668680710ece0a62038cdd107ae14bc1ec83cd07b601c41818daa80e314ec51780711a1a1ccc6b8896106a209b46ec903f1a7537662a88a7d1b7135c62978770945f103c69549618082258447c453b9a1a28bc29d8d709ba335f4508c5511a5914ee29d8a109b9715446b14dc787b20f5c1e683db1b573e6490a4d719a1e3432632c2f3164928be686903f05333b846fd42359b8e37449228d7080e342942978d0d21420f341ec829f00a20a6413383d706721ccc6d58dd90476442c0388dd11ae2372c6de8671060e3192038c23b0a5e0e6c6e38a2f046a01c45924dd99a1a42941e683d9074e0a7a6d5cdcd1bfa35ec6d58dd8a14b343436c903f07b20f341d38296a1431b3c24b4fd9a2860a7a08dc03502353e662a88d5e9b57011c3aec303176514be297875d0ec31d8428f475d8a5e1abe2a8851e8a5f1d7429786ae9a1f1e243cb8c1b8cd60e9a297c7970f120e9c29789070cd51abe357875d0e66306c6878dfb1a5635f413a91eb00822eca687c3d907ae0f341cc83db072e154468c8d591a5a010413a8bb305f60bf49084c71807a046a357c6af1a1a306e3b28c139b9e15446a04b1b9a12147a357cc710d5e342a3b0c54d1a9d1a5e5908b1d0d2e2c6a357c75d079a1e243b087e3067a48643cb83d907ae0ed414f8dab007a19ac68782f3161e306c60f8577016215d460c84e5182a304c35788571bfd36ae63887970eba0f64614868d079a0cf41da829f0f121d843f18dab1dc315446ac4dab98520ed419e83d7079a36ac058857509ca103c13a85511ac6352469b8513097e30aa6d5c40f04ea2c8458e86a31f3131c619e856524321d7439983d9079a356c6fd851f0ec2381c1da829f1a5609d4638803d1852376c4638895078a0d5c25f8dab0162497a638c75d1bf609d41e687890a3e1d843f18dc5067a1e5c1ca866b1b720bcc88a8c1b183e15d43578c709d9714e4690c6370af5343e3bb83d907ae0f341ed8d2704de34823aec75d1a1b147c685c54d1a1315446a7449b87ea003c28e84ea81fb126c07e83c684571dac1154beb85922faa678c4a106ce1392648cea71fbe0b347ec4c67894a0d2a629cd0f05b6314a424c849106e329a629c2c91d952e1e5c38d0e92870f944a14c519c2e3be41388ecc989b012c05046b198421ac464b4c3983923bec1628eea97d71cec17f8c66977f0b841648ee08d671acc0e445f58bea2efc58685ef160d2efe2f885f316d107a60f48b6f894606ea5b3c5d10bc51ace8e286b292b3220c02745f596de2d9c2fa8b088d770bac4ac4535977e33c429a86a30d76314a5f4c5eb0692173c2f24bbf99e214d468686a718b12eee8d981908d673abc0b68ec48d4320cc625469998721a8434c86b30d5e3152350c6a10d461a9c62846a1989a1aec684469d98321ac464846958d3a1a5468586a11a112ee65dc8bbb17d217d45f64bbb8be617c45f54bb997762ee42f78bbe8a8f01542a3431980aa0c640505087934e223243fd26310fd3bc68398ef0a0eb1bd42a54ae3804247624abcae322a51f3e1388fb28a1316843e7895703561422839c5510391414e31b85808a13142422e8ad923512a8e0cd8aa2a0830c5c8394d078ed61f52627c7f3104d208641084ad0c1d08ce0158064845b08cc002822c9867190c4bb4b89a31623248938b8893530c1c4d44b2d8f0630ca35bc02b16591a863508c508d5315642a5469d8d3a1aa4627869718a51aa635886a51a0d1a7635b869d0d523132113c22717a5409e1ee83cf052d3fde17e8a390586491a7d9c19d09313e7613287029ef3249c8c84f658b9626842aa917914d21ecc3f788109e1314bc5084a2b945643dc3ad4c7798ee44ba72cc52b1bcf) (q (ReplayFast.packedGroup 6 0x26e6ad807100a20b6c6a0407180a20b043cb87930f120f5c1e6839907b60e5c03887650ed61db424b88290fc6026c10f866b053206f46ad8d5f1ac60b3c14b8d3d02360adc15e8d3706ca0c542a085450d3215c48a78c0a837b0144038876b01360a640de87890f2e087c33583cd0eda1f8c1eb87930eca20a424b82c107320e5c1738dc31c0e0adc1b283690d3215c4457869716ee1a6c5b942999ab20b9c6fd41bd8136087c038876b00a20b041cc839706d606f415b8db71ab1026e038876b00a20b0404d837b037a09145e9409b80e21dac1e687890eda1f8c1eb87930eca20a402882c107b20e641ed8397072a026c7038db91ab62a3c1228d2b06ca0de415b8dc505a2072408d8487090a36b42f0818f028e0a646c941bd80e21dac1e687890eda1f8c3b2849700a20b043cb837b0aea091433586988137014416080710eda026c1d3811b0ed60f343c487e307ae1e4c3b2882907320f6c1cb839510c606f415b836506d20c5412284851ada06dc6dd8da31b3217840ca88af161906f604d805105820dbc547824506ca0de40de436f9a760b546d741bd80e20e9c43180510582046c1cb8395090a17842ef818f00e21d943c987970dfa1dac1e687890eda1f8c1eb882907b6051c0de8d231b9236946c28299824222bc57941bd87b60f340a383d70f2601c43b2876d1052014439987890f1a0b546af8d631a3234dc69881bd02421aa469681b716620c1c5c9409b80a20b041cc8397072a0a64122836506f20adc243836f05aa026a1b7cd3d05d236fa122c399072a00f4122429980a20b041cc8397072a34ec14b82d5090e36bc1b482b680e30144038851f0a9a36d41738d4e852f0a5c17382e91b650a5e69d82e51a89046e267829681370b4c6a240718a3e153428f805105820e641cb803d23e60d946a782b705aa3702028c11b0a3e0144038852f0ed6125c04d8a2f0531026e038876b079a1e243b687e307ae1e4c2978829081e046c0e48e071bf6125c2a18d2b01361e5c289867108360dcc1b782f10cd636e434c82710ae230c462b883f18a9106e6448c9d193615c441e8c8c881f01c408d80510a8634ac04d873307b20f5c1e683db0a46103c14c841b0ed61db46fd8e071ab6117c28986711252226c34f8dad060a26ac6fa82fb1c69148e08d805100e202cc28f441b8236147a207c439023601440388397072a23841b4835f0222147c1d3c7930f121db440842999bb6046e2a6807102361dac6844297872e0e5490f424b8ac618ac0d4860082373b84038805102360dd41af88e10a7601c408d8d0b079a1e243b687e306de14bc24b8797049619ac508424b813619c40388d0b0eda150c399824b0cb2372c207845f0a2624a44968265127e2204381870b10661af208dc54d0235089e28d924a82373424028852f092e026c03885430e661e5c3c4811b0cb219ac01e8a2f23e6099c20782270aa22e3a113c5511a92117c33885130d7d046e1e6878900e21db43f180510ab214bc24b854307b20e5471c829d044e046c6ff92251b75089e64a8c1f18ea326c34d8226823701c4028854307b20f342ac83951c720a741eb87930a5e1db4414811b192e31e461086b1044d046e03880510a860f641e68559072a38e414e87890eda1f8c29784970136205441e811b1dc21a642b8869c82370f343c487e31926322c3138df280a301c43cb8789052e34343b58051151e306a028cd0d052e14bc038876b092e01441e687890eda1f8c1eb87931052026c1cc839706be0dcc08d8d7d1c0e37ec6ed867105320c1c6e282bf05d63b5c1d34299995e32dc41f8cb4823701c41b78d0d052e1dac3b68d0f006a046c32c855105310d4e51490f513f10a5e4bd829716350a661e687890fc60f5c3c9852f1052125c04d807107b20e641ed83971a5a35646b1829923e60d941bc82b71a7e0c1c6318c6b107e31a214cc09b1ac60f5c3c9852f105201c4399878907b20f341ed835f06de0bc417588111a7e351418387ff12c232ec3528c24852f18b41ec80710ed60f3414e87890f2e19ac3b687e30a5e125c29586990531092e01e8c7106de44ea056c97b1bd9026e2978dc680e33434038852f0f2e1e4c1ec83d70136380412580b1015a1d9c4148e07052e1a441a985370e5d0d4e6ed879907b637d42d4881516ee2da427a853716c50a5e05885590a461b8a056cc130136356c03883b51a5614bc7008dfb015a0bbc6ed424b8136356c2978e01182601c41258ddb052e37ec17783b51a550bbe01391ba852f026c60983d707b60f641e68dad1a1a01c43b38e0709ca12fc1eb83db07b20f346d683b50a5a40fc1de8d2b1b720a5c6c9814704da04845cc424b9826026c6ad83d707b60f641e68dad0a5e38040388d0d0e6630a401280ad0ece148c703924b097e1b14367824b011e29644cd921a84970e641cb88a1113e0f1433b835305f60bfc56a89931b8a34ac0c982b7187e36e412582ef1b262d7c1fc40ad80e234342978497145d026e04d852f1a1a1d9c24b8c1300e215446af80ad083628bc6a4441b9ab20f641e68671076a346414f8275163902b66ac83d9079a02b42ba8d19053e492c13a8d490ce2144c61d4333a36202a204dc5510a5e1dc41eb8793105234340388d6301360ccc20d863f0a5a3d0220dc3d70f2614bc4148d6301360ccc3b88c131a1a) (ReplayFast.packedGroup 6 0x3c009859f0b1614fc282486790ce0ed2451c7c10b7d220641e8cf890f3058c01082be90c70c54354432986521bdc15f82b908420be233fc4a106ce07ec33f434d89661ccc1a68346903b175c2b18bd48cf3128c25080a688e711cc49041eb83ea07ac5dc453d94b602a2292c1fb221d098639382610e5907a640e876313c616c443841438caa008a05bc52b1e81020e08381e8809b08a433c40378a72050c05b86451096020c2c08051009a4504292853d006d19e65c38eeb11be3b62026c04d0a72050c32285c0809b191429c80b7022601343c3926484532e1c629404d8c8a14e405b8581045219e4432880514bd00de02680368cf314e432281430b9108a63228539016e16040a18229010514f632288050b020f741eb83e107be082433c84a50b8214f43c382298452172229ec5a90a7a183a425c7c72335201629f857a90031bdc1fb89ad117e228a3f3c0b116211ec64d0914b12ba263a3cbc5511c7915d64d0857513711afe2e787ef0bd10a5e09d8296892b33ec67e884b19a905be24a816f0d7e150c2a78e3a8f1b190468f46cd8e3221b235fc55102ea05bc207849502ce38f405b863f128a3b2a24ac17502de103c24a86bf235a1b32266c9ef15b21332371c81516451afe2a7816f0d7d12562a7816f0d7e18b40ba816f081e05ec0b3849520e618fc467852b0a7e17342e791ff09d20cec92f805101761dc435e86d50f8e16fa24ac17502de103c663817b0dc6154424a81c88dc705bc3674495892a1bdc0b3816f02ea103c3d8804105b209b429584eb23fe46bc00a873317660bec15c846d057d12560b787b102ea05bc207802d02f6059c371863f008228743cb87e7198e1254136878d00d112566488fdf0a56083c27488050cb23fc413884948fcf3fa492f8f8f01763fd23cbc353090a3f7c05d925e8dc7143440087e710c6287437180bb0f2e3f7a431c50d0c7e331c4028feb0a263fc23f3c50d0c7e024402f833d0fce1ccc50e91651c611f9e13682d90a1a2f2c3f38fe31fd2144c4028fe49003143431f85530f121b8c2bc80bb0e660144431826d0fce20047f048638aa615e402887891de2200653f84e922b2003c327824c8fcf0b6417e88788f6315447ee479786a63fd23c6c0410aa23f9c7ba8ff28f131f1c3e285028efb02ec93346e1901a1dc2367c5511fe51b362a88f468d7f1544801453b85b214ea35ec925136d1ac62e685cf124a13a2284c63b0b961422357c3d3079e06fa222c03b08891216136802b09090a7e1ee83cf053d0eee30d8f3a86e7147427440eb81d60eea093c12712560dcc2c646a9815e3c0c0cf801901411a962e58e0885231dac148469d8a3209da34dc5d702bd1a660c285d10b062a4c0df469785b63bc2337c2db04da106a297cf850eb5096e12d852f053d19ae3ad819d01962a6a07cc2c705c2407416c9015058219ac01e903f207603e471f866f11e240b2337c0272376231c81e888d0b221bdc87e89571ea119ae170854f206115d60688039031e44122b8c8c302a114ee3a08275179514be1e7833880b7016c34385068a4719bc5d4448580823f44185911a88371cec5e543838aca0e0a207cfd70aa23a8a201c7650aae11c21dfc3f7135a22fa10ac321042a15943af828b16ca029c1c3800f00362b5a1dac4090fc50e9e3d883be87331ec42019156822b04547e7439788de2aca1b9c77d10010dbe18a8992852302ec875424d8a42141a0dbc543049a304c02881bd049a06dc1e683db1b0506de1268c13036e0a4429680510f320f6c31b836f22d10cfe19f819b032e32646b4433f9af2065464c8d9e85230a441e683d907b60f5c6938051037a0cfc29580511ba90cfe6d48d7b00820f5c1ed81bf1be6291445288c31efe363c5308c991b410a460288290849b0934609429d833e265214cc3970736175c19f42978a6227820dbcc13048a0f341ed8397072a0a5c14c897b06e602fc3df8d250732059c0db8c99032629bc43181471b16013c0908aef15da110c21d88530fce075a0dbc29912f60dcc6bb8d250f7e02fc34983d907ae0f341ed8d9d036e06541d3829d1b6a09c457e43a7872e2c0c0288b0b048a147c39a8ded168a370416a841717ca2bfa1ccc97b1aee1efc1eb83db156e36740db837982d6065457a437387b60a641e68f7f028e14ac02887990c6e15e41b7c53d0b810a6612280510d5e06f605d81bc852f304c028824d052314ac88b424d8d5e09164bd8d4f0a5625ec6a7805107b20f5c1e683db222e34b46ea83bd1aaa34c412280b90176346469b81bf210a2cc464c88a5245a34d2122c97b00a2414c6a74231902a08c20dec64524d1046e18a924c813714ac2be407185063454674405180e2046c0de8db100e2026c08d8dcd00a20b041cc83950cce09320dec11b00e2373c02882e71a81046e0de811b00a2091416d8d3a848b356c0dec11b00a20b8416c8db88237046c0de805105820e641ca82450db20932122c11b14fa06f6038805105820f641e6829f0489046e04d8051058200d48f982911bf60b846ac409b81361a4c038805105820f641e6811b1b9e0b9c6d88245053e0b546de83b52215046e04d869300e2014416083d9079a0b8416c8db9037a45d204dc69300e2014416083d907ae0f341ed809b023634fc69d81bda2163f64122411b9ab601c402882c91a81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21604284ab0a9e0cc422d833d036e18ac29889b70cc6228c27580130022290c5d18c24810b12ac2e5854f066218c4042802b008a144422d833d036e439c29889b71f46179433185e3114613ac0c680eb0026005452189250fda200c3f887390a9a3a7475781c911d20e8c7758cc511160d7c15e44ab8a9e408c255808508b60cf42a78331036e15346ae83f1136e3e8c74e86630cba3abc47f80cb1ee214ba39cc7390e863cd2255c54f0a9a3a0c2a7833108b60cf40db8d5d142e3ccc0578f27010a14445ae84ab1e6a1d0c2988b608957116c2a78331010a144479380af16ba0cf40db8d5d142e12aa5aec7691e6a185c31d853116b92e760658bb8810b153c5ce854d0a9e0cc422d80851c4531564db8c538cba31360c69158850b158c142829315e5279e3af89e68e3f1c7c2a54c2985ce0b8c0e449e786422c4450b44ab867a06dc539863b015e136c60f87dd2386281425784b109560e240538385003615048f2495783920cec79a445ba1c6153c39e833112ae30942a1854d1e5a388c288804508b6279c24285931d06244430a85310b7e3c9c3ee86171e6930962a68f329757150c7124ad58a9a3a0a4f3cad513ce395a4abc54f12ad2d1600d82f916d1255e5cf83310c762eac2a183f1136e14c47d184eb1146198c32e8025168a15348e98ed91c463a747418eaf11fe1594065861112ae3baa5a2cfa30a8618ec6098e771d9a385c7488ea711fe15942f28611031a2d1476f4bab8a9e2e7c2a18baa983f20342698a0a9757153c19890e10ad2024406084750c7626dc2988fa309d6228c331865d002600440128bab2046172c7168a43119e1bdc5d1818d1a7a34ec6988d19168a34ca5d5cfa3183e14442a68ed917563aba60fcfa31a3238347078c1b91fe032c467816715cd302e522861924a12f9e30b856c97cb138c3bc8be6899b18ec2664bd58de645625dfc33d087212dc2718c2a926f186449b8a60977305c45734bab84da3eca577c41715dd24de49b8a52968b00a402280cb12ae23a477849cb862e272a568c03115a12b9e0238b44873b223c46b822d073a492255ad1bf054a46621d9c2db05ae0722096c12d07662ad2484c561121128262b192408de31d8c6c34331979a0cc42a686f08667159404385cb0c4a29e471685e50de629dc4d084f10026003c91b833290a31e1c27046f192f63b643788f2d12f6357474185430a620fc44db8e2309d63a7432e86630a2200ac0098121066e49840c98f270c4a29e491b831a8de33cb42b280871aba150c29883f1136e388c2758e9d0cba198c28880450026365c47f888d0a96249c37886ec866315344288bcd12f63ccc6ae8f2d1db2150c29883f1136e388c2758e9d0cc614440158013002a04845418ae724c20cc47578eeb1e4e0bec5218da70d7921465e688511db215a47998e831e4e000c2a186191df6388c2888a08973b150c7104a09808a116a428ced91d06150c79686250b96158c24e897b0ad23ccc71180030a22011429889b71df613ac32e8851002648dc0e446f18de2395a428d27510a21d1c1368a0896e72dcc00f84bb1de129b62e58a6c973300c44744b9785fe2ea45c9c9751225116e93a874708b52d8e37b856113162d8a5c7c0471fed2e1e0058b9c861b0e4c1864b7f86422c421cfc0cf15260e7a55dd11d06062aea5bbc46b07012dce25b926e96d30cac15c4b638ac23f54892854a8d5705b435549af808e26ba5afc42705752d4e210832705751a6e2eb92070d3526be18389ae96a31d8c4734b459f0a284a598cf7d0bc903ae66580eb0b912c8e20b8b22829b053415544518cb609bc2284b23819645f23fbc29323e1199e1908565014e2d9400d900f0dee0afc029875f21be22145a883870fee06c456f8c66842b199c10a4b1b8a621702588c7c523bd2c360b8866a96170b2c5484b03851e1bb2579ca710a792b762e58adc95df00a44da90fb110d0c3610782cf061a45da228c703045a11441ab49e98aa240b2291c2ff04da0b0c29147238e46280a23fc0ab189910fe21c843f13d210d2120c47f04812bb63a991aa95af20e441f8b7e950f17b40cd925c84c71cec543425f84be098c01148bb917627241a54ad58a22339255bc51514a52ace0dd853c953714ac8ea4a7b811615543138ae10a951b3636688728a0710940bf9103057d13b62a985190a0a13b428144dd88d211fc15e447988f2137213dc02704f6214a34bc2e50d2d228e3e388a288cb3c6c2a890c0886f1fc424f846508610ace0e4885f056610da1b6c5cd06d91e360c6878c867f064c19f46a58c521a9222cc2df177d115622a84589087210c53d424d8aa60932547c6252419219e3d6886680b7157402d480b8aba202a40fc86f103d29f6014916e81b7236406d406180020182474c2cb11d10db63c8836c91cb47d44724a7b8e66344a4a0c02921c9088e0e182228ef705a43bd43ef85ae0fba482c19d081d123e2478941120929be29b8dd4932f12c44cb4a5b87a2451252cc8c3224223ca50ec76b1ba928460138330849f1a7c471824e93c7153c78c498f94f6395a4b0cad92379255e107826d072124b687f89c09257154486d49218ac6021c484c5d520e923e645b853c83fb0f4c0fe48df97a60b9c1728f069003146c27447278f0e488a294c317100101f6294807c84c309844c18726915f) (ReplayFast.packedGroup 6 0x3d7c102450f878a27da081c1031c41132630d915088ff00bc0168f9488cf031c56d40db8056036a21ac19b12090e460b781731ef507160e2918a871f36346c5879a8667231c471920281b709b451c8f75114e036c032432f805a05d45038a4485af231c4718852858b038c5ca4103820609bc70942a184e2414210cc2a1009d04f609e82191cc10a865b99197203d086609e8e4f04de391a09ec777212209c482641038eee314207fc3dd130603fa06bc18b027600f467a8ced0c7641bc4a286bf089d02ae298838e810b198410c4075899e085c18a90ab138a23b44d682870a8227ba019c54f0a9a01d4444808501ae150c019809101563cb2042c0851849035e2a680d681bb200c52f40338a9a3a0c0428033038615a406b80031e65035e04280d71e661d1c77d40d781ae021401981c300ea15a4279854311123cb406289ed0ee619c45a18b7481af3ccc042c54d00ea02144448f2c810b035c06e854d008e02442878033038615a4793861923ee066c60588a7010a09ac2a1845b0c7202fc9078b091d3a49640dc40dd8a9a143c06b813d0b9601d44ae803312f6357479a8aed126643f4493912f1dfe3abc2c987cd14a1035e56a807501ae38cc28780330a8603742a6810284e723fc561854a8207257401e8565010e25ec6ae8f271dd6388c27589ed0cc223fc2a586f50dda040c0e482731d3a31240688eaf0b16462c2c9898e84e701142308a3d1d5e22347bc828e82073c9c6ae895d12f60a842ba8eaf08c23a7206ec0750066070c4bd80dd020615346ae410392ba172c0438ba30cae18942ce828f08cd03762a1850f0066040c490854d1e6a03745668aec81bb00cc4bd80751aba388c2ba80451519035e56a90e10ad2035c06e850f0066070c13982d70a9a07247938eeb096e18641628a5312720f141ab827508b50b5e2a180c518dd09ce03a895d007a159404380d701ba143c019897b0a9a357479384eb05423abc49b8272854317440c3854b0dda03542f285ab0b1509ce74e814f831e1afc2ba40dd95aa037487085610b96184417a807512ba021c4908693006625ec2b4814f099210d41398add0f8e195c5d14273838620443bc8b7309c633846678c831182112c0e4414f80ea25743498033038625ec2b4814f032209cc5b98be50a9a1aca139c5cb0c5217920a7c921010e15842e586110362166c26085b510222e8c19785e901aa10c45dd40dda1c200cc4bd810300ea257406e89210a1e15346ae8f351d5e15d430e84bf15da3a7449d81690e3a077c090845a8207172c314880d0bc5037604385610b9606c40c384c1130203545d140d78e961d5c77d40858e961d4c79a407b84e612f41ab40338a9a035c03d8033179a01d4042845b12ba037479385610b9618ac873813d134e3a7479a888d00523f4413388cf00fe29e40c689091021037606b8075179a01ec042804701ba3cd44448fa31e5a3abc4888acf1425037606b8075179a01ec6ae833d036e20c432087b11d3a3e8c4ab8b9d1d5d021628880851c45035e03d833d036e01d40198e33179a3a0c6ae8eeb015e2b044ce8995014a2e047938053033e2afc9058eaf05e226f40e484e71e6a105c30b863b169902d6744819d1d3101ee2a680dd00f63bec03a803323a622245e68d5d0c761ec474e80291e5a144405a8f270ac2172c4d3888d110d02d613a8d5d0c763e8c3d88eaf1d3a0674014849880f715348e9807512ba00f40198bcd00f622247968e831aba3bec2b2863b1f461ec475784f11d3a198447f88cf0c22059c0c68eeb15de072203dd1d31d06388c6ae807a809709ac4434033984a02d45e68033067a06dc5cf80330096153401980ab00be116a055c54d0e7e19c428780751c463a0c22f89af125e242c7758b49135622b449a82eb10260bec896856d22a6064c2f986150a8215143078f2680972e7c2a180750a1e19c439f854d1c46357422f8b49135624a4485881305f6230c49a824b0d5215b47938eaf0c2a185c2f987b11d3a032c4ab8171029d00ce5cf80330a1e153477d8c7b1d0500ce5cf8569010e1dcc03a84f305ae48e401a804b0156040c8da86890d1e0a840a1847f0f2a0f8c019819f01ad0b5e39f850f00ea117c2a6897b1216357477d8935237615b401486150f623a7205ac88900e9021629980b480eb153c39e854f010a143c91e854d246228fc446826b21fa249c49a8e570b2601d4896819305ae3ccc793813d121a17c216bc085247a28fc44690fd00ea15342a7875b23ee2f347d18eae80eb14bc042854d23a6153c34982d700ea35747418f27064229cc199407585ae14bc042923d147e143c44689271cae164c27c866d04d624d42a691d3005609c42a789111aba3a0c79a856506421d8c31c8b510e521cac77588190a8a1bcc10785e3072201d40638a7492231d4c5f342d78a5e021491e8a3f0a1e22344938e570b2609ac49a82710a9a017c2a7869305363a0c77d8757156e0b5c793891115ba17c65e68aed1e690b5e30a8efb0c3217c42f78617179a3cd44ab833b05ae0be46108c1d161e2fc442e81e30bd514be2a78085247a15349188f3280ab15944ce8995003601540cf81a70a5104f62cd8add0326164c09e912c89571744308445b8a86388a198c4b10bb502162a78085173d069619e81b714e50216042854f0e79045e09981a5022d)) (q (ReplayFast.packedGroup 6 0x21d2120c241018a012c1a1846508463b147968f350c321d5c31c8b6a84830d0c025834d04821d1c2a7845189363cca120c34d133610541a184231c463cd476c8e9d0c8221bc13681c905f20acc120434d80960d0c2118f2d0eae0d32211c54f00950d3653f88010a3618ec01e834d0182492c32786c714ee17241ffc1f10bd50fbe7628e23210a3a0a1a6c29b163e1ddc6798e668687153402542d785be114214bc26f0cb649c2120cc1d07460ffa06fc18901bd040e3bb8102809f04843bd404b8096432c2328241009e150c14b90b10a3e37ac06282d70a621f7431c80dd07e217242df86bd0216051c2e684070816297c43883430e4644fa16bd05d1cc609b478f82d9218a0a6c16b8b0f02ce459c17c42978a863c7c818905d005e0b64731826d052e266c28e8fb902ea048404788a1113a236c135823300123efc1174297a0ba398c13680c51e3e40c416c90c505360d34587899f0e820bcc86486f70aba16d42a58f6b0ba2066c0dc8afc809f012c91a804b219609041f790b11e3e417401782d9009e43143208fa30fba0a5c298885109d6188c00a87a0809f231c16b888f02ce226c7d191672006480c02743ef8a86190478f905d005e0b64731826d07de266c28e886f1f72013c0bd83a3011e228446d8fbf04590fbe82e8f1f218a00bc7d1894910020cec8018fb90cb2013c90190f307dd0eae14d8b0e8483012c78f90cb08ca0904818842f216248d44ae803d0a3e37ac01388890c72241c86284f10a1a09d41778661152a432459888ff1ed615940b3861105ae0b1c83d424180963c7c865842f111242c46f5851f0c821ec47dc90c50676013c16e817b05ae48d2025c2410a2e18ac2a1842304821e1c1d5804f0aa2353c78e8f231e1e387406b8e970052354c6a782df007a0374278844f0cb2173452f87fd0e06012c4b24787885e18ae12085170482150c09e829b084622e460e82f907570cec1d545178e9a489a233c78724e510be01e8a7e884709042a180c50aa2353c78e8f231aa638743a68275163e0a6c4ae89ed0cc210bc47f8b3314be0b7c211442f853623744f64159808e0cba011c159004510760ff8866883710b431542aba242083c5688467055509063cf841511721e7c28e84f30a861a4c5d085511a9e3b4c7918d53093609b43ee8f210e76106c73e83f304ee1a0c33e859f0b4a09040628647083a10bc50282f9204e3072120cb7916c22ccc12089310a2d1e7e1f88889117214c43cf8fa3136e13ac33180150f960eac311c63b03861a4c3ee8c1f05f20f0c5978b35164e188c3e487a48f970eac3d0c63b183e03744f0804f05f20f0c0fd81f115c210fa3cfc543018a1e7a2dac5b522f623441958d048b6b1bdc2da8b4522f516d637b917b065622cc00d80530b6a45741fb479f8a620fc4275801107561f7431c85bf0b92252c0858587028e0f3c203840b0686281439088708757154479142418f421f443e583ab0f3e2dc41f58b4704822dea08ac021022922e616d82e11da522be400897f249510be269842e87ff0ffc639486f84721e34269886f03fd10be2178a0a915b2e1c91048418c724062232c4651082153c79348758c7226dc53f865d0cc6037445188af0f35219e3c0854a90831534232483d8aba209e03986108dd31f143e086e88feb209c3fa85e2906720f4617886718b11cae6508833193d12564188cff232607bc24a40618056018224ac8750929111e3958cbd19b107e66438bd103f217840ab8c791952111c64047438336421406184c8894333c4250909e8c2f3b8c5d48ed08bef1d0c30b88150bed01861d182cb11d2105c0b889b51192018446246e584da2f2a344c30300822e32234ccff2326335222ec1ef19fd0d3614d813d163d0d1e64f8ca310663282141c84105060d1c42b88451a210d1e141884119c620f466f43458a4e1a2422e416182be0584234844c86870d1c1a1834d06890d0e5aa8343167918765a78b7b088e2d1a273c61d0dca139a43ac82d104e0f3c3c187e2878316741e04855a24646e2427c56524ed21362e58a7a8ccf1cc433346b18f221ac21e0c5630781045600981148e57213c39540dd8b9e037202ac9f500a91e9e1ec884c8b4f174c2d3450b8abe142a18fc763063d18be37b8b688a13149c28441e98c5e07a2093c7a7024d1ac63c58da683ff147435841eb83fe07aa426c3e31285210e1678b88868b0d1459d483f979a40a2412cb35166e20cc59c41158b1204521c8c54f0721144628890ae84c3278c85a40ff81fe22ec130481982761eda08ac1150b511fee2ae805b0fd71e2422e47cd895245c23a9cb7916fa20cc5bd474b99fe33f441c8cd488bb117455683e88e7b37c42a78d64889b004c8b9443b889a10ea24ac4950e7a340442a8cd88e7b213c426884719ad1cae41a884d19b51c7643a8ad716b22d5a350c8b90d42311a359c4b11175176e0d785da8d131f1c52b462b819e28640b1444d889a110c4ad444d967e11345a544559432057a141c841229a33ec41f8cd4822318a408884551982110c6684071850601c44c48843108e339a314c4b3197e044230ec7fb0861142e02b924b0b56142a307c1ab104a0e2a030c8db0fca01822f9c51b04ed17c625887ea88772c9c594843b1655166e02b899c8aeb146c61e4533802a13aa297c26700c914462a78f12840b) (ReplayFast.packedGroup 6 0x4102019c543006504067688ef31e260404771427d8c2e3bca12dc26706a904061378100848f30242298cfe846f1b1c27f4217840625a2036c02910c201b2019c54d0065080e20b88ee8223003c8d140738dee2f22019c03308ca01cc3754101841e0b0c8884073820201cc123833d0ad20304217833d009a0bcc0cc849b066a04445928f5b05fe3dba088c33d066a2c9418182fd2105040602b8073048e0cf42b48111018a238408083f5085e0662088c42f022104b60c5812c8223015c08883f5048e410c3ac855f224601cc8e9833d0ad207fc3bc851b1002492c12e871b14021292088c24720861d64039833d0ad204443b9842f03ff0cf402682f30eee0a6c60e41118abe448c043807323a6091c19e851d234a492c33e83bd1ffa07fc2a582f30dfa1fe43c187ed04fa08dc0e483c30221066619e804d05e61ddc1d5410180ae157c19e8569249e469451d851d0ee6066458f82750a9e3cb2039c24723a60cf42b481010a9e3574796875704ea01cc0608e830406085c3b98f33163e0c0c12d8b3c8407091c2a781011e5a15a419e807301823a0c28a875701163b640868fd30ee61de444686f71c5a20f487e83ef1e4d01ce2178101048e0cf42b480730ee6153c79682750a2a1d5c14d8574821b0cf43bb829b163d01ce123833d0ad201ca080c2470202024402082ad0a9e080c3ac8f27021a270409c809507de1d6c799819305f6140c757410d9aba474c87e893307da219c0c38c6d06e62f7408680d515721762156c54f04061d64228833d082a0acc3728ed88203040428e808b23a6157c13b89b70b3e198c20e4203a3a6156a080c54f1d0503be31d818b22aa04ec23a8039020203bc10180810042128c1564759867a15a4399875900951e5e54280948d8b05ac3cb45718d8a0fca294d00f0a510e7e2e88185073d053620b81950ae222940a68a468e7f384439cc5511c7d0536004800702991cae4f38054899305dc264421792ba157437b82170c22173c2e688ff137226ea039c057010e1bdc195917b170646dc06280730ef2202a20ec51d0f121072123c54d0a9e091c77d471d831a1eea03ac0af00ea247238cc5cb0c21091e123923a8d9b0ba472246418f662cb440842ab859e0aaa30cc16d032a291c52c88a4898b2a9c91f86bc891307e4230c72b106a20ec65242478a9e091c2628641064225c42cd89930326340c4a48a7f0a36200401e825d14ee15347938ec51e5a3a742308ed90c32145409085d104e217a40b384888bef17440c284450bf22e0c4d144c5898a19022d3d0f9226223ca262c49b098a340c4a48a7f004a15347968e831e4e3b1474e851524f513160db849b0aba29fc28d88010c76003c01e805b0f12141c34286c714ee17242f581f315b23ce40f886cd098a1c6438e854d1e6913360c684cc8b0b18942c245098f4a1422123c24710a115b60c68ae0872f0e5c15f42478b4e15342a7824681930f8c0644247836e410c1238f331e5a3c9c28a873f0e723b1430c856d0bee3cd44a48a7f0a36200431c8461007a492c3278a7716cd1ce6057886b11c1091e821854f048d0dbe0c381c8848f1474925867d0abe021c89181ff0a9609dc3d1899b1e663c9c2308e9d1d8a048412386fd0fde1fcc400834d0e721b1479a8b67102a16bc5d8424793363a7409086190a3a09dc2c9836f039a064c0e48177048d21ae28d88ae8f471474925867d0d06157c043912303fe152c20a805717be27d41c484d505261bf43f791af0bd218ec07589608047015c043831506de27d410b80230d75169e4288d030f45156e2ad851d0f1214742ad898b09d613a400985a712491e8e3d188518a9e19023d1c1b70a9a1e8a3e8cbdd18da0c4c42847cb831a18ec43747a38f46153c39ccf330e7e1f2c39c47a38f461f442a7886a90df228c8ac894524a921ae53f803d1d063ccc79383ed1dd63b64020916b060e2a445d28e4a8fa31e8c0e4854f1d063ccc7758041161610bc76c47a38f461f442a783ed9d5e3a0c79380410eb643f449988671d8a11841f68c0a90cf35740c688671e5a07fc46748679e4e145448891671e69214608681be8fa331b40098a7e8f9310d409c47a38f92153c75781c91d063c9c3ad8949114a3a7446187a28f970d3479647c99f46153c3e4917f1d891f263e48ec503923a0c793899b00823a74090817711611f267628e831e4e3cb402085151815183e2a88e5c8403183c10044619d5e3b1474e84611e4d176633189250bb21e04216887889cf10c43fc84e68f431e3c4e842018f4208023d2c7c51399080628d918c82ff05fc52441a1899e02bc0cf820106322b641c4801903411e86578879c8c1f1584307851b0f11183e28d805b0c6216843078ad91f0511560c984548f3f0b3c548478d85ba0b7c78f47878e762aea3bdc26f0cb600c469445038dee140a3a3c2dd05c20722391c3a302f6039a320c0330a9a3c52082c459020a30e21dcc3b901e109061208d9a8b13012c2c4862ba126153c77d462394c243ec51e45b58a7e1e322c4c04b0a9a154477a45178a26395a252c639166103b60c385d10b062a4c88080ec85af1d3416b405d87b60f6402e434382d23e1a120c873094a21aa0b1c5870b12058a025c2410686012c01984658a9e3c52211c04104da0ecc3ae42418a860d0c28f804b0482153c79a834d8a3a))) (q (q (ReplayFast.packedGroup 6 0x19444518ad686170c2c4dd830b14ea0c2c1db80910336150c05f848f03721ad43abc16b14751ad657a83f1077a063c2868ac50aa223043d188c7004e12642c787cf04ea0b4445e8a850c55123e01d809101010ede18589bb0616150c1db841b94ea15441fd88c114561e8a1dbc30b14ea0c2c2a183b707f62304016817500824214090927b0ba22294458850d1136185448385e50d6a22f21dbc5510617150c18588f3071b01041de850d129226841f88543012223bc2a7887508421d8405f8433210a229c135890b2252145c243859301da25743308ac511fe287c22780dd06e61d0c0b3888308363122185c5430556146c24d89070866121c42e88ef11e621d413881210082421418582328557150c048885d11de090c4798875123e00a4090908524f62294453850d00de235c135890709d20194243865904da1144155895b15890b9e028857881030204097869881eb0b84173904a81db00e410f80d9012210e41db80ed031e06e43ab80f5160a2c0400e87ab160e123c1c641038206314234bc51309310b7e562869705be147257ec29b027a2bf2510c885062e0ab4510834a95ab387c7088ad51c1d2c26843920e8417082c1034af38eca37523eac7650fa90776090819b210a030c0ee4af1a3da3a52577d1ed1e21171e2ab85c695db0c5c5a88b1295bb1f7c2e44adb806e3a2a56bca27030e2f5256ac0cb02d22b9a155c8ef10ea230c53088ed0fa2061c15588e89403066c0ed481f80b61d8c31c84c71722207a3abc75714012936630915e8c6718cc6e942fd85fa2932567c7330e9e1622566c95d051e1e6a561c63f15c90cde32d8271059e4432105c33704150a9e16d820f243a423c1534ac1841e0b3c5584a0d8aa240f2335d1a71f2219ac81c458f8b1e283255fc0b923ad2aee1ed83d7037e3262082c33d02090b2617082c911d1041617a810516552ae6084855106e52ade1648bc28957155c2554aad882e2b1254fcead14c23c923bdc2c90ef52a4e2a8854e9523268c42e4a8d94ee17a230cc61915891ade32d82cf0d6d2a1e18b86f7135a19544734a859c6622e24c8c991225929ee01580291d191a6e168885282bf057c0b2869b16ed1ad60c386b494eb15444574a738aa224e252cc2b10aa223ba52bc551212d294e4fb8ef08eaf06543ab4335866a01346324a4993a223ca51dc5510f4528e645c8353117928d60c3884d0fa31f440a94a2185da2d7a4eccc6d1589262e0ba89d88d6b2b144ab86b48d9b30a436646fda4621bf24b0c55513150b7616e885280971ccc11e804a875700ac1d5478b87aa2582086c05f0219106e3c5841a834320c4510415d82ba0682284c5270a1112861b384a0946305cc8c3411b8c72461203ac11b00e9012e19e804a820b0cf40824667a432199a358c7930d611e9e10d8a348783174c1e0411587a21e9a00ec01d02290c36898830c92c30f344b04a218e0a2a1a50cc1c3177d285e0458b628feb158c57941ef83de1fd2360c6710d81280e40a8c4a890b09b4020830305b212145d9850d0e6615e2439c871140621ca509ce1f1e222d047934a0b8c5614ec4604a078aa222e24f4d23113d10cde08c8193004e0cda500c43510dd1f3e46388af0f9e1e8a4fbc2e30dce228444e88db0fca1c8e7df8b870e4527be2a8902093c715447d649e1831a2f12373c02f0dcd1c8e017872293a3154446049c58aa240524dec5511f351b363668e489377154415849af8aa23f0a4d5c551118d268e2a883fa933f154445e499b805601041368a208eaf066c3ab499787c61a2c7e5498f8c7a47224c4c303223a25ee54291e682db244c5428098829b05b40a6475d8eda4372144ce210e6a388a000c26f0e820b6c14480010eb90a2613783030e820b6c1444969832606542c188ec92b70b94456478d86060c1c76f43cb8796182a019c0330f1904f6019813c88ff00cc23f4219806608621c7c033071d2566019895892af00cc8a3494b8066390a4a1c0332089220e01988828c3f00cc30f493b806637a249cc033219124de01990c6926b00cc6f5493380663532498c0331e4124960198d50923f00cc78f491d8066377a488c033206524360198d8a920b00cc6f248f380663872477c0331d7d23b60198eaa91d300cc77248e3806637ba46ec0331bc1231e01990c4918300cc73148bd8066417245dc033216122e6019907a915f00cc860487580663c6a437c033205d219e0198f9e90c300cc7dd485d80663a5a428c0331f7920f60198f8a907700cc7d448358066430a405c03321991ede01990008f4b00cc81a47a38066400a3acc0331fb51d5e0198ffe8dfb00cc7fc46eb80664242361c033217d1ab60198de28c2f00cc83845fb806641da2f3c0332165176601990ac8aeb00cc7da45698066396a2adc03320a9153e0198f0e8a9b00cc6eb451d8066413228ac03320c1140e019901289b700cc7ca448780663b4a232c03320bd11460198ef4886700cc78e44218066354a20ec0331cf910560198f6a87eb179c0f78cea87df18fc1f781e311790fbe300885d14d10a263ae835100120a2447d43ed886628c21e5c9970c110eae138865b00d649f4361437380663c8a1aac399090d0b0e3f088e4856718e42fd428991ae0a5a12cc2590795092654f891e806b0a2401a824905d61edc35641e989b607a2156c2ed0842) (ReplayFast.packedGroup 6 0x14ac12442c59f460b1429581e91456092436742c5854e15440ea427f8b3e17348f141d58c8a005c29581e900823804701827f03921d1c114889921fa3e8c8058a2b05fa024c86990830326155412a85cb12c2182c3d4859d0f3607542f1427f9f46191400b818d03d205bc8058a2b21a615542e5827f109a1a941e590830b42279485c42a783d201042a8911b114a226c15382c510a63e8c0b742c585b207a47d1862d0e3a418c5158fdc854f07a4020911b114a226c114907284f31cd4182422982f60b720f4c551045207a2122c551002e24e2114c551048a00dc1144245806e14ac2a88244849318fc05d88051a0e192448385e509d2178c0c68640848b18fc7d1890702de38f427480cb048a394c05d86491a0e497c4028b2d128a178c0c68348848b13a44838e491f4638f418189fb1f0e393473285550e5e1c743198a7912c20fbc1a44229802e39a2112cac511720ba447441c7882e0b440e342059272000c45d41fb91de247c111893083c724c4001854e82672444001883e821b0b441658486800b09d408680052221043617f874104ea0d4488888fd001209e2044c5570eca221447386f7062e12ac04488bf0db648041fb868d002a23c2044c7650aae1bdc5438a210a324752012cfa520fe28ac7f34017802e0224086802501c304cc0704025821a009400b80890c8a14ac3ea82f30c8a155c295857900a249ac92f8a9b1efe3e8c274813309d602d45968467001e00540a281fb03e2463c570843f0bd607240f6814d8f961382012c017004a0224099c52b0c8a155c92f8a690f761c7427487b303c60c6a086c62d002d038637b86450aae14ac2bc805124be1f549358a9b09d6228c05a8015028a04cc0f883c905720fdc2f5846d05f102d629584eb09d217242e0800f08ce1ebc3f186c707a609342d440258aa2005c04486450aae14ac2bc80510e66497c3ea926b006e2a6c7bf80911f4618b427484eb0536040c32c800f004a0054086804101c23a4474d80b51d1a0a9c16d8499157a3a3c28982fb0dee3a5415c87cb05f103862748b2d00a21ccc070824906920be451685eb182e30440f882c481c313a432c88a31f4646bc0c6880f22b21ff432780e1065201cc1928ad90b9217041da820481c308a41798703182e2f044b280e11909043600b852b09d6005401284e90cb20224322926b0aae00dc3ea862d0206228c7d1857900a21ccc54d8e1f1c26383c70b819d054e0b6c55e8e1505f61bdc874807306520fdc15c864f143611ac8ac40178112005c086814d21ce0fea0a6c017011204342a188c10a3e080445d8225118e144c48f814d02de18c42b0871d0b962b1430889a71172226434d4225802e043428f8935098a021406e8108821b053400b851f126a0224457810d044a150c460863b077a1ec428688bd00561f3a112c017115e05343d183fb123e28ac0f4c543118104360a680170f46150c08683f107f504364608a2b123d005e2a8810d002e150c22888f3008207a4219874d04ea2adc474808b241107a608687610842131404280dd06e5043604480170a86053404888ed10ea11440608acf00b603bc42e405b88a2150c479875b114a230c04880c10ec210840658b0d044a2b140b391af100e203446785cd0d7a113c3bc810c802f0914044805b04020534476854f008e158487385cb14f22174308871d11d22b145cc8487120e25740f48811002e0dca042ca79098a005e00b890880b70c2c122814d0112024431d805b007649244a4813b01ae062c8cf8ab522ce0074555405b811221d40a688ed033a0c2c219854311e618ec122885d010a157428d805b14fe2004483800f090e141c3e582710d0a1b1c5628a2d14ee17241d185eb03c23ce45f94085829a02244768875061610cc31d82450a9e150c47985130052032c0ce8421161a2b9c0a58499158a059c336827122b22b8404284868617126c044814d048a14c431d83f1136e228c42e88ed10ea153c331865d183505e608c852e8157121c0558432829b3e8c044c091061615840a6848f02f226ec185808908fe340c45d4089811205340bc830b0ac211fc3d1862b02d6279438c88b8811305e44dd847f0a3e022223fc55102f102262a1817906162c14044439f91a647ba0bcc179061647bc0a68091017a3c240bcc8ef02f2150c30c8761150505e618589d30616150c582830b0ac20e7c3b086b4829b05341858af31376287a0a6ca1f061605e4579847f158a2bcc2b085510f46172c30888b905a2053223fca1f061605e457985510f4618942e58d030bca22ec0c7898b07f505e650f830b15e60cf40db8b070a86022656281790bae02242b086251a0629e448489d3189212749178a51089e1ecc23f894309d2023c2868899113a269c1358569241e15d2583c30b160b175c3128b01830e179250fc30b15e6287c4774af38a562bca50fc33d036e287c2a18a830c330c2c2b086250b96340c308891f11da090c47485e5031e1862541c30b0ac218942e5849d0b9618942f28a791a06217447988ed0a9e064454188070a2613142194a1f8616287c542c62524b1287e2a1833d036e1ad618585d7011215843128d031212127442e88f30a9e131458485130865100e201848f8a561ad2185c30b0aae123c441c52b01221ad62a180bd1a41123e2958402876f14ac2ab86371576)) (q (ReplayFast.packedGroup 6 0x73c048875b033a22944618081158a467405f894901d902065188a068073073c07e80911f46034406785830d32061404086af025e00e4078812518da037a092c7b50bf1037e2a88a3881a300b44d140cd8276037c17681890772008406880cd01e21e0485583af0249073e4e8802d0aa205ee7bf8e3681fb005c07e8f7f14e503f601685511f8d018e171869e805b005c016404b97ea30dc0e78c2a805b00b407e806309da16847848521009613ac4ed800f007a09344fe8d8902f606ae2d2859f0b42190c11b417f8c3608c20bdc52109d600f431b80b480c7018c07e41599e1202f2031c02d0aa6012c048848f01fa4814016c04b005a018c00b8a0c80c703f4025802d02f605fc31b902b02b20104295862d00222f4c27484eb206e0d4c32c80131456406c2078c6d204a27dc37383a305c6046445088990b82236c493806282ff05640bf9231005a012c07e862d138905fe016804b02b203f44f4862d202105ee07e903f009602440ac805f02f602f42a8802d01fa14dc31b85810e66408480a80f90dc905ee2a8802d009640b407e876b14de18dc29b855102f60564020802d0096036404889b70cb240543358353081e40743e881c90dce0b8c1d189f71142226408c88db124e2c6c031c22d0b26018c27b417ba07e03f20acc02d0096150c39c41258f4e0fa2049c53902b100b60168093008e150c3074093805a0b1407e80930c5a150c36685430aa20cbc73240938126174407e80c3830e26ca049c55102fe00b42a18e3c805b0b14061809301fa0104090817f0a5618dc316802d02f61dac2388541128a049415981870aa2403457b9004824b012c06c81910aa203f4295876b0b0213ac00a8705039227dc8318af7065e41ac16081250fba1d445c582b90cfe28120bdcbd313ee05ec839817f035641f47f28af7239224aa0d5c17f01fa012c0488a350aa24022016c0fd0a5618b4061804102fe0484162809302ea012c0168091151206ac17d830705ba066c8428af7065e229c45482c104d619dc03281d704ce09c4259905b0eda0e0216ed0571ff641e44fb8551146a0722162c01101f90a9e2958dd483cf14ac50e41598172473a061c0fd0186004631385550b96127429580108187150c00b8159216e397c51580410185056600b898b008e154486980c38aa203f43168637065e402c83485d105c60dbc2f24093802e05d407e802d054e024c061862d0a86411c307892d011d030e0ba802d223a229444d808f05b215444c580fd009602443a38637091e18b44a281871fb9024e07e804b01220e7c07e8093054e012c048862d048a41b486b90bd05b20562049c2a701fa024c6ee852b0022150c85b81dd1cbd024e41880fd02ea011c4c589e501860b7444c90fd012a024c17d8193058a37dc6fc9007210214ac31b85d117ba079c2f1834909d10b7607e804b005a024404782d9073e18b483240c39402030c52242a782ea0a9c00f82c505ba423484c8543008e186c92b8e5485bb03f431b804b01220b748448543017a068216ec0fd0c6e012c048804713162bdc7f7848f0a8614ac3168e51128a413c090818714a50b1607e85550096220a153c0fd009602441cf80fd0096094604882458c7a123c2a1852b0c5a14fc05e84e90bc647442c0886508ce1382114c7730b1107a639b891283570484020802d223e284445588a7127e09ac03286b90d4e1c320bfc19511ea291a0bdc307223228a207ec551002e012c49c82b10a86230409080fd118e2a2445d851b1a0629fc48388af002622f4515835313ee1e8c4ec88b881fb012c15885431182048449a851f002e24e406c8531136e0804275865d06a627dc00988b9158a31b491b841a809706ac0bd855101fa2b14025833d036e24d4091c63b18a9012e0d5855102f614c410081ab01fa2b142a88245002e07a431582d904da2f2c11e804b0d4a042207ec551035605fc315824503d206ac0bd85510452226487e8139223e0c244fc889d0fca228446d81c3087214c406c8251043e0e8c171893b120a3e8c31d89b70e461e8c32c8a2d024603f4515822d12aa018c30f8cc284a322f44af88b8845314c437382019ffa22f20bfc24503d2010488d90ff045105ee0d5801714e605ec0d589aa82f706ac1288307140e094418182fb035607a40bf8ac502f60804153845f1252230c2a8899f0c563e8c35d91950f450a9e0d5817f158a08042a888bd085e22ea100c1e900820a9c373417f84a20c0c0db82fb035607a402f82c50aa248c450588bb05da08044578a2b02fe1e8a162c25106060bec0d585510c5622f44b3863b0ad90a9e44e826b1142236c13882e3074644a4116850d1f7d09460f48245223e229c48581ab0aa2231c28f8fa308be1e8c45d8a2b040222ba122c1ab0489079e3c1878f085a2b8c3c186b08357191429581ab0aaa172c24e80119baa01442e585550c5a13a42758a7900221fbc3d991fd098a3b5a0d5c1ab05960b1432280170a5607a47d1862d09d205bc451865903ce426485b8df720ca0b6413688531142227446d826b045a28fc1d1825118a63c120f3c2cb058a0a9c52b41d582321d420d5c5510a56005c3228f9312ee154c3c481ab05960b1484b82a703a906ae0288509151e27342c281e703561f4c8ed425185960b1400b9095054e43420f3ca8f0b0a16840f382508597) (q (ReplayFast.packedGroup 6 0x654012885d0c6e005c74f8097096617b431685430a563a34706824909d605448428013114e242c0e78ea10eda03743ae8af10a7e251422f85e31d3620340c4819113fe31740b241cf804a21743168e8d02a2150c70690851152253c07b80171d3e01043cf8e8f032a14ac1248097012212ec1dd8e93146a3a220cac02501ee005c74f885d1d2218b42a18e8d0cde38320c4c7670c19025e04b802510ba18dc07b80171d3e18b42a1852b1d1a3834275866f00820054748879f1d1e06245a08e9b0ed608ac2bc837106ce28ca0c4c02510ba2bc474a837d131903f631b862d0a560e6427485c90802463a04bc5ed01ee005c012809101fa217474f80971d22150c70680410c5a14ac746824902a2066c84288a90f3e253c7478a3505da06e47448bf907763a84380876d180d025e012885d031203dc16d809702a103f60128e93004a03f442e81898c5a3a3207ec0fd02a303dc00b802510ba2b6c7458e9f1c1a19bc748829101763a6c4c68b411d2903f607b82e5004a066c04b80fd1d22217431b85431c1a421445288a711520994485867702a23a6c29b876b0af214fc2f281670e86075c0ea8ea082a3009442e80f705ca1cd432d845f0e062bc43ff876d1d4103f600b80251d3d025e0cd8017004a3a7c07b8303012d03de0a880f7004a005c31b80fd0a6e0624148876b240a2afc762847114de388c121853f1e4e2914453826b1efe26cc74e8167024222c4119861b04ce3cd43ee87511b1223920c4c0251df6116c012815101fa14dc31b80171e6603dc136899b023200444db8f270ea2172479a81ef0dba1b543a291f881fb009400b8f3302a203dc79680fd1df6062478a8f7f0a863a747118031237506262a18151004a18dc4bb8f93002e3ccc79680fd1df61d0407b80911c4602f4211818d0dc217aa07ec0251e5a054431b80171e6603dc0c48f150aa614847c9897701fa1d741bd80bb01723c9c79a807f1d8a388c40a861b13be09c46254189804a3cb400b8f3301ee150c9188e2282f30f9c1ea8147109505ce7088bd71d7905660128f0b1c4a3a7c7588b0d1e5104960928aa282a3009448f405d804a0104023805c8297150c479413b87ce0f540a3906e81ef009407b891e827318ec62640f78c5a03da092c8ab127e1d14181891281fb14848c640f7804a3b62078ca971c8103be39a8b4881db12b4554833881bf17544e4405987a60f7c02c834481a31a5c79740cf8c8630cc7c9876d02b10336289814a817f03dc22f408d92922172040c0470f2e479a031c30712f62a7202ec8f31542153a016c70f013100962a880fd0a860094016805d07f6340c54283bd21ce0fc445d87a30a1a0ac463b88c680bb150c008802480731e044b3402f805e292a012c0391efe009401c802d0aa218b47cd4025805a36442a880fd039e00e4012805d01020d4c01680911f023e947c89085114a1f4444d80630391020601680bb052226bc01692310aa2499c7db405d81020172045ca0506ee2392040c0fd039e00e40128551005a02047bf8f8081033dfc4e088a5113600b431b85d10c5a17944de8167019900960e7802701fa00940458f050102270487f92028103022c0408039005a3dfc7d5408b8102009401c81cf004e00b43ad88a5113615440e492031efe3eb2040c0391efe00940a48039039e010407e802d0122022c0dc80bf1e0a3e3452388a51136023404040bf82920644016875b1152253c05f8f89077618dc786852b128a1d7205fc75b114a230c0ce802702e6163c0a8844b088610f45de8bb5134a2eda045c0250072073c07e802d0c8a02ec148808b0eb62294453889b121602fc2a8808d12ee3edc22f80c18c5a2f4a05fcfb108be26347d7408b805a3642040c62d1f2d009601c81cf004e010407e802d0116226444e90fd04d627e488f875b02722a0417d8193004a02047d08f8d05da191405d84cf06fe05e4104408b8072073c0128637011602ec267818d04161434124408b8102022c01685511f21022e04080250072073c02080fd005a291c0ca816b10a6229445482c11186253c2a8815108263f041dd86371f921db440684d1028218b41aa40819efe00e2012c1490072073c07e8705005a024431b8081017a022c295848f0c5a13ac40290ef128a26f400a85e309060d4c2a8846f057a0092045c637031e471c4d98945100a15fc29b86e0810300e43168039039e03f47bf818d0c6e00b402e85510102364c6ca91590f2a1e3c35e40818aa218dc01687771f3600b416c84850a762f2c2da87451f89017601689e2807300b4048805d011603042a8803908ea0fea01cc1cf010229d43ad88a5113602fc048808b0182067402e8039005a06e457e83f1107a20ec0b580cd85b2214a05fc0910116030453a81cf01021d6c452889b00ba00e4013802d09b6147407792030372140c562818f06f1022e02e899f067a06dc53a81cf01021d6c452889b00ba03f40168551011a2b1406f893507f60bb442080cd01150236171817310a5022e53a81cf01021d6c454894f033a00e407e802d012202fc0dc8aff011a2bd40c7883d07762142040c05d0072073c07e802d02561d641f889490dfa1eda02ec02d1346024401e80810116241c28d805d0a1a222401c8a75039e010407e80d70f92229c4858551118e26c445d4081805a268c01c8a3b14ea) (ReplayFast.packedGroup 6 0x459c8d7864d189a251435f837303de203c3ca86bd0e6e20543b7805b181e133c15287e3050500d601288ed0a862c34479402d804a000404b88ef005a23b4530848d115242140a5402d81ee005c0128001126200d41b988150e6e018c22888ef0336025c2f685430556146c27488f3120e19640208487005a088403e82fb158a054c474403580020094477819b0bda00d4474807d090e241c28d82aa80fb03dc00b8025089224c201ac0250002018c22885d111de03dc2108761012e17b404887d1158a05dc08d8035090e0f0c1d182e501ba01f401285d1023618e4031845111de066c2108761002e24c42f68091144e159c079879b010227fc2158095055e0264600815717b5026604c8c0517f617bc3848bff0a02300a04cc5ed02ae06fc5f085a50bde2f6204acbf702ae2f1a040c21d004a18e407b801712621b6c15e835d06b60d7c43987dd08661cd45a34035804a00040318451006a1bec2168a6a806b009400085d1023617b42108761006a01f63c080f3055500d604880250002018c22885ed0fa223bc0cd80f7002e24c42108761144e259c2b382fb01e61e6c32f84330e6a00d404c88ab127e1c3433689b9148100d60128091007e0104479803500f9018e01285d111de03dc00b893106061cec0928aa306e622ac1e28891158a061c58a4001812e03dc01280630c6e000406d8081012a03b40a081510e76034476488150d12150c39f40d1812217b455d80f7002e00940928d651e321e1c786818701a105460a080251de6009475c801f0c36205407b87370336174431b85ed002e024489681a1115622a405e893f0cee253c29c870b099217f477884f5030e0fd20a0c02502823ae4753817f003d050621a80f7004a0c0c39d814102e63af4764804702d90506012840f024a3aca076c063000202042f68250812b005c0128f17012a2eaa068cbdd084a456407686da812b005c0128efd1d8e011c52288a704d6024402f802903ba221c05e8f3723a23cba040c00100c6025c2f68017004a150c0408efd1abe358478b8e25005218b47d18edb1d62056409c852b09d209b40ce865d01a10206012800100c6150c04b80811de6385c04a8ef90a86009470b8c131a8626dc7d1865d1d4e04e40a0409581ee00945a081ce8103150c04a81d701ee009470d866f0101025607b873b0606009412186370a6e02545c688ab102620541e2893f032a43b43b387dd031219b4259825b0ddd036e0008063012e07542a180db004a1e3407b81d1004a1e3407b854304860254455893f03d20f1445291210c6e2614409819502a2075c316827c83af03dc01289891c4219bc060415181ee1cec0c484b309a60544929419581ee0094713866f0329036e0128243002e3bf47768e2501b6075a0eac00100c6005c01281d51dfa3c5c7768b8f03af18b476d41d580c600943c68091002e150c05e862d0669074676f8ef31516073e3168ecc8003018c00080910aa6123a0b9c0cb0685054622c8440800347b471780630a8647b404b85ed002e1dc40008fa306760562000c01723da1dc42a180250002385c7d1833b1d4e05065868ef0800303dc2a1802500fe19b41318e210002024e3168e1280ff2f8c126406380fe1db40de80170bda01fc0dc809702a20094049876d23da090c295817300fe025c049876d23da054400b85ed037214ac0e781190eba150401282430c6e0a247108e111c36018c0cd8a450ce2050445588a71152386449f890b0cee05dc38584fd0bde07620e7c52b002e17b403f81b9012e054401280930eda47b412186370eba15042e4806302e7073c0b9862d1d69073e01480f7004a291409088a5114e01bc46188d704d6242c5308065039e3ab44c78f070c5a13a45e988df0cb222b20e7c02508be09c4040c62d1da1018e07b80170bda01fc0dc809702a20094049876d23da090c31b82891c42384470d8ad500c602045228671131e385417d88ab114e0e9c70c8967127e242c709870b09fa0e8c2f78cc883731db48f680930c6e14dc148808b84561f7404581b90ea1022e1ef83e3011506e60a3807707a223920a8c09301ee005c0128e2502a23cbc14882b31d8e3c2c0909085114a01bc46b862d136e3b6c32c895a82a3009404980171c4a00a43b691ed1e2e144c93d81bd1d8d01fe04b8017004a150c03f8f371c4a00a40a88017004a3cbc71286370bda18b42958edb09d213ac05a824904e2003c6c48ec7152a27f4289824d1e2d054631b8017004a0a44902876b22d23b1c78b853f0336186c0908e6b132101fe04b85430bda03dc012807f02a21cdc40a81b90a6e0a44902876b22d2090c2a08b8d05f60c1c75b802512ce3ad431b801701fa07bc2758ccd002a0e8c4d68eba8373150c01281b9059638420dcc54302a218dc2f680f7002e0094316852b09d213ac05a8249001e362476189fd04f2093475e4151804a0b2c764407f812e150c012807f1c4e01040148121210a229445388c304d629840328eb302a23cc413881958c5a3b720a8c5d1114a235c03781210c6e03dc012862d0bca26dc76e81870cb2256c786407f833618dc2f680f7002e1cdc40a861b00fe1dac123407f8c36025c40a80f70e6e066c0e185430c6e17b400b8025012212540d0837d0ade0dec03f89df16b6336c0dc86af09762db45d781d102422fb40c38e18812f))))) (q (q (q (ReplayFast.packedGroup 6 0x14c8078f670375033641481b5022d005e02882a7002e155c0288858802f06dc00b86370ab214ac1734017867a0f5c3c9882f00a20f641ed80db0672046c06681bf002e03ac24b8741067e2ff46068709181d005e08d801701ba0cf41eb83d90672036c31b8793105e01441e687dd0312090423c910b01a22fac157411b806e046c00b80dd01b60a2431b83d70f2620bc028879907b60e54921924923da08e411881c1048e082c2d4812502e200c417785f501d607ac0c44017867a0f5c1ec833901b60a2431b8793105e014441888150e8a005c65c80cd046a00dc56991ed02360abc2a0820b04f245a4075409f864e027c191891881db03b40cac551006105de2a880ec82db11442e880c28137156404d415389b6219c291886082971b6414d4117895e029a07bc177048605b40bf815281c30a7c20240bd843a48c40ee4031806218b408b408b90621cdc30d881508b902262f2847b0bc500c607b81a1022e052c7bf852b0556150c0e88031037209b404482a501fa13a404585c70cba066c0eb813905b61cec11582f90746304436c8c728117045c7bf80fd01120a940a5854303a200c40dc826d055614ac070822103aa0a6c2898c27186a0e8c07289e10455022608b8f7f055614ac2a18031038602f412a819503a204840a581b904da038411080450466223c4618a61046e18dc12283b70b0207bc27481cf03ae1dc436c86e28063045c295819b00620a9414880bb1fda075a018c19b0a86074408b8f7f055614ac07081c3024200c40ea81e70ed602240ce8643011506760eb8195022e073c30d88150e6e18dc0f78cfe8113045c7bf82ab0a86074409080310b8e0752018c19b01c208842a181d1008a052c08b8f7f055600c4349851312360cdc0eb819d15e60222148c0e10442052c08b8037052207445a081d481c3045c2a9851905ca075c201814b01ee0b940eb81170a320b840e88ac3046e0ef41558a7f10020384007819d00c21f2c11542e5822e146417085530e0a004453f84710c6e2634400827f001e38bc282824d0b4a1b1c32789fd09fe29dc1ff8d8885c33c2408b410d8872043411242c78cca17442128bdd0f0221e404f8a26812f0b1c04b862a858f0b8416388b885bb448c2a642d5810e29b2165c565062a04544f989f10cce029c00d85288593460c05442c5836a158c52185d30b3a006457c861285671bdc1df400180020c32157c0011af90aae0008e6c854b00047384289800235e213ec0011c5509be000830e84cb00047b4426380023d8212dc0011ea109460008f42848f00046b3424380023d1211bc0011cdd08c60008d688457000473c4221800239ea10ec0011e7d082e0008d74841300047aa41dd80023cf20ecc0011ea5075e0008e8483ab000474041d18002382a0e7c0011d0d06e60008e7683430004697419d800239d20cdc0011d0506560008e7e830b00047b1417780023d220b9c0011e9905b60008f5882b300047a5415780023dba0a9c0011eb905460008f4e82970004739414180023d5a098c0011ed904960008d728237000468e41178002107207bc0011a5903b6000841481d700046bd40dd8002360206dc0011afd03460008d6e819b00046b540bf90ba061447640b984de1d041ab40998e8a2e5a04bc2d50c2d025633486fe81231144164891e810324d42a8842080c7018c463874f0dd501f64d5843280c71d543a4862a80bb15440844047808e23bc0b7883c808f011c476816910b9011e0b7816b025500b6437822310690096052856306421d8c3788b8515be029c7bb8653070e29c4149868c802f1c1425f88150c3611a2000c02d000203dc00b80250a86011c43a8f291c3e18b43378ed4808f150c01680f7002e00940088d03126223cc2a783030cde02fc2438041911210ca016c025005a114400080111ded00d639b8220805b00b401a8025008e23bc0008875084206dc07b83f100c622244db84c510ba29e42438659100e200c562822106e500b601a8025008e23bc020854f005a10cc338854311e60334544896910b9011e01a80250082153c0008875084206dc01680f70a8623cc02e84330a262d0405f89a9090e0bec47482eb008d0176000802510ea172c467818d158a3e8c4768a790c4a452c42e805d084222244db8531098a121c075866309d61e443f887ed1732005408b88e9057a222c189831106b60d643c5813080c700040128875084206dc01680f70e6e1cd41b9843301ba1312023c6250d76454c3fc85410df204e457288bf07d901060008025006a340c43a40358002009400880351e222bbc4c692050eda02ec05c8637002e18b44008a7f016a003c6c489fd049900d6008802d0002009427980351d8200dc1488f25142618b476a4035808e13cc00080250022355c6aa8637005a03dc00b8f7f0c5a150c2958e991daa13ac2748a13002a1964792879f0ed606e4331865d1dce45a479588ff0a82251439b82210bc63c142378c7c805b009400b80011e520044498400180023dfc0008041005a00d407b873b0d12205419e85ed002e0fc41144035805a00042f680f7004a010401a81b712920fc41c6854f01ae016e2198b41090d010600b80251efe24c201acf7f000100b600080251efe052a000c097000200b47d180250c7610843b080f7002e24c42f6809111da067401a8ac5031a) (ReplayFast.packedGroup 6 0x5940c9819d0e52204c0478899116a064c2ff8a74833b00c404380bd0642150c02480270cda1a34094825f007a023c53b82f71132227c2748381124e19dc28684b3033a011427d419d907e0fe42ba41278062021c31c833d036e150c1a687690fba14c400185bf0b92042c0a383d1079e135c149812710e244fc2b2871e832b00c4079896307e50616018879b0dda19ec48741838ba2297a0bbc03102ee231a0bdc03107a60f7c0d6853c82ef088c49b41738aa2153c2198487158223a20afc031120614f20adc03107ba22cc0bb831e82b315440fd400380620b740018b7f11c5053616e800311c505161028030828302cc01841318dd2299a093c3e921be0b0a08fc3e9098e1f7c502409b813600c208ec387070a482c17b40fd9e52284c79240f78a2631fa076c5511f91038e75c82751d85033e4e980310362175c0b2856309820a64142815f086102f605e8ac4818700c441e83fb0446218205ec2d1044902ee01885cb0ac6189c24e801705aa1be48e68c61101a0db2043c087006300c47bf80ec806f017c0cc403182b200dc0184097920e119a01bc0ed0aae005c31b862d153614ac2e384710af613a427580b5165a1d94233800f091e07c40a285eb03da05341a4403182b203b401b80311e1218dc31680cf14fe20048f6800f1c5e093405a80659b1227f2018c03700ca049c018406580ca150c02480c301da18b401880bd1512056a032c543018600dc0ac80ed002e18dc2958179006213a403286630cba23fc0b980ed0a5600c431680490242025c05d89f720e5025e07689b302ce18dc2f180310c5a02240c3846f101a120c05d80ed0a5613ac00a80310092025c2478541057a03dc2a889fb04c5025e076852b09d6005427486590062009c3b588590a820af407b82cd10a6228446d9127159647ec4ea4065826200c201bc065006e00c404b815b01da00c48f68e2f0261025e07680310c5a025c05dc5510281025e2a1804901da025c13a862d0d260a6c018855105b20994076852b09d6003c27480fd0c5a005c3e581c905f248ac1284097806215441314065806e03b406180650c5a150c024803105de48c4104406581da14ac061803702b200c40b980310aa203b40188fa302de150c27480490c5a05041318659008a009c076863f03860b64136802f1142226444e83c511b6249c1c9826b045a01941d083a30232047407185c10b92164c27e80bb187e0d442488709012e248c261883103de095c62140bb81da18fc39987450e0e45841a7853f128a12cc2f1818d10b606148e18f0c806f03b401b80c3009203b43be80bb038605640bd876b023d05ee0de80ec82e7154412841318aa204c20adc55104c9056600880ec82a304844fb413d8a361a1c3f58ad915b9049e2a8825a823f14ac8e7824903b205cc12d815904f20542075c2d10d3d0366180826906a1010e25e887d023e010a061c13d00610126024819504f901ce4c18072812718bc2368a2480932924024817b0aa201245248f7f1c1901260248a49033a030c2a88e1705b6024a061ca49033a388c72982d90c5a3922024ca49034a01247118e65018638f491981b4818729242ac80b8809329242ac8049017317440618650809329242a88049235a383c0ce8e17034a387c06c8a490e7e2984075819721f223340ed8a9b1c4d01ee2ac8611065623c402b8519132600544cc85bd0226056c51240499c1e067470b81a51c3e2924712873b0372232446288c3074a0f1446d893f129a01244ed88f10a3228bc32c803d04ee16f433686c70e06164c39f870d0e161ff40c1817f05f6204c30a8e27132621b40898b6e8093067470b8e250e76069470f8d171a3629242ac8e1b037e1cfc024817f1c4e14ac3168de70efe13a470981030296388416b80b90cb22d0c1a8867100f612d438183011882049c43e41bfa35a29220dcce0f034a387c5248a61036b46b439f41b38e9e456a0adc4a902b606ea0d4c1b30e4906960088ba6833b067413e80b3118106765d38195016702cc31b80b682ef1bcc34641698fde44aa0abc54505720aec00d8413059104f62a8815680d301a4018801100d205da088cb6b106e2df2058c9310a9e247c077843280d3092c03481110ac6021c2e5854b0fe620a457c800f00d229e4278871d069101a631a806900a21f9c6868068812f1ef412c4069878206a431a91a10ac6021c03486bd0baa037c4f54069816205a40d28549036a025c2d08111027a164c0dc850d02362924022819d0056271c03441b98ee60a6c2748b430a6a01f20dac0970b4605a40d48635234204442b185b10fbe1f740da85cb13b906d62b188f909d248a416a419d8a3a121c5e982ef08c902c60d486352342158c0588e35128e06d441084af033a0e2a0dac0b10c6a06a48d085470ac62b644a341a19e2a388c76c891b1e65066e3bb82a082d306a431a91a10ac6025c0b480b1002e251c0ce89dd033506762d98804833702c40d4854715b1062617788c682d306a431a83c1007a46842b1860109e2206c68689b8812f06a431a8ac88123025c048411182d206a431891a10782021c2e5897d02e21c840884171810e172c5d1847d0bc505a600b8d0c824b20c403187791839046e54988ba822f3cac2a890d481d71b1470781691c1903761468a971039036e0da913681a30cac8bd80a70036)) (q (ReplayFast.packedGroup 6 0x121c47480450a260cda063c14100b22b1408685430092031c34f889d0aa209ac45d8a3f1179019e0a080bf157200c42af802d00b2015c03385db09ce02fc1908a09144e1bd41a58141047e25242e88ac501a61ccc3948a7f100200f41a48a2d0d8e17a417b810d0bc618a4230816703f1034e01880bf00ae019c1908a090abe289c37a85db06960cf40a081b7005a016404380310abe289c37a80570bb6448c2e88ac514fe2004079851b007a0d24552924b0ff60bdc08687db0e260d1a033c067005b00c42e8814100b22b142a18049062a2e0c069805713262524504819303f6049c061802d0046255c2a888530562227c33b84c881a700c42e88b8300e305040d280ce80b300c40a08059007210cc069891f0a860124078854f0a26011450788e900e223bc098848700560cdc09085f710b904c602c814122122174069833d036e01c447780f10a9e00e42198543009200c40438513008a10842b28a3d111a249c28b85930ba2152c4ae8b0281e3034c19e81b70062448c2b2851b01e617440c3880104ba06142f440d380620504038805903f5033e0f1803080e300c402c8039017e05042a1804900d2067c93c887506e610cc2a789950cea24c202cc03100b20a740188059019e17dc03840cf828226ea038c07100b205042a1833d036e031c4d180310092061c2e8856502ea1544513893511761bcc0228513147a179485d88930c2a31844078677220e035422a40c7807205044d54071806201640c380f30ba2448c19e81b700e2142c3428c610bd101c601880592246159419e81b715ad016601881cd00b2019e2e880390062021c2af8a7f1002152c01e922880b300c402c819f00e10166018818701a6019c2af805900e305040d240678062061c4c08019014602a41b3836b015e02fc06985d122c60d84063806700e2049a033c087006203c40a081871302006405180af029a02a41ae836b06c603540e685d100720cf40db85dd18c2019c91486530a161a540bb8132818f00c407881871302006405180a906ba0bec0578363018e02fc06985d122c6104c0e680390282150c024864b0b5a16dc2268277019e252c0a240f18ba22c02069c031017e158c0d8862501e21802033c16108de1204226816480b300c401c80bf0282150c024815d11ba00c416e873d0d5a19d44714039911200c401c86a905f63c0c06388630ad60cf40a081b713ce49e403480bf0a860124033804500b20dcc498891f11d22174243887503d22b444b640598062016401c86a9063a0bec93c80691e06034c06380bf0c0e104c431819f015e0c6419e8141036e279c2a18049019e0b044a58137126a0fa2067c02700ce01142a888b9117a083c51b82a880cf179c13085d90bf622ec2ad81e912ea45da02cc03100721aa4057819f03020da431d8206807300c40678039028205640a24039819e049c018815111c20cf40a081b707e61a0c02b855f02920d143f08a99019e02fc41680590a4e19f4079814d02be04c40b181fb09960dc401c818508c2329c6548847194500e619e81b7158a02f417482e3117a019c01c415180620cf40a081b707e61a0c02b855f02920d143f080cf029a016486f8a99017e20b429382770cfa03cc0bd8a4d18c2132c09385af00e210441af83b102a206520bdc0310a4e0cf40a081b701e60fcc34180570abe05241a287e1019e053402c8315153202fc416867d03f6049c05e817b06d20d6c0988185094220920c2c08702d105ee01880cf0a4e0cf40a081b701e60fcc34180570abe05241a287e1029a01640938a99017e20b433e815f0262058e043816900e1057e01885711001049e01880bf02821e94093880a82a3061c21488070915033e0188971006205ec3af83210aca02fc2e880cf02a2057c39686f516220cf40db89b70d7a0d24147818702c505ee018875f064202fc2e880cf02a2057c39488d1086e26dc33186cb06820e020afc3610be206720a8c03102a2057c2b28a270dea2d9c01883210ebe2c4419e81b70b5a1f64147818482a300c40a080bf0a8601243d283730bee14c444490bb10a214540a88ac482bf00c406783210ebe2c442b285d1017e0cf40db81ad144e2e0c37a8c670e521a040bd849f0862132c0af417b80621d7c19080bf019e06b42b28a270dea319c39486810ba22e0c259833d028206dc588817b033a06bc48183fd09962b145b385e902ce06d47fe82f7021a12220dac0310d020c843af8b11067a06dc2d586c9051e1ee40c241ad8062021c190875f0aca174405f807106c21acc0ced1390061033e01883210ebe15942e881b10c4a180450486d310460064067414d829a00c20c1c03106421d7c58886670706085417b414980620cf40db83cf063a215209dc4470e95049e1118108804700c456281fb017a0ba41718145117a00f4011402d806200b445740bf806218e405f80af033e06044e140bf810e00c431c85d1067a05040db81490a8601240c188090bca4964093813b033a23bc0fd80bf086604842b280290a961bb4079828f0a9e164c0228513112e145a0cec03103062024401833d036e067428d80f310022abc925419d828206740d2c5510289067601880870a86012401381410ba218e492c81270bca059c0c18809101a0cf40db8565064216643b18b8302b6152c27380bd0de61bb414780d50b26) (ReplayFast.packedGroup 6 0x9c4029854f008a144c03780af109e01541f588e9041e0b3c35b833710fe235407d8927000219cc27c406f80620c842b2808d014e064c037408d8062021c2a18049001a1d7c02980410aca247c1ba81730dee0cb482086551c5a2bb2037c03111de150c024800d0ebe10cc029854f0a26011448f8041090e1d8c1b9802b005a23b41658b6511d2006404683370232048442e818f1445014e01880410a860124006875f086600b4476833d036e0a545c2859b03260dd402988e920821f34035c03100ae1e7428d80590ff5014e4778487123e1adc46a90f91292275c42e404180620034029891f1c6623a4020803d0ec60dcc190802d11da108419e81b700d623bc0468193032e08fc43a80190c4a290c0b8406b8e662b1416983730ffe27b431d8be90cb2059c10b870280a700c401688ed123e108419e81b70a86012449881fb00ea23a4029854f00b6035c42e405380620104562802d11da10840fd807511d2247c20b82d3015e0cf40db855f00ae238408a838905f60aa4475848d025a462442e404180620034210833d036e0bc402980af00d601042a788e117be0eb438d822680d72b1c018404180620034498842100a602bc3998543009201ac20f82fb01ee0102035c031015e0cf40db8365050e0a2c14083a90ede16d40534053885e021c0188543009200340fd875f0866153c28980450aca23bc178802d11da108419e81b7007a053c42e8047005204840658053147a223c037887701ce08348e540538062150c024800d11de048401481fb0ebe10cc28980450642159401688ed04ce0dec03580a7111e064c91640398f4622e445e896f07f5003601880390a9e003400e808311d22174057802d11da247c210833d036e150c024805b12621594190899d1702213c0528053099a135408e405b810e18ec21080ab128a233c35f85cd0d7a113c02d40ab808a059c0c68ac505a62e641018487125e222422f8432810700c42a18049015e247c210833d036e00b418a82cb00ea24c42438b41086614c403cc63b136e13ac32e8663001e005447f913d071217942f18541072d007601880af067a06dc06b8474801b021c05f88e9007223bc2a7808310ea00b4476854300920114210892512660cf40db800d003a2174023802914c203a406580ab118a232c43d85950b2e1f94106820f042608444a084870f5600f448389ed12ba19842c680790b7223fc49e81470bc625e41f587fd08321fa440b83c6803b00c4006802d11da020c43a88ef123e02fc4748039019e0c842b2819708420cf40db803b027e04bc06480d306e602341f883bd134216e400e40d3954e056a064cab30061007601880870aca063c4208ae101fd003605f88e9010621d401688ed11de00e42a78543009200342c9801d0156217451180c72316063c56240c7918a242c28b83f1086502ae2a18049008a00b4476802914c2032c4a988c510f6186c485820f06e6145c055400d817e23a401c88ef0a9e020c43a85430092011448f802d11da003428680c70c462172063c031010e150c024833d036e00b4476891f0072020c06780bf11d20034298887511de15940cb84211342031c1b980ff011a1514379814f031e2a32063c031010e26842b28421108218e456285c310861f5c243866104e50036477854f008a00342198513018e0ef442e40c78052048419b8907090d003643a88ef1112121c1f8802b041e217453080cb001902fe0188039019e0c842b2854f010600b419e81b70a86012447388850566019c336801b002a086c054833100b206ec4c38107017e13e428685c509de1f7448040bf806200e40678565005a019c477808310ea23b449488c314c20fc442e4083810e00e403480cf01064824474408380620cf40db8421007201a4067807106e60c8447785630a8601242a7891f005a23b404180a501b6029c3fa8193011a18843fb8487158210ca046c959158a12ec3ff82d30d56169c48b408380620cf40db8421007201a406780710c4a172c190802d12420b543798a790bca01dc1a4849280ef00c431285cb0bca29e42b181a900d200b491b847b18c2120c0c7810f07020b14142813500ee170a038c08720cd019e0188321005a239c4428655056500e60189043006200e405781fb08420cf40db80670a3600c4190899304ee0974089859f103d019e018802d007202bc0fd8321132601642af833d036e0dcc0338fcd0d0a146c018855f084209dc3fd827f0b5a12c425181631001019e0188039015e23bc43a83730c36247c0fd897108661d240168321132601640648421067a06dc2a18067175a020c5b68a4f09620a0c0f6813a80cf00c401c80af11de150c0248121011901661e98a62807300c45c281fb00d221d448f89310abe015c927811512d600e430a864706e6205439b8710807300c40fd8421067a06dc0348875034624c448f811f06e6114c4df402d9f4600c402c80bf067a05040db802d00ce312401c895d13da19840388565144e1bd440880d30842031c39e40d38062159451386f50ba2241c56685ab0bc5031e0a089bb0062050402c802d017a150c6248957017e019c01c895d00e2159451386f5102227b4330803d158a012425d869f09d62d9c44f86150b5619dc14781df02420e3a01cc14114b2050454880390282150c02480290242031c219891f0a9e))) (q (q (ReplayFast.packedGroup 6 0x49e398803082473c0c018411f851a00c208ec993006104664708030822b16440184113800211da087c00110bd043604387ee821322dc018410792d600c207dc8d1006103e64a8803081ef00040e540f3800207da078d13d006103ae000909c81d300043b840c580020312050c0a1006102a6054803081cf159401840e380023eb206dc0012115034e000909a819f000431540cb80021de2061c0870a9502fe0008774817b000475340b5864600c2059c00109c502be00084e48157000426f40a780020bd2052c00105f1028e00082f2813b00047d3408d80020a6a041c001209501ee053803080f3028c018407792e600c203ac1b1006101ce0d3803080df0274018406b80023bda033c0011d2101960008ef280c30004228405b80023be202bc563006101562af803080a715640184041805623ec47e88d7209100e6450916d113900b60188001005a007c2ac877e805b000401680390b8e154477e40398002171c84e402d8062000429680230ab20ef40168fad0022425c0bf80b91fe500b600080230ae6196481f85511d9a14b41de8e91006a3bc40088ef702fe05b47534023806246b4011402584ea38a422f40238a563c2402480251d8a241c0088031008200e454d8f090ae61564011832b0c6e13ac03d80b5002a36240394023800200c40438f09009200940168eb91d6a0b6c020829b00722a6c7648ec30eaa008c7bf8e8b005215cc32c855903fe3adc1798577041e2b2c3bd8c191562236417d8ebd12ca264c92587030d661b1c42440418b8e00e600080311e1201240128ec71d7215cc2ac8f7f1d1600a431684710c6e004475a826d00721dfc7618aeb1d7a492c2f98065035500e60008f09009200947628eb91d6a0b6c1368ec10ae6052c7638d371a723b240f78771102a197433186d51842312c62f88ff05f2215c0448c30805b00c4016852d219d00b6295800100623c2402480250ae615642be84eb001e00f401d89731d6a3ae4761802302963a2c17d871b24963af42898c3b0ce23b1c8bd8ec50ef63ada012c031000246b44f78031235a03e431680250e663dfc29580270ab215447c89015017209b4207816f09d6405c047800f0326228428780a8804b396401840238002038a00ec6c108bd006682c8ed905de41a2006c55100021ddc0cd909a80070f9c1f081ba800300c40598031010e000c057833d036e00040168543009200342b2859b133a1cac05289e717020064007801d0aa21e8c49a88bb118e467c26683fb158a02f4278816f00c2080c45e892f12ba198428b88ff0b26162c04a401d8062000c006833d036e1cac012400d8062000c057800d0abe045402b838922460cf40db84cd0062000c057800d12d6064c47082fb13ea00040168ac500460e4400e803905a22c8c000802d147500e60188003001a27d4012ca070001008e4a4800c803b0004016812b0722071c433400d801a00044d580250046150c024801d246222ea012ca730001008e018800d00060cf40db8001005a150c0248551118e1e8c49c8935117622f431d845f00ea1ec44f6892911720fec33088c302de26d409c8aac801b003400e88891179003600e800d126a22e401883150a62000c057833d036e00b403c400d8546007410f8003067a06dc016893507e200e40918ac480070504001801d0561000e0a08001005a28ec0188087003a05040068003115e008c01283fb1c6622e40208ac5126a159419e81b7029d010600085430092071407540258a86012453088c5120e09ac286851b147a011445d40238062021c0a0800d000600744578197126a0c842b2800102d6150c024833d036e009c01688bd00460fec065901705820b3417188b9158a2e0c37b89cb065a0aec61682ad084e173401f8021002a2bb403586bd0285008e00e8141117a25242a180490282007445d800d000205ac01188b9059a214c44e826b147e0fc44634023810e00c445d83210aca00040b58543009200b416586f707e2152c4638067147e0dd444788c302ad0036000800d028229ca006c031028200b411187a300620504382800d20860004111851b0be622bc01280230582492c2cf814d067a06dc53f89491002241c00a80c30c9e22f40bf8c61059a042452f88b90a8a2972012c1970002405c1de83fa801b00c40a0870504460512001c087006218942b185cb093a000c19e81b7005a38b42f285e30de61c54304859d02e231844154003806200943798545001a2bcc001833d036e0c8401680530c4a01c402040538062021c01286f315e6000c19e81b70ac6195c4d0816914f101062f28077032100960438e2c803b1544000400d80622bcc001833d036e0c842b180db022a1fd400687f703050036018832115e6000c19e81b70ac6045406d87f5004a029c5c2800d0de6007434683870e52102426582530c050076205840d0252180c394400d8062021c2b1854b0c0a00c4190872c800300c40598031067a06dc0168543009223b448f8001126207ec006854f003a217402d808311d10036018800d00a610cc3b48373000207ec0348875015e247c4988041090e1ccc47089f505f623a45c9917680a700c400081fb015e24c40208487123e150c0248b410a9e23844fa82fb11d245dc84786b6800300c42a180490082121c015891f08422494006833d036e1c143af84330cb6) (ReplayFast.packedGroup 6 0x13743d0401187360e5426c400d917a0ef428689a10cb2150c0248045019e247c13682d9073a49d2005c51300c21d044e78024801309d400e4007805a001c006805b1e12012400480650a260114008806b0046014c7bf8067147a223c4618a61017202f2004cd03006a00342b98519000e01ac011800923aa007c30d8f09005a241c081808d025e193c02980870d8e29dc31b86a0801314642b9812f0c9e04a400381b7005a008c0e18053132e1a2c4bf83d107ba340c05c80c8800f00e4006862d1e1201247bf8a7b0a5600b43bb80230ae619640298059009a048402786430af21ccc03b81a1000e00247688aeb1db5002616d804106ad001e00680231e120124016862d1efe00e402c804d024201dc0d0852b00a6013c32185790e6620c42b98b4314f600643bb808d0cb212dc25a800b1e2e351c6a58ed10a460b6c020835101b20bec025888f0466010c004803f000e245414b80a911aa23640c990f912ca1c0c655815501723aa2025c00d00463c24024802d0c5a3dfc01c8059009a048403b81a1011a1ddc00c852b14f615cc5a1804f1062190c02985790e66002c7688f17020212dc78088c3017202ec7548a6101f9002e25a84bd096604840228aeb0a263b6c19b8c3700960eac61d82db1562074c0378673001601b4611826f11ee115a03bc52b00a6013c32185790e66008c7848049005a00343168f7f0072016402681210eee15cc32c8bd31e263cbc79680450a460b6c1198ee90082223c1ab88c3096e3c1c05c80bb153d013e01680390a56014c0748470809b3a6c7468e9524623a7a01cc62d001a014c01c804d009e3b42026c03915363dfc0168f09009218b43bb8023001a15cc32c80591e323a540268f1480b3014c027c0b90ae618b429581331efe006478480230386013c2bb8096809f014c238403995363dfc0168f09009218b43bb8023001a15cc32c80391e5a2f4c74d8f31009b0b6c0444039953600343168f0900923dfc53d852b003200b43bb808d0046144c8998a19111e225446b83c500723b747468ecf097e49b40908c2b058201345cd81350dee052201cc52b0c5a00e4160804d0a66053201cc02d1e1218b404680230a562a6c0248777143200347bf8a7b003215cc32c8acb24da08bc60a8f351dde3c34106874d02c2024c61e846b0aee17aa00cc02d1e1201243168777011a008c00685730a563dfc05b809b09d62c5c00780770e3601fc58e801915d216ec2d78b2116321a8c27a8f1280333a6c2898e94800312dc0538b2b00022c3a006c62d005a0064784800d009100660168019009e00640118f090092009c02c889d04d644cc2958f7f038615cc32c80530c5a18dc23880110172025c04e80db0106048407a8038812f04bc09585a50d8e1c6c2e48a65023901667bf801900463c240248027005a014c2a880e302ea023c160852b0c5a18dc238810f009a13ac00a814d01d604fc54485e301b615140b282b8809f154406940199efe00b400c80c10ae63c240248023005a006432c802f135d006602980b9002214ac23886370c5a3dfc016802303863c242b98097003204bc09585a50d8e1c6c27f811d00b22db200cc05301723dfc0118f09009215cc32c801905b200bc2a892131f6e0114289827a8033014c05c80110c5a3dfc295855100463c2402480191f36418c7ee91d5009e12fc83540358ae61464097811d0e3647b2016c0231e1201242b9865900a600b47bf877f01a200d401780ed0ae619647848049004600b40688035005e09b4029877f1efe005c331865d0a5a070c25f85511b2a23fc2e3863708e2004405c81ef1366178c36a86d9032211ec618402f85b209b40158175024200e401740898242038201ac023005a045c25f81851e120124068826d00a61dfc7bf80170ae6198c32e852d038619642e3863708e200440f78f2902f21b5436c8f271d3200d447f8c3101123c1208bc18500a61dfc0088116830b00b4784804901a209b4029877f1efe15cc0118659030a3a8479a82db017229f47594185805a3c2402480d10ae6008c32c8053031e02e40c2418f8046186c2f6802d1e120124068826d00a61dfc7bf852d0ae6171c31b847103de3a7c36c8a02830b12fc1368121009e3abc16d80e1808206ca068cf7f005a40fc0118f090092014c0c280d1097e0384746804f01723a92068c0d100a61dfc81f85511db9061681f80e100223b52070c55101a340fc068801120c50346011802d00a61dfc81f906b097e3dfc7cd8f090092013c05c8fdc810f021c359403181a200c2000c00101c1060e00084a70061037606e8030819b0334018417f85ba00c204fc09f006105ee163803082ef0b54018412580020492049c0930061037e04380de812300040484095810e02520b8c001045103d600080f482db000416f416980022b3a07fc08701fd04060008100829f021c0a741678bee00c20b2c86b0061058e04389de82c32894018415f970600c20aec0010b11018e000806282b745c40184159800208620abca55006105460438272829b18bc018414b8d3a00c20a4cb53006105160008a5a828700040fe4141810e1afa026c001009904fe00086e0816f02dc01841378cf200c209ac0010a49040e0008102803f000400f41339ee600c2098c599006104be9258030825b4864018412b84ee00c2094d1230061)) (q (ReplayFast.packedGroup 6 0xe42f280170b9a0072008c00f00060004024893502fe237447182790d5a14c4451400b800a003c00180011062002c3ca87990b9a178c2f28727031a061c009805300f61a442cf814a80171f140018001001600440038039002e007600c8001009217ac4a281410d7a113c02d877718b631144228832802f00040018039001e0e540568023123a205467b8ccd01ca2fba008c003000220c400380be8017001c0088019000600044188039017e004c56284b9002e007400580b2803b04ec671883719c1002e0c08ac50006000441880bf0072002c07b814503ca041c34887850f1e11cc677861c802f000400c8013158a12e40018831017e00e42ef80c300aa00cc00b81450d221a3c32e89b6802f00044188283190624044f680a48027000c0008831017e00e4024818d00c204445be8b6b16f6211423d8b5480231f1400780030002151432985e3002231840c68051002e02b448e87bf009a147a008c545000a1bec2f18003000220c4408800700221eb405f85c3050607cc0594011800a1bec2a0800f0006000441888110f5a001c05f8283016603dc09b80ab03e60f4c27f40058032001c0088005085e0092008c049000e00440018001106202fc01c8065001e2224298804f014613ac599801300c2048c31d816f03de323c5e78ca303ea211464140058092001c008806500060094483850d003a14442f380050bf500460078003000220c40248875126201d440a803d111229fc058400f800e18942e5806900ae000c00088310092002c01c80bf00c203745b585e50322007c53c847b16fa21145aa4003800220c40248011000e009c0328061000605dc3128a7915c2003c03180cb00da2cca007c007000618942e58035000202146858028800701240088027000e0184032801901ce00040108889136e14c4051865d0cc613ac00780f100f200a43a78b3300a21c5c0618a27000623fa014c011000e26dc32c853100320124158891f005a00bc100402180920044013800700c2019400c80011062018c0658025166627b411d8b1f004201f2013c00701ce0004418812d0dee049c0af81770b9e173403b86bd019500460038d0d003218ec03480e7000220c400880cb00ee009401e89ed14fe011c0138ae107aa0f843e087c3031a02ac141402793da19844ae863b000220c447f81390bc61c9c025402580ca0004024877700b6028c09240118c76039c0008831136e14c432e8663114604e447f85e3021a0d22000c0071572001c0008a59002214c4275800f0002001c03787dd0b92228c4db86630cba2224034833b1032057456280a500a2129447f81f103c207cc52f80790142027c368843a8023001c008806902e2001c008806902ba0144000806f004a04a428d812f00b201cc0ad40258022010c003833b158a3e8c024802515261544015843311da23a4014806a804b00447d180070092006448f88c711761e8c01383328023001c52c8001800e000402481c300c100060248019000e01fc0008889136e19640088373004a00bc28a40118a6222240058049038618e400887dd0b7e13842e4810b0b0e017c52f8407101a2b1400680a52301000602481c3000e002c00c8001002218e40b8815d0062014401b895d13da198401f8b6714be23fc3e387c311ba000c2fa403f901a21a456284b7020900460bb862514f22b84406819102620042000c001000e0172000c007009201fc00c876106e610840158433005201042a7803f111e230c03880490866008401581c310ea00c45308065000245ac476407f8232340c28d880102ba1c6c09740418092001c01580290082340c0b8407780ee03ea03dc3e307ca0f441ee80b5019101de043836101f101060038931086601042a7407580320dcc43a893111d20264243406f8c7218ec3d2406d8906029a018c03102bd01ae01f8417111e230c8c44067879a0f5c0574065800e024202fc05f028d018602f80c480b7017c04640498a86012202cc0e70279013e0058152809b17b4045404b81ce0252023c0e701fd01160c3817a80131d040044037806e0062002c0050031007e00f8162806314fc018404381ce209a020c02115d500fe0109132801b003400c403b8016011a019c033003100e611e8018806b015c24e402d80160fea015c00b10b9009600588508047002c486402184ea006200fc0df01990066003801900c1004603a80570306047c15a807a8017252408d801100160182006c16d076622f2000cba700be03140008ac4801700ec0068ba70022011402f89a1077a196428680c50ec2007c243802b04da49d444788d70016197433186d70dbe247c58f921d0e7605a44748a171261002e02f80c50866002c49880e7033218442e58030803f00443b08421077a14344d08659001a29645d383f112ba19840ab891f086623fc43a8169004a24c4073816702be05440a788ed11d2164c56280c72315004600c800d14b22e9c02283bd0a1a004413682d9049e154413d8ac502d611143d14011933e004400cc551019d00460068a59174e00641f881670022009c00f889d04d6221c4d5401f974e009c3ab808e803b29cc17789aa80332e9c2a883f1019e062449c401185820454048400d801a004406b400d831605f42a1804909e600ec4d0800d07e218ec92491bf142a11d48cf8ae100e601bc53b802102e6) (q (ReplayFast.packedGroup 3 0x203c06a80810089002600480070c6e18ec0018001106202fc01c8005009217840308b7d16f61d4c41c87c10b6e2d5427580f3022610240a18067002a118c08482b68013001c31b863b000a003c00180011062012462789ff08a6381415f801b00c20282003c00f0006000441881ef0032000c0008831000e00e405f80090022241c009800d014a2b1425c8c83016607d459940098a1a000c0008831000e02fc01c800b0032003c024851b0a62004400e8017115e176436180ef0ce22204004401d800624e42a88930802f000400c8013158a12e40018831017e00e440a8ce301ee2df2008c0070022000c0008831017e) (ReplayFast.packedGroup 1 0xc0008831000e18dc05f80390c7601240308005016605645aa40058012001c31b863b0006000441880bf007201240308afb007617442f4800518da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32636 : (runProg 6 (evenMask 217) (s32636,get4 s32636 0) p32636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h98 h108 h110 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s32636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3181 u46 46),Z7373,(R u1 Z3 1)⟩,⟨Z824,(R Z4218 u106 106),Z824,Z824⟩,⟨(R u91 Z1423 91),Z5240,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R Z6702 u118 118),Z2414,Z2414⟩⟩,⟨⟨Z191,Z3326,Z7625,Z191⟩,⟨Z1016,Z4514,Z1016,Z1016⟩,⟨Z1545,Z5453,Z1545,Z1545⟩,⟨Z2627,(R Z6897 u70 70),Z2627,Z2627⟩⟩,⟨⟨(R u27 Z531 27),Z3563,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1155,(R Z4771 u8 8),Z1155,Z1155⟩,⟨Z1808,Z5850,Z1808,Z1808⟩,⟨(R u38 Z2769 38),(R Z6983 u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u110 Z701 110),Z3859,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1249,(R Z4902 u8 8),Z1249,Z1249⟩,⟨(R Z2063 u102 102),Z6166,(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨(R u57 Z2929 57),(R Z7185 u118 118),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3247,(R Z7431 u118 118),(R u65 Z31 65)⟩,⟨Z885,Z4286,Z885,Z885⟩,⟨Z1475,Z5326,Z1475,Z1475⟩,⟨(R (R Z2458 u44 44) u46 46),(R Z6727 u70 70),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩⟩,⟨⟨Z347,Z3378,(R Z7702 u118 118),Z347⟩,⟨Z1041,Z4582,Z1041,Z1041⟩,⟨(R u91 Z1584 91),Z5504,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2654,(R Z6916 u70 70),Z2654,Z2654⟩⟩,⟨⟨Z576,Z3615,Z576,Z576⟩,⟨Z1184,(R Z4796 u8 8),Z1184,Z1184⟩,⟨(R u108 Z1849 108),Z5974,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2847,(R Z7014 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z753,(R Z3990 u8 8),Z753,Z753⟩,⟨Z1321,Z4965,Z1321,Z1321⟩,⟨(R u108 Z2201 108),Z6278,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2948 57),Z7222,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3272,Z7489,(R u1 Z89 1)⟩,⟨Z927,Z4374,Z927,Z927⟩,⟨Z1504,(R Z5385 u106 106),Z1504,Z1504⟩,⟨(R u110 Z2477 110),Z6793,(R u110 Z2477 110),(R u110 Z2477 110)⟩⟩,⟨⟨(R Z402 u70 70),Z3441,(R Z7809 u118 118),(R Z402 u70 70)⟩,⟨Z1095,Z4646,Z1095,Z1095⟩,⟨Z1627,Z5606,Z1627,Z1627⟩,⟨Z2672,(R Z6941 u70 70),Z2672,Z2672⟩⟩,⟨⟨Z608,Z3713,Z608,Z608⟩,⟨Z1203,(R Z4827 u8 8),Z1203,Z1203⟩,⟨(R u101 Z1896 101),(R Z6054 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2866,Z7049,Z2866,Z2866⟩⟩,⟨⟨Z776,Z4058,Z776,Z776⟩,⟨Z1357,Z5073,Z1357,Z1357⟩,⟨(R u108 (R Z2271 u106 106) 108),Z6418,(R u108 (R Z2271 u106 106) 108),(R u108 (R Z2271 u106 106) 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7284 u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨Z149,Z3295,Z7545,Z149⟩,⟨(R u91 Z980 91),Z4446,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1527,Z5417,Z1527,Z1527⟩,⟨(R u98 Z2577 98),Z6859,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z472,Z3510,Z472,Z472⟩,⟨Z1111,Z4722,Z1111,Z1111⟩,⟨Z1655,Z5748,Z1655,Z1655⟩,⟨Z2690,(R Z6960 u70 70),Z2690,Z2690⟩⟩,⟨⟨Z668,Z3799,Z668,Z668⟩,⟨Z1232,(R Z4864 u8 8),Z1232,Z1232⟩,⟨(R u101 Z1998 101),(R Z6096 u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2893,(R Z7115 u118 118),Z2893,Z2893⟩⟩,⟨⟨Z804,Z4134,Z804,Z804⟩,⟨(R u91 Z1389 91),Z5126,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2371 110),Z6612,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R u108 Z3098 108),Z7321,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u110 Z3196 110),(R Z7392 u118 118),(R u1 Z10 1)⟩,⟨Z828,Z4238,Z828,Z828⟩,⟨(R u91 Z1427 91),Z5294,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,(R Z6707 u118 118),Z2429,Z2429⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3337,Z7655,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1027,Z4530,Z1027,Z1027⟩,⟨Z1549,Z5468,Z1549,Z1549⟩,⟨Z2641,(R Z6901 u70 70),Z2641,Z2641⟩⟩,⟨⟨(R u91 Z546 91),Z3574,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1167,(R Z4777 u8 8),Z1167,Z1167⟩,⟨(R Z1815 u97 97),Z5854,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2824,(R (R Z6989 u70 70) u118 118),Z2824,Z2824⟩⟩,⟨⟨Z709,Z3863,Z709,Z709⟩,⟨Z1253,Z4908,Z1253,Z1253⟩,⟨(R u121 Z2106 121),Z6190,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z7191,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3259,Z7453,(R u1 Z37 1)⟩,⟨Z901,Z4302,Z901,Z901⟩,⟨Z1483,Z5345,Z1483,Z1483⟩,⟨(R u110 Z2464 110),Z6731,(R u110 Z2464 110),(R u110 Z2464 110)⟩⟩,⟨⟨Z352,Z3386,(R Z7730 u118 118),Z352⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4598 u106 106),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u91 Z1591 91),Z5508,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2658,(R Z6923 u70 70),Z2658,Z2658⟩⟩,⟨⟨(R Z590 u44 44),Z3644,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1189,(R Z4801 u8 8),Z1189,Z1189⟩,⟨(R u108 Z1853 108),Z6016,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2854,(R Z7029 u70 70),Z2854,Z2854⟩⟩,⟨⟨Z759,(R Z4010 u8 8),Z759,Z759⟩,⟨Z1331,Z5005,Z1331,Z1331⟩,⟨Z2222,Z6334,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z7230,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3276,Z7501,(R u1 Z103 1)⟩,⟨Z932,Z4394,Z932,Z932⟩,⟨Z1508,Z5401,Z1508,Z1508⟩,⟨Z2481,(R Z6803 u118 118),Z2481,Z2481⟩⟩,⟨⟨(R u1 Z408 1),Z3447,(R Z7815 u118 118),(R u1 Z408 1)⟩,⟨Z1099,Z4662,Z1099,Z1099⟩,⟨Z1642,Z5634,Z1642,Z1642⟩,⟨Z2676,(R Z6945 u70 70),Z2676,Z2676⟩⟩,⟨⟨Z618,Z3722,Z618,Z618⟩,⟨Z1212,(R Z4835 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1903 101),(R Z6066 u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2870,Z7069,Z2870,Z2870⟩⟩,⟨⟨Z781,Z4078,Z781,Z781⟩,⟨(R u27 Z1372 27),Z5090,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 (R Z2275 u106 106) 108),Z6446,(R u108 (R Z2275 u106 106) 108),(R u108 (R Z2275 u106 106) 108)⟩,⟨Z3052,(R Z7291 u118 118),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3305,(R Z7564 u118 118),(R Z164 u8 8)⟩,⟨Z995,Z4462,Z995,Z995⟩,⟨Z1533,Z5428,Z1533,Z1533⟩,⟨(R u98 Z2587 98),(R Z6881 u118 118),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z481,Z3521,Z481,Z481⟩,⟨Z1115,(R Z4735 u8 8),Z1115,Z1115⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),Z5752,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106)⟩,⟨Z2694,(R Z6967 u70 70),Z2694,Z2694⟩⟩,⟨⟨Z672,Z3817,Z672,Z672⟩,⟨Z1236,(R Z4882 u8 8),Z1236,Z1236⟩,⟨Z2011,Z6106,Z2011,Z2011⟩,⟨Z2903,(R Z7142 u118 118),Z2903,Z2903⟩⟩,⟨⟨Z809,(R Z4154 u106 106),Z809,Z809⟩,⟨(R u91 Z1393 91),Z5165,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R (R Z2380 u102 102) u106 106) 110),(R Z6619 u118 118),(R u110 (R (R Z2380 u102 102) u106 106) 110),(R u110 (R (R Z2380 u102 102) u106 106) 110)⟩,⟨(R (R Z3129 u45 45) u53 53),Z7330,(R (R Z3129 u45 45) u53 53),(R (R Z3129 u45 45) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3206 u118 118),Z7402,(R u65 Z20 65)⟩,⟨(R u1 Z842 1),Z4254,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1446,Z5314,Z1446,Z1446⟩,⟨Z2433,(R Z6716 u70 70),Z2433,Z2433⟩⟩,⟨⟨Z300,Z3353,Z7663,Z300⟩,⟨Z1031,Z4546,Z1031,Z1031⟩,⟨(R u27 Z1558 27),Z5491,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2646,(R Z6905 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z555 91),Z3579,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1175,(R Z4785 u8 8),Z1175,Z1175⟩,⟨Z1825,Z5870,Z1825,Z1825⟩,⟨(R Z2831 u39 39),(R Z7004 u70 70),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R Z718 u70 70),Z3872,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4918,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z2143 u34 34) u44 44) u46 46),Z6219,(R (R (R Z2143 u34 34) u44 44) u46 46),(R (R (R Z2143 u34 34) u44 44) u46 46)⟩,⟨(R u121 Z2940 121),(R Z7199 u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3264,(R Z7465 u118 118),(R u1 Z43 1)⟩,⟨Z908,Z4326,Z908,Z908⟩,⟨Z1495,Z5370,Z1495,Z1495⟩,⟨(R u108 Z2468 108),Z6750,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z388,Z3413,(R Z7773 u118 118),Z388⟩,⟨Z1072,(R Z4614 u106 106),Z1072,Z1072⟩,⟨(R u91 Z1598 91),Z5539,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,(R Z6930 u70 70),Z2662,Z2662⟩⟩,⟨⟨Z596,Z3658,Z596,Z596⟩,⟨Z1195,(R Z4808 u8 8),Z1195,Z1195⟩,⟨(R u108 (R u98 Z1858 98) 108),(R Z6034 u70 70),(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨Z2858,(R Z7033 u70 70),Z2858,Z2858⟩⟩,⟨⟨Z765,(R Z4026 u8 8),Z765,Z765⟩,⟨Z1346,Z5053,Z1346,Z1346⟩,⟨(R u108 Z2257 108),Z6354,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2976 121),Z7244,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3280,(R Z7509 u118 118),(R u65 Z118 65)⟩,⟨Z936,Z4414,Z936,Z936⟩,⟨Z1513,Z5405,Z1513,Z1513⟩,⟨(R u121 Z2519 121),Z6824,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u65 Z441 65),Z3472,Z7844,(R u65 Z441 65)⟩,⟨Z1103,Z4682,Z1103,Z1103⟩,⟨Z1647,Z5661,Z1647,Z1647⟩,⟨Z2681,(R Z6950 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3756,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1224 u8 8),(R Z4852 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6071 u70 70),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2875,(R Z7079 u118 118),Z2875,Z2875⟩⟩,⟨⟨Z789,Z4098,Z789,Z789⟩,⟨(R u91 Z1380 91),Z5101,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6486,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R Z3076 u44 44),Z7299,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨Z173,Z3315,Z7570,Z173⟩,⟨Z1005,(R Z4478 u106 106),Z1005,Z1005⟩,⟨Z1537,Z5433,Z1537,Z1537⟩,⟨Z2600,(R Z6886 u70 70),Z2600,Z2600⟩⟩,⟨⟨(R Z508 u106 106),Z3536,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1132,(R Z4747 u8 8),Z1132,Z1132⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),Z5779,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,⟨Z2699,(R Z6971 u70 70),Z2699,Z2699⟩⟩,⟨⟨Z677,Z3823,Z677,Z677⟩,⟨Z1241,(R Z4890 u8 8),Z1241,Z1241⟩,⟨Z2054,Z6122,Z2054,Z2054⟩,⟨(R Z2907 u118 118),(R Z7171 u118 118),(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨Z814,Z4178,Z814,Z814⟩,⟨(R u27 Z1398 27),Z5193,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,Z6628,Z2389,Z2389⟩,⟨(R u121 Z3138 121),Z7339,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3239,Z7418,(R u65 Z25 65)⟩,⟨(R u65 Z866 65),Z4270,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1467,Z5320,Z1467,Z1467⟩,⟨Z2444,(R Z6720 u70 70),Z2444,Z2444⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3372,Z7680,(R (R Z326 u5 5) u39 39)⟩,⟨Z1037,Z4562,Z1037,Z1037⟩,⟨(R u27 Z1566 27),Z5499,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2650,(R Z6912 u70 70),Z2650,Z2650⟩⟩,⟨⟨Z565,Z3603,Z565,Z565⟩,⟨Z1180,(R Z4791 u8 8),Z1180,Z1180⟩,⟨(R u98 Z1845 98),(R Z5954 u70 70),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2837,(R Z7008 u70 70),Z2837,Z2837⟩⟩,⟨⟨Z731,(R Z3974 u8 8),Z731,Z731⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4941,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),Z6238,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2944 121),Z7211,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3268,(R Z7480 u118 118),(R u65 Z69 65)⟩,⟨Z921,Z4358,Z921,Z921⟩,⟨Z1500,Z5376,Z1500,Z1500⟩,⟨(R u110 (R u108 Z2473 108) 110),Z6766,(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩⟩,⟨⟨Z398,Z3433,(R Z7794 u118 118),Z398⟩,⟨Z1091,Z4630,Z1091,Z1091⟩,⟨Z1621,Z5583,Z1621,Z1621⟩,⟨Z2666,(R Z6934 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z603,Z3694,Z603,Z603⟩,⟨Z1199,(R Z4812 u8 8),Z1199,Z1199⟩,⟨(R u108 Z1862 108),(R Z6044 u70 70),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2862,Z7037,Z2862,Z2862⟩⟩,⟨⟨Z772,(R Z4042 u8 8),Z772,Z772⟩,⟨Z1352,Z5065,Z1352,Z1352⟩,⟨(R u108 Z2267 108),(R Z6390 u118 118),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z2998 u106 106),(R Z7269 u118 118),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3284,(R Z7536 u118 118),(R u65 Z129 65)⟩,⟨(R u27 Z954 27),Z4430,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1518,Z5412,Z1518,Z1518⟩,⟨Z2541,(R Z6836 u118 118),Z2541,Z2541⟩⟩,⟨⟨Z459,Z3491,(R Z7849 u118 118),Z459⟩,⟨Z1107,Z4702,Z1107,Z1107⟩,⟨Z1651,Z5736,Z1651,Z1651⟩,⟨Z2686,(R (R Z6956 u70 70) u118 118),Z2686,Z2686⟩⟩,⟨⟨Z656,Z3762,Z656,Z656⟩,⟨Z1228,(R Z4857 u8 8),Z1228,Z1228⟩,⟨(R u101 Z1988 101),(R Z6086 u70 70),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2879,Z7102,Z2879,Z2879⟩⟩,⟨⟨(R Z799 u8 8),Z4114,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1384 91),Z5119,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),Z6586,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u108 Z3092 108),Z7308,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨Z186,Z3320,Z7600,Z186⟩,⟨Z1012,Z4498,Z1012,Z1012⟩,⟨Z1541,Z5442,Z1541,Z1541⟩,⟨Z2619,(R Z6890 u70 70),Z2619,Z2619⟩⟩,⟨⟨Z512,Z3545,Z512,Z512⟩,⟨(R (R Z1147 u70 70) u118 118),(R (R Z4759 u8 8) u106 106),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5843,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u101 Z2745 101),(R Z6978 u70 70),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z685,Z3833,Z685,Z685⟩,⟨Z1245,(R Z4898 u8 8),Z1245,Z1245⟩,⟨(R Z2058 u102 102),Z6150,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R Z2911 u118 118),Z7177,(R Z2911 u118 118),(R Z2911 u118 118)⟩⟩,⟨⟨Z819,Z4198,Z819,Z819⟩,⟨(R u27 Z1403 27),Z5211,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6684,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u121 Z3149 121),Z7362,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u110 Z3187 110),(R Z7374 u118 118),(R u1 Z5 1)⟩,⟨Z825,Z4222,Z825,Z825⟩,⟨(R u91 Z1424 91),Z5242,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,(R Z6704 u118 118),Z2418,Z2418⟩⟩,⟨⟨Z192,Z3331,(R Z7630 u118 118),Z192⟩,⟨Z1019,(R Z4518 u106 106),Z1019,Z1019⟩,⟨Z1546,Z5460,Z1546,Z1546⟩,⟨Z2630,(R (R Z6898 u70 70) u118 118),Z2630,Z2630⟩⟩,⟨⟨Z534,Z3564,Z534,Z534⟩,⟨Z1158,(R Z4772 u8 8),Z1158,Z1158⟩,⟨(R Z1812 u97 97),Z5851,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2775 u53 53),(R Z6984 u70 70),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨Z703,Z3860,Z703,Z703⟩,⟨Z1250,(R Z4903 u8 8),Z1250,Z1250⟩,⟨Z2064,Z6179,Z2064,Z2064⟩,⟨(R u121 Z2931 121),Z7188,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3251,Z7439,(R (R u65 Z34 65) u97 97)⟩,⟨Z894,Z4290,Z894,Z894⟩,⟨Z1476,Z5330,Z1476,Z1476⟩,⟨(R (R Z2461 u44 44) u46 46),(R (R Z6728 u70 70) u118 118),(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩⟩,⟨⟨Z348,Z3382,(R Z7709 u118 118),Z348⟩,⟨Z1042,Z4586,Z1042,Z1042⟩,⟨(R u91 Z1585 91),Z5505,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2655,(R Z6917 u70 70),Z2655,Z2655⟩⟩,⟨⟨Z579,Z3616,Z579,Z579⟩,⟨Z1186,(R Z4798 u8 8),Z1186,Z1186⟩,⟨Z1850,Z5978,Z1850,Z1850⟩,⟨Z2850,(R Z7015 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z755,(R Z3998 u8 8),Z755,Z755⟩,⟨Z1324,Z4985,Z1324,Z1324⟩,⟨(R u108 Z2203 108),Z6294,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2949 57),Z7223,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3273,Z7490,(R u1 Z90 1)⟩,⟨Z928,Z4378,Z928,Z928⟩,⟨Z1505,(R Z5389 u106 106),Z1505,Z1505⟩,⟨(R u108 Z2478 108),Z6794,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z403 u70 70),Z3443,Z7810,(R Z403 u70 70)⟩,⟨Z1096,Z4650,Z1096,Z1096⟩,⟨Z1629,Z5610,Z1629,Z1629⟩,⟨Z2673,(R Z6942 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u108 Z609 108),Z3716,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1206,(R Z4831 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1897 101),(R Z6056 u70 70),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2867,(R Z7050 u118 118),Z2867,Z2867⟩⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,⟨Z1358,Z5075,Z1358,Z1358⟩,⟨(R u108 (R Z2272 u106 106) 108),Z6434,(R u108 (R Z2272 u106 106) 108),(R u108 (R Z2272 u106 106) 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7287 u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z161,Z3300,(R Z7558 u118 118),Z161⟩,⟨(R u91 Z982 91),Z4450,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1529,Z5420,Z1529,Z1529⟩,⟨(R u98 Z2581 98),(R Z6860 u118 118),(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨Z475,Z3512,Z475,Z475⟩,⟨Z1112,Z4726,Z1112,Z1112⟩,⟨Z1656,Z5749,Z1656,Z1656⟩,⟨Z2691,(R Z6962 u70 70),Z2691,Z2691⟩⟩,⟨⟨Z669,Z3811,Z669,Z669⟩,⟨Z1233,(R Z4867 u8 8),Z1233,Z1233⟩,⟨(R u101 Z1999 101),(R Z6098 u70 70),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2894,Z7124,Z2894,Z2894⟩⟩,⟨⟨Z805,Z4138,Z805,Z805⟩,⟨(R u91 Z1390 91),Z5127,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 (R (R Z2376 u102 102) u106 106) 110),Z6616,(R u110 (R (R Z2376 u102 102) u106 106) 110),(R u110 (R (R Z2376 u102 102) u106 106) 110)⟩,⟨Z3100,Z7323,Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3197,(R Z7395 u118 118),(R u1 Z15 1)⟩,⟨Z829,Z4242,Z829,Z829⟩,⟨(R u91 Z1428 91),Z5297,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2430,(R Z6713 u70 70),Z2430,Z2430⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3341,(R Z7657 u118 118),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1028,Z4534,Z1028,Z1028⟩,⟨Z1550,Z5488,Z1550,Z1550⟩,⟨Z2642,(R Z6902 u70 70),Z2642,Z2642⟩⟩,⟨⟨(R u91 Z548 91),Z3575,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1170,(R Z4780 u8 8),Z1170,Z1170⟩,⟨(R Z1817 u97 97),Z5857,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z6990 u70 70),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R u110 Z710 110),Z3864,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1254,Z4909,Z1254,Z1254⟩,⟨(R (R Z2112 u97 97) u106 106),Z6202,(R (R Z2112 u97 97) u106 106),(R (R Z2112 u97 97) u106 106)⟩,⟨(R u121 Z2935 121),Z7194,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3260,Z7457,(R u1 Z38 1)⟩,⟨Z904,Z4306,Z904,Z904⟩,⟨Z1487,Z5363,Z1487,Z1487⟩,⟨(R u110 Z2465 110),(R Z6745 u118 118),(R u110 Z2465 110),(R u110 Z2465 110)⟩⟩,⟨⟨Z384,Z3388,(R Z7731 u118 118),Z384⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z4602 u106 106),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u91 Z1592 91),Z5529,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2659,(R Z6924 u70 70),Z2659,Z2659⟩⟩,⟨⟨(R Z591 u44 44),Z3645,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1190,(R Z4802 u8 8),Z1190,Z1190⟩,⟨(R u108 (R u98 Z1855 98) 108),(R Z6018 u118 118),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨Z2855,(R Z7030 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z760,(R (R Z4014 u8 8) u106 106),Z760,Z760⟩,⟨Z1332,Z5010,Z1332,Z1332⟩,⟨(R u108 Z2254 108),(R Z6338 u118 118),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2956 57),Z7233,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3277,Z7503,(R u65 Z115 65)⟩,⟨Z933,Z4402,Z933,Z933⟩,⟨Z1509,Z5402,Z1509,Z1509⟩,⟨Z2488,Z6810,Z2488,Z2488⟩⟩,⟨⟨(R u1 Z411 1),Z3449,(R Z7816 u118 118),(R u1 Z411 1)⟩,⟨Z1100,Z4666,Z1100,Z1100⟩,⟨Z1643,Z5635,Z1643,Z1643⟩,⟨Z2677,(R Z6946 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z621,Z3750,Z621,Z621⟩,⟨Z1214,(R Z4838 u8 8),Z1214,Z1214⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z6067 u70 70),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2871,Z7073,Z2871,Z2871⟩⟩,⟨⟨Z783,(R Z4086 u106 106),Z783,Z783⟩,⟨(R u27 Z1377 27),Z5091,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6458,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R Z3073 u44 44),Z7294,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨Z165,Z3311,(R Z7565 u118 118),Z165⟩,⟨Z999,Z4466,Z999,Z999⟩,⟨Z1534,Z5430,Z1534,Z1534⟩,⟨(R Z2589 u118 118),(R Z6882 u118 118),(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨Z497,Z3522,Z497,Z497⟩,⟨Z1122,(R Z4736 u8 8),Z1122,Z1122⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),Z5773,(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106)⟩,⟨Z2695,(R (R Z6968 u70 70) u118 118),Z2695,Z2695⟩⟩,⟨⟨Z673,Z3818,Z673,Z673⟩,⟨Z1237,(R Z4885 u8 8),Z1237,Z1237⟩,⟨Z2028,Z6110,Z2028,Z2028⟩,⟨Z2904,(R Z7149 u118 118),Z2904,Z2904⟩⟩,⟨⟨Z811,Z4162,Z811,Z811⟩,⟨Z1394,Z5171,Z1394,Z1394⟩,⟨(R u110 (R (R Z2381 u102 102) u106 106) 110),(R Z6620 u118 118),(R u110 (R (R Z2381 u102 102) u106 106) 110),(R u110 (R (R Z2381 u102 102) u106 106) 110)⟩,⟨(R u121 Z3132 121),Z7334,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z7403,(R u65 Z21 65)⟩,⟨(R u1 Z849 1),Z4258,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨Z2434,(R Z6717 u70 70),Z2434,Z2434⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3355,(R Z7664 u118 118),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1033,Z4550,Z1033,Z1033⟩,⟨(R u27 Z1559 27),Z5494,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2647,(R Z6906 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z557 91),Z3589,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1176,(R Z4786 u8 8),Z1176,Z1176⟩,⟨Z1828,Z5871,Z1828,Z1828⟩,⟨Z2833,(R Z7005 u70 70),Z2833,Z2833⟩⟩,⟨⟨Z724,Z3874,Z724,Z724⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4923,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,(R Z6222 u118 118),Z2170,Z2170⟩,⟨(R u121 Z2941 121),Z7204,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3265,Z7466,(R u65 Z63 65)⟩,⟨Z909,(R Z4334 u106 106),Z909,Z909⟩,⟨Z1496,Z5372,Z1496,Z1496⟩,⟨Z2470,Z6759,Z2470,Z2470⟩⟩,⟨⟨Z389,Z3415,Z7774,Z389⟩,⟨Z1073,(R Z4618 u106 106),Z1073,Z1073⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,⟨Z2663,(R Z6931 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R u108 Z598 108),Z3689,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1196,(R Z4809 u8 8),Z1196,Z1196⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z6038 u70 70),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨Z2859,(R (R Z7034 u70 70) u118 118),Z2859,Z2859⟩⟩,⟨⟨Z768,(R Z4030 u8 8),Z768,Z768⟩,⟨Z1347,Z5057,Z1347,Z1347⟩,⟨(R u108 Z2258 108),Z6358,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2977 121),(R Z7245 u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3281,(R Z7519 u118 118),(R u65 Z125 65)⟩,⟨(R u27 Z938 27),Z4418,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1514,Z5408,Z1514,Z1514⟩,⟨(R u121 Z2525 121),(R Z6826 u118 118),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3475,(R Z7846 u118 118),(R u65 Z443 65)⟩,⟨Z1104,Z4686,Z1104,Z1104⟩,⟨Z1648,Z5733,Z1648,Z1648⟩,⟨Z2683,(R Z6951 u70 70),Z2683,Z2683⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3757,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1225 u8 8),(R Z4854 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1985 101),(R Z6072 u70 70),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2876,Z7081,Z2876,Z2876⟩⟩,⟨⟨Z793,Z4102,Z793,Z793⟩,⟨(R u91 Z1381 91),Z5115,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),(R Z6522 u118 118),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3077 u44 44),Z7302,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨Z176,Z3316,(R Z7575 u118 118),Z176⟩,⟨Z1007,Z4482,Z1007,Z1007⟩,⟨Z1538,Z5439,Z1538,Z1538⟩,⟨Z2604,(R Z6887 u70 70),Z2604,Z2604⟩⟩,⟨⟨(R Z509 u106 106),Z3538,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R (R Z1144 u70 70) u118 118),(R Z4750 u8 8),(R (R Z1144 u70 70) u118 118),(R (R Z1144 u70 70) u118 118)⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨(R u101 Z2738 101),(R Z6973 u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z679,Z3824,Z679,Z679⟩,⟨Z1242,(R Z4893 u8 8),Z1242,Z1242⟩,⟨Z2055,Z6126,Z2055,Z2055⟩,⟨(R Z2908 u118 118),Z7173,(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨Z815,Z4182,Z815,Z815⟩,⟨(R u27 Z1399 27),Z5195,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,Z6674,Z2392,Z2392⟩,⟨(R u121 Z3142 121),(R Z7340 u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3240,Z7419,(R u65 Z26 65)⟩,⟨(R u65 Z868 65),Z4274,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1468,Z5321,Z1468,Z1468⟩,⟨Z2445,(R Z6722 u70 70),Z2445,Z2445⟩⟩,⟨⟨Z331,Z3373,(R Z7682 u118 118),Z331⟩,⟨Z1038,Z4570,Z1038,Z1038⟩,⟨(R u27 Z1570 27),Z5500,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2651,(R Z6913 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z566,Z3604,Z566,Z566⟩,⟨Z1181,(R Z4793 u8 8),Z1181,Z1181⟩,⟨(R u108 (R u98 Z1846 98) 108),(R Z5955 u70 70),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨Z2839,(R Z7011 u70 70),Z2839,Z2839⟩⟩,⟨⟨Z733,(R Z3978 u8 8),Z733,Z733⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4942,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),Z6250,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2945 121),(R Z7212 u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3269,(R Z7483 u118 118),(R u98 (R u65 Z70 65) 98)⟩,⟨Z922,Z4362,Z922,Z922⟩,⟨Z1501,Z5377,Z1501,Z1501⟩,⟨(R u110 (R u108 Z2474 108) 110),Z6771,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩⟩,⟨⟨Z399,Z3434,(R Z7795 u118 118),Z399⟩,⟨Z1092,Z4634,Z1092,Z1092⟩,⟨Z1622,Z5584,Z1622,Z1622⟩,⟨Z2667,(R Z6935 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u108 Z604 108),Z3696,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1200,(R Z4815 u8 8),Z1200,Z1200⟩,⟨Z1863,(R Z6046 u70 70),Z1863,Z1863⟩,⟨Z2863,Z7038,Z2863,Z2863⟩⟩,⟨⟨Z773,(R Z4046 u8 8),Z773,Z773⟩,⟨Z1354,Z5066,Z1354,Z1354⟩,⟨(R u108 Z2268 108),Z6398,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7270,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3291,Z7538,(R u65 Z130 65)⟩,⟨(R u91 Z967 91),(R Z4434 u106 106),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1524,Z5414,Z1524,Z1524⟩,⟨Z2554,Z6848,Z2554,Z2554⟩⟩,⟨⟨Z462,Z3495,(R Z7850 u118 118),Z462⟩,⟨Z1108,Z4710,Z1108,Z1108⟩,⟨Z1652,Z5737,Z1652,Z1652⟩,⟨Z2687,(R Z6957 u70 70),Z2687,Z2687⟩⟩,⟨⟨Z660,Z3763,Z660,Z660⟩,⟨Z1229,(R Z4858 u8 8),Z1229,Z1229⟩,⟨(R u101 Z1995 101),(R (R Z6090 u70 70) u118 118),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2890,(R Z7104 u118 118),Z2890,Z2890⟩⟩,⟨⟨(R Z801 u8 8),Z4118,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1385 91),Z5120,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R Z6590 u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u108 Z3094 108),Z7312,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨Z188,Z3321,(R Z7609 u118 118),Z188⟩,⟨Z1013,Z4502,Z1013,Z1013⟩,⟨Z1542,Z5443,Z1542,Z1542⟩,⟨Z2621,(R Z6892 u70 70),Z2621,Z2621⟩⟩,⟨⟨(R u27 Z515 27),Z3546,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1148,(R Z4764 u8 8),Z1148,Z1148⟩,⟨(R Z1789 u33 33),Z5847,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u101 Z2746 101),(R (R Z6979 u70 70) u118 118),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z688,Z3835,Z688,Z688⟩,⟨Z1246,(R Z4899 u8 8),Z1246,Z1246⟩,⟨(R Z2059 u102 102),Z6154,(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨(R u57 Z2916 57),Z7180,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z820,Z4202,Z820,Z820⟩,⟨(R u27 Z1404 27),Z5222,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6690 u118 118),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u121 Z3150 121),Z7365,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3188,(R Z7389 u118 118),(R u1 Z6 1)⟩,⟨Z826,Z4226,Z826,Z826⟩,⟨(R u91 Z1425 91),Z5246,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2424,(R Z6705 u118 118),Z2424,Z2424⟩⟩,⟨⟨Z193,Z3333,(R Z7631 u118 118),Z193⟩,⟨Z1022,Z4522,Z1022,Z1022⟩,⟨Z1547,Z5462,Z1547,Z1547⟩,⟨Z2632,(R Z6899 u70 70),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z541 91),Z3569,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1163,(R (R Z4775 u8 8) u106 106),Z1163,Z1163⟩,⟨(R Z1813 u97 97),Z5852,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2806,(R Z6987 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u110 Z704 110),Z3861,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1251,Z4905,Z1251,Z1251⟩,⟨(R u57 Z2067 57),Z6182,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),Z7189,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨Z35,Z3257,Z7440,Z35⟩,⟨Z896,Z4294,Z896,Z896⟩,⟨Z1481,Z5338,Z1481,Z1481⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z6729 u70 70),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩⟩,⟨⟨Z349,Z3384,(R Z7724 u118 118),Z349⟩,⟨Z1044,(R Z4590 u106 106),Z1044,Z1044⟩,⟨(R u91 Z1586 91),Z5506,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,(R Z6918 u70 70),Z2656,Z2656⟩⟩,⟨⟨(R Z588 u44 44),Z3620,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1187,(R Z4799 u8 8),Z1187,Z1187⟩,⟨Z1851,Z5998,Z1851,Z1851⟩,⟨Z2852,(R Z7027 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z757,(R Z4002 u8 8),Z757,Z757⟩,⟨Z1329,Z4988,Z1329,Z1329⟩,⟨(R u108 Z2205 108),Z6298,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2950 57),(R Z7224 u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3274,Z7493,(R u1 Z92 1)⟩,⟨Z930,(R Z4386 u106 106),Z930,Z930⟩,⟨Z1506,Z5399,Z1506,Z1506⟩,⟨(R u108 Z2479 108),Z6795,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R Z405 u70 70),Z3445,(R Z7812 u118 118),(R Z405 u70 70)⟩,⟨Z1097,Z4654,Z1097,Z1097⟩,⟨Z1640,Z5613,Z1640,Z1640⟩,⟨Z2674,(R (R Z6943 u70 70) u118 118),Z2674,Z2674⟩⟩,⟨⟨(R u108 Z610 108),Z3718,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1208,(R Z4832 u8 8),Z1208,Z1208⟩,⟨(R u101 Z1901 101),(R Z6058 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2868,Z7055,Z2868,Z2868⟩⟩,⟨⟨Z778,Z4070,Z778,Z778⟩,⟨(R u27 Z1365 27),Z5078,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R Z2273 u106 106) 108),(R Z6438 u118 118),(R u108 (R Z2273 u106 106) 108),(R u108 (R Z2273 u106 106) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7289,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3301,Z7559,(R Z162 u8 8)⟩,⟨Z985,Z4454,Z985,Z985⟩,⟨Z1530,Z5426,Z1530,Z1530⟩,⟨Z2582,(R Z6875 u118 118),Z2582,Z2582⟩⟩,⟨⟨Z478,Z3517,Z478,Z478⟩,⟨Z1113,Z4730,Z1113,Z1113⟩,⟨Z1657,Z5750,Z1657,Z1657⟩,⟨Z2692,(R Z6963 u70 70),Z2692,Z2692⟩⟩,⟨⟨Z670,Z3813,Z670,Z670⟩,⟨Z1234,(R (R Z4872 u8 8) u106 106),Z1234,Z1234⟩,⟨(R u101 Z2000 101),(R Z6100 u70 70),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2895,(R Z7125 u118 118),Z2895,Z2895⟩⟩,⟨⟨Z806,Z4142,Z806,Z806⟩,⟨(R u91 Z1391 91),(R Z5129 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R (R Z2377 u102 102) u106 106) 110),(R Z6617 u118 118),(R u110 (R (R Z2377 u102 102) u106 106) 110),(R u110 (R (R Z2377 u102 102) u106 106) 110)⟩,⟨Z3105,Z7328,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u110 Z3200 110),(R Z7396 u118 118),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z830,Z4246,Z830,Z830⟩,⟨(R u91 Z1429 91),Z5303,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2431,(R Z6714 u70 70),Z2431,Z2431⟩⟩,⟨⟨(R u38 Z267 38),Z3351,Z7658,(R u38 Z267 38)⟩,⟨Z1029,Z4538,Z1029,Z1029⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨Z2644,(R Z6903 u70 70),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z550 91),Z3577,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1173,(R Z4783 u8 8),Z1173,Z1173⟩,⟨Z1818,Z5863,Z1818,Z1818⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6991 u70 70),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u110 Z713 110),Z3866,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4910,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2138 u34 34) u44 44) u46 46),Z6204,(R (R (R Z2138 u34 34) u44 44) u46 46),(R (R (R Z2138 u34 34) u44 44) u46 46)⟩,⟨(R u121 Z2938 121),Z7197,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3262,(R Z7458 u118 118),(R u1 Z40 1)⟩,⟨Z905,Z4310,Z905,Z905⟩,⟨Z1493,Z5366,Z1493,Z1493⟩,⟨(R u108 Z2466 108),Z6748,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z386,Z3390,Z7771,Z386⟩,⟨Z1069,(R Z4606 u106 106),Z1069,Z1069⟩,⟨(R u91 Z1596 91),Z5535,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2660,(R Z6928 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z592,Z3649,Z592,Z592⟩,⟨Z1193,(R (R Z4804 u8 8) u106 106),Z1193,Z1193⟩,⟨(R u98 Z1856 98),(R Z6030 u70 70),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2856,(R (R Z7031 u70 70) u118 118),Z2856,Z2856⟩⟩,⟨⟨Z761,(R Z4018 u8 8),Z761,Z761⟩,⟨Z1344,Z5038,Z1344,Z1344⟩,⟨(R u108 Z2255 108),(R Z6340 u118 118),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2973 121),(R Z7235 u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3278,Z7504,(R u65 Z116 65)⟩,⟨Z934,Z4406,Z934,Z934⟩,⟨Z1511,Z5403,Z1511,Z1511⟩,⟨(R u57 Z2490 57),(R Z6815 u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z434 65),Z3469,Z7817,(R u65 Z434 65)⟩,⟨Z1101,Z4670,Z1101,Z1101⟩,⟨Z1644,Z5649,Z1644,Z1644⟩,⟨Z2678,(R Z6947 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R Z639 u5 5),Z3752,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1219,(R Z4842 u8 8),Z1219,Z1219⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z6069 u70 70),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2872,Z7077,Z2872,Z2872⟩⟩,⟨⟨Z784,Z4090,Z784,Z784⟩,⟨(R u91 Z1378 91),(R Z5093 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6478,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3074,Z7295,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3313,Z7566,(R Z166 u8 8)⟩,⟨Z1001,Z4470,Z1001,Z1001⟩,⟨Z1535,Z5431,Z1535,Z1535⟩,⟨Z2594,(R Z6884 u70 70),Z2594,Z2594⟩⟩,⟨⟨Z506,Z3524,Z506,Z506⟩,⟨Z1123,(R Z4738 u8 8),Z1123,Z1123⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5774,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2697,(R Z6969 u70 70),Z2697,Z2697⟩⟩,⟨⟨Z674,Z3820,Z674,Z674⟩,⟨Z1238,(R Z4886 u8 8),Z1238,Z1238⟩,⟨(R (R Z2036 u8 8) u39 39),Z6114,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2905,(R Z7167 u118 118),Z2905,Z2905⟩⟩,⟨⟨Z812,Z4170,Z812,Z812⟩,⟨(R u27 Z1396 27),Z5177,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,Z6622,Z2382,Z2382⟩,⟨(R u121 Z3136 121),Z7335,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3219,(R Z7408 u118 118),(R u65 Z22 65)⟩,⟨(R u65 Z859 65),Z4262,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1449,Z5317,Z1449,Z1449⟩,⟨Z2435,(R Z6718 u70 70),Z2435,Z2435⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3357,Z7678,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1034,(R Z4554 u106 106),Z1034,Z1034⟩,⟨(R u27 Z1564 27),Z5496,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2648,(R Z6908 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u91 Z558 91),Z3591,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1177,(R Z4788 u8 8),Z1177,Z1177⟩,⟨Z1837,Z5872,Z1837,Z1837⟩,⟨Z2834,(R (R Z7006 u70 70) u118 118),Z2834,Z2834⟩⟩,⟨⟨Z726,Z3875,Z726,Z726⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4937,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2181,(R Z6224 u118 118),Z2181,Z2181⟩,⟨(R u121 Z2942 121),Z7207,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3266,Z7467,(R u65 Z64 65)⟩,⟨Z913,Z4342,Z913,Z913⟩,⟨Z1498,(R Z5373 u106 106),Z1498,Z1498⟩,⟨Z2471,Z6760,Z2471,Z2471⟩⟩,⟨⟨Z396,Z3425,Z7775,Z396⟩,⟨Z1083,Z4622,Z1083,Z1083⟩,⟨Z1614,Z5578,Z1614,Z1614⟩,⟨Z2664,(R Z6932 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u108 Z600 108),Z3691,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1197,(R Z4810 u8 8),Z1197,Z1197⟩,⟨(R u98 Z1860 98),(R Z6040 u70 70),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2860,(R (R Z7035 u70 70) u118 118),Z2860,Z2860⟩⟩,⟨⟨Z770,(R Z4034 u8 8),Z770,Z770⟩,⟨Z1348,Z5060,Z1348,Z1348⟩,⟨(R u108 Z2259 108),Z6370,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2979 121),Z7257,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3282,Z7531,(R u65 Z126 65)⟩,⟨(R u27 Z941 27),Z4422,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1515,Z5409,Z1515,Z1515⟩,⟨(R u121 Z2529 121),Z6827,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3488,(R Z7847 u118 118),(R u65 Z450 65)⟩,⟨Z1105,Z4694,Z1105,Z1105⟩,⟨Z1649,Z5734,Z1649,Z1649⟩,⟨Z2684,(R Z6954 u70 70),Z2684,Z2684⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3758,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R Z1226 u8 8),(R Z4855 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1986 101),(R Z6082 u70 70),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2877,Z7083,Z2877,Z2877⟩⟩,⟨⟨Z796,Z4106,Z796,Z796⟩,⟨(R u91 Z1382 91),Z5116,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),(R Z6524 u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3089,Z7303,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z182,Z3317,(R Z7585 u118 118),Z182⟩,⟨Z1008,Z4486,Z1008,Z1008⟩,⟨Z1539,Z5440,Z1539,Z1539⟩,⟨Z2613,(R Z6888 u70 70),Z2613,Z2613⟩⟩,⟨⟨(R Z510 u106 106),Z3539,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1145 u70 70) u118 118),(R Z4751 u8 8),(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z1773,Z5783,Z1773,Z1773⟩,⟨(R u101 Z2740 101),(R Z6974 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z682,Z3825,Z682,Z682⟩,⟨Z1243,(R Z4894 u8 8),Z1243,Z1243⟩,⟨Z2056,Z6134,Z2056,Z2056⟩,⟨(R Z2909 u118 118),Z7174,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨Z817,Z4186,Z817,Z817⟩,⟨(R u27 Z1400 27),Z5198,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,(R Z6678 u118 118),Z2401,Z2401⟩,⟨(R u121 Z3143 121),Z7341,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3245,(R Z7420 u118 118),(R u65 Z28 65)⟩,⟨(R u65 Z875 65),(R Z4278 u106 106),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1469,Z5323,Z1469,Z1469⟩,⟨Z2455,(R Z6723 u70 70),Z2455,Z2455⟩⟩,⟨⟨Z334,Z3375,(R Z7685 u118 118),Z334⟩,⟨Z1039,Z4574,Z1039,Z1039⟩,⟨(R u27 Z1572 27),Z5502,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2652,(R (R Z6914 u70 70) u118 118),Z2652,Z2652⟩⟩,⟨⟨Z567,Z3613,Z567,Z567⟩,⟨Z1182,(R Z4794 u8 8),Z1182,Z1182⟩,⟨(R u98 Z1847 98),Z5958,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2841,(R Z7012 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z739,(R Z3982 u8 8),Z739,Z739⟩,⟨Z1307,Z4948,Z1307,Z1307⟩,⟨(R u108 Z2197 108),Z6262,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2946,Z7215,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3270,(R Z7486 u118 118),(R u98 (R u65 Z71 65) 98)⟩,⟨Z924,Z4366,Z924,Z924⟩,⟨Z1502,Z5378,Z1502,Z1502⟩,⟨(R u110 Z2475 110),(R Z6776 u118 118),(R u110 Z2475 110),(R u110 Z2475 110)⟩⟩,⟨⟨(R Z400 u70 70),Z3436,Z7796,(R Z400 u70 70)⟩,⟨Z1093,Z4638,Z1093,Z1093⟩,⟨Z1623,Z5587,Z1623,Z1623⟩,⟨Z2668,(R Z6937 u70 70),Z2668,Z2668⟩⟩,⟨⟨(R u108 Z606 108),Z3707,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1201,(R Z4822 u8 8),Z1201,Z1201⟩,⟨(R u108 Z1864 108),(R Z6050 u70 70),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2864,Z7039,Z2864,Z2864⟩⟩,⟨⟨Z774,Z4050,Z774,Z774⟩,⟨Z1355,Z5071,Z1355,Z1355⟩,⟨(R u108 Z2269 108),Z6402,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7271,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨Z139,Z3292,(R Z7543 u118 118),Z139⟩,⟨(R u91 Z971 91),Z4438,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1525,Z5415,Z1525,Z1525⟩,⟨(R u98 Z2570 98),(R Z6853 u118 118),(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨Z469,Z3508,Z469,Z469⟩,⟨Z1109,Z4714,Z1109,Z1109⟩,⟨Z1653,Z5744,Z1653,Z1653⟩,⟨Z2688,(R Z6958 u70 70),Z2688,Z2688⟩⟩,⟨⟨Z665,Z3784,Z665,Z665⟩,⟨Z1230,(R Z4861 u8 8),Z1230,Z1230⟩,⟨(R u101 Z1996 101),(R (R Z6092 u70 70) u118 118),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2891,Z7106,Z2891,Z2891⟩⟩,⟨⟨(R Z802 u8 8),Z4122,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1387 91),Z5121,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2358 110),Z6596,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u108 Z3095 108),(R Z7317 u118 118),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨Z189,Z3323,Z7623,Z189⟩,⟨Z1014,Z4506,Z1014,Z1014⟩,⟨Z1543,Z5449,Z1543,Z1543⟩,⟨Z2623,(R Z6893 u70 70),Z2623,Z2623⟩⟩,⟨⟨(R u27 Z518 27),Z3547,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1151,(R Z4768 u8 8),Z1151,Z1151⟩,⟨(R (R Z1791 u33 33) u39 39),Z5848,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2748 u118 118),(R Z6980 u70 70),(R Z2748 u118 118),(R Z2748 u118 118)⟩⟩,⟨⟨Z698,Z3854,Z698,Z698⟩,⟨Z1247,(R Z4900 u8 8),Z1247,Z1247⟩,⟨(R Z2060 u102 102),(R Z6158 u118 118),(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R u57 Z2924 57),Z7183,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z822,Z4206,Z822,Z822⟩,⟨(R u91 Z1421 91),Z5231,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2407 u39 39),Z6694,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3158,Z7366,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u110 Z3194 110),Z7390,(R u1 Z9 1)⟩,⟨Z827,Z4234,Z827,Z827⟩,⟨(R u91 Z1426 91),Z5264,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2427,(R Z6706 u118 118),Z2427,Z2427⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3335,(R Z7640 u118 118),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1026,Z4526,Z1026,Z1026⟩,⟨Z1548,Z5463,Z1548,Z1548⟩,⟨Z2639,(R Z6900 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u91 Z544 91),Z3572,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1164,(R Z4776 u8 8),Z1164,Z1164⟩,⟨(R Z1814 u97 97),Z5853,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2813,(R Z6988 u70 70),Z2813,Z2813⟩⟩,⟨⟨(R u110 Z707 110),Z3862,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1252,Z4907,Z1252,Z1252⟩,⟨(R u121 Z2102 121),Z6187,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),Z7190,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3258,(R Z7441 u118 118),(R u1 Z36 1)⟩,⟨Z898,Z4298,Z898,Z898⟩,⟨Z1482,Z5342,Z1482,Z1482⟩,⟨(R u110 Z2463 110),(R Z6730 u70 70),(R u110 Z2463 110),(R u110 Z2463 110)⟩⟩,⟨⟨Z350,Z3385,(R Z7727 u118 118),Z350⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4594 u106 106),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u91 Z1590 91),Z5507,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2657,(R Z6920 u70 70),Z2657,Z2657⟩⟩,⟨⟨(R Z589 u44 44),Z3642,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1188,(R Z4800 u8 8),Z1188,Z1188⟩,⟨(R u108 Z1852 108),Z6014,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2853,(R (R Z7028 u70 70) u118 118),Z2853,Z2853⟩⟩,⟨⟨Z758,(R Z4006 u8 8),Z758,Z758⟩,⟨Z1330,Z4990,Z1330,Z1330⟩,⟨Z2207,Z6318,Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7229,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3275,(R Z7498 u118 118),(R u1 Z101 1)⟩,⟨Z931,Z4390,Z931,Z931⟩,⟨Z1507,Z5400,Z1507,Z1507⟩,⟨(R u108 Z2480 108),Z6798,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z406,Z3446,Z7813,Z406⟩,⟨Z1098,Z4658,Z1098,Z1098⟩,⟨Z1641,Z5632,Z1641,Z1641⟩,⟨Z2675,(R Z6944 u70 70),Z2675,Z2675⟩⟩,⟨⟨Z612,Z3719,Z612,Z612⟩,⟨Z1210,(R Z4834 u8 8),Z1210,Z1210⟩,⟨(R u101 Z1902 101),(R Z6065 u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2869,(R Z7065 u118 118),Z2869,Z2869⟩⟩,⟨⟨Z780,Z4074,Z780,Z780⟩,⟨(R u27 Z1369 27),Z5089,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2274 108),Z6442,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7290 u118 118),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3303,(R Z7561 u118 118),(R Z163 u8 8)⟩,⟨Z989,Z4458,Z989,Z989⟩,⟨Z1532,Z5427,Z1532,Z1532⟩,⟨(R u98 Z2583 98),(R Z6878 u118 118),(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨Z480,Z3519,Z480,Z480⟩,⟨Z1114,(R Z4733 u8 8),Z1114,Z1114⟩,⟨Z1658,Z5751,Z1658,Z1658⟩,⟨Z2693,(R Z6966 u70 70),Z2693,Z2693⟩⟩,⟨⟨Z671,Z3816,Z671,Z671⟩,⟨Z1235,(R Z4876 u8 8),Z1235,Z1235⟩,⟨Z2009,Z6102,Z2009,Z2009⟩,⟨Z2902,Z7141,Z2902,Z2902⟩⟩,⟨⟨Z808,Z4146,Z808,Z808⟩,⟨(R u91 Z1392 91),Z5144,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R Z2379 u102 102) 110),(R Z6618 u118 118),(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨(R u57 Z3112 57),(R Z7329 u118 118),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u110 Z3203 110),Z7398,(R u65 Z19 65)⟩,⟨(R u1 Z836 1),Z4250,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1430 91),Z5309,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2432,(R Z6715 u70 70),Z2432,Z2432⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3352,Z7662,(R (R Z268 u5 5) u8 8)⟩,⟨Z1030,Z4542,Z1030,Z1030⟩,⟨(R u27 Z1554 27),Z5490,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2645,(R Z6904 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u91 Z554 91),Z3578,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1174,(R Z4784 u8 8),Z1174,Z1174⟩,⟨Z1824,Z5869,Z1824,Z1824⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7001 u70 70),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u110 Z716 110),Z3868,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4915,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6218,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2939 121),Z7198,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,Z7463,(R u1 Z41 1)⟩,⟨Z906,Z4314,Z906,Z906⟩,⟨Z1494,Z5369,Z1494,Z1494⟩,⟨(R u108 Z2467 108),Z6749,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z387,Z3412,Z7772,Z387⟩,⟨Z1070,(R Z4610 u106 106),Z1070,Z1070⟩,⟨(R u91 Z1597 91),Z5537,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2661,(R (R Z6929 u70 70) u118 118),Z2661,Z2661⟩⟩,⟨⟨(R u108 Z595 108),Z3651,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1194,(R Z4806 u8 8),Z1194,Z1194⟩,⟨(R u98 Z1857 98),(R Z6032 u70 70),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2857,(R Z7032 u70 70),Z2857,Z2857⟩⟩,⟨⟨Z764,(R Z4022 u8 8),Z764,Z764⟩,⟨Z1345,Z5041,Z1345,Z1345⟩,⟨(R u108 Z2256 108),Z6350,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2974 121),Z7239,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3279,Z7507,(R u65 Z117 65)⟩,⟨Z935,Z4410,Z935,Z935⟩,⟨Z1512,Z5404,Z1512,Z1512⟩,⟨(R u121 Z2516 121),Z6821,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z437 65),Z3470,(R Z7843 u118 118),(R u65 Z437 65)⟩,⟨Z1102,Z4678,Z1102,Z1102⟩,⟨Z1646,Z5659,Z1646,Z1646⟩,⟨Z2680,(R Z6948 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3754,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1222 u8 8),(R Z4845 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u38 (R u37 Z1909 37) 38),(R Z6070 u70 70),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2874,Z7078,Z2874,Z2874⟩⟩,⟨⟨Z787,Z4094,Z787,Z787⟩,⟨(R u91 Z1379 91),Z5098,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6482 u118 118),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R Z3075 u44 44),Z7296,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3314,Z7567,(R Z167 u8 8)⟩,⟨Z1002,Z4474,Z1002,Z1002⟩,⟨Z1536,Z5432,Z1536,Z1536⟩,⟨Z2597,(R Z6885 u70 70),Z2597,Z2597⟩⟩,⟨⟨(R Z507 u106 106),Z3525,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1126,(R Z4739 u8 8),Z1126,Z1126⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5776,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2698,(R Z6970 u70 70),Z2698,Z2698⟩⟩,⟨⟨Z676,Z3822,Z676,Z676⟩,⟨Z1240,(R Z4888 u8 8),Z1240,Z1240⟩,⟨Z2047,Z6118,Z2047,Z2047⟩,⟨(R Z2906 u118 118),(R Z7170 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z813,Z4174,Z813,Z813⟩,⟨(R u27 Z1397 27),Z5189,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,Z6624,Z2388,Z2388⟩,⟨(R u121 Z3137 121),Z7338,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3227,Z7411,(R u65 Z24 65)⟩,⟨(R u65 Z862 65),Z4266,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1455,(R Z5318 u106 106),Z1455,Z1455⟩,⟨Z2443,(R Z6719 u70 70),Z2443,Z2443⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3359,(R Z7679 u118 118),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1036,Z4558,Z1036,Z1036⟩,⟨(R u27 Z1565 27),Z5498,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2649,(R Z6909 u70 70),Z2649,Z2649⟩⟩,⟨⟨Z560,Z3598,Z560,Z560⟩,⟨Z1178,(R Z4789 u8 8),Z1178,Z1178⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5953 u70 70),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2836,(R Z7007 u70 70),Z2836,Z2836⟩⟩,⟨⟨Z728,Z3881,Z728,Z728⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4939,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2188,Z6234,Z2188,Z2188⟩,⟨(R u121 Z2943 121),Z7210,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3267,Z7479,(R u98 (R u65 Z65 65) 98)⟩,⟨Z920,Z4354,Z920,Z920⟩,⟨Z1499,Z5375,Z1499,Z1499⟩,⟨(R u110 (R u108 Z2472 108) 110),(R Z6761 u118 118),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩⟩,⟨⟨Z397,Z3432,Z7789,Z397⟩,⟨Z1089,Z4626,Z1089,Z1089⟩,⟨Z1620,Z5580,Z1620,Z1620⟩,⟨Z2665,(R Z6933 u70 70),Z2665,Z2665⟩⟩,⟨⟨Z602,Z3692,Z602,Z602⟩,⟨Z1198,(R Z4811 u8 8),Z1198,Z1198⟩,⟨(R u108 Z1861 108),(R Z6042 u70 70),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2861,(R Z7036 u70 70),Z2861,Z2861⟩⟩,⟨⟨Z771,(R Z4038 u8 8),Z771,Z771⟩,⟨Z1350,Z5062,Z1350,Z1350⟩,⟨(R u108 Z2266 108),Z6386,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2981 121),(R Z7262 u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3283,Z7534,(R u65 Z127 65)⟩,⟨(R u27 Z945 27),Z4426,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1517,Z5411,Z1517,Z1517⟩,⟨(R Z2537 u97 97),Z6831,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z455,Z3489,Z7848,Z455⟩,⟨Z1106,Z4698,Z1106,Z1106⟩,⟨Z1650,Z5735,Z1650,Z1650⟩,⟨Z2685,(R Z6955 u70 70),Z2685,Z2685⟩⟩,⟨⟨Z647,Z3760,Z647,Z647⟩,⟨(R Z1227 u8 8),(R Z4856 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1987 101),(R Z6084 u70 70),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2878,(R Z7092 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R Z798 u8 8),Z4110,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1383 91),(R Z5118 u106 106),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z6572,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u108 Z3090 108),(R Z7304 u118 118),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨Z184,Z3319,Z7597,Z184⟩,⟨Z1011,Z4494,Z1011,Z1011⟩,⟨Z1540,Z5441,Z1540,Z1540⟩,⟨Z2616,(R Z6889 u70 70),Z2616,Z2616⟩⟩,⟨⟨(R Z511 u106 106),Z3540,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R Z1146 u70 70) u118 118),(R Z4755 u8 8),(R (R Z1146 u70 70) u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5813 u106 106),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u101 Z2742 101),(R Z6977 u70 70),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z683,Z3830,Z683,Z683⟩,⟨Z1244,(R Z4897 u8 8),Z1244,Z1244⟩,⟨Z2057,Z6138,Z2057,Z2057⟩,⟨Z2910,Z7175,Z2910,Z2910⟩⟩,⟨⟨Z818,Z4190,Z818,Z818⟩,⟨(R u27 Z1402 27),Z5209,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6682,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u121 Z3144 121),(R Z7350 u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3246,Z7426,(R u65 Z29 65)⟩,⟨Z883,Z4282,Z883,Z883⟩,⟨Z1470,Z5324,Z1470,Z1470⟩,⟨(R (R Z2457 u44 44) u46 46),(R Z6726 u70 70),(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩⟩,⟨⟨Z346,Z3376,(R Z7686 u118 118),Z346⟩,⟨Z1040,Z4578,Z1040,Z1040⟩,⟨(R u91 Z1580 91),Z5503,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2653,(R Z6915 u70 70),Z2653,Z2653⟩⟩,⟨⟨Z570,Z3614,Z570,Z570⟩,⟨Z1183,(R Z4795 u8 8),Z1183,Z1183⟩,⟨(R u98 Z1848 98),Z5963,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2843,(R (R Z7013 u70 70) u118 118),Z2843,Z2843⟩⟩,⟨⟨Z752,(R Z3986 u8 8),Z752,Z752⟩,⟨Z1319,Z4951,Z1319,Z1319⟩,⟨(R u108 Z2198 108),Z6274,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2947 57),Z7219,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z88,Z3271,(R Z7487 u118 118),Z88⟩,⟨Z925,Z4370,Z925,Z925⟩,⟨Z1503,Z5379,Z1503,Z1503⟩,⟨(R u110 Z2476 110),(R Z6790 u118 118),(R u110 Z2476 110),(R u110 Z2476 110)⟩⟩,⟨⟨(R Z401 u70 70),Z3437,Z7808,(R Z401 u70 70)⟩,⟨Z1094,Z4642,Z1094,Z1094⟩,⟨Z1626,Z5596,Z1626,Z1626⟩,⟨Z2670,(R Z6938 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u108 Z607 108),Z3708,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1202,(R Z4826 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1895 101),(R Z6052 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2865,Z7044,Z2865,Z2865⟩⟩,⟨⟨Z775,Z4054,Z775,Z775⟩,⟨Z1356,Z5072,Z1356,Z1356⟩,⟨(R u108 (R Z2270 u106 106) 108),Z6406,(R u108 (R Z2270 u106 106) 108),(R u108 (R Z2270 u106 106) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7283,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨Z141,Z3294,Z7544,Z141⟩,⟨(R u91 Z977 91),Z4442,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1526,Z5416,Z1526,Z1526⟩,⟨Z2571,Z6854,Z2571,Z2571⟩⟩,⟨⟨Z471,Z3509,Z471,Z471⟩,⟨Z1110,Z4718,Z1110,Z1110⟩,⟨Z1654,Z5747,Z1654,Z1654⟩,⟨Z2689,(R Z6959 u70 70),Z2689,Z2689⟩⟩,⟨⟨Z666,Z3789,Z666,Z666⟩,⟨Z1231,(R Z4863 u8 8),Z1231,Z1231⟩,⟨(R u101 Z1997 101),(R Z6094 u70 70),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2892,Z7110,Z2892,Z2892⟩⟩,⟨⟨(R Z803 u8 8),Z4126,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1388 91),Z5124,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2365 110),Z6610,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u108 Z3097 108),Z7320,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨Z190,Z3325,(R Z7624 u118 118),Z190⟩,⟨Z1015,Z4510,Z1015,Z1015⟩,⟨Z1544,Z5452,Z1544,Z1544⟩,⟨Z2626,(R Z6896 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u27 Z522 27),Z3550,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1152,(R Z4769 u8 8),Z1152,Z1152⟩,⟨Z1799,Z5849,Z1799,Z1799⟩,⟨Z2766,(R Z6981 u70 70),Z2766,Z2766⟩⟩,⟨⟨Z700,Z3858,Z700,Z700⟩,⟨Z1248,(R Z4901 u8 8),Z1248,Z1248⟩,⟨(R Z2061 u102 102),Z6162,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u57 Z2927 57),Z7184,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z823,Z4210,Z823,Z823⟩,⟨(R u91 Z1422 91),Z5239,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2408 u39 39) u45 45),Z6698,(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3173,Z7372,Z3173,Z3173⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32636 ok32636)
