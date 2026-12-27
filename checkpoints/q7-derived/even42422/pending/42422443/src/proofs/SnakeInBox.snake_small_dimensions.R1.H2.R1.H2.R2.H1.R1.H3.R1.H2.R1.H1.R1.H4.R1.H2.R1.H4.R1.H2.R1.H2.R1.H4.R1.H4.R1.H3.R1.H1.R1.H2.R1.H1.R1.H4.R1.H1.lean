import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 139653278580836) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115288670369) (lf 9371783753541599313964) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738633) (lf 1044933531652653104) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1215997190170861574) (lf 3342663) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61026184060971) (lf 1116987273641295900) (lf 61026184060971) (lf 61026184060971)) (node (lf 1958031) (lf 7084387492795500675124) (lf 1958031) (lf 1958031)) (node (lf 70926084153393) (lf 122055320911886) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101715094446217) (lf 92369177608216) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447589) (lf 1144046255204073500) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048106303450790821912) (lf 8486466154184659615816) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1040503) (lf 127554758180906) (lf 1040503) (lf 1040503))) (node (node (lf 106113677910169) (lf 126455380754476) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224218816401005428890) (lf 9297969753449839362088) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345474265) (lf 806222407751811080) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099734106302) (lf 1044956069359321102) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3211553) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 8264898033328603856920) (lf 128105521160357) (lf 128105521160357)) (node (lf 1468229559387750471) (lf 8265105209906579554348) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 132506789404873) (lf 130857722863726) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384971431) (lf 954865381221548060) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433429) (lf 9372062981116543303732) (lf 7852433429) (lf 7852433429)) (node (lf 141303419314385) (lf 127553281785876) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10404224882845128286226) (lf 12080021532) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023609) (lf 7822194193255813709854) (lf 2023609) (lf 2023609)) (node (lf 123709622395033) (lf 9298239987019668127816) (lf 123709622395033) (lf 123709622395033)) (node (lf 136904835801273) (lf 118759872987196) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (node (lf 35738221912093) (lf 9150485872852442087464) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504023779) (lf 16577232932) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590881) (lf 1044956070164627482) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 10134560903) (lf 10134560903)) (node (lf 1342104577880981547) (lf 810734797835190300) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57730333745223) (lf 7896044228741662457902) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150634525732254580904) (lf 127552476479496) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954846693886673028) (lf 3260783) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 62126769446957) (lf 1035937872303685660) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151126) (lf 8855473085556978401338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 90170691190816) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 102265185058846) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 9298059819944828796958) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 8855464093750886432854) (lf 53332690001951) (lf 53332690001951)) (node (lf 1711438235534573684) (lf 1802448) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 9298167911833444024360) (lf 1564735) (lf 1564735)) (node (lf 1062977070778040484) (lf 14899634270) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304358772929) (lf 7969840210036866383914) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 110511187370119) (lf 3277117) (lf 110511187370119) (lf 110511187370119)) (node (lf 1351112876781576228) (lf 1026913080728420380) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 1648386740367253606) (lf 120960238813192) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320616) (lf 1026943867054456860) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332287348761) (lf 9150593972437638709312) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121131093) (lf 108862657576996) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 116559507521576) (lf 105014032031887) (lf 105014032031887)) (node (lf 67623924883483) (lf 7822194198753371848744) (lf 67623924883483) (lf 67623924883483)) (node (lf 1144037465621446814) (lf 9150666049822886068324) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104127525053) (lf 17181671552) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6912548903) (lf 131955623329876) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 7379481350381815316524) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1112511164086730778) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260675) (lf 1044956073117417542) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286727) (lf 3277077) (lf 286727) (lf 286727)) (node (lf 89464347826477860678582308) (lf 139653412798566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7121298999747529801888) (lf 8412616112101741101100) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66528037642281) (lf 1044943977214443590) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (node (lf 61026049810471) (lf 900815587817930780) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079633) (lf 7896107282434980642868) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363565) (lf 140747018862606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119307817394313) (lf 109961363914776) (lf 119307817394313) (lf 119307817394313)) (node (lf 134702322458773) (lf 6346436652957855711262) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930391) (lf 8412724213885960978504) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089207) (lf 103365904662576) (lf 2089207) (lf 2089207))) (node (node (lf 105563922088088) (lf 139649520484396) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738222026797) (lf 8855274917277769089064) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474209) (lf 129754385678344) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105473) (lf 936845489448812564) (lf 2105473) (lf 2105473)))) (node (node (node (lf 303109) (lf 3195173) (lf 303109) (lf 303109)) (node (lf 128104984289417) (lf 7896107267041817853976) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430052551) (lf 9371954890327439704108) (lf 14430052551) (lf 14430052551)) (node (lf 132506789388489) (lf 81372987424776) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83417800140907063963435012) (lf 3309923) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781442908838841073806) (lf 1080966172666970140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330785941) (lf 8855337977568157040698) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445818464107210014928) (lf 87971265249306) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1270046982769172498) (lf 14227767324) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1564839) (lf 9150359766565317345310) (lf 1564839) (lf 1564839)) (node (lf 8265118743802991411352) (lf 8265105231896812109908) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 9187586568371679461560) (lf 15839232060) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 24741763391523) (lf 138550545711156) (lf 24741763391523) (lf 24741763391523)) (node (lf 68723570745373) (lf 8265096200508301541416) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 16577331248) (lf 1876069) (lf 1876069)) (node (lf 70926621089889) (lf 936845490254118944) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11208351879) (lf 3244337) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431523) (lf 1026907583170199580) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973286921) (lf 9297996778346138517550) (lf 5973286921) (lf 5973286921)) (node (lf 132507057823917) (lf 936826796945555464) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954862087250813060) (lf 3457393) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11216124835161333678124) (lf 1144024264971190300) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122609976631495) (lf 9150666026733141884986) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 108862389141536) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165839) (lf 117658348077086) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622837) (lf 9150593953745941037086) (lf 16711622837) (lf 16711622837)) (node (lf 1576312652513853470) (lf 8486529217773582450784) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 1711436586065756220) (lf 15973613678) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 125905424130181) (lf 139650862661696) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341883) (lf 9150611973642008690728) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1933491) (lf 1892455) (lf 1892455)) (node (lf 141304224555201) (lf 9445777894319919530026) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110512261111941) (lf 3547567) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915460059301) (lf 1134999473395925020) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044953874296258696) (lf 8855446057362144362542) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1648386740300070958) (lf 8560262102494514708488) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 48930482233365) (lf 3416479) (lf 48930482233365) (lf 48930482233365)) (node (lf 1080969475564863656) (lf 1135030259721961500) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332287332425) (lf 9298239982621621616704) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852564565) (lf 122056797306916) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124557991190806554) (lf 8855211866882985787432) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 70925010329633) (lf 9372081021903331885156) (lf 70925010329633) (lf 70925010329633)) (node (lf 9335178535360133824700) (lf 140752387571806) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766215) (lf 123159664394326) (lf 11342766215) (lf 11342766215)) (node (lf 70922862469153) (lf 9297942734051098345516) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500755045) (lf 135805525032992) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 122060556337246) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 138555109113976) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933327044768) (lf 9298059827641410191404) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108807456308923179341512744) (lf 1112511168247480408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3227993) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155307) (lf 1135002771930857500) (lf 105015240155307) (lf 105015240155307)) (node (lf 1522263958689046546) (lf 9371846808334429126708) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 132507192074417) (lf 93468420816916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969714099905612644488) (lf 131951596797976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9002839869819446395028) (lf 7822176178857304195102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 9371954905720602493000) (lf 136903762043033) (lf 136903762043033)) (node (lf 70926621024345) (lf 14765391920) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1008911880453079192) (lf 109962840309806) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 33539064504349) (lf 8265006128515753967656) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345375905) (lf 16577052686) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023841345) (lf 1044949472692207636) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 90169886703749) (lf 3375401) (lf 90169886703749) (lf 90169886703749)) (node (lf 8560081976655523119240) (lf 8265096191712208519192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127007083520135) (lf 9298194935630231552044) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474212521) (lf 93467615510536) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980840616371454885892) (lf 3424615) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 954868679756480540) (lf 1450033) (lf 1450033)) (node (lf 1098999269854716114) (lf 9150539925943575281722) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445818464106941382832) (lf 13959905306) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12483543195) (lf 15435874332) (lf 12483543195) (lf 12483543195)) (node (lf 2023591) (lf 8855220868584682405918) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 9298194957620464107604) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 118760544075846) (lf 8389615675) (lf 8389615675))) (node (node (lf 88253503491431971867082756) (lf 123157785346106) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187757) (lf 9298113868637915480104) (lf 106115557187757) (lf 106115557187757)) (node (lf 13134604255219359170596) (lf 1703987) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 116061638510497148122693696) (lf 1044956070567280672) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102266259734699) (lf 1144001175226662940) (lf 102266259734699) (lf 102266259734699)) (node (lf 128107132035271) (lf 8265006131814288850990) (lf 128107132035271) (lf 128107132035271)) (node (lf 138554573168812) (lf 990882087102087176) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 10671562903) (lf 3539315) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 1080980466318344220) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061472918) (lf 9372080998813587701818) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056371) (lf 122056528871456) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615247) (lf 138549069316126) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416524441) (lf 9298194927933650157598) (lf 12416524441) (lf 12416524441)) (node (lf 15101321431) (lf 9298194964217533874272) (lf 15101321431) (lf 15101321431)) (node (lf 139105067180253) (lf 127557845188696) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6641602578041397330052) (lf 125357748158536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 9371981909726180720680) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118569510) (lf 17181335680) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 9482770506747171700960) (lf 1044956071641022512) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 900812293645844612) (lf 3260741) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304007577765) (lf 837764092583575580) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827025) (lf 8855473078959908634670) (lf 1827025) (lf 1827025)) (node (lf 16175194287) (lf 87970459942926) (lf 16175194287) (lf 16175194287))) (node (node (lf 84122774184073) (lf 3359103) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532083) (lf 1117018059967332380) (lf 1532083) (lf 1532083)) (node (lf 48933972287513) (lf 9372081002112122585152) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712114357) (lf 140748495257636) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 95669054717996) (lf 1318945) (lf 1318945)) (node (lf 103916399583387) (lf 7822203205952626606120) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025212113) (lf 9298276032309361573990) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634747966) (lf 15973843054) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745419399) (lf 131956428636256) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744829) (lf 8264952087519248678956) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129454243913) (lf 129754385907748) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260681) (lf 999920078051590232) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335443) (lf 3293467) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 900803493189877784) (lf 101716705222821) (lf 101716705222821)) (node (lf 827477) (lf 8855392013067104190508) (lf 827477) (lf 827477)) (node (lf 136904835916005) (lf 129757271711838) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161240211) (lf 3211615) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221927) (lf 900818886352863260) (lf 131403519221927) (lf 131403519221927)) (node (lf 117661972979858) (lf 9371954894725486215220) (lf 117661972979858) (lf 117661972979858)) (node (lf 132507057856689) (lf 13959856148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161560200) (lf 10603446300) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515699) (lf 9297915704756752678942) (lf 1515699) (lf 1515699)) (node (lf 136903762026697) (lf 8855473093253559795784) (lf 136903762026697) (lf 136903762026697)) (node (lf 113643491687329514818043960) (lf 130853695766576) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6644129827) (lf 131953073193006) (lf 6644129827) (lf 6644129827)) (node (lf 68723570860061) (lf 8265042157312772997160) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746396616225063072) (lf 16577151002) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 70927023743073) (lf 7969840201240773361690) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 9150593950447406153752) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9298276000423524368428) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 13959757832) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190661) (lf 3342697) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695688745) (lf 1144019866924613660) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269854716052) (lf 8486511182484352008250) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 111830139851395718072385586) (lf 127553684439066) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477275) (lf 17046683676) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543157) (lf 7379535385880762466334) (lf 4362543157) (lf 4362543157)) (node (lf 16913244372) (lf 9372062998708729348180) (lf 16913244372) (lf 16913244372)) (node (lf 17114816699) (lf 15839313990) (lf 17114816699) (lf 17114816699))) (node (node (lf 88255274414894044227608580) (lf 136351925076026) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472885) (lf 9150548923247225389096) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081112293) (lf 14496981080) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304359002305) (lf 999913477492162596) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740205143286557491204) (lf 3391803) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 900812289282998300) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 8486403089496225153070) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574823) (lf 936857583271591944) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429642899) (lf 3424633) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 1080981565829988380) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882133) (lf 9371846814931498893376) (lf 66526426882133) (lf 66526426882133)) (node (lf 9224480056518695862450) (lf 140748226822176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326807) (lf 98967321215016) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638710399019) (lf 9372080983420424912926) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101321375) (lf 8855473108646722584676) (lf 15101321375) (lf 15101321375)) (node (lf 141304224653501) (lf 14899970142) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526040113556504708) (lf 138551887888456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 9298275998224501112872) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 1044933529370951694) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482761497348356702400) (lf 1044949476047650886) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 1062952877965025450) (lf 963864884028997660) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1958087) (lf 9372026949020989390894) (lf 1958087) (lf 1958087)) (node (lf 1974385) (lf 108861181181966) (lf 1974385) (lf 1974385))) (node (node (lf 119307280507017) (lf 3506559) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661720085) (lf 1117019159478976540) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 9150539933640156676168) (lf 66526963769369) (lf 66526963769369)) (node (lf 16443547861) (lf 13960036394) (lf 16443547861) (lf 16443547861))) (node (node (lf 87046201075363972919820312) (lf 116559775957036) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 138001260044443) (lf 9371729708147047514152) (lf 138001260044443) (lf 138001260044443)) (node (lf 141302345490649) (lf 9372081028500401651824) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358985951) (lf 936833394418073614) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1384489) (lf 126459138850916) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 7896044227642150830124) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273269289) (lf 1071955129014272042) (lf 57731273269289) (lf 57731273269289)) (node (lf 3211535) (lf 1153051261475487832) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 131956831289446) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695665) (lf 7896071249239915102252) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500738601) (lf 129754386006064) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96217938911367) (lf 3195219) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060967) (lf 1135001672419213340) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978771065127054) (lf 8855274923874838855732) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577380161132323209264) (lf 127552879132686) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 119307280490633) (lf 94568200896536) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447573) (lf 1135043453861691420) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509781) (lf 8855401035659521736776) (lf 123709622509781) (lf 123709622509781)) (node (lf 974951) (lf 15839084586) (lf 974951) (lf 974951))) (node (node (lf 123705863954585) (lf 131952938975276) (lf 123705863954585) (lf 123705863954585)) (node (lf 9224227823600260169882) (lf 9371756729744811786280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961569) (lf 806229004821676040) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445881521099733975230) (lf 1071977667123593230) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 73733) (lf 3244321) (lf 73733) (lf 73733)) (node (lf 128104447385737) (lf 7379508360984463310872) (lf 128104447385737) (lf 128104447385737)) (node (lf 1468220762355195910) (lf 9298122878036193493036) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 132506789404841) (lf 135805659873390) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46731190542357) (lf 3342687) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015105904783) (lf 1008908577555300380) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308436063486623764) (lf 9372080995515052818484) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303419314353) (lf 15838904340) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1270031589472165906) (lf 12482723868) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1564851) (lf 7895981169550786134046) (lf 1564851) (lf 1564851)) (node (lf 136904298930329) (lf 9372026963314640552008) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445854497302812360920) (lf 14765490236) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15235113123) (lf 105565196386356) (lf 15235113123) (lf 15235113123)) (node (lf 68723839311901) (lf 9298059825442386935848) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789603) (lf 12013879338) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590849) (lf 1153042461221715994) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 11208302727) (lf 11208302727)) (node (lf 1342104577746755618) (lf 837756396002066460) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 48933166964745) (lf 8264979110216524578862) (lf 48933166964745) (lf 48933166964745)) (node (lf 9150666052579047833768) (lf 15838806024) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 954862087250813074) (lf 3285391) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 62126769446953) (lf 1080973869248479260) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110882003) (lf 9150620990736868098106) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 93469226123296) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454287) (lf 105563719991326) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526453) (lf 9150539910550412492830) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 8855473100950141190230) (lf 69825498701855) (lf 69825498701855)) (node (lf 14020102025499227619388) (lf 14899871838) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 125905692598437) (lf 131954281152576) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 9371954888128416448552) (lf 8523358271) (lf 8523358271)) (node (lf 1099005867797004452) (lf 16577708126) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304224751841) (lf 8781496949281563050026) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110512261111943) (lf 3309885) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390292645) (lf 1035920280117379100) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874766045382) (lf 8486466139891008454702) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1648379043718676526) (lf 999913475613114376) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 1080961229026328744) (lf 1035951066443415580) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426882121) (lf 9371954901322555981888) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131061) (lf 13959987236) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 117659019165736) (lf 122606218076303) (lf 122606218076303)) (node (lf 94902964506261946789871642) (lf 7895981175048344272936) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843297) (lf 9372026978707803340900) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 127558247841886) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912598055) (lf 136353669906516) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 8264925065921484406828) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870067985174806694) (lf 806237802525442080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 8781695123058330501190) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 286739) (lf 286739)) (node (lf 89464347790445215167578120) (lf 136355548954736) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9445602264933595545776) (lf 8486403088396713525292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129453998121) (lf 129755661099078) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1543675923) (lf 3359063) (lf 1543675923) (lf 1543675923)) (node (lf 61026049810447) (lf 1026916379263352860) (lf 61026049810447) (lf 61026049810447)) (node (lf 132506252353737) (lf 8265042163909842763828) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 84672327663636) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119309428072601) (lf 116558433779736) (lf 119309428072601) (lf 119309428072601)) (node (lf 6936804533563976614036) (lf 6420223629252828135454) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509721) (lf 8486511190180933402696) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023655) (lf 108863462883376) (lf 2023655) (lf 2023655))) (node (node (lf 123156108132504) (lf 98967723868206) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738222026781) (lf 9150422822457658785832) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345441489) (lf 1071955126732570632) (lf 141302345441489) (lf 141302345441489)) (node (lf 70927023841401) (lf 990888684977258516) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160329) (lf 8265042148516679974936) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 8486529189186280128556) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388457) (lf 84671522357256) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83418980732527781374738436) (lf 3391845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651726) (lf 1116994970222805020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134705007239381) (lf 8412670162993851039802) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445818464107210014896) (lf 90170288537626) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 102815008776339) (lf 14362001436) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564823) (lf 9371720695450234617886) (lf 1564823) (lf 1564823)) (node (lf 9150593986187843240088) (lf 9150548947436481200212) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 9445854497302006923448) (lf 130854501072956) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29140078370853) (lf 105565599039546) (lf 29140078370853) (lf 29140078370853)) (node (lf 95509714830349899919687708) (lf 8486457129393218813992) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 6778806309) (lf 12617932860) (lf 6778806309) (lf 6778806309)) (node (lf 70926621089857) (lf 990888685782564896) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13355835527) (lf 3309873) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649251) (lf 1080950779503951900) (lf 102816082649251) (lf 102816082649251)) (node (lf 7047028745) (lf 9371783754641110941742) (lf 7047028745) (lf 7047028745)) (node (lf 139104127590573) (lf 936830095480487944) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 3482023) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333678120) (lf 1008922871206674460) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798002144061571270) (lf 9298239979323086733370) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023603) (lf 13959954464) (lf 2023603) (lf 2023603))) (node (node (lf 52228882915351) (lf 123155906297886) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526441) (lf 9298167906335885885470) (lf 12953526441) (lf 12953526441)) (node (lf 1576329145255452702) (lf 9150612004428334268512) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 1711438235534524476) (lf 17181573248) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 99517413499013) (lf 116561655005256) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 8855473075661373751336) (lf 8523341871) (lf 8523341871)) (node (lf 61029942616135) (lf 2023660) (lf 61029942616135) (lf 61029942616135)) (node (lf 141303956250817) (lf 1044949474571255856) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 1144006672784883740) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 9371954891426951331886) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203907735783) (lf 1044956068956667912) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48929945329673) (lf 3441021) (lf 48929945329673) (lf 48929945329673)) (node (lf 434227) (lf 1144037459110920220) (lf 434227) (lf 434227)) (node (lf 66526963769429) (lf 9372026958916594040896) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980582645) (lf 127554355527716) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104910) (lf 136350717116456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559979) (lf 9297933724652820332584) (lf 105016045559979) (lf 105016045559979)) (node (lf 70925010280481) (lf 9150666050922397696102) (lf 70925010280481) (lf 70925010280481)) (node (lf 9445872510601273245884) (lf 15839592552) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503532199) (lf 136353804124246) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241712) (lf 9371729710346070769708) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273498697) (lf 1071955128343183392) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178761) (lf 127558114476136) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 139654620758136) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602263833815416992) (lf 9371846803936382615596) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108807751456828358694338600) (lf 1112516665805701208) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403094675) (lf 3277145) (lf 10403094675) (lf 10403094675)) (node (lf 97318524510351) (lf 1144009971319816220) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 9371900851529957670964) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 96766955749396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822190145161576596) (lf 136349643374616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857884217955877012) (lf 8264898036627138740254) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493385) (lf 8486529204579442917448) (lf 123709622493385) (lf 123709622493385)) (node (lf 113643749955258445950943320) (lf 122057602613296) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 123158188531864) (lf 116559910174766) (lf 123158188531864) (lf 123158188531864)) (node (lf 68723570860085) (lf 9150449844055423057960) (lf 68723570860085) (lf 68723570860085)) (node (lf 9445746397716005191888) (lf 12013699092) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023808625) (lf 6493974574551758274586) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1105927) (lf 3457321) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 9150539907251877609496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503909063) (lf 9150666019036560490540) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803273) (lf 96766150443016) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83418980840616371656237060) (lf 3178857) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 26941189365801) (lf 1035933474257109020) (lf 26941189365801) (lf 26941189365801)) (node (lf 990910679573217428) (lf 9298113878533520130106) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9445818463007429755056) (lf 118757591285786) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12483518610) (lf 16107044892) (lf 12483518610) (lf 12483518610)) (node (lf 2023575) (lf 9297942726354516951070) (lf 2023575) (lf 2023575)) (node (lf 138553499295956) (lf 9298239993616737894484) (lf 138553499295956) (lf 138553499295956)) (node (lf 8523833403) (lf 14765572166) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044227608610) (lf 125356808634426) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139101174472891) (lf 9371900844932887904296) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307766132963) (lf 1704115) (lf 130307766132963) (lf 130307766132963)) (node (lf 116061638510494949099438144) (lf 936845490522554404) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 102266125508770) (lf 774711497837576220) (lf 102266125508770) (lf 102266125508770)) (node (lf 114912455614601) (lf 8855301942174068244526) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554371768492) (lf 936845488643506184) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10268893319) (lf 3252619) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783081) (lf 1117009263874179100) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798001593970114710) (lf 7896107289032050409536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 127554087092256) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282395) (lf 139648580960286) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622825) (lf 9371981904228622581790) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 9150666047623862812768) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 15839461464) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412526040113757855906) (lf 126457259802696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 9150666016837537234984) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 17181892736) (lf 131407277777123) (lf 131407277777123)) (node (lf 9482770506747171700928) (lf 1071977669405294640) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 7379454317793297612932) (lf 3293509) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812916909) (lf 864785690750451740) (lf 130304812916909) (lf 130304812916909)) (node (lf 1958097) (lf 9150620984139798331438) (lf 1958097) (lf 1958097)) (node (lf 17114718439) (lf 90169483231246) (lf 17114718439) (lf 17114718439))) (node (node (lf 119307280507029) (lf 3383707) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466531) (lf 1135032458745249820) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 7896161336625625464904) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549861) (lf 96768432144426) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793629) (lf 102266124582956) (lf 53328528793629) (lf 53328528793629)) (node (lf 138001394393259) (lf 8264925063722461151272) (lf 138001394393259) (lf 138001394393259)) (node (lf 141302345490653) (lf 9372081023002843512934) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 17181802624) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503581351) (lf 136354475212896) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 9371756731943835041836) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243881) (lf 806241101731463210) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293449) (lf 1044956074325377112) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 89070240841860) (lf 3490077) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121808009) (lf 954846689523630104) (lf 97318121808009) (lf 97318121808009)) (node (lf 1459221260487163908) (lf 9150539918246993887276) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 128108608659657) (lf 1071978769118249054) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7748434236364146507923) (lf 3244383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155279) (lf 1144013269854748700) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 9371972909123995729972) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 118757188632596) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269787) (lf 11274616860) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 6420241643651337650206) (lf 1564857) (lf 1564857)) (node (lf 119311307448473) (lf 9150620998433449492552) (lf 119311307448473) (lf 119311307448473)) (node (lf 113643749955258445145505848) (lf 140749300564016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11208532131) (lf 136351119769646) (lf 11208532131) (lf 11208532131)) (node (lf 35738221977645) (lf 8412616109902717845544) (lf 35738221977645) (lf 35738221977645)) (node (lf 1859683) (lf 12013797408) (lf 1859683) (lf 1859683)) (node (lf 70927023743041) (lf 990895282449776666) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764917767) (lf 3260715) (lf 4764917767) (lf 4764917767)) (node (lf 32438747504683) (lf 9372026936926361485336) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973286983) (lf 9372062976718496792620) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063176) (lf 118756383326216) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117108257235077) (lf 3162479) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446959) (lf 963880277192015900) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 8486529196882861523002) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 15838953498) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025429) (lf 92369580261406) (lf 33537051025429) (lf 33537051025429)) (node (lf 3825639465) (lf 8265006123018195828766) (lf 3825639465) (lf 3825639465)) (node (lf 138553499295956) (lf 9372081013107238862932) (lf 138553499295956) (lf 138553499295956)) (node (lf 139654890217658) (lf 130855172161606) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 99517145063587) (lf 138550948364346) (lf 99517145063587) (lf 99517145063587)) (node (lf 1135012671898730668) (lf 8412724196293774934056) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 130307766132901) (lf 16577658968) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358969537) (lf 1153035864823037988) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9740205152082650513412) (lf 3440955) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538393350187) (lf 954855485616750620) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668971721) (lf 8855337970971087274030) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129856897071) (lf 7969885227341442498568) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546503) (lf 3449251) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 1117010363385823260) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603545) (lf 8265105220901695832128) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007157) (lf 93469494558756) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 102265856147496) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064422427) (lf 6641602578033813061672) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862815) (lf 9150621013826612281444) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224522429) (lf 15571058792) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526040113757855876) (lf 139651399532616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 9372062974519473537064) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 129754385727502) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162371) (lf 990910678565584966) (lf 3162371) (lf 3162371)))) (node (node (node (lf 148436083138566) (lf 3227975) (lf 148436083138566) (lf 148436083138566)) (node (lf 1062952877965025444) (lf 1008900880973791260) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1630351) (lf 9298276001523035996206) (lf 1630351) (lf 1630351)) (node (lf 70926084202601) (lf 13959806990) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 88520954912905) (lf 3178881) (lf 88520954912905) (lf 88520954912905)) (node (lf 64324987297813) (lf 1135033558256893980) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426767385) (lf 9298113886230101524552) (lf 66526426767385) (lf 66526426767385)) (node (lf 16443547829) (lf 118758665027626) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756967207516225564) (lf 117659287601196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7010609527555859234970) (lf 7379508369780556333096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123710025113761) (lf 9372081032898448162936) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358887615) (lf 936842190511226894) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 26940786647049) (lf 131956697071716) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557105825) (lf 8855274919476792344620) (lf 106115557105825) (lf 106115557105825)) (node (lf 66528037642341) (lf 891811144321777712) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244303) (lf 1044957174105440350) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 136354877866086) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695649) (lf 8486367059599694495788) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731139051561) (lf 1071955129416925232) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11745353871) (lf 3375445) (lf 11745353871) (lf 11745353871)) (node (lf 61027123601455) (lf 1144008871808172060) (lf 61027123601455) (lf 61027123601455)) (node (lf 15101206729) (lf 8855301945472603127860) (lf 15101206729) (lf 15101206729)) (node (lf 13577380161132323209264) (lf 15838855182) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 119309428007061) (lf 95667712540696) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973625493) (lf 1144050653250650140) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764505) (lf 9150548940839411433544) (lf 119311441764505) (lf 119311441764505)) (node (lf 974935) (lf 130853293113386) (lf 974935) (lf 974935))) (node (node (lf 123708011454623) (lf 136350985551916) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 7379535391378320605224) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 806237800914829320) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881518900173848766) (lf 936836693355659284) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483200005) (lf 3277089) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222793) (lf 7822284261949826400280) (lf 101716705222793) (lf 101716705222793)) (node (lf 1468229558448218118) (lf 9371909854331165917228) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 136904835915977) (lf 1153052358504087662) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (node (lf 131404458746027) (lf 1026922976333217820) (lf 131404458746027) (lf 131404458746027)) (node (lf 121510599237843) (lf 8855301948771138011194) (lf 121510599237843) (lf 121510599237843)) (node (lf 132506789224625) (lf 130851816718356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1270046982769180699) (lf 12885426204) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1466535) (lf 8264916051025648255006) (lf 1466535) (lf 1466535)) (node (lf 136903761928345) (lf 9298276015816687157320) (lf 136903761928345) (lf 136903761928345)) (node (lf 9445854497302812360888) (lf 122058407919676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8338730055520019054755) (lf 109963242962996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33538661785629) (lf 9371846801737359360040) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504007331) (lf 16577282090) (lf 15504007331) (lf 15504007331)) (node (lf 70926889525345) (lf 9445777885523826507802) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 13355786375) (lf 13355786375)) (node (lf 1342104577880973346) (lf 963857187447488540) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 57729259986953) (lf 8855274920576303972398) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 130851011411976) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215908654132681343016) (lf 1117002666804314140) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311441748167) (lf 9298194943326812946490) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 96767761055776) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 109961766567966) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622761) (lf 9298113863140357341214) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 9150621006130030886998) (lf 69825364418591) (lf 69825364418591)) (node (lf 14020102025499227619388) (lf 15570960488) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 99517145063557) (lf 136352327729216) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228341807) (lf 8486529186987256873000) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 15570722920) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224751809) (lf 1044949474168602666) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915728511147) (lf 1080956277062172700) (lf 103915728511147) (lf 103915728511147)) (node (lf 972891882211819656) (lf 8855401021365870575662) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1648386740367253550) (lf 1044949471886901256) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 18143619768341) (lf 3375485) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080969475564880044) (lf 1080987063388209180) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106505241) (lf 8855473088855513284672) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389566565) (lf 118758262374436) (lf 8389566565) (lf 8389566565))) (node (node (lf 7010483411371519295630) (lf 125355600674856) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 94905178124558541550665770) (lf 8412490009113151242280) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329689) (lf 9298276031209849946212) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445872513900345000124) (lf 15839510622) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11342766243) (lf 138552693194836) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 8486285994806401679404) (lf 70922862567473) (lf 70922862567473)) (node (lf 1908841) (lf 891811143248035872) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 120960776274008) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1161947396767268868) (lf 3326229) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 89464347826477860678582280) (lf 138554572243056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445602264933595545760) (lf 8855337969871575646252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500509225) (lf 1071965574978715718) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812111379) (lf 3408215) (lf 1812111379) (lf 1812111379)) (node (lf 91276186993368266130636814) (lf 1080959575597105180) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131956429430984) (lf 8486403092794760036404) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107185) (lf 87970862596116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119309428007049) (lf 123155503644696) (lf 119309428007049) (lf 119309428007049)) (node (lf 9002857885867424759972) (lf 7084306415907579953182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 8855446071655795523656) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023639) (lf 13960085552) (lf 2023639) (lf 2023639))) (node (node (lf 1008911880453079192) (lf 102266258800686) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723839311931) (lf 9297996775047603634216) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709622460577) (lf 1153019920025387016) (lf 123709622460577) (lf 123709622460577)) (node (lf 70927023841393) (lf 972891878654148628) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 9150485864056349065240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512007) (lf 9150611975841031946284) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899593) (lf 87970057289736) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840616371656237074) (lf 3359079) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 1135009369000722460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510599237781) (lf 8486457139288823463994) (lf 121510599237781) (lf 121510599237781)) (node (lf 8892402629997261095088) (lf 96767358402586) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 102265185853586) (lf 15033171996) (lf 102265185853586) (lf 102265185853586)) (node (lf 2023615) (lf 7084333437505344225310) (lf 2023615) (lf 2023615)) (node (lf 9150593986187843141784) (lf 9150593983432754987092) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056315) (lf 140750105870396) (lf 2056315) (lf 2056315))) (node (node (lf 55528357437477) (lf 109963645616186) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899516968988) (lf 8855392010868080934952) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7047258149) (lf 13289021510) (lf 7047258149) (lf 7047258149)) (node (lf 70926620958785) (lf 8191201133424225517600) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 837765199746654370) (lf 1116979577059786780) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57730333745161) (lf 7379562416274619760686) (lf 57730333745161) (lf 57730333745161)) (node (lf 138554573168868) (lf 936833394015420424) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 84023517438318590189256710) (lf 3359091) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124835161333661736) (lf 1026937269984591900) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076798002144061571222) (lf 9298276008120105762874) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056419) (lf 118757993938976) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 131951999451166) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 9371954882630858309662) (lf 12953526425) (lf 12953526425)) (node (lf 12913288357932668993566) (lf 9371972933313251541088) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141304224768237) (lf 14765719640) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125906229502117) (lf 117661166649416) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 9150620980841263448104) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 15973376110) (lf 61029808365639) (lf 61029808365639)) (node (lf 141303956119745) (lf 1071971072335527984) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 756688309476966532) (lf 3195205) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884139) (lf 783720896249823260) (lf 130304812884139) (lf 130304812884139)) (node (lf 1044953874766045320) (lf 8486529190285791756334) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16175194343) (lf 81373390077966) (lf 16175194343) (lf 16175194343))) (node (node (lf 48930482233353) (lf 3473789) (lf 48930482233353) (lf 48930482233353)) (node (lf 483379) (lf 1035953265466703900) (lf 483379) (lf 483379)) (node (lf 53332287332377) (lf 9298276011418640646208) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712114405) (lf 15839035428) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 138549740404776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105016045559963) (lf 9371720700947792756776) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585337444088872992) (lf 9298240003512342544486) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 2089087) (lf 130857453863016) (lf 2089087) (lf 2089087))) (node (node (lf 11745419427) (lf 139652339056726) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421873) (lf 6862999537914772619308) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273498665) (lf 114361223118884) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211529) (lf 140752254009472) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 139654889193596) (lf 128104984289447) (lf 128104984289447)) (node (lf 827465) (lf 7896161321232462676012) (lf 827465) (lf 827465)) (node (lf 108807751488355205353373736) (lf 135805257089128) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161191059) (lf 3342681) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221931) (lf 837768490630152220) (lf 131403519221931) (lf 131403519221931)) (node (lf 14295916691) (lf 8265105214304626065460) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 103364025614356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7969822186296669536392) (lf 138548666662936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516153) (lf 8855193846986918133790) (lf 516153) (lf 516153)) (node (lf 136904298930389) (lf 8855464086054305038408) (lf 136904298930389) (lf 136904298930389)) (node (lf 113643749955258445950943288) (lf 127555160834096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1335331) (lf 123156980039726) (lf 1335331) (lf 1335331)) (node (lf 33539064438813) (lf 9371810772940340330536) (lf 33539064438813) (lf 33539064438813)) (node (lf 9445746397716005191840) (lf 16577101844) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 70927023808609) (lf 936838892781600794) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034123400) (lf 8265105198911463276568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023044231) (lf 9298239971626505338924) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803241) (lf 103363220307976) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516071190675) (lf 3211625) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688749) (lf 1116998268757737500) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098997070630109332) (lf 9371900854828492554298) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1007733) (lf 14765211674) (lf 1007733) (lf 1007733))) (node (node (lf 102265185853586) (lf 16643981340) (lf 102265185853586) (lf 102265185853586)) (node (lf 9076653869361316282518) (lf 9371729702649489375262) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15034196180) (lf 9372026969911710318676) (lf 15034196180) (lf 15034196180)) (node (lf 17114833147) (lf 122059079008326) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274378863047984037892) (lf 126456320278586) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 8265105207707556298792) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474425509) (lf 1704055) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304359002361) (lf 990888686051000356) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 22541666164743) (lf 3522871) (lf 22541666164743) (lf 22541666164743)) (node (lf 102266259726498) (lf 783718697226534940) (lf 102266259726498) (lf 102266259726498)) (node (lf 128107668906183) (lf 8265042160611307880494) (lf 128107668906183) (lf 128107668906183)) (node (lf 1135039063399366828) (lf 990888684171952136) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14429659287) (lf 3375481) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849705) (lf 1135023662652096540) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777753) (lf 8486403099391829803072) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 15839002656) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326811) (lf 94569274638376) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622809) (lf 9150666011339979096094) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 9372026976508780085344) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067049149) (lf 130856380121176) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8412490009117514285188) (lf 131954818023496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 9298239969427482083368) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643271) (lf 806237801317482510) (lf 128108608643271) (lf 128108608643271)) (node (lf 9482770506746634698944) (lf 1044956072446328892) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 900812294652502150) (lf 3342661) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304812884133) (lf 900814488306286620) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712271) (lf 9371981913024715604014) (lf 1712271) (lf 1712271)) (node (lf 17114718383) (lf 93468018163726) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929289) (lf 3408255) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 1144039658134208540) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 8486457146985404858440) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549845) (lf 103365502009386) (lf 16980549845) (lf 16980549845))) (node (node (lf 10625612834976808796184) (lf 105564659515436) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 138001394393243) (lf 8486285992607378423848) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025212065) (lf 9298276037806919712880) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711701987074490430) (lf 140753461313646) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15503515783) (lf 138553498501216) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744817) (lf 7084387488397454164012) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755017) (lf 891811143919124522) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326217) (lf 129757137797208) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 6862900447727854010392) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 9298113870836938735660) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 1153057309192093790) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (node (lf 131404458762415) (lf 864793387331960860) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933397) (lf 9298239976024551850036) (lf 5704933397) (lf 5704933397)) (node (lf 141303419347121) (lf 14765162516) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 17044376608787) (lf 11543085084) (lf 17044376608787) (lf 17044376608787)) (node (lf 1515687) (lf 6641602572536254922782) (lf 1515687) (lf 1515687)) (node (lf 136903762026649) (lf 9371981927318366765128) (lf 136903762026649) (lf 136903762026649)) (node (lf 136905641238745) (lf 108864268189756) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11476967587) (lf 138550143057966) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977629) (lf 8486403086197690269736) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040483) (lf 16577200160) (lf 6913040483) (lf 6913040483)) (node (lf 70927023611969) (lf 990910675612794906) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 4765048839) (lf 4765048839)) (node (lf 32438613270563) (lf 9372062965723380514840) (lf 32438613270563) (lf 32438613270563)) (node (lf 7047028807) (lf 9372080991117006307372) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063144) (lf 14765064200) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117110136316053) (lf 3211631) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 1008916274136809500) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 9150611983537613340730) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 130852219371546) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477269) (lf 94568603549726) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639541) (lf 8855301933377975222302) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 9150593984532266614870) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 140750776959046) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499043) (lf 139650460008506) (lf 99517413499043) (lf 99517413499043)) (node (lf 1135011022429913260) (lf 8855446054063609479208) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134706081079461) (lf 1802419) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358904033) (lf 936845490925207594) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 79791760605869319544422404) (lf 3522875) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538124898341) (lf 963862685005709340) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013001) (lf 9150485876150976970798) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826572574767) (lf 8560181037701221892104) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429708439) (lf 3473785) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607913) (lf 1135024762163740700) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348809) (lf 9371909865326282195008) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389599349) (lf 96768029491236) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365609119) (lf 105564391079976) (lf 122608365609119) (lf 122608365609119)) (node (lf 67624059232299) (lf 6862963506918730334248) (lf 67624059232299) (lf 67624059232299)) (node (lf 17114587351) (lf 9298194966416557129828) (lf 17114587351) (lf 17114587351)) (node (lf 139104664527069) (lf 1933532) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 1071955127135223822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195139) (lf 8560262136579375169606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 148437156880390) (lf 3260743) (lf 148437156880390) (lf 148437156880390)) (node (lf 1433647) (lf 1026915279751708700) (lf 1433647) (lf 1433647)) (node (lf 1958111) (lf 9372062977818008420398) (lf 1958111) (lf 1958111)) (node (lf 62129856913457) (lf 118756785979406) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715631349909) (lf 3309953) (lf 101715631349909) (lf 101715631349909)) (node (lf 93091568025198314593337380) (lf 1117024657037197340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297584173128) (lf 9371900862525073948744) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16443416757) (lf 14765342762) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756967207516225560) (lf 123156845821996) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9224227824150620029098) (lf 8264952085320225423400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345490593) (lf 12013600776) (lf 141302345490593) (lf 141302345490593)) (node (lf 140203773386943) (lf 936845489046159374) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 57727649128485) (lf 136354743648356) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728433) (lf 9150422824656682041388) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129454227529) (lf 135804451422256) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260687) (lf 1071978771869712478) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 89462576903014139050622984) (lf 138553901154406) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197630113) (lf 8855301941074556616748) (lf 141300197630113) (lf 141300197630113)) (node (lf 66528037642313) (lf 999907980940656710) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95668115988614) (lf 3391829) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026184060943) (lf 837765192095219740) (lf 61026184060943) (lf 61026184060943)) (node (lf 16174948553) (lf 9371810779537410097204) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 130851414065166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715631349897) (lf 105563317338136) (lf 101715631349897) (lf 101715631349897)) (node (lf 103915996881045) (lf 1144052852273938460) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 9371909869724328706120) (lf 123709622509769) (lf 123709622509769)) (node (lf 2040055) (lf 140748897910826) (lf 2040055) (lf 2040055))) (node (node (lf 123708011454617) (lf 138550008840236) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026805) (lf 7822257249148155150376) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890896033) (lf 846775145363636232) (lf 123709890896033) (lf 123709890896033)) (node (lf 9408965512754617893054) (lf 1062939681945321492) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3178789) (lf 172037) (lf 172037)) (node (lf 128105521225897) (lf 7822320290746845429784) (lf 128105521225897) (lf 128105521225897)) (node (lf 1468229559387742214) (lf 8855446056262632734764) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136905372803301) (lf 78074452492296) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 1035930175722176540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 8486403096093294919738) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419117745) (lf 140747421515796) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1270046982634954770) (lf 13422362652) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1466519) (lf 8855211861385427648542) (lf 1466519) (lf 1466519)) (node (lf 9150593986187843240136) (lf 9372062992111659581512) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 9445854497302812229816) (lf 127555966140476) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (node (lf 68723570810925) (lf 7896161319033439420456) (lf 68723570810925) (lf 68723570810925)) (node (lf 126459139874978) (lf 12013928496) (lf 126459139874978) (lf 126459139874978)) (node (lf 70926889525313) (lf 936838893184253984) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10134610055) (lf 3211569) (lf 10134610055) (lf 10134610055)) (node (lf 102816082665643) (lf 1008893184392282140) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047159881) (lf 9150422825756193669166) (lf 7047159881) (lf 7047159881)) (node (lf 139104396091621) (lf 140746616209416) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087049461892) (lf 3342703) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11216124826914795126824) (lf 1135017065582231580) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311441748119) (lf 9371981919621785370682) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 103364830920736) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165847) (lf 116558836432926) (lf 52229017165847) (lf 52229017165847)) (node (lf 12416622745) (lf 8412724190796216795166) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145255452758) (lf 9372062999808240975958) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1711438235534573628) (lf 1933520) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 125906229469349) (lf 138551351017536) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341791) (lf 8855464068462118993960) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611172) (lf 16577790056) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304224686273) (lf 1153035865225691178) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 110511187370117) (lf 3408193) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 1116985074618007580) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044949476249747592) (lf 8486511175887282241582) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13503584177088541540398) (lf 1153035862943989768) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 18143619751945) (lf 3391869) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080969475564880040) (lf 1117015860944044060) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 66526426882073) (lf 9150666030031676768320) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389566549) (lf 14765293604) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191075032088930599054) (lf 126455112319016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94905178124558541550665754) (lf 8486276985408123666472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690018337) (lf 9372063007504822370404) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445872513899808129212) (lf 130856782774366) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745435815) (lf 139652204838996) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 9150368781461153497132) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129454243941) (lf 129754385874976) (lf 62129454243941) (lf 62129454243941)) (node (lf 3416479) (lf 1044953874765250648) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3227927) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 139654083887216) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595480224) (lf 9150485875051465343020) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108807751488355205487820872) (lf 140754065948800) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5570207763) (lf 3490135) (lf 5570207763) (lf 5570207763)) (node (lf 97318524510375) (lf 1116988373152940060) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 8855337974269622157364) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 90169885884436) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6789122479188201341064) (lf 126454038577176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002857885867424759956) (lf 7379454321087469649950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441666201) (lf 9150593976835685220424) (lf 119311441666201) (lf 119311441666201)) (node (lf 2039929) (lf 118759067680816) (lf 2039929) (lf 2039929))) (node (node (lf 123158188531870) (lf 105564793733166) (lf 123158188531870) (lf 123158188531870)) (node (lf 33539064504365) (lf 7379562412976084877352) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345441441) (lf 12013649934) (lf 141302345441441) (lf 141302345441441)) (node (lf 70927023841377) (lf 120960238911508) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 7896161310237346398232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023060679) (lf 9150620983040286703660) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 90169080578056) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840614172431630340) (lf 3408231) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 1144016568389681180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206549) (lf 8855392020763685584954) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445818464107209818288) (lf 108861986488346) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10604470418) (lf 15301640220) (lf 10604470418) (lf 10604470418)) (node (lf 1368215) (lf 8486285987109820284958) (lf 1368215) (lf 1368215)) (node (lf 9150593986187708924056) (lf 8855473099850629562452) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523849851) (lf 13960265798) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528894308389) (lf 116560715481146) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187765) (lf 9150539916047970631720) (lf 106115557187765) (lf 106115557187765)) (node (lf 7852564517) (lf 16577511494) (lf 7852564517) (lf 7852564517)) (node (lf 70926084087873) (lf 1153035864554602528) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 13356032135) (lf 13356032135)) (node (lf 95669055742114) (lf 1134993975837704220) (lf 95669055742114) (lf 95669055742114)) (node (lf 119311039013063) (lf 7822284274044454305838) (lf 119311039013063) (lf 119311039013063)) (node (lf 131957302001836) (lf 936838891573641224) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 10268893331) (lf 3391859) (lf 10268893331) (lf 10268893331)) (node (lf 97318524526761) (lf 1035944469373550620) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076770979996205891734) (lf 9372062984415078187066) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056403) (lf 14765260832) (lf 2056403) (lf 2056403))) (node (node (lf 88521357615255) (lf 136350046027806) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711688377) (lf 8855473070163815612446) (lf 16711688377) (lf 16711688377)) (node (lf 1576329145188270110) (lf 8855473106447699329120) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 141304224768221) (lf 122060286967896) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125906229436549) (lf 123158724870216) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 9298194933431208296488) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 16577839214) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141303419248833) (lf 999920075367235632) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 900803497552822404) (lf 3227973) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 810742494416699420) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712327) (lf 9150611976940543574062) (lf 1712327) (lf 1712327)) (node (lf 140203907735727) (lf 84671925010446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954929301) (lf 3539325) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482931) (lf 1080989262411497500) (lf 1482931) (lf 1482931)) (node (lf 66526426865737) (lf 9372062987713613070400) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114389) (lf 130852890460196) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 139649252048936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528627387) (lf 7379481348182792060968) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025212121) (lf 9372026979807314968678) (lf 123710025212121) (lf 123710025212121)) (node (lf 70927023726687) (lf 140753058660456) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503515811) (lf 125359358771296) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421857) (lf 7084360466799689891884) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642343) (lf 135803646017572) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 1153049061915361384) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 810731499300290584) (lf 128104447402121) (lf 128104447402121)) (node (lf 6778691657) (lf 8486457131592242069548) (lf 6778691657) (lf 6778691657)) (node (lf 132506789404901) (lf 1112516666208354398) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403111059) (lf 3162463) (lf 10403111059) (lf 10403111059)) (node (lf 97318524477583) (lf 864790088797028380) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 9150593965840568942644) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 108861583835156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576584) (lf 139648178307096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93696104730989123072213014) (lf 9150341752166807830558) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709622493337) (lf 9150611991234194735176) (lf 123709622493337) (lf 123709622493337)) (node (lf 113643749955258445950812216) (lf 15839133744) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2885984291) (lf 126455514972206) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860077) (lf 7822320299542938452008) (lf 68723570860077) (lf 68723570860077)) (node (lf 9445746397715736690848) (lf 12013748250) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 70927023808577) (lf 936845489851465754) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 4764803079) (lf 4764803079)) (node (lf 8560118009301034107016) (lf 9150548914451132366872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1035945575462789254) (lf 9372026947921477763116) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789159081) (lf 108860778528776) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136283283) (lf 3309929) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622121) (lf 1135012667535654940) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364884) (lf 8265105217603160948794) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 958563) (lf 122056126218266) (lf 958563) (lf 958563))) (node (node (lf 18143888236565) (lf 16912449564) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 9371756724247253647390) (lf 1515577) (lf 1515577)) (node (lf 16913268957) (lf 9298276022413756923988) (lf 16913268957) (lf 16913268957)) (node (lf 16980598971) (lf 127556637229126) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414894044026257412) (lf 131953878499386) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138605) (lf 8486466136592473571368) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497681061) (lf 2023632) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304359002337) (lf 990895283120865316) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9740061028098481635332) (lf 3359035) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 837761893560287260) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 8412616113201252728878) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 990895281241817096) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 3408249) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 1008923970718318620) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348821) (lf 8855337980866691924032) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 130852622024736) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 95668786282536) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 9298239963929923944478) (lf 1531963) (lf 1531963)) (node (lf 17114603743) (lf 9372063005305799114848) (lf 17114603743) (lf 17114603743)) (node (lf 141304224653533) (lf 140751984918616) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526037914533249156) (lf 136352864600136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 9372026945722454507560) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 806241099852414990) (lf 128108608413863) (lf 128108608413863)) (node (lf 9482770504547611443392) (lf 972891882009591878) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 900812294652502148) (lf 3162439) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 846773498580123812) (lf 954857684640038940) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1827015) (lf 9150666020136072118318) (lf 1827015) (lf 1827015)) (node (lf 1144046262788341934) (lf 96766553096206) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 119307817394327) (lf 3441023) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 1080990361923141660) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 8855392028460266979400) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549813) (lf 108863060230186) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756950164884652056) (lf 109962706092076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 105015911211163) (lf 9150368779262130241576) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179345) (lf 9372063014101892137072) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304358985967) (lf 6272586617472006963214) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8486285992611741450374) (lf 139653010145376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744801) (lf 7822257251347178405932) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500754985) (lf 999897534976213034) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162383) (lf 1153042465382465624) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1409359877) (lf 3178785) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 6641584554839210524696) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630687899719) (lf 9371900847131911159852) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 1071984266676387944) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 15944596496403) (lf 3293535) (lf 15944596496403) (lf 15944596496403)) (node (lf 96218744414351) (lf 900822184887795740) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385237) (lf 9372026952319524274228) (lf 5973385237) (lf 5973385237)) (node (lf 132507057660081) (lf 122055723565076) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437673631771) (lf 11677319196) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 7379472335485979164702) (lf 1515671) (lf 1515671)) (node (lf 136904298930377) (lf 9150666034429723279432) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956185305) (lf 13960183868) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15235063971) (lf 139649654702126) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311925) (lf 8855337967672552390696) (lf 68723839311925) (lf 68723839311925)) (node (lf 1594330349893869602) (lf 12013830180) (lf 1594330349893869602) (lf 1594330349893869602)) (node (lf 70926889590897) (lf 9445705827929788448794) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 9597689991) (lf 9597689991)) (node (lf 1342097980676988962) (lf 774706000279355420) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 4899528713) (lf 8855247898978539700270) (lf 4899528713) (lf 4899528713)) (node (lf 8855486620552901755048) (lf 122054918258696) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 3244399) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62125695672361) (lf 1026930672914726940) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 9298185936127558189114) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 140747824168986) (lf 2007267) (lf 2007267))) (node (node (lf 10478020867438799962132) (lf 95668115193886) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120639529) (lf 9150485867354883948574) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 9371954913417183887446) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889607229) (lf 14497218648) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 125906229436579) (lf 109964048269376) (lf 125906229436579) (lf 125906229436579)) (node (lf 1135012671898681516) (lf 9150593959243499175976) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1099008067021611234) (lf 2023644) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304358904001) (lf 990888686453653546) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 92919001325703) (lf 3195197) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350181) (lf 1008898681950502940) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 9371846805035894243374) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438291503) (lf 972891877848842248) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642887) (lf 3506553) (lf 14429642887) (lf 14429642887)) (node (lf 864788446912544936) (lf 1144031961552699420) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 66526963769431) (lf 8855446067257749012544) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131109) (lf 103365099356196) (lf 8121131109) (lf 8121131109))) (node (node (lf 87421577519247) (lf 109962437656616) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576050203) (lf 7379472340983537303592) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587295) (lf 9371981942711529554020) (lf 17114587295) (lf 17114587295)) (node (lf 139104664395965) (lf 15973711982) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3154452519) (lf 123159530176596) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 7084333445201925619756) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 1153019920428040206) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227907) (lf 999920076843630662) (lf 3227907) (lf 3227907)))) (node (node (node (lf 148437157003279) (lf 3293511) (lf 148437157003279) (lf 148437157003279)) (node (lf 26941189349391) (lf 1080958476085461020) (lf 26941189349391) (lf 26941189349391)) (node (lf 1826959) (lf 9372080992216517935150) (lf 1826959) (lf 1826959)) (node (lf 70926084202545) (lf 14765113358) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 119307817394325) (lf 10200776728) (lf 119307817394325) (lf 119307817394325)) (node (lf 93091568025198314593337364) (lf 1135039055815114780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103971162662587912732344344) (lf 8265105225299742343240) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 991351) (lf 122057199960106) (lf 991351) (lf 991351))) (node (node (lf 10625756967207516209176) (lf 125355869110316) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9224227824150620029082) (lf 8412526037910170271784) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890961617) (lf 16577003528) (lf 123709890961617) (lf 123709890961617)) (node (lf 9445881521099734106334) (lf 990900779202691086) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31338833158153) (lf 138553766936676) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728417) (lf 9297996777246626889772) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129454227497) (lf 1112511165563125808) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293455) (lf 1153043565162528862) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p32654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178e38585e28bb71c2c2ed50058e1640122eec70b0bb9178638585e0834b0bcc0d250038e1a400a265c70d0995134e38684d2899b1c3426644d18e1a1342867c6cb219d18be1358bb48b8f18bc2e348c18a96230444ec8c31139092600c8249026544be1318bb4a25b1c4430a512b866a03f418280bea10f074437d9086a2531dbc6bb5127805a067400d48c591422312892c76f0cc9445e07d9116a247100488e5121805e075288fc7ed0ff2016403d80e30282062a88ec04100860cd288bd1170181446e2e5860ea233007c0758058a22f005403647f590ca1fd2884c10900ef08a403ac075001e01da813c0372211076e18b86b9204e214a0e9c1db0026074a88ac15f0669444e230806ea22308ac19a50eba1d63b2a887c83d1031215618b886910a9413e38f852e9027238c409463b8a5e1914827863aa21b191432185a10bc5442e016822303b54426076844300b14036178900ca20f014400d510582a243425e0cbd917821e545ee510385460cd2880c03f21ff00ac03650f587a243d40b6437f85e20f5c1bf50fd81da016287dcecf02723ad287cc9c913821e544e250f785e20dfa87ac31f0811133e38684ce82eb20940ba50f387c60b22878c19d04a522c646d88b0919f233c35c50ef802e0752876c01703a143963e78a7e902320448728178a1d704e4758480591c62012874c32b0811417e068905e900f234c40350e782ea2044872c8e1103d438e347871f0fa143861f1817aa1bf068c12a50dd805a041c10f8076a1b71cdc1be50d9833a074242fc8e310bd435e1a68408a1ab03ec037486191862182412c8c3104920d641a88e11089434e37a8762a1a3024c09750cf864a1b542ee50cd85ee075a40bc8c3102d432e38f868f0fb143261fb84050669431e17a82f30035212e450884a9fdb3fb42b28fe8a18b055c0ad8334a1870364266507d8e120f6483e47838e121e0a860c093003542fe39787010f1a19743b850bd80f601643fbc7f711c21faa85dc31f063605ba85cc5750a6d42de1e9840aa11f016c3f7c8d30fdd1cae383872a91e3423c478502d8e0e40b285ac355205942ce37786358c6a42aa858c3d30f7e10421b3c2ed023e0d9a857c2ed06cd42b618f831b02c9219e47988f087d7219c1f550ab8e0e0d4c39250a9829a048a853c32b082121b6471886ca14b21ec46987faa147040c037485791e6215a3f3c48f0fcd4286195810e861b1bcc1a582ef0772071c186509f8b661b6283dc70706a641ea84ec7070c5e1c9284dc70720f54266084818ca12f129436c484d8de62132445c6ff0dc2404438c908f1115425609d8eb485ff0bac17f50938e121cd43bf488791d2221a848c2ef07720d0c37b830ea11f23cc46a508b867e1bfc8454833919620ca46cc8db11b106ae1cd81aaa11b08ec7df4fb7835a3eda189c2ef0625422e1068719211320cc46588dca10f0bbc1a1830e909b191c3b141ab867e1bfc17586e303561c6417e816b909a235a0b3c167065605aa842c6f70ec9420e2bf8534a10316842df48cd8e0e1bc41a487248fd31fa446686b88fcf1f9c44384a2a0ff16842ef441f8bf2107c72e486790ce2136474884ca0fb1ce43c148518fd2214418b48ad91e622b283dc6eb0e49232646588c8a0f31b4419a50778df60c4283ac70907ba1e0c3c286d105320cd22e8c7050cb6107c2e8507385e21c2439c86d8a0e30bbc186431185de0c42837c3c504761cc41b2c2ed06c941b6479888a85571cd43c042a985520ca4155506b8b0603fc0c94bb5833a093a5cac19b03ed202646188089467124c25a476b85e20df4362833486170bbc18547678ed61af43b3438185e21cdc1c045c78e0e1bb4519437b85e20dea2e0c7071769104e38581ef0b4a177208cc5c10d7e171a088c119063e0442207c4130636103a5c9cb9517221e545c950698eae1f6429983530dde1ca2833cce31aaa1eac6ab506599ce35d43c88d76a0c71f041e98782a0c30d4411a505f869a060408b440388060fd419a48b790e618443f1c7e3116d21be469886ea0bb0d2c11a905b8652102a5dfc34f0e5528865df870714422ee45df50598e0e0d4c39544b9a0b20cac3c244b389661b0425c50598e121334367877e846f07ac2f0423184620c7411b4a3386a61ca2518ca31146628dc26b8a38a0af02f425a4bb986aa1caa5dac3550e512ea65d38bb9177e135c5d74ba7974e2ed426c8ba8974f137c2758ba69463415451a84d91461415626f84eb145d414e0f985a10bb941463768722a09f0d448075031888a40c2826c8e11069412e0a19049807201ea823c0210406016a41ec7e31079411607d80bea08721cc417c8a1105d41062398475055d40fe80a823e906f238c41b503d806a01f281dc03920730a1c03e503780fa405680a8836a06b1a5c3275033805207ec21f9031806e016a817c281047d40b63758726a05700a40fe85ad036940a61148070a04f23a4467487791c221da812c21b00e1408e01c807ca043088c038501f84e2193a80ec8e10fed406e07a8334a033238440850179026405647187f89057234c41550138dce1d12452c8a71149404624784c0a01f1c2c0f58334a01b0f6439c837ea01707cc2f15009a01235ac2ff8bcca013179c2f68bd2a00f179c2f58d1ea00b07ac2ee500381aa1332800c227042a0cd2389c6ff0e25) (ReplayFast.packedGroup 6 0xdc21152618dbe1c4a92fc43f1cbd49760f985dca0c70cbc2ef45538aa6418c3679002a4b7006c86381ed066949661e58770a4af0a0412052558e6642ba929c3cd21ed49463978770a49f1bdc39b90f707020c6c1ea862f20e149362758716a497492c5d08b9d0bd22e6a925d24b0c0617dc689524b9a3617b468b52498e6a1e0a89cc0392271491e2e59242a48b16a430852438c221f8c43f52418e6e094a91fc3df0f0d48f62c09228a40f481c868523b8a7248e61eb8868a46f1d5c3ec523584fa408a8d8c01f236103de08580f7066944ee89d87eaa467055486852318e0e18f2917c27105d1466e3ab919aa19b4334057522d832e1f72915c40705d148a63ab8532a44f065c0da5225a03a2112911c14900fd488600a807282c7058c86852158df6485290fc00900b5444e0819112a04f110c813521d88ae01ba90dc46100e94866197816ca42f20048e45215839a41c2909c28700fd4846005823ea41f0cf438a520d8516408a905c7f91026048a904c08d004e471c401901902451ce604691dc87b31ce41ec8780a40f0f5c0995205851640de81b9056a40705044695201910621f28ffc28b207d47f601b801f088a23f48a091b0a3f7198c8fcc8c50ffd47de04483570265340e25e8d02a3eb214c40a51f38ade14ca8f8c335020244028f7c0dd09a1444610b9110a3db043407c8334a2d30a4c8b451eb868e0c3a8f4c19d04d607528f3c10308c5479601f88e2a2070a7c88151e3805a00fc81251e1892e133a893c0930265409e8138037097a449a8efc1bf003547760a28122a22b058488a51db8126434429c888d8266058443444c1891e13042518887111947661ec873906f944e689c8122a3af040488e4105802e075a079c10501e60cd28ead01500fd43f622490fca3a705242b38177a39205dc8e8c8250ff9473e3f5901d2391471e24f91c6a39b013c19a51cb811a02aa8e4c14900f5471e07480aaa38b024c01591c3895a040c06044c3898612628e0c19d04c607528dfc28b00fd46f63ae84af0a7146ee0d185a6a37345ec36c51b7840640c28dac0ed236700d402c51b181ce01628d7c1e7054d46b6127825303ce0d861ea82ac86bf09fc03e41db86be0d840ed51ab900e20528d4c7572059469e37883490e4d21d60168874a34b12f421051a3897a46862e58d00a33f0a3c127519d829a01fa1bfc73706fd466e2c485368843172c21051298e2244a28ccc0bf0182465e37e9070a32b1bec189519382aa04ba8c8c1a30b85463e0e881d50b7a0c3a8c6c141025d462e34e91898eae194217bc2f7015d461e25e8422a0af065c82b51858c02299a8c1c37902654606884917f8fee015a8bec19f0baa169a8bdc095093145e600c81d4a243448418740c9a14a408a061c0c90022030a8bbc267049d45c62de85b722e145d63a886d8915f22bc44985b0a2e716e42d991718a6e14d43a89096a2df09c48ab516d829a01ea8b5c83d101545a613382290d320b8a8b3c00908494596455806ca2c71d5c32651618e3e163c3ec515f8fb21f5c39a8786a2bb0f6439c8786a13f16e484f515b8b4217728acc27f2045455e346864ea2ab1a642e151538d0e193a8a8c2930c5d08f611e87dca037041c80d514f90ee21aa8a6c699229716ec327514987aa43da8a3c549228b227443e514383461b628a0c8770fd521d6111806c8fcb1f9443a513f866a44f606b80db003544ee80e807aa273205c3fe807aa26f0234091513582a604cc1be88690d9e44ce35e91318a6e14e42c184b4a07f40fc040512b832e08fa893c7eb10ee108a891d11d00d9442601a903891a3067c46850ff8b1e14b286dc6cf099d430e11482e6a0af0a2c11f50558336006a808c02f2255401e218801a824f023409348fd8b961092479c42511d3198c473c8c510fd238e016821b00d923861f9912291b703ec87f48d3806a01ea468c5b5119f174c2d348cb81260302461c22300e522ee00c80be9157084c112833491530114893488b89b2222a2e8c5f10ba1229e230910891131bf482b44b98e1212e2381c4f920a9173e38185ce86d30bb41b4436385da0d8a260c70509811dce38290108e2f1bfc38b471b8dfe1c6a38ac6ff0e291c6637f87188e031c043b947758e021dd23b8c7010ee10bf62f4900685d70bac17e486985e2436a42ec86910b92076434881c90cb236c44447e590ca1f9241fc865107d2036432880c90032194400449191c612423eec8e30fb920a64718828911f229c447481b914e206a420c8cb1081228647488ce912f23a4473489391d222aa42cc8e910b1210e47988428b3f22842cf4891914223f2431c8a110c5220e4618892819b234c06647df91a61f7a43dc8d31121214e469887a8fb723843ed480f91c222ea3f0c8e1112d1ae646886b88b3f22a42cf44919106124218bc853062d033640780cc801b1f8400647dd8fba00323f2c7e500191f7e3ef800c8fb71f6c00650b58e0e42d285fc3cb217d427624b90c285571c24155435386a6427283fc70b20fd418e384906297731c1c5dc50518e0e41425dfc707177d414e3859052846f1c2c11b477f8e121dfa1c1c2f107051e1e38487868f031c243c0437d85e20df2394c7070e511c9638387248e471c1c39147858e121e1204dc2f501351c9e3838726861f0bbc18745df8e16177a805c70b2015)) (q (ReplayFast.packedGroup 6 0xd1c06946ed8e1a42721a9c6ed06a54ede50989c90f4628529dac3fb05d1448689081d2a76710f447e53b1808a114c81253af851605248ea53ad830604ba9d5c3cf05594ea613e862ea74f088c03a53a586e2499409653a38fc2152a9d0c58d09194e7e37d85bea6a700b49a9539d82a60fcc0c7539b8b42187480253998aea14d2971c02f25c502be07180aea72f1a6c328400d901200329cac7610a710dae1b58250a727159c25e8548a1ab00ac86a539181f6238a812c02d2049444e015803f22254e3e0168223033a16ec0ea538d8e4e1afc376938b8bc618fa8e1c10323854e260ad9110a70f042423151178056445a9c2c8d910b54e0e2e5828b18b14e064158838a23f00d488f537f816a006a3f4c03523911d163f488e50e89473e01a91cf21f9242e24f890a8e7304dc39c4a23814e288a8e5c13723954df63778722a6f710fc93753798d4a12329bbc49309954dd60cb91fe82ef05240bb520f83024ada371c47708fa176a0b5c6e302d6483a9b9c093025941560279054a6e303542828112a6df1e1483e83d307754db614a912ea6d71cc43a15369a1f63c8a9b3c5410ee54d9637e80bd23d54d8e36f860326c30cfc38a535f867e182438d535da0da23929adc6dd0c121c52371c6e305d54d661a193578dee41c29aac7c5069e40b29a9c21b03a94d461ee87848e031cbc380534f89b215229a6c5bb0c9909068268240a6971a8c10e82e8a6931d149a3c89711ad47568ea9056a68b15d40c653438eb614da9a0c7330e014cfe346913aa67b0d1437d81c706214cde3789336a6770f44206533986920c3a99bc3490e514cd61a486f120e14cce36685bea6631a74997c7590ca142de3b086508f770d3c3dd90b6a65b113c246532b8056044a994c4ad0a51428e01590a2a64f07cc1565325a07600e485288fca6472ee482c8074a64320044515017829a42a480b9290a38700ac91091c2a63f01fc91282c8a63b00b4180821f03a143ce12f90f2a63701bc31b806ca633065c817475f8ebe1b6298bd00d0ac14c560cb8242a62744241439311a44a0b1a987c76f25f523a62e5828111d14c36197822ca26f04dc89b530b8bd225aa984c34706154bee97d807ca60f0114038530586b6090a981c03911f94c061eb8334a5ff040c03a52fd8a462ee2877c00f21dd4bee3ff88c50cc94be643f88c50cc146de01091b691d323a496952f78ede2d3297ac60d12cd4bce01691c0a5e3198c41fc83f118d4bbe4eb848b13e54bb62d085daa5d7450402e5031806e1114818914111f94ba601f82250426431404352e787f6064a0a7c097029e04ba972c34506154b8e18381d0a5c308440cd81d0a5bf086c17452d584ea4b5296ec5bd0b6e1b6296dc46d08de11a296cc347017a045296bc1491fcd485e1b88250a1e309ac8785147a4e200e490b88808847110c01b84bd228e108a96ac19d06e2094a969c03708494b460ce824ca59f0b5c966c0f703214b2e2dd8654a593026424c51cd8ae648a23b9c0cb0ee543fe38f90fe809b01348e652c788de11c426952c58ede19825fac35b17e94b0e23e85e2a58300dc21f8058a57f006400980c4a57b082495dd0890e31128e24784a2942f0be450b52b98196130295bc34d08194ad606a84cea5670cac18d8116a56311dc2cb52af806e461a449c89311ad4ab60d681af075924ae49a892909b224aa955c00f020942861a690a108194aa649a84eb12594a9e099812f07ae0df2952c01903ad4a8e082806c91ff23fc49080a512514a8604690a8a53f0534469529d924e24a420b892ea537273c4ef841713dd4a663b0875f0b7d4a5e29190b4a52b156c949c3df0f094a260f580709903133c23b84cc94e71354266870294df0e841d2839519010e761ce838b14de0e1c539438b873a0e2c1c88beea4f74a245d085ef173944ee13886509fcf00d489d805a97db303460485fb181d2ce60a6835b16710e765388bed073a2fd27ebd27b1e1534f621f8fd69a1f39942248fe69a0b032c44544e781a205ba069c0bd09cd033e06980cf003528e688e801a946f259430489fa854b0a841528334946b1d6c29d4a2d8b7e09ac2e14a2b83fa0be40dc4a298d12194227dc035007238da27bc0d90035139e37e831089cb25f44bd84df1309138639792510e8a225c47a44dd89ba13942708a2b09be28b2270c4e709c2343a272c4dd19fe28a427c8d0489bb13742728a3509ea28da272c4fb09ee34f226ec4dd09c6139451c529180720202947c44b087a396293ec95f2512275268fd27d1a3d483e371920ea51b17dc57b4cc18bee3302945c85711c94a2630485f31a354a1e2f886070c162f32942c43d1e5d4a0e01a805aa50300bc05f527f80a2431a694c08d1a5134b6046813b1a5134ae1649225204534a68ce8a31a02e42a2381ca310e0634a427084db1a5934a669584ed1a791c0e279870309ce34a293ed27d24fe182c2fe8bc8a4ff49f45e986051ac149f6303860d0c022f1a68fd27d24fe34543018d1ea4ff17fc3048d16a4fb2e7c5d085fb173549ee78984bd1e1d49e601c8424a4ef036c068806ea4eb12f427f5239826648e409752738ede152a938c4bd24df00e4211526da0364592935c58f07fe064a07ec0fd0802064a934c0fb00560fcc1fd8401233244740489164a26b44d409752678266499600c8252a4c7) (ReplayFast.packedGroup 6 0x9cc9da5305832e4c121ebd12721a20f5c9f1d3e127c621a43264d3f8aca1dbc69f52698b92190a279c9d709e62422470c0fb11c249a2a73c3cd05cd4e3624694cf0b0a11cc9c6910ca9cb068412a54e38d3e4f82a70c4ad2105537e2d493e0a9bb0a441b554db8e9a1b62a6cc6990c9d2ef60a6927297232ef45e1879b1721535e3b78546a9ab1d843294a3984c6086c01694cb25e606740e893fd0df616fc36386cd2292093c04982911471475e015807123ae01d297fd4cb05c60ba41e78403256d0a7623092fe85330a6414e54d388ba4092a68c3ed2239533e38587070c8552262309488a99b0ff417451e788f6479aa65c2ef05e60742a64c6a729014c1e2299306a98f09f403f429d853a0cd2a62c29304c60b8a32dd0230cb649e2a61c0990db1530681687270dde14e2a5fc3f905cd520e22d9482a97b116ca5dc577091948ee868923b224d52e62b1848ca8b70bbca2d54b78fea46caa18c6a3286152d63519488a9671db487c87970f3a27ca9c3c44b1ccd4af6036938700e13f7617882f304a93f6e32c8c5e9cd30cfc95e4e5d9cba111c21e8fda9cbb3fcc21d8fe09cb73f7472e8447087a396a72ecfdd1cd210ec72e4fdd8896112421f8fdca963005c009806ea95f1bec8f554ad81ee064aa55c045086d17562ea91baa5e7086c97954a98b06042497348e191c2238aa53c5870a6d42f601a90bca94b006400980c6a3f347e4892544581fe12b4a229472a947098c129457b8af61232a50c45b2741527e07d8076a93b161c29a5011829e00bc86880932021526e38387090fad52660c980d1031d525e3539492a92b1bbc28e85c0a9271644246549188be1232a47c7fb10a649c2a46c459260d522e07d8192a9131c7c32254878c8a190c2d085c4a90b07c492d50978956425aa41c6a12903162c24653f98e3e1a84322504f8b16413a2cfc30727f106660cc859ea8ff18c4236547d8ace5052866c00b032a4332a3dc357224d51e601f9020a8ef11848105435812250d2a3ac5810a5d51ce2c19471895a14eaa37c141010d51b607f85830a76063494b80c2a8d70244269546981fe12b40605467840a40c2a32c19f0035518e2b483e902f937b66f68def222151860f985e0a8bf040ca03545d820612b4297545b86860cd2810c02d20415166390852c9a1f343c223844b1cbd507e1ad9256875b023409d82f902460eb440a80e3283d515e008944ea8ab1c34384856090c7070406143ad827602340c5819302820f840918819102a218c40383ad01621cf424d853aa8a7172c30854518f720aaaa27c151025d51369b2830f0dee14eaa25c02d020e4f3aa24c3cf0815511e383852ca88b4d5c06154438122006a7d7c3e51f5d51060a090d0a1cf051487387389f1b03b40738f8ca87f124c26751cb893e472aa1ec7cf081d50ee074817ea873270c507943387a61e12253c4a72865501e2569406a86f04e41ad93d8a86b024c0b45433812a130aa18c71f0c7950be881824ea43f487c0d845a7833e169aa16c35b024950ae1f188ae84830a041205429895a160429a542787d21dbc3d848af8502096c164459d8b3a22bc2e7528182024a02461c02d08c2230aa12c14524110cae195832f054d508e04b801aa843148428d8532a83f201c054541d8b964fdaa0dc2ef05e61b0c36a85bf03ad506601580f10122030225fc1010606030a072c21f04220cd2066c08b0076039425f80cca82f12bc36c5415897a1522a09c0d10669504627f84bd1dfd4a061829280a8170674a05540f8036024488140e181e20244070540d88fe006c12a8087251f035c947540b84d24b8a92fc14524bd090612d8240a8130d5c09453fd805a087c9fe5407860e030a92fc13921c134f669e925f1cb150161408664a807002c058511583364452a00c0d1012e04ba9ffc3e90ad205ea0bfc13d02fd4ff618281d0a21f096c09c835b24ae443c9ec4549828a1522120c3e306b60b241208844a7f7216418b53f981264a029fbc2810cc54a3e1eb812b02d13f669478fd9087e3992942d2851e894fd61f3817aa7e700fc01690c6a7e30f4417251df839e477a9f7c1d321220ba28bcc01122f14fb64fc89fb0bde27f29f5c3fb077d4fa60a88130a2670544882812f0262005404c93e706fa21a489953e78536056c04353e581f644029f1c2730ec219529f0c2670c9d479e01f802b2202479c03853df84e642da9eec10323c92236049888d21a14b2e34c92caa7b700dc9d953d9828a04929ebc29304a140a601f802b20514f5617782f107794f4e17a82f102654f4606b80d125014f3e10f806ca79b024c0178307018d4f2e01f90d4a293094c8a4824ea023054c82a9010a7931d841dd43018602074a9e3c6fb20e14f1635e86cd0b854f0e38680dd066948c63859230a783094c8789190a77f1d8485c53bd8b964eee33d876f1add4ee60789100a71f19ec3b78a0ea6df03440894a2b804a28aa8ead09326dd29be14591d4871729bc1c551c7804e471a87ec02321f9482609b9208a6b7117c814416b867a05aa943c79f26b534f62248d3ca4bf10ec92f527ba50e49ea926c6e124991746138914c83c7078c2e8536784d64e3a1b5c26d06d5483e1e8920ea6b3135c9b352e1805a4b829a0c3c92681154e2858552a49f0ed492752558792495294bc3b926b142763e1929681a7))) (q (q (ReplayFast.packedGroup 6 0xf40d38243114e11ec01f92bd002604249f3847f09022edc18e829703ee54b42ed92ed0f0a1afc1888f411e8a3a647a18f4b295216b43b78f1f198f0be464d4bb7807a090c453847b007e4af400880131302513c08493e708fe12042f08f411e8a3be47978f431d6252a42e5837b2a5a3c7c3c28f4b06b61dbc66343ad9b32365c19a424389023d2423d803f007a090c2318075176e0a5c043951d028205440c1825704e60eb25dbc47b007a090c23f846300ea03d42689285090217848804981852645da460cda51b460cd2121c03f007a4ed434c8243052e021c86182e3028205440c28257075b00a47a08e991e3e0eb475842439b6e00f49da91690052230474c8ef9036a3cfc78f8eb1032e127c17c813b06b60234058916b0485230601f93e702a2515c80d82f5025d12765db8d430c123512167c02d29950a6e77b825d1e3906d677c825d1e3d066640988990a9500f623a8199036a479c01e821b1dc500f60cc8475036a479c01f847f08f600f412b8481034e0b3c23a91e70426089401f802b218e510c14d93f1010d06d60cc8475007a095c114869923460b8a0ccc19908f612040da823708fe11d401e8257007e3d047a28f491e5e172c24e82cf8cf21a7416a946f059d12767a18f490ca21d5c7a59093277506d623a849d1e8206d4771449d8332120423d849d052e178414d829308ea11fc01e8f451e923cbc7a18ef90b96097478f94cd0f0a3d2c3b78a08893b11d423d819908fe00f412b803f0902021c17181410cf21a74167cf451d963d247978f431e96172c3b78569118219820ccc47508f600f412b848104521a64a6c953105c616cc14b900b03321a641148439299e01d4321849d2a2906669f7847503323d02066d0b70eae103201ec475007a00fc4c0911323ce084c066829b059d0336240803d005640a44c0911327ba040c8f381f9007e021c7a0814108fe12b4a9188cb019a099c8bb93d70032068c95f951f0ca503367a48f451d963b8c7a18ef91e9616b401481970ad203324c0c03d2052468c4c0502988f610e48149284a34700fc01590c7052e0a6c1678db71bd10b3e01590c70436089411482cf05aa510a4c0d1a313023d028d1c03f010e00f4015847b0902479c23192771e9211fc2688481046e44062318f451e7e3d0c8d18f2e930300fc043847f007a00ac23d822922d21a642e89101277254c49ef82e701c605a4a1a91db241e449c1eb801b09361d5c1ab85a9032a14dc2b18981083645960148ee2930321cc438883d1106090c77d94111ded00f623a803d1e8112766d991ec807b127401e843908f64a1434c93df2a2610e411480750d324f7c01f808705ce483c44ac581101b1d5c29b449d807a11ec79f82fb88763cba01ec4750079076e2d681da807b3d0401e81b5836a478c8f2851b0a4214d20dad3ef2a56478a01ec481007a0a4c23d916904ce45dc2098f451e923cbc2e58980819b12740da403d9dc63be40cb8db31b6e12047a48e99007a00fc23d847f1e5e3d0c0cc8f450b5a076c79f82fb010e0a5c14d80cd23da004404b916485f7009c6d98db709023d24765814102c2057c455880d1e3e0be40db882f093a21cc2b482fb083520363b08537272a54a428b8074893b209c41787e110e6152c20d876f05f7126c100d23d1e95076e013849f097a546c20d419988fe3d0c23d8f2f1dc63a6476582290d324f7c78f82f9027a066479f846100ea4c244d24199804e03a424f84bd0ace02cc27f880d11290336042812e807b3b8ca12847f08f612040148eb11e8a36c47658e991df23d246da8f2f1e8616b404681970b96051439c8819102a20bc41e819910de03343ef9227036e090c20d803d04020bec24e81daaa674c2403a55219e4e04e4769542588fe11ec01f82290d324f7ca98942508c2544c03a9521010d54c601f829b010e0f44173542588fe3cfc7588ecb1d3250947a14b6598562d942fb8c2caa5f52a4a224e23807e4f9c8f2802d2996406a710ce211c460cd2869d0d30a6a1b3c35e84b4aa5b101c2c78192a8af08a401f945700d947c62038589032537a69dc91f09bcf379c6f48334aa5711ec23155298ec214e42899518a887193c32886f30b861b1c2d194430669533613994ccaa4f1604a92c7570fa9548e256923caa4303440b452bf8b861bec37c92beaa3f493c05f551d807e021c0c082dea99b1a74a66551b90d621dc21055198ec214daa8bc7610a72145c29b551585d24d54328475f8aaa13323aac7550ebd41e63629078a1a714d48698536aa2708a434c94cf00ea120414b829b221a47b438f85230a3a1b5495b900b05d218fc3258532aa230d34089550f89520254060550d8ec251caa85c5e724f1542601a91b0a10f086c016819d210e4bca567ca5b159e17dc5695507894a126210cc219041e0cd2a82c91b0bda24c2a81c80f2249540634f94ed8afe53b2a7fc32f063a044a84ec69905c6536432885b3213a402c32153ef84e24fbaa7ec007230d53ee92d81f1066953e622d848c944f03ac24f8a2680ab06c4003805501514fbe34c821d0b764fbc96554f785c253ae18e94eaa9eb25dc16d89bea9e70dc493354f18afe1232a77c04508a64352a76c45d091949069209148a85b050ca1650b5a16a4d540c954eb86360aba8dcd1bd0a721d448dc54e986620aba9dac2290d32) (ReplayFast.packedGroup 6 0x4a260fa9288a0d3526c83441ffa7b6172c0ff55158046519a6aacc6926a23552994c57f26514abe22192aeaa2711049925209828648228d0c4412341541e1459016a9fb039c9eb50a388ae428a9bcc45126f153360229020a99711849d348358cfa20d2a3ac3e91e5951be0ce9240a26f44dc3fc417582ea1ff2a2bd0bd0282062c0c7834d0229513622f86a12925510e80581f30daa0cd2a1ac011002a01c2a12c017002601c2a08c49f1d39503e9f3906527e34f9ca074ced99da41949f393f099db1e4c3cd878d19d9503e3d38d7aa7cf1eac3cb93e6a7e31e4c3c58ce8a7cf1e8c6bc44cd864e1b5c26653dd89264b1a9eccf6b185b16b47764c2b985630242fa8c2ca6234c4403e4df984fe37e41af53d7829242f29eac443006e4abc8a0d14122314f262b4876f12964a4c4fb5393a30e45149c953b9a78e19327d6d06b24ee4a5ca394d57850e0b2265bd3c50c99325642582c8909f07bc2d285de90370674a0742ff85fe04fc40d884e8c4f1f2c313872495cb050425d85610a823eb254ec523234d035628780d5085e045c8f085df00c2019c0f7801a8c3f187c391872b0d7e0c742ee4a958c4e41421cecad7196e0e4464a438b96022bf43ca8ae487130e741c58a9d152a0e2454b4a9d87360e3c54e4ce1a7724f24670879b1aad4f263cc87af19dd4ee63d587a90f26338a7f6c02f060e07624efcfed13d227cc26c89dea62b1e2c4e352f9a96627da978c32f063a0452975c43d26494ba679387111e410416016810500e54b8e3998364a58b1d5c51452bf892e036404d495d92d2257415d8956a4ef03fc895c4ad0185405680a912aa08b00ac82252438f5605aa912c7610a7548461458df29bbb17bc304896685bf0abc16f40558012015241ad02f050220d41634d979b1e050c6cb4dd59bba0a041438dd4a3fb1e1c3e84df9a44a0b126eecddd04fe37e28f3c03506bd2306192832306320c9c460825b1b55442e13a85bb221526ae17982f104a5268e4d189ab0726271a641c39f071a320a8f2c82b0361468e0cb8297804a0a5a6cbc14105e20bd409a8d96a2d709c4167515185e60bc41338252859f086c1674a1f8ec24f5245dc521022522862908116911b03041a380c690bf024c1ba8132904f48440554631898a108a22ac4551e7d183e765808b811647921d5c23725da104c0ea435d8b964f6c33d81ff8ede4be2066c8bb25c5022e04580cd1e8e454477c40cd819a18c40458f41060e09bc011843f1e8e1d8496583bf07fa3d147a585cb27b619ec9ef835d10fe0b742d487e30756183c3888f3e819b3d040ff80cd0c6107fe78f8827047218c40ff8eb121d60d6c0478f4727b2205442993db229a3d12413c6311e8e09c4066c0cd1dc506d60cb81b48c6300f47658e391d3218c48fe8f44875700f471c8f4527b621fc462887910da11142e5841d0cae0eac2d492ed1e8e119c20d849b247a3d2c33d92c51a323d0c32391f2875700f471c8f45088a107432b84671e8e09c41ac81d3119a0d741d5924a8c63022c309c5d11e8d108e04c950688330d1ca2642898d3a0a221d5c5e10bb6104c18e86bf22410d7613894d486b31a748b143378132130a045cee31b6e022a18bc27d0c620b8a144c7570ca906660a281990e7106de25e92af0ede21f444e8546836b02341ad87df10724c52045cf41011647940668f4702c24f7c33c8f45087e16b42e5820324864f6a066cf471d9610fc014841d007a03342338f450b5a172c10193db234621fc07180ed0fc63cfc3088613095a19ec38794751e95033678f80cd1df206d40db81ff911a43440b1923b028214dc7a184ad0ac6108c79f41b79d6243ac1ad93151076205c9ec808f88fe3d0a045cf4123ca3d1c045808f1d95058634c93de811f00a474c80e723464f7c34c8f4481173b2c78f8037087e00a41d5819704ba3a646d88db51b66039c09e82f923463d14047808d1d6205840db8827105a413443b8809262a44ac96980b306ae0d641ae82890b9a1284045416185f200a42d785ab083205848b580b282c30be412e931522560d5c1ac835d0512022a047c00d1a89022e01e8089011e022c09a88a102be058418b9001066e07fc185810f143d0eae78f8037087e00a474c8ef901ce04f417c910104ce468c1ab8f450d32194439e875723623d2c3f683e710be0eaa8f2c03d1c71476e01091da819b1a64149910104ce0b941e682e30ca2089c06651e38e7a14e28edc203206146960058244a347111401b820325d623f28b4c33f0411459e37b83128cc7198c45e88bf106e214c8b3823ea26f204c89b51138ede15942a6c4bd0a99440613393d6a1ab0fec13993c8992f3cf417c8711192d10862208420a18b19ec331502988824692711d2f1225536662ff81b0884312f49c9914508413516012813d05f202a25dbc0d509a1152668884b919fd0a5e17c81b68487159c112c4bd028a152409c88991136204c42994fd024500f601e84751e8d076e0ed8f37088e3cc20edc43d08763d4201ec03d03b611d47718db723ca086c1388e23052e54720edc475034e00fc01e81db08f643549f282250452118ca978f4083b712047a482430426089401e81db02123d046db8db30b064ba486282d30321076e121822908f611fc0ed43118d8e170a0edd2851e8a3a6479f8f4303b63cba121c4811e92)) (q (ReplayFast.packedGroup 6 0x3edc9748a210f1e2f6a693caa315561e545574bc7978e0e5c1d48a570c062aaa5e3cbc7072a29a43018b02978f33142f68b8c93f32cd416d8bc7030e101c5b289f91a3329f465fc3a9072a32fa4fccb351e5a3ca43468781181e25944fc4c0f9ace35943c78d4a92cb17dc4b24bc7966a0b6c95b87cf0d3a14ec0998f29173b43ec53ecaf3154a0e5c53e4b9b83de1daa20fc3971e510dee1a383cd06f64c249e39071266a1aec35e945b24a60df420f8b9b051e068405a80b92aca551c0fa8b3505b6093a59ad5372012358459a8d5a97374c241a38b9a883f0f341bd9309068e41c435d945b0d7a0df40d08a4724a6107c5cdcb9b0811291e1a382ef009a559220fc3cd068e0dec83886bb0d7a0df49299309083e516c0d08a47173706048684a47868e0bbc08b911d2ac9107e1e6834706f641c435d945b0d7a0df41479253261202e407f841f148e29460b690d0948f0684024940c883f0f341bd930901fe4adc1a390710d76516c35e837d0342494c99a93c702c6434420f82150d4618f43b5c1f52ac915ce29d8f5c883f0504984929726ca15e429d810301c63bac7358f811fc2008421f90bc86f70f349b2834705de1dac52392b7081229442b9886923b20df41bd86c50d7a1b3483c812b04320c3c05c905521b655bc88e81f5251e417c2bc853b083e2e6c3e8871f08e23faa5cdc53b0d461a9c7f54b67a2d21b74a62459d8dca197c2ce441f868e179420f82db0d3a16fc890496794c62d9c1d48bce8797259c5ce85f90bee2b1462e8d2719f2303c69283cb0cbe1b9c5cd4b9d93a61834502496792d6259c2fa8b6f14b22e8c5d28b5f0796197c36e8b9b8752138220fc5e50af21f44612852505c607342f3841f0bfe2f2c2f58b9e8bff17b43028d18883f179c2f28d41178e34546ac844b083d179e2f385ff0be6182c68945ff8bce2e6c2f88bc48bcf179c2ff85fd173955be1a383cd0ae60df435e830f0ed65592a62d0890e251dd619f8774a1b70d1c1e6857306fa41e435e830f0ed62b7a2b9c347079a291c204876b04c655b41848a51256e0bbc86d81c72ae655bc3e78573298a05b22b9c3cd148e4adcab9956f0ae636faab9c347079a291c204945b051e44baab7d365262f14d46df50db8812098c89082d3043218bc6e54a51868e0f3486d837d06f61af452850dba1b60d1c1e68a4708121dac131919ea1b70d1c1e6945b20f21aec9298a51a1a20c3a523c187030255cc05c80b501fe291c1e6945514a24154a2d4a47a6ca061c0c095732af60f345238ad79b7e516a523ca4726ca061c0c095732af603fc05a80b9068e0f343b5905521a20dec56b824f15bf07c4ab24ad7848e55dc73f8f4d1e663d6475a814d097a2522528d23314a2436c9294a51a4664c5a523d57303020f34386956f28b529165228a4715ae15145754a478a86150456f4a45948e291429f8a50aafb21a439b862f0ed155ee868853b2af31cdc92955778092021aab9c347061e1af41e6818706fa55cc13584191eb955d621784ce9117032c19f888aaae70f341a3830f0d7a0df435d945b0df6061c20c957322f2079c3178f5caae706041a3830f0d7a04bc92955718ca63d72ab7c0b9016a415426986cf21a2494aab6c347061e043c37d9352a51f0f343b5818102da4a3c2048049007a006c017810e8ed7066c0ce876aaad7477c9e35569868e0bbc19a88ab25e2559e0f481e52acb02e49bf554783d2551aab1c8972ac31b749b5555f8e3e190aaaec1092435340620e85cb097a11042f08bb71a01487602281092439556e43d84feaab310ec8a3555782924dd2aaac4bb2651554e2569398aaa31c8c82886eb0c99553e0a49212aa9b41f433b554b852a0942927c737249e1d8aaa4c6f90b85551e0f2801aaa8b168c00d47758cba1e4c1e5871511e21dd2aa1cacd09de2bc214ec2230539550634a9488a9b71a6c99654a3897a159427e4e558d2a395290fc1e70559035e83e83df02ce05b406b81329fa30d3ca604fb58042211c42488290fde487a72ac64f0ca216e42d994da8373008402b41b3837200140d94e519caa3ed4a518e509cab39547e881fb1cd539560fe82031ca94c16a1b8819107a4c12a9fc55523dd54f62378e5aaa774b6c246553987a611cc3c34b3396ae2ccc32e8b589eef05240a28f76966b17cc5e44b2f85162cd45978659166154dea9b9539178e17a45e555398c0617dc6ac55378c1217bc2fd8bc49f931ccc3b84fa59e5a3e941ad8fc8a9cf0dec1ea94e68b4b07bc2d281a4aa6b1a9c352872aa29f0ca418d822ca02b09fc1af82592029288e0a68fe691d319f44744a1987a2102a055d14f08350296046813b0155028e05280a31445029650c80a5153154c621d9270aa5f12ac8f951ed80ea01c402191ecaa5b1254099474b8e621d0c94590ae8e8f0d149ab46b58e8e1ad43a5551f85de0d1419a551d87a206140b653e78c36456a614c7b52125309628885c0965702dc83b4b258f2e1e6c5e94b2396463084592854518512c8e6128b230a7e2caa612c5410a863092832cced20ca4f9c675551b83f6528e1028eea99db1db4676408b82e2022a827c45b209d4fe622d93f8a8db12b4a3653a584da4e9298cc2592631189e1a78626a40f024c90352e387924b8a965c19d2945038602080e0a50f09c496551e1867e4a1a06cc0d923c1) (q (ReplayFast.packedGroup 6 0x1bec18781cf037e28dc16d8aa6886b176411980d50df60d1c18781bf06f62f4c51b82db25a210c417e85e526ca27bc2d084352ac92a9e52383ab13ff1a342df44358e1607d4a2d85df07e6011421a8527256527be4f783d30f7e27f695b80ff0d531aa42fa92f48d5327f44ff86a9151729642fb8ac093ff329c2fb8b8493fb2d7c2fb8c0a8d530e5479687111f8208ec4c845d98466035437d8347061e02d41bd8a3726ca0bbc35485d893df276c2fa860d17a125fe03088a08d531f3c0c392b707a60ca419685e50d52045c022897f099e1b3c369884d0a72166434f85be92ff0f4c19685e512fe1f3c36685b70ec627ba4fcca9f0bea2a9a4f7c489136714e42cc46a98206142c4bf85b709121aa423c89fc92ff16fc32384990e761b622ecc3470df60c3c05a91df046503561bd823317a628dc16d843105fa03542f2936505de176405c81d5033619ac500897f030e344c2f289f9109e11e4209497f93de26cc3ca85e50e6625fc5308a8b159a0cfc2fb86e109d61c5c57688d50826219c32b925892ff0b6c4ff8f2d072a25fa4ffccbb080519ae38483d328b5176651b82db04660bf48bc90ef06f610c406a8347061e424435e89650bb227e4812810f030e0fcc203812d083224bc4ff8bcf177619ac3c04bcf9e5a42547534bbb8f2a1e846b449ff977618346844965868e0c3c35d82ef241e0604201819b2ad917661a3830f0d7e1af435d9091146e0b6c11982fd21de0dec5e9843101aa17941778965021e045445083f3080e03dc2878419172a24bc5e7846713fe17643c049ff8ac227fc7ac8cbf164527fe7968a010f1627fa4b2c347061e1aec51b82db04660bf48bc80d50bca0dec9a9819b28b60fcc089852108ae213c096896508324da45764d418f423ffa51bcbd304660bf417180d5039a28dc2184207867e081c844871697a710c417e82d71a2e2f4c30485f714052f4e6ee896888630bf421882d71a2e2f4c59a4d17879e1c2c0f9945a97a710c416b82fd0bca0d1c1778bd312d6282c2f98a0497a71c2c14c905295cb49f493d8d6b0bf22f4a218c37b137210c457289849a2b04cc0b24cbd87a20fcc9b9936895cb2b9411d899a978f2b1453385f915f12b9657289349143061c4504ae586f608cc21892d1072a3bd2218c2fd01aa08cc2f281bd039a09c416d8af11a3e2cd468a843093fb1204028443181aa0dec65e90911aca0e6479442fd81aa08cc0e389fd0466086c17e81c705ba06ec10781c501aa2b944fd8347021e179430389d12aca10c43364ae58466071c16e80d527d90bf611981c705ba03541a382ef07e6403c9f640d5846617941a382ef01aa0b7410d820f15ca0fcc807951f05fa1aec18780ff08d21794237846c95cb035416c837b046606ec10781c504360b741a3810f022e02d45e3847b1a2e14842878d412a3e04cc384816515c935061e883d315cb350449a898513e627ac4a789b902e60e545724d418bd217ec8038a029a2f345c30085fb13a9345e4eb85fd14152f1e1a3810f016a0b742f2866d05fa08dc24091068cdb0d1c08780b508ce11d488340d5978e16a411985e501aa06f416d8b350cda3456ab28b9b00c210c4028847508cd19b6336834702262f1c087909108ba50847a040d58cda08cc06a8013005e55b206ac5a904662f1c33685e501aa344c0ea819b166a1c2c97f4d138a421f3c245859708ee118a06ac2330b5207540cd8bc70cda0dec689920f256e0cb41e992ff0b5243bc8bc946503aa4d941a3812d1a2a179420980d50d1a345c68ccf291d7604e476a4d178ac229147b24d158a6a4da4a824d138b524d9417784030e162cd465dc7c70a7636fa5e3cbc7178930ae84a8e9c92cf0d1c177830f022a1aec80d819b26a519b62d4866d12cd2f3e349844f0bb52f365e68a5714d20e5c5294bcd8ac23d6459183a9072a2e325e4c561148a2a0455583971e492f1e302860112d52f164eb860312bd2f0652c8603158919b611982db21de0fcc2f2866d01fe03ecab292db0336516c38589f99782492a336c23305b643bc16b840707e617941a3830f21221aec35f865328b62e5433686a908de176a4b3c18107e616a4119837b068e2cd4385945b03e6066c0fa82e303962e6c00d81310b4b0c3c360809a84670d1c83886bf0d764c2494b9335278e17941bd82ef13f2516c20183d312ce095c1198bc50bbe1774aa585a52aca10c468f868d1e5230b468c4bc5978a259465d8aed1ab635746af83950f163cb24b2c96513f92f165e38f2d178a17b49854bc5940a180c5e7878b17a12f065e085eb0c0a18045e64bc1978217d42fc8bc897832f143068d5a84670d1c83886bf266a4f1c2f282dd04662f040358bed85fa2fb46158d590c0e356a615c5f50be235825f6cd171a2617bc68a42fd85fa274c2fe86011ad5259e1a390710d7e4cd49e385e512ce0b7416c823300d62fb45e08c2b05fa18046174bc1a00a11e42ef4967868e41c435f9297266a4f1c2f2896716cb177c510c4790bb9259e59a82db16ca259c3298f2893f34c2405c8347278e4cd405a936506f64a5c838954717362cd416d83290d7a27e45108bc112cf35042f4860312cd350661c8a8107322ff25e0cf290d3e3c7a510cbc71e521a34510869d256d2886071818701fe14ec2038f2d0f0228845e086030bda35c2510cf2d0bca) (ReplayFast.packedGroup 6 0xb5c1a3823320e2069c18782dd01aa0ac49b2811709aa27bc35186a5241e1dcc2918627253a2b940b98940967f53d41ca89ac928324f41ca894095cb25f41ca89b08ee722ac5728b3f16821dcc4bc8395135d2d064c2839513712cfe4c6839512e12b964aa839512b52af60ef8e6893df4d9434988ab07522f2c3e3920f26e522ae48d8929123e24d43b9c1df22d20cfc37092ba8d271f2c466460f9dae183c76446419d063ae44f78f008be3371ca2d4417839a035479486991e4d08ce0e682dd05b60dec9b282ef0d761b0437b86fb0ee62af405c80b50be203ec081803d0bb201c417e83d3197a011411992b5082e2b8c34f88aa8be303542f88f270be207343528f1e8be3073435d86f70de21bec3b98abd05b64d9405a82dd06f608cc65e945b026617c45cd86408be3073437b86fb0ee62af418480d51dd60dec9b282db05ba08cc65e8ae50d7a1b049b481870302101c07f8feb0d261e0423892c72a7a3d645e685f1035a2c8a572c69f0d323faa55ec2dd05b60dec9b2930912ca45e40968a37253908ce119843494872af456287a1158d28de6158f228ee71bec0e682dd05b60d1c3b99309083243bc0c39025021d1dce37d93650dee073416d80d506f6449c329853b030e105c5e585bf8d4a2f3a20bca431e5208ce53e84171109073606a837b26ca0d1c2df86f70de21bec0e693090466449c3b9929c910b29dc550839715a91dce29d818717961914114811721062f3a1d4c3a913760e544c343a987520e644b9463b89462214443906d11ae18ec59f8b410f161c4a31dc5450ee517c66048cbf1e5108ce2df86fb0de21aec06a82ef0be2123411983f31fd6400432242338be2073498480b50b7e1bec37886bb01aa0dec9b2834705de28dc1fa85d9022e18ec572813304652b962df86fb26ca4a7251bca37256d290e21a8f289157061c08185d907ea16622f8c1cd0b7e1bec984818726ca0dec05a85f12539176645591d6839b16fc37d83090de203542ec81cd1eb517669b280d506f60d1c0e68419030e043c01e821b286a0bf40978bcb253916fe1a390710b7e0c3c07f8407234e07340c3848d148516fe1a390710bb216fc08b8ae5039a148c60b41cd843a191432181cd17a5305e9b28534979f43ac78f4ba793ee27a42a2894a82e705cc7654af784c64b42572d3650bb20d1c2df81172106290e06a8f448b7f0d1c18785d906f6449c83880d526ca2e9c5e58ae5068e0c3c2ec907126ca2e9c57b821b14860d1c838821b061e02d405c85bf0d8e519417181f125fd2e9e1a38103179e086c5d3864317a7345c1714bcf8e4e4d543e6853a974f086ca6782ef039a475c32283f50e4d2bde1a3830f06f61764838936505de09c45d38af7022d2f2ea908eb8974f193c2db9429256e0cb48b8850b23712e5638387090fa12bde1a3907121e209c401e821b05c640941e781f1256e4b141574a43a84a4d4a2ecc5d914852bb62dd864494870dec95b8347061e41c465e8a4306520cb405c936525fe2b960e6929c95832b941cb8aab150e2b0452b4ae594a629b45408ac183be2d9a553caff16061e4c583438b87162a9c3d2878d15d52a9e58187a915d108ce7ea82331f61290e95b837b068e0c3c8389365038e28de65e929c93ff2b0c54f8ac515921e4c7d245d9868e41c406a82ef07ea176410e8e150431176606a85d9299e38522ecc34705de0fd418791d7068e0c3c05a85d920e202e4177840320aa045c4ff81cd296a52047ec892693ff066c17181d503e255aa4f7c35b0286290a2ecc347061e02d41bd85f0846704e47d040d586f64d941a382ef0bca08cc06a8707266e1bc446685250a460c3c1fa840708061f2c3e2853b016a08642ec85f182664da22ecc5d9158629642f98b9b158117662ec8a65173617e457b45d98c1617c45cd8a62886b2b1c54f839714e910c6572927d24f617d43068bca87970f2c2188a630bde2992218c60925190f2e5338afd0be62be217ec3d11a29035617e85e506f64d941a38431146e0b6c06a86fb061e17641e58435241e4dcc4f7853513fe191c34f8aa7256e4da41e98b950a1e2bb45714b95868e1bec18780b508da0184ab54acf8ac229147b44aa781fe03ec23649ffa6ca28dc06a86fb0bb20f2c21a8535086227bc9078233068e0c3c1bd8bd305b60bf41778acf0cd61d9c5ca871113fe3cb465e8aa728b617dc3868ba6972b1d9c7948ff515db4dcc07f850f26d22f342fb893095c715845228f24959f17941988329172a4adc88e804d01fe11a2553caa709d6305c1d48d30954f35441cc8cb893ff2b3c2758ae30bee297a4f7c6fb068e0c3c2f2870b13de0fcc4fecb9b28b527be2d089ff256d10d606a86fb146e179434e908101aa1bec2ec9365146e1f1c29d87bf080e0fd41e58233068e0c3c05a8bd305fa0dec21a8117007a01840998b9526d20594a2d870d0d5351545228dc2886b08cc06a86fb146e0f2c353869d07ea0d1c1878bd305fa179417781030b7e119c363804d172a516a1e5c5d90466035437d8347061e0dec5e98a3705b64b4421882fd26ca0bbc21a876d13de1aa44fe87890f8e0f2a354ca8b05b64b442f2832d07a20fcc1fa93730d524da429d917126662132545ca8b0bea183453149ef81aa1bec51b85e50b4227bc4ffc32913fe17724f7c2330bca03542d0870b068e))))) (q (q (q (ReplayFast.packedGroup 6 0x53921fac03d082d0e2e1a3804920e2083c1fa86bd00ce4a5c99a81730a42040c3e8838b09ea1e1c23c953908cd13d6033838b02e6040c260c47108ee119a1c5c20f00920d1c83886bb05de100c1fa93c700ce40045cd9430841f019c0249297266a07340b9920f041e148428780ff256e0f4c1c58ace841f483c1a3804920e21b040339365252e4cd405c81cd02e6035410784c1061213d41f992b300d63dbc22f948d256a26cc56744f5839a012499a9297041e05cc2608309241e0d1c83886c10d76019c9e380b501724adca2d818701f62b3caba84e32a8e18f2271d53b08d913061a3804920e21af41e9878108fa1e0a184caa70f3e1e2c580420f80924cd42e74049839a012426a820f234e13041848934898307349b28928883302d405c82d1079e138a184c04909d60c240e6892c8613012426a820f234e0d1c9b281cd00ce0c2405c8173030e22844bf806b2aca06f4260848b1a261664a46914d0a721d8c36784cf1255083e1a381cd00ce012426a80b5017205cc203811700d6018410784190f9e006c260c0b926ca06f40cd92ff0e1a24aa20cc06700920d1c0e6817309aa101c08b806106f602d401e82fd00d60fd406a82ef2aca55ac0cd866b08061c34a2a8a450be21a8c27a420f85de1c1c99b862d080618940cd86b70e8d012603380b504660dec26080ff00920f4417e804b88fe05a2024c04b00ce13040b9850f0a4201243878233039a0dec1778419041e116c78f9565033619ac52285611d6e3bfc6e1835b0806349c7b44419833a5592107c0d5039a05cc03384c10096143c2909565033619ac041ca450ac23d8a025c0670982040c07f80b5017208cc0e6817301aa0dec00b808305a608741078af71da619b402582fd0c823c9a041c0490e1e069c0e680d505624d94041841921dd13d69188e168107019c26080ff02e6143c29080b5017207341bd8347242a13d416b81f125fe19ac354808305f913d69b280d5039a069c024870f056222aa260c0490e1e069c03380b5017207340b980d505624d941a384c1037e48540e3801b12fe018408b905f07e622ac05a80b905ae07c4271866b0e1a51545228e108983012438781a700ce02e40e6817301aa0ac49b2834705de16fc27a863909820f3c45546398376559227ac06121de045c1f984f48b7f1c3c05a80b9068e0b6416d81bd0b7e006c03081170c720fcca2d4639816a02e482a8b9b0c7a11a2024c067061202e40b9834705de01242e78707266e18b431c87270c4a101c201811703361d1c03086b785a207da2e7c1cd126916fe9188e1289eb0874709821889831d1c6dd945a8093019c0e6817301aa0dec9b283470a42143c07f852515ce2b6c5698aab009219ac582853f09821adc37486e715e22c0c90a81c71502299c27a92b728b61e243e3870b26822bf457c88f70cb2078445885ce89eb2b9c56d8b050a7e2aac1e883cf0ac22bdc547823b1dfd13060e681730a4a1484573850f15b601243358b050a7e4d94569809d09820f4495c8a4c898307341bd81730a4a2aac024866b160a1484573850f15b614fc9b28ad301fe027495b878926821f9c47a4049839a0dec0b9852515564d94569850f15b6148457380ff016a0274194819b256e55943c4804905fa293406593590a82223c47c9341160a1ee458186e70981019e0e6817301aa0ac41bd9365068e0bbc984830f2122069c35d86db0de2019c450810f022a0fcc0c0840709aa143c07b821903ba13d42df87731606293456d8a8115ce2aac3989359072e4d743a447739cd2295c5348a5314be0e5c3d08f2c8b7f2b2c5698a5b15aa1e845b3406784660d1c18786c101361bec0b99309039a03541bd806700c24bcc2df83f30212259c0de801a8b7f00f408982fd08c2105e79386411da508ce1bd8233068e105c0898173021e01ac26a9365061e1bec3789309039a03541bd84f512ca1dca27ac1a70562106616888aa882f0dec0c08130839b05cc06a81cd082e22ec7ad4417882e1062271c34728b655a4a4282e2883303540e68bcb030e4d9429a8f5a8753106451b41cd82e64d941a384e30d321a9435183a9117602e405a81cd030e0fcc07d80ff0a76119437b93570ec6415483c41cd89c61a8c0e6837b09ea05cc314920f0ee616fa45dc3470832061c45d4773a6e604b48bc930887530dec27186a30d4a1a640e6876707523c7a3a3c19b03a9138e1a384f509c64f1c3a385bb1b951d1e27a834709c64f1c0df86fb061e073417183cf15be516a27ac17306f64d941a382ef043a1d1c114930920e2228435d853b197a4002271c1cd02e60d1c177923109c618f437893350a4a44848d3819b0805138e5e981cda6ca07340c38535068e48541bd80d505b607341f98181080e04c416c8a3701fe469c6df8f5b28b62e6c31e41cda6ca0734271853926d1138e9b2853902e603541a38417021e044c2308f5a882f0dec119c0b5026507361bd9091016a04cc1a39357037a07349b2853526d107368488173068e25fcab2417381aa0ac41bd9365068e073416d82d705ba08cc838830f034e105c2718173030e101c07f91a70ee625045a08ae509d613d44e544e3834e0b7416b82db05620f84081902521de0114313877312820ea45a087c7109a1b3c95a8b3f09de138c4ee4941924e24a4277893482e7105c1bd81cd05b6) (ReplayFast.packedGroup 6 0x2b842a189650b7d09ee1b4814b07ea08cc1e8866b06f64d94374827b1a4e1c04447838b15cd09ee9b283f506d21ba41fb827a8dd31b7c3748ad287ef4d941bd866b04660f441fa814b06d20fdc312c9230c7224a449a85118b7e24e21fbc4d515961ba431c862484f70da49b2866b07ea020c0a580490dca0fdc28880fb04f6103c3e886950d3614ec7f54701960e1c0456a43f7a6ca052c1fa8233068e044c1fb88bb1ead1c063f38ae90b7e2c0a372d3650a7608cc1a3811707ee3fdc9b283f504660d1c08b83f7117514460de8347242a14422f8c25504f114469b2956500c24a721b4c14b068e020c90a83f504660f44196866b00924d9417786f1266a0c3c0e581bd038213a486487cb06d24cdc08b948d0be22edc52285108be30f442b09565256a018436992c30c7d144629d956500c212347f443698a4a4a720a5c083082e0fd411983d1041e19ac024837b030e190420787890f9a247c1a3936507824854288814b154a292457a8acd15de2bc485f896511ee051c46c8a610e260704aa1914f00d62afa0a5c5f11265051e39882ed0dfe077c19f936111aa215c43388510e0249440a3814b1f260a041b445f1868e4d941e092150a221b94557872f0be11b9639889390be31b9485f88f5112e1d02288caad160e2a4456a8af315fe2c0c39986e90cba1dc447b88d924c24d8426a84ef14d2045c0358ac68107012404185a90a2217c432086551e2d17c69b2853b1e2114461bd820f07ea012433580830a2225249b285f104b60ad41cb86410a7622122dfc4eb0f2a16fa442c2511df90e5e57f8397155117c61fa891c8a2316a42888f290caa17c434a8f268be33cb449b89390f1624d22e7c2b3123514462d483470de20c3c79486550f9613a620780ff0e4d020e1fa8083068e24bc9e38f290b763c9a041c3f5046619ac1bd9365068e29f444286fb061e020c0c383f70a7603fc2f891a7125613ac45585cf1fed020e1bd8347278e1bec18781c7037e4d941fa888504660f443358049081e23c43e685f109d2277438f8511010527769b2853b1e99259e292862d266d13a626a84e9266e18b421a48f18092103c0d3936506f60fd4442823307a20f04107866b068e259447884d5022e5594495806109de10d2495caab16060e5c54048f18f1225244788967160629a44958a8292cf1e245608967147e2a1452985430572439453d4967872e0acc52b4949950e2a441cb8a6c91e323c44a48a87072e2a424b2c6e10dce2c0a4a4c8f112922aac1cb8b0292931c4c49588d514ae29ac4a0c867268123c65418a8515021c04478871292570acc55e4919867e493247cc60926c11dd648f89390c7224cc48d892f0bf61dd245dc92909aa469c95448b189d624d2455cff7111f1e843c78b04911713bc38947e795d2293c2a18b068f7f2c0c5278a6915ba222c56a45f1954617c4574477394c22afc3058aee8d6f2a2c5e346a9925e24d4301891a8c0b1aa430291848d532bc43068a608d23096c13f8b1b17d6150c5f1466da86a04d2320c187287918e649689190a8624e2312cae715462bac2dfc71311e24d0220fcbc1157d105e1bd823307a204c21fac23307a20dec098834700920fd40c3840f0f9e1f249b48d1922c6485432843f584660f44024837b26ca0fd4207841726e64da429d87571a31105e11983d106f60ea21fac23307a20dec1fa83a982620ea2201cfa11f3a1c447d143f586f619ac11983d107ee305c07f91a701f64dcc9b2840308fe158420b83f5083e169484286cf08ee133a2d2c9bb13ca284408f84eb1f39107e20f8399135e26e427584f58f423fda20fcf2d1f361e8408f89b8882f02d49b2834708ee11c4028956b08ca4a6a201c0ff26e63d6417e90030d821b3c3b284031362252c4fa811f07323e6a201c3f50a86284c4de8a1513ce047c1cc84eb1f310fd64a3894f12a613ac3ca8ff685fb2e9c16d89530a7e252216dc5410a8627b2119c34700921024a2d818708164d946df853b0eae372a107c04926ca0d1c1e78409030e0f3c98b945a839b06041e88168834b0f3c0f8945a82e70d1c05a85a480cf060417e404982e64d940249297041e019c0c385210f9e035624589b280cf069410782dd05ae0b6c1a3804920e21b6c0339365278e4a5c99a80b5046607340b980d505620dec1fa850f01fe040c27a86a70f7e119c23d82fd01050fd60d28347009241c435d8067016a08cc0e680d506f60bbc20f84070806045c01e82fd082e0fd220fc1a5041e0b5c16d80670466073406a837b241e107c07d825107e9107e0d292db02e5069610782dd05ae0b6c1a3804920e21b6c94b9335278e019c11981cd02e60354158837b26ca1a8c0d288a1083e13d629d920f09aa143c07f92b707a62b8c5ce8bcd0b7e13d455185f1872e29ea2dfcb0315062a440d68abc89eb15845228d411791107e024929726ca0d1c0b9837b039a019c10782db05ae1a8c0d288a10d221a6483886bd266a045c1f9878109ea16fc5558b03083e2a022dfc5bf0f42173e3ca8b068b7f3cb444284eb1ff113d65518ae9083e29ea0d2c34720e21afc05a80b900c203ec95b8329003609440d2438b8f162baa107c347009241c435d8067278e4cd405a8233039a05cc06a837b05de083c20384030716045c01e806b00c20bf420b83f50c7a07bcab24417851e)) (q (ReplayFast.packedGroup 6 0xd1c17793370e4e0ffc1f88113022e516c10b91d688d70f2432c84e08097012c033441792f6261c4b9897d082e0ea44c488e50a7e2502027c04f03d23d7221ac8d910ca1c4c48c84a30bca08c45b1441f97ce345c61743f5930e26144be83f509e9105e3d0878f18750fde0d0825287eb25f44c284eb12f10ea64c389732ac226121ccc70b13f90e5e787843b1e15051e4b8898712e6261449e898912aa1b743c5814686cf0f441b38164862b0c544b883c512e50e561dc853886f70f44a8e8367807a104218ac9711306261c4c289890cba1b743c684e083d301241dc81e9030e079429c427ba29e104213cc2110e8d083ea2a813e83d301241dc853683cb0d1c05e85170225071601690ef00e104fe383870d05fa378470e8083827e020a0b9c1731d6907061e3811f0e9506ee7198f1504063b720b9c0831ec204fe09f8173023e24b43d0893682e726ec3d089b0827f252c3d08950810724d44dc811f129d019647588e511b2215c0329255142627dc4b7891913cd01964dc895b135e24644d8405f85fa277c7f8404f80920ee41db8652809301241a3805f065210240c3804f00ca559c99e930903824d9429d957080cb017c02781e503d20d1c9ab9091038a4dfa027c3470092017c19484090302061c205837b26ca0bbc03280830dee4d5c84887b9033602e405a80ff027e06ec7898173009e006a0ddd3991e2104fe194840901fe03ec0c0819b08161f1c3e287b9030e0cc409f801b009a07d40b981bb0ac2133c9cc86cf0ed211c42328aed08623faa0ddc1bb01fe2edc79283951e9e3d6427287570be105ce29e8bb705f904fe0f8801a810701941a3804900be0ca42048181030e102c1bd93650a76020c37893350f761f2c1879373027e05cc107819b15bd083e0dd83991f36047c49f893b057225320ddc95b136e0ae44c64173868e012402f83290812066c0c393650a760cc41bd8f09073255940d281f50cee26f44db898d0cba3f4a09fc3470092017c1948409030e4d9429d8f11068e012402f832901061bc418793350336102c3e5896d016a02e402f8331141a006c15c81a51339020e041813f06f626e41bd895b068e012402f83290812061c1bd89b100920d1c02f8329081610240b8878909d605cc48c413f81060d1c024805f065210240c3806508161e240c081bb0dce0e64398814b11d6239447788d910ae207409f830f0df608cc13c820f16264d8c5a3427980920d1c02f8329081206044a74233878e0d9a107c919249a0c54857811f127504fe0b8809d027e047c49d894b1232253a0ddc3470092017c1948409030e27d41a3804900be0ca4204818112a201941bd8049068e017c19484090302061c9b2853b03764dcc07f85a483770dec024834700be0ca42048181030e0ea2041d36513ca0d1c024805f065210240c393650a7601941a3804900be0ca42058789081206041bd936501062d0c65883c7023e0e6439890af1f3621749b988ef061e1b6c0a5408380ca0d1c024805f0652102c3c484090302061c1bd93650dba020c0dd86030bee083c1cc8f09040a395c07d83a8841f4d941a38cab195a1bec5cd830e83771e2436e936111ae225c4d7814b87324daa041cb11170e0f1c08f83990e9501969b28929068e012402f83290812061c0a5873d00ca020c205878902e22594496893509d61c4c0b9c8df114a15b20a5c0650106012402f837b068e0ca420481810816061c9b289370f7224b4274862480cb020c1a3804900be0ca4205840903ba0cc41bd86f1266a1eec3e587c5061e069c0cd80fb01fe4cdc0a58a472aca06940328967126e247c49c892f0b3a24c2032c63f2926485469e80648297066c3b54083868e012402f83290812179404186f1266e03fc18740838d5217941a3804900be0ca420486fb278e06fc0e7830f016a03ec07f933720aa020cab281f50d6e121c23540838bca4cdc5cd83ca80bf01241bd9365068e19ac107823307a20fd404185e500be1bc499a88cd266e3094349830f0f9a1f14292810315c614ec11a814b242a01945e6860b072e29fa0a5c5e5046a052c5b290df033e4484326827882971dcc2f385ff14c9017e041841702e6012402f814a80cb296421a8a8914ea0acc784405f8bca0d1c117906100ca017c0dd801a8297020c1fa86a9082e09ec04185e502e6052c1fb8061085a121c23343f7868e55aa0a5c3470df60c3c90a804904f619040a580830bca0fd435b908122b628a420780fb01fe1b9452189350c1a246a13dc08307ea0d1c13d83f7278d09ee1fa80831a3e0f2c2f2834704f60c3c35f8b6484f7052c04185e50cd601241a3827b12fe5594215884e84f71f4420780fb01fe138a0a5c04901060d1c9ab9091029617940dd906100be55920a5c20f04660fd4041834726ae012413d814b07ee14441e8866b0eea24d21fbc5e5038e0f2c83f85a11441052e024827b2122020c1fa93650f8e103c0a586470a6a1d9a0a5c0ff0bca0d1c07d82350c0a107c243846c81070d1c02480830dee42441fb814b0a230fd49b284e992521b8449a43f78f8a13a21c5c03f010d0da62dd863c82970124041827b02960fd411983d10cd60dec9b2892d0c72248c288892884f7061c3e4840e82970fd449a4083a6ca0dec335823307a20fd41a38083242a052c1b4827b154a292457a8acd15e2) (ReplayFast.packedGroup 6 0x4daa0f0c20b10b623640b286250f9e1e240c381e5042e0f2c0f08afd15a2299437093608417059431283150f9e1e240c381e5042e01241dc838504162bf45688aff14ca1b84398936b06ca23ac54688d91a2e0f2c9b0420b82ca189418a87c100920fc41fe8187076e0ebc1c283e1068e038c0f0870b1a2e516c0f7824d0732044c2c0857904160afc7c58fab1f7e3f3c11d90e724aa2a4a105ca6b051a29520f0c1650c4a1f043c4818703ca085c02483b9070a07845338a6314b629ac53486e108d507860b287c10f12061c0f2821700920ee41c281e112ca2b4c31c8ad483c3078447c88d511ae219c44b936b15f62c1c32c83c91f91078657c8b0308d62c120b2c625062a01241f883fd0f120edc1d7838509ea08340b286e703c21cc49b588eb11ca23b446c885710ce2104119826106c60afc10583070bce37f4a2d83f70b490d8e3e087cf0f12085c024838506c62d543028d7686c7345c02487cf07e21e240c38217068e0bbc19f93610e2e17dc21884d509b22d3c450806102261274ab281ed278509860248385062a07840b287310f120834373936b11ca215c1b2823311d6236427a87c10f9e085c1308363067e4d8438b860d0bee135426c8c5b18ca2cc4638842f0aaa2eda1b2c23b078a0d921b1cc771aee0a3611d92e284c301241c2878902ca083437381e126d623b442084f5062a0ff41db83af057e082c18385e704a21692105c3150092013c1c2834720ee069c13041e1841a059427a83150f821f3c02483f107fa1e240c38217075e0e141a381e11a2e0e6408985811e220afc1598c4483c31b9c1058ccf0bfe0782105c6e70e5e404c47588ed11b223240f08cc3199217cc32c82bf0d0507868f08cc126c1059610684f5062a1f043e7804907e21e240c38217075e0ee40b28ccb199a334415f86090be2237446481e11892345c66286590d09078630482bf0cba1a0a0b2c20d09ea0c543e087cf00920fc43c48187042e0ee41c2820b10ae219c42186411af635e42f882bf11ba20cc0f08c7f0476077c1e2828d06c601e408d811f02ca2d620f0c21700920ee43e08d7b0f9e35e43048315057e0ff402783471a2e35cc0f09169034e41dc05c80b50bce37f428e464180920ee41c283c90e6608cc92a93410ee2046c29e81cd16662d5c68b865916a1082e10684f5062a1f3c02483f107fa1e240c38217009e0ee41a3883111aa17c46ba82bf0c8241dc0878113034e014c29085811a4a37f4305945b03ba082a320c21700920ee41db83f107fa0c541d78347017202d42f38dfd28b614741fb908d18f517c602483b9068e1b8419f88f926c21c5c2fb84d51ada0e64089420d89ea0c543e087cf00920fc41fe8789030e079410b83af07720e141a386411a6632cc69d8d37057e182419f85f1106223549af84d5022e179c0298dfd041a0774a2d45f18e66215c433823324aa4d042f88b448c8313d43e087cf0f12061c0f2821700920ebc1c28641196232bc65a86dd23c21cbc9a4464189ea1f043c4818703ca085c02483850e6218e469c86b511ca215c433823324aa4d042f88b428c731cc402487cf0f821e240c381e5009e0e141a3833f0dba4dac47588e511b2219c47c93610e2e34d430685f709aa0f243b88cf71a5e044c32b8b9b27cd13d631287c10f9e1e240c381e5042e01241d783b9070a13d45d78bb3175a2e1c5d883c90dba138432c865d1756345c5b84625862a01241f883fd009e0edc1d781c70c49189e03588a089eb0c5402483f107fa061c10b83b7075e0ee41c2834709ea044c18386258bce16941fb8ad68c0b49549a085f1823614f40e644f58f821f3c3c484d50a4215e430284f50236047c0e68b15162e2c3c2f88b188c0b2e145c68b8b1712181c37387130bff4d1c35a44f589ea2f6c5d28bd717ba17c637086070e62404c9a3871289eb4954399885b10ba2364477901317b22e8c5ea86e10c0e1c4a18ac7c10f9e01241fe8789030e079410b804f076e0ebc1dc8385068e0c5499e811309aa14842c08f1109ea15cc08d85f116c22dac5ae85ff16d917c62b9811b0be2306c60f8c1917ee4d7c9c292548be315cc08d85f117f630d461b85ff89ca4a2c92a45f18ae6046c15c85ff09ca23ac2f888d926be2ff22ffcc3917d230443068d170c863d6a272c6e709c917c647588e511b2215c9af9255187513d65408a77150629c453f8a530dc213d447c4315862a179e0c381e5072916fe36385c4872b0e540244315809202d405c87c10f9e061c0f28217076e0ebc1dc8385068e16fc18a898512f2147426c870d12f516fe0248307016a02e41fe83470bce16fc7a681032a8e08b22f3c5211e9916fe02483070f821f3c1f883fd042e0edc1d783b9070a16fc081831512aa345c3218e508b7f085c1cc864308623fca10bc2170f9a2a722d2cee71e22096477e42178092013c10b80bd077214ec37d86270b3b0edc3288f5c8adb14f4591852587a61e0a28ec3cf034a496a10bc3470a4a0124027907712ce085c28e85230ada043a2b9ceb51d3a04dc767456d877214ec0e7933d0e0e0bbc8f683f1119a16ec7ae4525842e148c28e804f068e41dc02483ff119a16ec1dc8572842f013c4b3821684f300b413c4517a03a200a288c7a112f913d69a3936a89cb052c809872f1801138e1e883cf0715085e37887070092))) (q (q (ReplayFast.packedGroup 6 0x194408c40cb809e01241dc818703ca0594065933d0382040c29c859908e216520e6c329042610420e0c1c1009e032c1a381c702ca061c13d81cd042a04620e6c3470196012402781c7030e059413d83ed03821bec2df945a838301241dc83b7030e0d1c02781650196071c32880d585ba18ac2088329045d032e0b2818703ca01241d783b9039a082c0e09127068e01241dc83b7030e07940b281cd02c6082c18383af04a2032c06a85390b49035610580b9039a013c0f1818703ca0a341a38049077205940b18307016a027406a81e1042e1bec1d782ef07da08240f682990d321a7ca2d836509aa142c2d085a3009607dc0268fd913b2276c4e989cb139a1b742fb863a851b0d1c024818702ca07341058307009e1bec19686c7053210420f1c5e71eb907360c381e500920ee429c8347030e05940e681e3051a043a06ac347030e059406a81e3021e07342f3828d8ae6044c146837b0aee3d02146c347030e078c0898521021e01241d7866c83c7013c37d8049076e0ee41a3830703c6228403086510b8a168cab241e380920c1c02786fb03c616842e2804907720edc32840d5830e079402483b90a7201241468187068e0354450820b02ca013c1b1830886cb1a6434693c50f010d8e19883ed060e058c37d82ef053216842d181f7009a3d7434c869f062b3f644af430980920fb4183804f0df6516c3638299a2aa1712146c187068e082c02481e502ca058c18380cb009e1bec1d78411072a1694130c36b21be171206ac0490772061c0f281650416040c06a820b020602e402483b9030e07940b280b503c207341d78071008600fc335806726e6256c49d896d12c2257c4b7811f09de1e2c7cf420b868e061c0e681e500920ebc1dc810f0226148429c820a84671ac42dd86ae841b0eb46ce81371b29082e2b99435026507860f080cb030e079410b8049075e0ee41c289e3133628444dc86e70e620c5483741ed87da47b20f1c21700920edc32184311ed642dc7ad41e1842e01241dc8a1103da05940f18dd303c107b61a38165030e058c10b8a0a83c7085c3c681e10e12284a0f0c34702ca061c1e78411009e516c0d281ed2aca0d1c83b810f0226148481241cd839a085c49a41cd842e01241a3818702ca078c0b18d1707960f3c20881e5075e0ee41c28233039a29a452b8a5b14ca1e7c10588eb11b21c4c26a84d9022629743868418839b01241dc8217030e0794119834702ca078c0b18d170796032c1d7838503c22ab457f81cd06122c1c9b0820d11a907360c383cf0822154c0e690750a7a1efa0f0c33f00920ee410b818703ca08cc1a38165079e10440b183af070a0bbc0f087090aa6073483a82990a7a1e0439682610f3e2b4456c8d05149509861c2934926c10786119830926c20784ab188d683c7247c0658165030e079410b8049075e0ee40f1423392ca1b7456a42098226176408b41e3830e0e1448d8929126e13a449a892320de216c46c91e103c624cc49381c1891614844d940cb80920edc065891c82c70f3c16b8410819701241db83b9130e085c02483b7130a01241db83af12e6032c0e08049076e255439886e700920e141b1816283c70cfc277860d0e31058e3738165030e079402483b707720e140f1820902c62622104c85d11de052c3c5898883c7059402483b7068e073449e41638e621b9c0c3878b202623ac47288d910ce4d8413093410c0a183429e8b27163e122c2cb40cb830e079410b8049076e0ebc5b08c1b17ee0cfc39880cb183e1e2c0b140cb830e079402483af076e2fdc176821718361bfc0b28385068e19ac2a981cd03ba305459083c70466032c9fd4163830e079402483af076e2fdc398821718361b740b283b9070a0d1c0a588eb11ca236442b82610466044c08b8b21016a0dec1b3816300cd07060c381e5042e01241db83af03c607045b08c1b17ee478436e879f268e052a0e0c34700920e141d783b7030e05940f1804f0dce0a341e9866b0aa610440ee82b1039a0d943cf81c123c20cfc30488dd11ae20cc44388970412052c0d38bf920ee136404e84a283832d740e08b0886cb1b9c10b8049076e0ebc1c28bfd0e622ca41b1c233062b21744778748839b0f4c0c3855b06f61e0c0e6885f021d0a36373821700920edc1d78385051a2ff461d878d0792138432e8659083d0a363cf84e511d6239446c885710ce47845b68b5d0e5e18141198b0883c719e40c381e5042e01241db83af07722dac61c8c1d17fe0cfc30486e103c630f43c9828d11aa1c520f1c0490772061c0f283b7183a085c61c86e10c120cfc0b283470e120f4c33585530822077461182b109b2422c38c805311aa043c45088ad017202d45cd8c110a3a30c40f18be8851b215c433864084c30cfc26a85210e2e1c6c37086dd0c1a33ea106c7330792215c43383650ee22a4432c8d1715f5082e398874312ca1b7456941e195522ab45578aa115561cbc4b2874311d623648f08a57201e189c54f89f9111505963e78789042e01241d783b9070a18940b281e115522ab45558a570bfe47820f0c1650c4a0c543e087cf00920fc41fe8789030e079410b83b7075e0ee41c283470416216c42c885d11b223d447781e10e16345ca2d81ef049a0e6408984d50b0208341308a6b14d242fc52a4261a6be0afc8468a8e841b2bf45688aff0dc2) (ReplayFast.packedGroup 6 0x31b43018c7282e717940278df0821f0c9419182ad021d04b60a380cb0bca0214192832300960ab46d986d10d860c640b98ddb1b021a6c7ee82050f021c946ef80b516f204b45bb848b0f2a2dca0b9c0cb010a0c94191804b055a05cc1028fdd016a255a0b9c14701961794192832300960ab46d986d10d860c646c58d89050e1a6c3c087251b1a058e096848b029726544cd8795133d051e6d9804b064a1b5423785e2821f3f746ea40cb9b66371434b8dc8817b1b0c18c85230e4d02e698c883d0ffe40ea05acdd51c0a48446eb40859b66012c05a8319064a02f4237822f03f20c8c15686790d860bc405c869b21e242ac0658085021e3754096c12d028e2f8462e86490bd2315a0a3c5eb0bea2f9c3248c6e825b31645f28c730c921804636410f864a0c8c1568e051bae37ec6f9843d2705032e18c80bd064a08bc11a802d00c7018c86340b98cf2012c05c8db2810b380470f8dd9010a382205ec6791b661a5c02580b9864a0c64237832303f20c9c7018e211bb6021470540b58c46433a04dc2ef05ea4112042c03901070a1c988404f805a506a025cdc90d1636ca024c9a9070e26ea00ac1e9002a032c10b8049075e0ee41a38067021e02d402783fd07da449c025817280cb1a94a7c404f80920edc00a834700ce043c18380bd013a045c26a81e90196085c02783af077236fc04185a512f224744c38973130a25f403286e11c7a052c47588d9086a1c4c287844b12ed020e37d83b7075e0fdca2d83cf04c1019e024818103d2032c10b83ff075e0ee47b08083075e04c475a4065930e14444c24015819601241dc8537002a03ec08484b3009200541fd806700ca3c42033c2ef068e01241d7801503020fbc07d8109009e41dc0df81cf042e032c1ff8067267a0ee45d48ff7010a25ac3cf896c80cf1c3488e806680cb005402483b702120ffc065821707720194042c049009e085c065801507fe03ec084834720ee06fc0e7933d07de06041d783b901363d34042892d116224a204dc2ef00e250d4021911d025a19ac107408580c202144a389e113c6026c4d74085810a27cc4d889f11296026e314811f0262100a042c4d709d627ac033c01b02624afa032c2bf07e9005602480cb0772005429b8dbe802b0d1c024838507720ebc1db804f042e032c02f83f101720c1c0898015037e073c00d947709aa071c0d3878900a61bec177945b03ba051c28d850f08ae14ec04281c102c63d6c08d80670dfe026c4b6896112c6256c36e848f05da1cc49b580650e89019e08d8789142226e44f189eb05da1cc43738705091e1d1480980658b36019c032409b8f121bec30485f70136283450392ed0d12420204dc33f0dba081c38b88d7112e0ea40a582b3136a345c4c6408580920d1c05c83070226013c0df81cf002a006c0a3845700be0fc4a3b81c709024bb40f0808501350706494891b126e13a449a8923125a4dac9a3891881370d1c02483b9075e013c10b80cb00be0fc405c830702260054a3b814708ae1204976851b0a1e073c0e382ef08fe04c404d81630d9e1e1c522853b123624d449885f71ff5051e02780b9002a073c0e38070827f04fc5338ac50c162bf209fc13f14b2181c532413f8c1a1824561406781321b643bc816d026100561a3804901720c1c089804f039e071c02f83f107fa032c10b83b7075e0ee417780150086018401f911d0cd6019c099870d0e1651540b186b7148a385c6ff90e3055a073205cc04900be0fc41fe80cb042e013c37d83b7075e0ee41c2834705de034c51a80b9002e010c01f911d0cd61c3436387d10b861a3c156824d028d02e6027834720ee02d405c801b0b461bec09f85c2828f169420b413f809e0d1c83b80b50172006c2d180490df60edc1dc81c10c5618a4a12405f827e0d1c0248147060e044c02f80cb009e0ebc1dc82ef03c60cb41e883d303be005409685730a7645c49b8856105fa3d920efc1cf00e2146c22e81de83c70d1c0248147027e0c1c089804f039e017c06583af07720bbc208816302660054a1a94d30a36077e29d8f4082c7044c2b9853b0a3601c48f68043041904fe1a38049028e0c1c089804f039e017c06583b7075e0ee4177816326e2146c0ef8071286a019c021812d0cd6158452281e307da04fc8f641e388220f3c78981cd923e173c48e4163868e01240a383070226013c0e7805f0196085c17781cd079e345c0b183cb03c611847b78935125a1ea449941e38a4e1c348f641cd868e01240a38307022613540d3805f00a6032c10b83b7077207320efc03d09c610420e6c91f123624dc2748935125a247415981df0f42081a0a3c04f0df6051c2e18049075e0edc0278347039a058c1289077020602d405c80d300be032c1dc86c70da61b342d085a3224e0d9c0f083d307da006c02292b50ac214ec2d281e283c30bbca2d911d03ed051e0e6804f00be18a4a1282ef068e01241d7804f20ee02d40e683b9076e085c065805f01a6040c3148163049a0784208912707a20f0485885e507720edc1d78147077214ec2d241e38a7615b47ac41e187da00f4104806702661c2410741cd8092032c06983b90a76167202fc04f0df601241db83b9068e071c99e806b039a035408181650452104402f81c18ca2171202fc3d100920ee406580d30a7619ac24682170da632042b0805e82cb)) (q (ReplayFast.packedGroup 6 0x10da290d24908fa1e0228fc3e117ae2c943ce87230a3e2e42192c05305620c6419289ab046a37141028521118242dc6de452196d219f43408dcd1ba24b146de451d973e2d7c1608b8e8a23104c8ad81d689d72e845cb84eb1731143e11486428a170ca43bd85dc89f304cc27bc01904a913d69578443296e22021a8d0ad267507861a881e089df0f8433c82c312b909a60ce8269263913a618d831d06320c8418f926c89cb4ff400c928089c3087c0168075284a0d1c0e844d98082508a26bc61b25d9133606e875e89170d2c16c840a876f0d0c1db8408837f1bbc0f640ef89f21c6200ac0ef0029033e245862908c501860698889037e073c24a80cf23be018496c44b19a1a2e642f98d0a8947335c690838d1951127634d864e891f00dc075805c88d71a543a6864c886b1d5c34e913a885f00a4913441f821216340c5858d08ba12340848075085e107c235852c885f037421786c1258d10be084858d086a1174246842f08d71f2c0c9442f88ba163406e8109085d10d606e858d08ba123408480750c6a10be9ee852e883f14a4859852c88331c34a2341e183ce078220bc2750ca9104613a94d4872b0c1ca5283948807162435187d887fb16249a1415782ae4e221fbc4bd0aca1dbc2a443f58d2e12321f7c71129450fb629b8535094a1d521e4c26d216d0f1e8a093da878b1d843ad86aa8783227488943b98b7640d21d6c68d0ca10bfe18f831b02d9029e05382fe875310742e592ed1ad50e661a1834b03ad0e5613a8fec8367410c0d9437b83420a7c12743678dee0c3a1b2c1fb004208521b1c56917790cfe1e8816c864f0f9412f82c886131a94a5042f3808a116403942ef84ce462a176d2410ca10b7694f814d011a482a117c22f2505038606f80e0859f025401783070952031a14cc67d040a4c4a146cc5b26a2348a13dc2870ede199a130c5cb0502388a126c2810cc508be3fb807c842f1a548c44215806a4a0c109c7f72071083e02284572049083634c94de8417246c49982c31249081e017881a83ef0f74924847d055507b61a7872483d3103499d83cd0261078e1ed913e83c30f6ca0941df8a324df20eec02b00dd0736378933881bf037c27b41c1819e00520dbcbb90b821bac3ea41698dde145439341638926320208bd0930ca102f612d92568177179432b87890cf61dbc8498d231ade17d42fc8d7721562f5a034c56502c5018e0278d7d1b66018c02786c306321b5c1938db908e213346e080691b26045425a849f01d628bc25e846f1b5901a605e8db308e201a46de949d017606da034cdbd06460c9c1788587224e11d403440bd80c6013c6d3832506460c6419382f1022e070405e8dc91b3636e46c9915101da368c0e68dbd224e0eb40b4835b1b5609cc50f41cd88e236ca0b4c31906460c9c19283ad1b360bc40b48dc1028a28720e0c04f1afa0c9c02780630632045c36186d7013a12d46dc80eb121506de6d9804f064a0c9c23a846f24fd018e0318db282e710fc96940639b4e012c031858d29424cb436a83250bbe1b4419186d7064e37146e48dad22a211d423884732082368c6c784d31b821e1c6e6828b0b96319c631853f18e9018e6cd81731b8a11c40b980bd0046369c2258dc51b92370423a82f305de363c6cb92d7217a07e410180e71b3e364c138806282e711d422d80bd1b4e0c941918319064e11c4237816d02e6382c6ed8de71c3210fc0e0417385ea0bc4193832308e205b409a847308de116c19291512082363c36883230f0e0c9436a85e3064e05b40258173087e07340db8df71bc63ddc4a241cd9c3637ac0e0c149128906de1458c5f18b6196462c41738da20c8c3c383250daa178c0258e071bca37d47068149165d02f60278d7c80d305bc0c54063805e0742027cdb31b4e013c8a88dc8809f05cc32b80bd219e1b54361804f0b86012c03181c100961b0c18c872529021ca2031c1b700d2018a0dbc1730cae02f486786d50d86013c2e1804b063206dc22e8729166a37120dbcda7064605cc32b8325007a0abc02582e7017a433c36a86c3009e170c18c8075036e1c940e0cbed1b8906de025848d030e1b0c18c86d7064e0bbc17a94810b0a12c4089802b018d02f60278da702e6195c025832506461b2c22f8229036e123403a915108de410405e910c809f369c0b98657007a012c19283230d964ec4167821b009e098c22f910d055e123403a80bd85ce1f3405e41b78daa1b0c2e28da702e6195c0258319064e117c1149487036e123403a80bd0b16164499541b780961b54192845f04524c1c9c541739b6611cc6e6404f9b4e45ac10d804e82c7110c0db41478b9640c45028609140504b63b78198821f117c2bd40cb99da503c678404b9b92012c34b8db2809737146e480cb021e012c12b89ab1b45032e0658da6821f36cc34586791b9a11bc23a8dad1b1e172c01c93b311ce4fda065c0cb1b65012e6d9804b01971a7c6e440b58ede15a45a6404b809611d46d940859776303a025c0851c060214025832506460ab46d986d10d860c6434b869b1fba433c70087811e361c9405a8162810b0c94191804b055a36cc36886c306320c9c0a380cb0bca043c0428e210d361e0439281631c4902160258db3010a051c065812d08de043c1928323055a36b42f286c30632172c5ba8be503fa05cc34d86490e4a) (q (ReplayFast.packedGroup 6 0x16dc2dd847308de176c21895510a2a4bf405181b685d704cc15ec5bb1eb5051e09985bb1eb604cc0a384731e81051e0a3813302d6073c017802d039200742dd81a70c96191c15e932d1e810af637985a925da10c40d58e9d1e8211d4a5d8e3d089612c415e84a1083606dc43584b70926407443b83391fbe3dfc17588d286734f6c9318f831ffa150446942eb8a82150c68342bd8672323c6068b9f1a46335c19d82bd0f3a0baa19cc3390be6302c6468d1d19aa0afc19d839a86732d7c5bd8b8f0a3a2e9419c839b8f5e0bae1cd83c307d60baa0dbccf5172e17cc67b41ab8f8a07b20a3c13302d600bc01685bb0de6191c25981470e0e1ca4aa89355036e0c7c18c874d25ba06ac6878e611fca289c7c741ab802211c423784d10931051e0178133005a07242dd8647086210cc0a3418382663d020a3c4b31a1e3f942758147093e3e3a0a3ccf70c1233e2099c02d039216ec3238147030606ac218843309e6343c2dd8647028e04cc0e48183035610c4219870b1b6645c2279c647028e07240c181ab0987257c27989d4886711bc23992ec864b425c26141ab8266051c2dd86470355060e09981470ea21d5c01681c90b6e16ec32387072136554418c831d06aa4b7484b8529098a177c0c181ab891a3d120c1c48d1fb2274c4af85f313a904ce3a88757002216ec323853102661c1c84d95510a120c6424c92dc8267191c2dd85b703921d5c0a38183035614b429883250ea21d840088431027e10cc2c18133179d13ce30489d688671c2c00885b70b7610cc24c8db325b910ce219906309a106ae2b786e320a210c20c1c52d028e1d5c3b0816b005a004c00885bb0c96191c0c1856f0ab215d48288d0f025e14820c1c52d0a620c940a387570ec2073c017802d002616ec325818324820e047938389035642845e588ff1f2106ae79385831a1e06ac7418f631d722ce478041ab830a149a0c1c52d0a620c940a38757039e00b40e480110b76192c09781330b0606140c190511a1e06ac27989ca8267192c3b09239176a04cc1ea812f0a62141c0b680dd093114b62988325028e1d5c3b0816b005a072400980110b76192c323847108de15fc2c3847325da41442188e5b0a4204bc283953f093114869208381179627fa283c7510ec2192c9e99239026604bc96e8bb507aa0ccc0b64325890216ec23d92ed0c8e051c23a847f0eae1bcc1788f4b1e8602ec7a442f18b763d120a3c02d0b761484323864b0b7600b417887510eae1d840e4801125b6051c28583250a62160c283849925ba0c841968331081a0ba415643258b7600b428585b7028e497496d80110c8e192c17887510eae1d840b581c900260c94292d0970a690c96190832d06620abc156924105d210348c98db708de371c6e781df9b8636bc0a5c5cb2776374a0a3c761028e191c32581c905c63c243178757039e00b400885bb25b6052c2c19239081e0e041c4414b8b7600b428581470eae191c32581c905c63c6c00882f103be05ac3178e771de63c64145814a828f00442dd802d0ec2051c29083250c5e48e2290c47508f6119a192c5210b7600b40a3850b25b60ac4323864b05e21d442db82ad06620c92290c5bb005a051c96d86470c960bc43a885b7065a0c9696e90970846141c29a414785620044323864b0b7600b417881df08721d443ab876102d60724009801d001e16dc920852107020cb4194831b064a4b74207944907a24b6c2858583212e130c2ee81470931077e3a887570b76191c38381df2aa2143696e850d093114863b0875121ee192c15886470b7600b41788757064a103c205832125b613262c19170828f131404384c90a42149428f825b1e023bdc0a38f048a4b38fc3488e308a43389c7418e751cf223a4743451f9306255415c897089933bd47938f2b1c6a23a478e43258ec2192c32386f30b76073c3ab816b03920e247968325090a3c7a192cce1064a132415e8ce719be1e5467544c99866301c3d68c26864b338428f8b9285e31d5c3b082f106320c8c4d593d300c60ac419288c10816361c6c68d851b060f945fa44c1805a018c1928d7c82d705ac0e7802d039216dc2dd864b0c8e1304264850b88f211cc23344c98e6a00bc0088525212648fc3c3915d0eb21d5c3dc81350a1628dc1c483cb1e4d05ae0e781c90b6e16ec3258647099214843ac87b70f721ed40b5915f22ba142c218852787123c9a0b5c4730992073c01681c90b6e16ec32586f30c8e05ac23c8fd88a43132439a8709039e00b40e485b70b76192c37986470f060c8c96e852702d5132623e85570e6a1c240e7802d0392003c2db85bb0c96191c371852508621484155832307a64b74264855d139e27344eb84df035514963da909b06360aaa290c7b50f721d5c3ac8471039e00bc01681c9002216dc2dd864b0de63f54290907308ee157424c84b309aa3f640d5c95f12ee26944eb81ab137d14860e7864b071105ae39a802f0022069c2908c29212648fc3c3915d0f121d643ab87b9026a142c51b843102d514860d384790a421e243ac87570ef61ed433986750a4905ae562838902d62a62292c431034e55f44d289ad13ae25dc1c7816a8a431cd4290907d0a4a0ca418d85df213610c44d289ad13ae26fc4bb89d5071e490a293c00f0992045c23c84731fb1132621c83290efa11c42ee8fd90992) (ReplayFast.packedGroup 6 0x44446f44577804a097c2bb45f5807240522bbc13d0aed17c600892208bd7099c77e45e98042409a2f3c3e328e9177e3ac86950ca1176613386508b8b00e42e2437386e6094a2e7c4612abd171614588f2849b096c12645c1802e4ff22dfc62f1d8516d601f819d04d618bc9fe82068b63097482b45a58452486a2d1d2e52a65167600c8091285d0a966cc91a28543039489141e3946245b2070c62f033a4ff415082a503c603822cdc69522c5089e11394be8b33201c00142dd82760b722cac25d2409163e12e91a2859b0f94166457b8a0e175413b41eb83d6187483f45798af22c3459682b9167915e62bc8b0b05762c522bcc2b705862cc22bbc2f9052f500c14b45738f221e5c50840b38a620efa056c53d02924f22001c0b3000602b22b8d39524750e464db89330722269a1a2c3d908fa41f20e3c345038e4f1a0fac1ef03ea006a2b6c43120a6347a2aec24f176a46422adc779213d156618f90e886330c6403182b108110c86190832d0815022e3078f4901163cba235c5bb08d5155e18e834509d51556190832d08110df639b83cd07660df22a9ceef04ba3c122a5c3cd06f915262a4828705023dea2a4cf7d05163ef229fc2a907aa43c2297c1e7275514b60f3914f0559149e44985b08a43026c470451d80464b0228ac25b283d03be1a080ee8a1b09cc998405f80ce017a285c44511d114261da924e899f1e6c26744a181d21282283c5b522f906ae37581aa87d70f4ca28405585aa0faa000c00100a906d612e81b489e7088c6f644eba99e4432267c67927e113063859442896f098c84344b1a7a64042250c0272395126612f8a2a8867053475443af879a0d0c1d7840a881b0d0c1e683af0819108e37b8737076a1d8a1f5c3dd0cde487a1efc26d04a50f2e1e782a685570f7c15543c3863a416a1cdc5cb11e50dd68a38f688677407443b865a8673485432642eb8fde43f215ec6fd0625089684f87510ca1072e1028214837b06f40e5801a8393011402084ce83330c7c85340dd8aea522a06bc37104da499a067c5bb1eb616ec2db80dd04ea4a640678f6d0ca21a2c7a240cf81ba16dc2dd929903923d8c0678ea101ae3ae429b8563057a3dbc3b781991da6161c7a240d781ba16dc2dd929903923d8c6e38dc50b5216f406780d725ba3a8409992d52a3214e4780812f093612940a082251ede0af62c28f44844b158c013876f0a962264451886d1002106c15e91bf1d05035e7ad82eb0ea609d475090b706721cec19d8f63044a3ae4a8c87bd0262475424080d686773d142b8951885d709d475083751d723d6c85b8339044a3d8c2388f44844b3b4c39c881311323d14345869b08ea3db47b783631d0503762dd8f5b01ba16ec0678dc71b8a16f4112833902660bc4a27919305d63a0c7b187fb10a63d142c3846f22e23cdca988f5086731b3c3a8913085e304cc95342eb8b76371c878862f06f209f4099812f289e0504741929101023cdc01a88a91c8108962dd85bd01ba3c9c0678ea10b523ae409d822505d61b3c3a882f11d420ce4013841b1e8a161c299846f096a3cdc20f843f1c810ce624d849f0a66160c7a842eb8b763c9c75c80cf1d4204ec04682eb1e023d142388f6308de3cdc23a84731d06541c7b642f190d6406409342eb8b6e16f42dd819d145a4522112c35706b643c478040dd8b763d142dd82f11d060bac32586471e4e033c7508ed3027a371c6e28f5b0eae1d447b792dd07ce11c42398f63022e3db40a485690ede08940cc857f1d722d34671842301ba0cfa178c5bb08ea3d12175c5bb1e8a16ec7ad85bb1e4e033c7508ed3027a009c2d485370ac615fc2c285711ea23dbc7b1849f07ce089474182bd083621c4412943a857b11ec0ed42258b76033c7508f5101d205240bc8821100a471c00391d2841700e40a4807b23a243820dbc46f03b5033e15e80cf036e14da0e4c47105e106de2dd8dc51b8e0af4067875125ba12a429a418388e23d8a067c5bb030606dc0ed8f371b8e16dc6e282bd05e23d442c285710b0e3dbc7b18ed3097a072475c912721a241f4a9f91b90a6212a496e885f1e4e0f9c06784730ca23db4138876f081e3372067c69f019e103c66941c98b7606dc79b82f1057a15c47b185871da6158c0c181db1ea216dca0a8145044a22649c98f271026001c1838275253250241de41b788de0bc2066c02f060e09d406641838b763d142dd94e11eb505ae2378f36827f086c03a413385ea026496e40a3863a0c3c970401d8c8e192c2dd81330146130409f874d0eb205ac017802d0392004400e82e905d611b40c1858f036e082c78842eb88de0074323864b0b76028c260813f0e9a05ac016801108d2119c2c581838fae526c28c850c803b16ec2db80a3027e00b4285818325b61f14323864b02660bac3ac802f039200741e581b724560ce42278f40867338f47998f5f28ce3c420c1c42b0bb504fe09985bb027e3d6a0a3c039276504fe0c18471027e060c051813302d600b42dd86470a1611bc9768f591ebe4ef4799413f82663d82051c64703920bac0a38133005e00b42dd80a30eb21f0c09f85910b1e343c261413f827e06de7678f23027a3a72051c0a3036e0bac016844b087a073e2378e36836f028c175802d089638e2051c133036e028c7a041b7826600bc74e40a38c8e07241758147039e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d2070cf4303c636cc7868db7013e03842408ef91cf645643fd88531e82120473d80fb005e3d0c20e95311e7e0414295423daa623cfa0f1cdb31e1a36dc04f8f411d32078c71c93d51e7e160c2408e7b0a6a54648cd853722e21bd42528f1f1e961d44320843f0db20f9477c88d10dd63d120f1cf411d3236cc786809f090239ec0f18eb123360da47a58f45047a3c7c06b93952a32126c2c1843d0ce23cfa11ecf45013e120473d80391e1a0f9411e8f3f08821bac8c38ef9110218bc4009234847b3d1404f8db31b6e120473d8f0d083a160c8b892850c821bac77c41e3807202340a6916d03c61fe409d88131e3e04a43b0827506ae42dc1dd90f10cf20f8477c835f004e08f204fc09f1e810b3621d824282730c4c37e875d0a71027e04f80d5890239ea04fcf0d013e04e423e8f4301aa082e79f95591d9503567718f3f01aa466c7a5803901ae3c7c12f820b1e8a11040fe82cd230e21dc422420b9b6e466c9e986872a6222044009049204619ac27b814104fa0d1409786770132174c36c909f0eba193209cc09f1e7e3ac421d87050e0103562fa8ef8813f035423e809f062a471401c8ee31e863d1474c843d005216b409c8ecb23921fe4414886d0932106c78f849b272904e62d680290b0614d4a8c849b1e3e106c8218498813f027c06a8db71dc638e46d9813920663b2c38187ea813f11f47a180d5238a00e46db8ee31b663a643068f4b02723b2c0a491c90ff21ff4412868928c604f404f8f1f0c92035c77c41398d0e160c342853522e614dc25284ab22a61d4436c82770492233a06ac47d1e8601e420e803904160c8c0b3843320921ff441285fd04ae4b1409c8f1f216e53547718ecb1e8a3d2c0fe83e9127603544a1413984be3e547d38fbb02724ffa2fec41d0072082c191843300f2059c38a8ee31e8a00a449e85fd04da3be238ac41d0072082c191843320921fe441488131dc63ac45e78ecb1e8a40ac00591dc864701e42c18ee31e863ac47a2802922da4a142d687f9105221b420d849b244a3c7c31c82a389323a62105c47d04163d0c7718e391d6200840fd843f1445082e34382a30646095c96290b71e3e097c7d38fb91f2a3eec09c856904150c8e7a180790d0e0a8c0b38461086641243fc881310521c5419187610c9a16a47718eb11d963be4217873903f2470c74c43238e261d5c306858121960c6619183188e27059c38947158d0e1c541e487128e2b36cc30647138bc6103c4a146899b663b2c30693ff1e9510ce0a48432854711842c18109054610647a18db31d623a64342814d011a1a2478f46718072461c43e8881110620048ac8fc507de3f1a1b4c1a70d0e4d9c46885bb0c9a0da4208875d0ea2530c91c464184d618bc338864e8a5751a4320852a8e0b00e438244f382ce25140a281491ef1134606f84d086d31c2c199832d0e0e37bc27983688e1b024c8cc4705a91e45b2381c039203a4724380c47d1e8519d640b87fd20950d7e33a835e8dff3ed416646eb84b61baa172c2e503fa38ba2fec1fd00720d7c13f87f90ff620a44299227262217f4a8546f18c5e3be2375c03906be09fc6fc87ff0ff6212c42982c90be717cc93c40d586960352374d3d51d010b3634082cc8bc71bac78f43158bc608c420e84670629178e2f186e91cc91bae2f38faf1f511ba62f18e5303fa393a373d4111e99178ea8d8fcb04063eca172d51b037507860c7819303c20b920fac1f50bc51b9607d911700ea12b423140d188fa0342371c1410286434475d459fa25e3c0a20bce29255e3a7a1c1c761082d0b3e06c8702837b0b3c9e6885f282d036e3b08275060e0ef41df83cd0705034601790d101261204903816d01b6034489e93d10b3e06740de91df2472194a370c5f70f651a2609d91388be31a248b14105821200b42dd822322a61a1c2308aed04ea17c408287210e3a51a4187452b8b0651cc93b84ad0eae1d7418287250a550386016826b01c11b6e90685a923823c0a36ac26b0c9d1b469d48f048c7b187432983d50eba0ab490f831d22410d86811863d0ff6172442992d284f309ac31790f104f20d82365c27d051618bc77e46c380224a92360c26d242d19ce9df86728d6f1a3414a8267049e4b1442786af852a552c23e954c8d570b7475046a9811a04ec0584693811a1922341c6990562018c34285830a6a45cc29b84a509564f8434146918f26276a347d14324810a4e1338292871712cca0889ca81bb148406e437fa27a05b2149d10113020a4c00b82e5010e0fec328815106fd0a8e8e2950d279618e20adc2a302b60e2a342c5830ec245cc32646838ea248e436c8019119d19d63ff827f192919ce8c9857502aa04c406c91d90ac119be26990fe8cd70de427b46638b96093232ed0b705d9196e8258143226d1926012922c8c87067417641e38072078a320d50f28d518ee0a1835b0272049231cd55328da42eca2246358042050c1018fe68c4f03ec4319116834b005c02081a503a1189600290cc8c473af48688ea48c3b09b4a6a460d8d0e1d5c2c08b950c19183e09e93fe8c1b458c87185b30eee425c91e4609893615da303c3e32875179e2f38f1b07ce3c22302c0250369180e14093190c0320fc89245ff8eba54ba2adc56f0eae473434a871f172a1f44252855b22c513de8249023028209f427b81348bf3) (ReplayFast.packedGroup 6 0x6ac03382bf1ede374c16984c3273617ba169c4c908d906360e18f4105e21d840958f2d04e248bc0e383888257070c7a0876104e2027c849830d033a18bc32785b5003a0e9c1c6840105a6463c306818521a103fe236842d0b0603fc8ef812b03190e9e83d88cd21b10c36138864f03860eec0d583f31e821d84138809f212600740338f1f0bfa0c34306858308da343c1d345fd8d5e3d142fe84c28d5f18342c18d0e80cf0fcc10d806729d20b8a2fec46d0b0618321ddc1c304e2027c84983bb07190bc63b08751070221a419682f080cf0fcc200806689df24d4499879312710eee83d94f72135070e9a681c2857319fc7a442b792ba0adc27782b8856f270c15b89988387027c24185fd013e50cc7a086af0ca2070c1dd8f4a8387011401681c300da061c29b41c3838619321ddc3bb0b0611b468784f68e2709ac32845fd9e9617f47a0864d20a21c0e2c185368e0343b4a2546eb8b9631c2033c21b00cd1b5e33d86811f991b2631786b78a7e487a357c1ed0b7a1932033c06722451836357860d14161e5450746af93ee27cc3c989f08d23275434889d68c8719f4a0e41bda7a606f22dac26b0c8515b62f2856c8aaf4fcc2da43498692155a192c6d70649098612c826081bf004406f4649a0a21922297c03f10e9123e221848e85a70b4c297468d8b16536a284c6f70a11169e2db85a68d13195c68043a98cae0ea205dc53d01750c96364832484c319f41304403880e100a247c01f091d09ee33f827a810b158c04240618a360182343c1cd03ad0ae615c898e8d0b1ebc3cc89c88d0744f40b74677a34e40b411081d28ceb00b4466909b25560d5403645ef93aa275c2f789d28ce34aaca25449787ca3c7a038c02d00e2138488e405f805a0cbc18e821125c2017c891439387ca0e4a06fc49701bd13de27b89d881ff03fca5740df81be134a335c16f03211926466905903a519065a68b4b0f162d22033c0f500ce4b8480d45fd8bfa19043d387ab142119064e2879f138d18e601180271c51183e87c94b325f21eb4509451f919a42ac0e942bfa70e3fba15ac2b50a3d0ace4ae851f05660afc4cc42b5856a25a4159899887770eec3068a0f0f1e2832306c7a90f32284a15ac2bf056a255a1ddc3bb13e90d1e016840921ae4f3a10fc02d043e0d1c036438d871a18343d5879b142518365058797141d17f65068a0b0f46270a2f8c5592a210e4e6528c85072633a22e9cab9156e1e2c55a45738f1a1e9464c4545a76e15cc98a89c48a57062c50c81928a27284c4a7854513d50e7e78d839f1e5913e65e289d089ef275c3c589da873f096c783438d938627143c989c8870f320c64e8387199501264d18049071a0e7c4d041d9833a09ac0ec44cf99c2419c6a9879719bd032e67680cb20ca133c3cf8cee874f25dc4d283a7071e276443489ac89eb3e2409d8f96845f00d41174001905e201c00044f387ca0d7a23ec00701010eee4f8879f13e50eb67a28f3f0e223d2a1b9c04521450da601590c086470bfc99d4311863a1022180c27f02924c7a14dc29b1dc10b9664b8f1c813f11e404f42a583fa44b204fc09f1e5d0a86440880101010a5607d802d0126053c9039281054108f61728e4084171aec18841eb832e097417c8025054905ee136837281c309d418040d5893603462d4841a813f035404f80d11b6e4db4346817b1e824f7c8b7933f0ea211f407082f11d6105ee04f80d11b6e09c49b6868d1e824f7c962916f267e3c7c7a5875108fa3d0c0f58ecb07ce1c0c0a48569103e05ec1788bce83d745bc15880630991034604f868d01a24f7c7a040d19e82034478f809f083a11f42408ee31e8639ec01c81eb0d6e3d1477c825d047a3b2c8e487f90ff620a43f791b71c72082c8e28e990b5a468a11ecf431dc63be40cb8f450072107401492850b5a0a5479f85830a6a14dc24d9239083602243f241eb81a2120473d803908fa3d0c7718f1f013e1a340f58ecb239205243fd87fd10a6209411e8f4b0ad20f9c18a817d027a038c74c83d721a20bfca9893c722563cfa11ec09f0562018c306823c862b15a49fa41eb890239ec23e8f431b6e027c1588063083a1a0c0f58f3f1df2065c14ac039005254c443c88810fba2004044918d209107ae8cd814f0d1a0a54133864f22ee13e40d083770d5e1c2c0f5833508020b82068ceb101a23d02092d01b00ed034623e8f1f01a2027c20e812509023d0c73d8ef91d9619d4a1b41258d1a4f8413382ef024a0eb2068c48101a218e473d8eb101c33d0c79f843b0e090346758809f09021a3420e80e122ae0eb4962812501a239ea092d54b0d5e0a54abc81eb05c1038604f84811cf6099c068cf1f00723b8c74c86051df1027e23e8f41062a03847658f43013e10740688eb1028a0c8c94281250ec209d496284810a6e14e427985130b2d04967a1831501c2027c0688eb11d96051478f8bcf03c6049440b87fd20960352191c5bb090217c42088712862b03847658f431e1a027c20e8f411d32120473d8039239205243fc87fb0ffa21b44298825064616a42dd80272a624a1420d8f3f09364e5491e8314864717c420883159e96183c78f40e181c23d020f1c35706b643c477c40e181c238e404f8f4303c600bc20e843f0046120473d81051e7e119425e870509ea273475880e326ee232a082c4ad0b06)) (q (ReplayFast.packedGroup 6 0x19c77c85b5036a06ac3b780010cfe3d0402681c701430f2477c828103863b8c13a90b6809b3d040d580010cfe0ac43b7804d0f12027ca27910527d202641ec8b0101963c7c1f28ceb075e0f342058c9f069a28ec0508e9881971d84a8c93950b0612d437c86ef0c9e0ec406541c79e821e2402681ab0ede000433f8f1f07ca027c0338ef90b6a33ac5808eb11dc604ec12f8e99038e3eb423d82bf044106d63c2915d28661dfc849831b03690afe271848b27c908ae849831b06720e4a033c2b10502019c9a88ceb078608aa149c281038508ae158823905020f2c63c41b58d7a41c41c940019e1a3d040da81ab0ede01343c4809f007a4f7c78f847b04561794000422b88ce3f64691915d2866424c25141b58356013433d8f41057e11ec78680019e3e0a4c01e91331c723d147978ef91d62008c2e88ee300d2000479f8fad1d31055e2c1955d021208ac0ab81b503210afe9ef8f0c85733bec98c8ee4856b3bdc98c8ee0844334f42328d22838f045c61b41b589c6102a000c2f904ba06d41ad813b024e20640008814809b01347a1406798f250cc629404d9cf606ac0268f4100ce19fc3b78789050e070c77c83c91e3e0f9412f931f1e3e069c04f8141029a3ac4868813102723a641ec82208387070c98c40678f123b8c6d98066809b013478641ab813e3d220c3c287006a4bea095d5031089041e14586010b61028e2c19518809b1e24158806300ce027c7a08ee31e923d0c6db876f009a041c08280a3075a3d1410c85ad0cf6358c8288d76820f01347a1809f1e921dbc3c482b100c6019c7718f4127be3c7c74c82f90256229c0d58f3f020e11642414107893e15943c480770b46041c15a8c99192605a40c380ca82573c7c7718e9905f23d0c04f8f490ede1e247a282190b5a19ec6b19195193d01367a1809f1e921dbc6db8e7b0f120ac403180671dc63d049ef8f1f1c7200d40e3804d020a3cfc2b2844902563be4133864f0ca216cc2dc84830ea21b64254917b0852045c5648c1307420e9466c9297192104ae0cb828b04ba40fc095814105674344758404d8f120ac403180671e82027c9ef81c71cf638e401a8f431e921dbc7718f1f1d320be402682b304ce193c08b86510b72120c1898c9108aa0ad62b2849f193214c464942b39d3200a404f8f491e3e3be40cb825d0c0a415c7588839226a02243ef404d813e4f7c78f8ee31d320be47a18f490ede1e2421c8449087e3cfc79785830566013464f8313266a4b942dc86448567027c8498536809b160c21c8f1f1dc63a6417c809f1e921dbc6db82b100c60acc64c85730f521ebc6518ca1190e1d4439083f3009a0ad420a8c9a856b186484f84c5086d0ace1859335068633820e3ce391e86027c7a4876f1dc63c7c3c48f45043216b433d82030896358c5eb8d23038e51fc93b8c9f04770be474c40a3845203ec29088db21860ba40c481f107b6028a110c2f9193d08663bf9093196d070e41f8664835750cc9a890c2830b45749a88250825705345de93210101047e94f80ffa6422ef2053d0571df9028e13382ae80cf070c04f806701fe00b405190f104d618bc1ea921f055a43648f4831d00861bec1da91df0a12024c18740a39e9603fc0168067013e070c84981ab014603ec7a087510ec21d74a8780a70db24b740cf864f0c4e14c4a4583990a55029e190838c814703fc016809f0146088ca4684828147028c0e1822101fe06ac033809f21260864848837d02e2027c3068531030a13bc0958a0b134e26dc4fd89e10722253436f833d023e029a051c1c304421d743b080ff0356019c04f82a9212616ec32585b705e204ac05185dd071a42444c18a0f1332269c50189b70cbe08ec1c78fc28443070c07f81ab013e424c11085930c19088607f802d013e48742414219838603fc0d5809f21260e320d5c1ab0432088caae902d234e19c210cd07b0ce906ae01685bb0c960d4c84d88cd0e01063667084cf031a1eb43ce8d76831b133c6708ceb0f2a339a095c6d71e8903fe033809f0386424c07f819d21e209ac317873707aa0ab41978331063a04ac0c6838d1ec2193c32e801d026653ea0c6c26b2296426a095c3b3078503fe7a58f4101fe00bc0e1875d0ec21d44033809f0552424c0d5812b031a005419086d90a0e120a0c6d06b071a0adc110902c82571d740c6906b0e460e3207fcf4b01fe16ec0e18f410ec2019c04f909302560864848837d06420acc9aa860d030a13bc09882b51e3e0ae41c842b589ea3c22159c7610ea2027c24185830af6149210cc0ff03863d043b08067013e0aa4849838d03560adc1108f1f205a0f942c189c30d0a27020d5c0671e1904ae8a580ff83863d04033809f0552424c07f864b1e96027c849812b031b06ac30685831a1e11b4348412b8ec20e3483d909b119a5544361831f06360d542c191350cd503fe3b080ff1e360e7c15a898312e2417415d897481ff1d743b080ff0a3e0e34848905d03a503fe3b0809f05e203fc0d583c3064241748ad82d3056a10c47e540ff871a41ec46682b307123c2200ad50f012a12a400a80c680cf09c48a582710c9e070c7a0812b0ec209c404f801d00ce43c4317828f052216d41d3814f090603fc2008e0f066903fe0a7829125be3dbc07f8e0f043103fe86c80ff0ad9019e0e1801d1e8204ac138809f031a) (ReplayFast.packedGroup 6 0x453c807437b8a2a3bf20ecc26b21e218bc8f481d906f60f54a8f428fa1a238aa069c2730ec24fac97380d3244903de3fc8813106e4694090409985460ddc8c98099003215d40aa9455029e48cc29a91770a6e1bd414784b501ee0cd42009344885338ac09d8e28874f4e648de90b909520dfe3a8868e840f00bc31781d9060a081a1bcc13d06290dc634c80a08163097453740a9811a009417c813b2152205440380b109e202a21b6c021003e3e1a1a0c69d27bd0b8613887570d3a101c14487d920d20b842de94eb0e510c7e8e0939f21b10ae67928e9f1dd23bfc3028eb685470554098426584ca53ca142d177003204ba141c6ed025d0986145912484a34574024424d8346093a108c5991071042e085945883c7099c12841c584da177a09ac26d0d820dc4129801903420ab41ed813482c704c4097836d012e0e9a0abc71f08c21a54aa084eb0c960c7419484090fb103960ce90f1005a0de426c813301ca47a2093cf671dd24c6477f404b85723d5201dd27123ea42a2019c02d01ca01b2000cf0d00663d1c04f803b08f611fc01f80010cf23d0c7978f49009651e429781c528ee4d9c34a843901c63a6479f8ef91e96127c25e8281224a1594aad88be80973d040198f47013e3d2401d847b1e5e36dc01f802d0002012c33c839f1e8a4af4942821107fa1d5c2e5831f1e3e51cc1268eb11d323be40f1813b004e09ac29c81270ca6126c40a85a910de106a019c03b0852071c13084291e8239ec0ab8ef904fe00ec00086791e5e10547a48f47277e1a547a18f4b02c600cc79f426188523d0473d81571df209fc01d80010cf23c7c0e38f2f082a3d247a386951e9600cc79f843b02c63d0c3398eb10a2a20e441e883710a61ffc45e926f2522501425d81410eda15d42b04163aa62239c892415b88ee3d0a0abc429007604269b38f46814752ac0b185348077028c01d800108f619e477c8ee31cf6065c12c8f47013e3d2482b8839105640ac7a2869508ee055a051c0a30076000433c810908fe3d1c04f869502af3be47718f431e92180c7a5410980763be473d8ee31e5e096401c8f47013e0dfc7a440a380763be47718f2f1e8a09840d58f468077028c23d80a31e82055c01d800102b6012c7a3861d04da18a4315837b00ea36dc80d403b8146055c084800109023d1c34a81c508fe19e47a18db51b623b8c7a48f2f1e3e3a6479f8f4b00520f9424f8565087612f43b785471132227c44d886d118a2244429887b083644943d887b3230e13fc2d585af050a0a0c39f8341000e00ec42a84910d7104260ab80a31e82000402581090d2a3d1a0abcf4100020e7c1fe8f410002028c24086ad073e1d5c23f86791e863b8c7a48f2f250a3d1478f85ad03fa172c17886111e7e22d4a39882905450426084858302ae118420c434d86f249948c140a3882a3d0400084291e8e028c1a643c380ea50d49d6434d8d2a3d2c73d8f49050e19e4216847708623d0c78f812b0785028e00086951e96012c33c8e7b1e920a1c7718db7085a11dc051834d1e863c7c758825f07ca053498f442d9cf63d241438f2f085a40ec78f87ff10960f0a218c4590ec2187431585b90c2e0bcca558a330a710d362c185350c6214dc8b984ab0ea20d32216d3bf090510a620a8f4100020e7c8cd86ac87370a1c01c839a882b027c7a3440b84fe0a1c78243cb9dde0a1c73941c5807e00ac07d931a806700043c4839f0b76088c33c810908c20714461825704ea00cc24b835e81ff03fc8ce42f3805603ec179439f8d66027c358421188fe3d0c7a28f3f007e00b423d8463257a3cbc03782110d1100061e58f47073e11dc00043cb87963c321e9c49b23e50f2e1cf8f47000211fc73d839f1e8e00047a093bf1e3e0f941e581ab0cfe3cbc143803920761ffc3fd884b10a60b2412b864f2766033a1e5c39f1e8e00047a093bf1e3e06ac33f82870786211480e903b1e5d0f0e1938ee287770a1c33f8998876b09b48d643b39772469c82c905125450ebe29f9326874f03948bc439f9e960e7c7a343a588ee3cba1d0c57d02aa464c29b80d9031e1ee42b0439fa3363d021ccc6c923d10c3e18791fc87270534758439191022004948438d893605b21c4c023239d0dfe2a4903683670be40d9406787c6019a0dec09328ca06f21a9c5670c0d0ce619c90d0869b175436c433d886601ea19cc02f240e0dfa190c56724bd05b68689207283205b2020c5892916010446d431f842216240a780e52192054c84c430f8fb20f4c3e8430d863a0ab211ed51b04790bc6923902885a71fdc88c42bf81da159c27f4293827a285a115c31f021619ba112c0e91f1a397a110c7f9100a20a42bb40418086010486440df8032037a0e3c4592999070e2a98f2a814302847a1417f84ce089432740a182fe3d0405080010f12027c0d5876f038e3c7c20785e703863c343c4867f19d61e148ae822a83871e2404f81170385071e1e490b704ea3c3477c8ee30cfe0a4a0e1cceb0cfe3c320dac76f287105fe000817f0117027c23d808a82ff02847a08001013e3d240bf8789013e4f7c78f8f490ede0f9c08b8e7b02922724191895282ff095c13882671cf63b8c9d78ef8819705243f491d1062902860008eca80cf039c0bf400180023d0a026c79d059100063c4809f03561dbc000867f1e8201340508f1f07ca))) (q (q (ReplayFast.packedGroup 6 0xac4091828385ca3daa091c01108de076c09141699e7a11047ab4123802211bc15882e500223d4c2378c2d1e7202ae77680ab1d4500467a080111d95004e24f80a48023004473d8f3f1e8a004c78680011c721134036c20500460852009cf451e7e004c0368e39089a11b47a3827123360eb432489d680db0bdc10d86e4802739ec7a28f3f1dc6004c71c8035089a00848ed8203208e3cbc0918fe680273b8c73d8db70cae03ec06e852123e2064c7a181891e9601b494a876f03b6118c4ed40119d3239ec79f8f4505c2004400941238fd6407403e827d05163be47a3814122ee11dc00c8f43025e0e4a009cf0d000238e4102844d08a9004673d8f451e7e3a640088f47002638e401a844d22321fac80e807d04fa0a2c3784013802239ec7a382711e7e3a6432b8477005a086c7a183f9093e3d2c1d683b300261dbc4cd93511425004673d8f451e7e3a6477180251e8e004471c8477089a03ac1018f43217a08bc0a0814d04fa0a2c75882851df1004674c8e7b1e8e3b8c0128f451e7e195c02284771e86127c22385ad0026106c4358123203a3ac403f8141233604bc14181311e960eb4008915d0ede13a44f382fd02d2144a170cf451e7e39ec79795131e1a3d1c1708f2e878319ec89442f7808a4e42036cf3f1e8a111c01485ad1e8e466c7a583ad0cf601b471c80350406185445a88b3117221b43f087f50836017424d84db09da4e64a6b8f4280db3cfc7a3919b075a3d2c6db8657005603ec28380dd008a13a4290806d2a1e06247a180a10e560b5426692950ede351c63e8a3d09b6004a091c027011a05340918815100e21bc20d85a90b5a3b8c10d827111c6074c07182f682470234091812902760d5c86a8f1e802701147a2865704fa0a2c77c82ef08ee45dc0f1862f1e960eb47a1801303464574771876f09d216b43958d672a9234e20a5c14b052a1a7c7878f151cee3c2c34f84410b9649e4248887f1e26231426b42958b0e11a4246414b8b0e522c14a83c102963c2c6d7850687833c546e38506829700e42c380fb031605048cd93b3029621f478784911e260f0478d414b8b0e522c07d86570d3e11c428391f128661c2c0a58dc2810b161ca458295010a3c546e38520852b39dc6c88520810b172c2c3948b01f6062c1e8814100564c0c440880125220a2c04284991b523bcc14a819d08e21a0a24cd48b01f614849738a391b4902169ec81191e2e522c07d852123e24b9c38586bb0d8a1c1c3848dd31a921d8c04242b5887a0e6a0eac67d093e009c1588ee10b5a07f420d8873105e20f43f18499056a185478e87110ec209b49cb8f3c80c300b4317819d04d614fc35b82ad21b201c40ea831d231e448c030922487e716b40fe88b708350fbe7a08f111cfe3d6c74e8f4d0dce11c498185cb004e3d6443c887f10fa220425e886d118a220c400841b0b5216b4a718ee71dfa1b2c2e28669252217ec2a184fc85cb0fbc03186571e5e36bc73c8ec91e161a7c23885871e6a123423493df05ca09c410d92df23160b8c1f984b700be0aba172cf2f0d3e4f7c78e8f371d2e3cc477085ad098a3bdc17794e31e7a55448ca856505c90fbe0ed84131e1a3c3c78a8e771d26172c9818027093e21e443f887d10da2314441841b0b52124478984d722c60fbc78d44d78cf21a6c330876f1e3512462388f0c8827076c1708ecb1da63b34746847109210b860ed82e11e8a3a0c7508f510d3e11c401c8027093e3d8c8c3887927be20dc4368f27083616a4a71864f1e0209c42d88eea85c3076c32b84130d3e11c42c3848d08d24f7c170852f092221e47368e9f1d2a20dc2a384d71d1d151e2388e9f0d3e195c138802d2316045c1d593bd1d4d0b8634f8587091a172c32b8e7d1e424c0c43c88370a4a3bec2e285b10cf63b941708f568a4b3d3c34f86570a491246013869f093e14bc43c886d083616a42d6864f04e21242297d30320523a02248c69f0b963ba4739953110f220dc436841b0b52538c32783591db6095c248852b8cf61712209c5cb03b6195c73d8e991e7e118c981849f004e21e4436841b0b5216b4771827105123d2c1d686490cf6346c2e2841328c245dc77c44d78b623a4417794e304ce135c753452585de538c1338f5709af135c08b93bc81574c0c014849f0155028e0518efe8a3f11142208e3a83ff3bfc0ff8f068a130674ab290d88a0f1484a4544f584ce45dc16a82ec89e3231413044a384fa0a2c2df43f98d3a48aa1e1c1a122ed0786203922b29360782024c1cd009105562d684c4824b3c8475986051df502be2ba919302aa0224057818a81eb128c17440a38ede3c1a03bc45900ee03d411488a70786028c9ce85d702490b7e78e813d1d2d09a610d802d00da044c137821b007a0c7418d83f904d20b7a277c21b005a4bcc13194af21b10e863ab85890a6503661d0919302aa0a8c1ec80d90ac10b967708f311e6e0b9474b44e385363b8479b8e971e3a39e477b84cf004a0be414584c5032e388c41c85ed23c9133e2618e78856b0ad478544c9a0ae3b0a262c5b12702163a261cf1d1dc216c477b44a387f2534224bc413233e456a248ce891de2415c783448b9ece45b43114431886238fa240c19d04d61874329875d2241119e1028454861b0c348c74455803e085221bcf2304be3b9a218ce291c6a38ac2148d28885b) (ReplayFast.packedGroup 6 0x389c3748e78801b00c4006805880270fec973818f29324bc408a831b2176089c13282ae801b00d42c386a5091a11c49bc865700ba037408e800d1eae3a6c7988f211e9e1dbc17c80131d664e7429b81390f0a42d408dcc9f19321ea465040139e421a9408d808d0276049480b94e304ce0c5a006c5870d4a12349bc805d023a11c406e80210cae003400981611d2e3abc79e939d0ede159409c878519320be478e4161897a49c443c887d10da220c0b0939d0a6e14d43ae849b096a106ca9685a927c505867458ebf01d6127c2b284fe823b166c3ab862d0805004e23885871b863adc0a7939d0a6e14d48cd87850eba42d47b484b5031a12542009135066a53ec1e1400d801a3c9478e806923363cb2006c021006a00340098e9705f2127c046813b0d5203fe8d590a88027053425e927100d221e443e8805113a153c3b680ff1d4e03ac00940ff880e5492006c11b1d3e0ae417c849f011a099c17686a9032a003206ecee11d1e3ba477284bd24e203ac00f849f10f221f44368883083613fc2d4856506b23bc202ec4710b0e195c79c8ea306da3d947a98f29097a49c4075849f10f221f44028883014a140475d870f273a434c203915e80b3161c23893791c7638a471b8e3f1c5e49c431c849f10f2390c41b886d02c2106c71a85a90b62538c71840418022016473d80151c7200d479f8db700823d0c02e8f0d20720a1c1b287fb1dc6214c9578f2f09623ac407f8f4b23363d1a02ecf470d3202ba020ce7b002a38e42ba802300823c3488f8365106e3b8c02e93bf1e8d01769198eb11b6636dc78f85151df23d1c13583a68083184c0208ee30aea38e401192331d6200d46d98db71e3e03740718f470d3214d429b849b09521cf43a8909f27c2193c77c8257032e16c48ff8839107605043f7886f0fbe21840c7805d083604741f092ac81bb15d407e8f3f031647c40ac8535298211dc232943f09b9016673d8011002a38e401a8f3f1d3203ac00f80dd00b21fac80e807d05163be4075801f00b21fb4436849f083608347a3414b843a101c351934b23e20b9c13194eb0229037673d80351e1a084c02c404182c23d1a00ac01508be51342c3846f08e2010432b8e7d1cf23a041fb8e888083117c2c3848d0d4a11c4237944d0cae01047988f3d1e6a3c2c3b78565050e31549a88d108083117c2c3848d0d2e3d4c22f8587091a1a5c237944d0b0e11c429a93771eca12f467f85651ee5005679f80011cf608a40208459299a0bcc77180151d31010600082291b6636dc797814b01f60374020852103123d0c7a581412a624514889414b80023a6400a8ee327de3d1a00ac49f1e8e009c00093b50d323c7c0308015015f02848cd8f4a80c3202c404883d10e216c420d94df1df1005617c86a9015e3ac2008c0151d9e018400a801108de3972030c0150022018473f8e3d08de3d6c79993db23b62204773880120461b2c7ae40618022005473f8f5b1e9a0184a778f332606220440090490282434475a8705024711c47ac4061802a3d34008806108a60e2a030c0151eb639fc799932507de3d7200ac011002a018204dc757272d01867698ecd088e39c476980611d8a4c94042c46f1d9101862378ed31ce23b249818881100241240a0806121a210cc2388ed080c33b242098ed4802b00440308123002a3a0c78a81b703a901b681d87fb10a6060a00ac1b702460054237808500da389ca8a8e7880db4c940368e36810b39dc7858e332606476c4408edd1002408c906827d1de618bc78b40158b0e00ac237948b01f6026c1f08015031605041e88085029639f473c8e85233611c45df8e8909963a0438884bd13d5052e33e80fb00560a1c9929213263e36bc3ff825710960b2c0fc81fd11b6448c2e08ee0810b026c237814b010a3c2a091c2b100c606dc23781230562052c7a94123824605a42378587052a1a9c7b7846908e2273c2b28f6282d311bc091858701fa195c14a86a72a6a11a40b489d713a61c442e58f3c82470ac42c3846f0a0e052c0428dae80c300440918061046e0a1471d844b1ea10a1611b828508923902142c447046d0a0e01a82d3221108de237823681ff159407f4237846e3a847a882f71c8108de11b8e7d1cda389c1428e78846f0a0c99282371e1d0a0e7858e3708ce3a5a11bd5131d260a1471940618246004423780611d063c540ed81d588de3cdc81d87fb10a63d440c1d27103050186008846f0246076c23785870cae07546c78e7d1cee39b46c88e790cfa172c013849f07e639cc742806108e239d429788e70c85075623781d51e1e4c9479841d588de161c32b82831e1636b474b8daf050e19f479c81d508e2018479a82a91332265434d82368507544c1728f168247004409182831d423d44720846f05ef3cdc9ea818285070a0c28f846f1c6e113479842e188de39e2142c037078d0a0e23785870cae11a42389497091a273c0b489d30b963cc479a82378aca3cf20b4d2ed046e187c27c412380220ac4237812305ca3a12091c01108de0ac414181230436004423785870cae0a1421c8471292e40949918169008617841708f310b964bd450242e188821c4479a856513e50a16008846f05620a141728f52850b004423782b105ca0044091802d043611bc79c8ea3007223f4013849f10f2220443688010db6106a091c01108de)) (q (ReplayFast.packedGroup 6 0x5c475890eb02860d6c0bc8821103e204c80e847d0241002e02288e31e7e05c432b8e9924123ac40a58e99004e3cfc24f804511c6038c138821b1e8a111c78f84ef1df20a2c005841b0b52074c10f83670ca5002e09e849f10e621c441e8809238e000c005823f071e09120a5d40104d103367a28f3f088e39ec7979303007222044008f47002201f49d48ef880833d1473d8f3f1dc6111c2d6802900823c3433e839b03fa3cbc23b8f430292553c2b387f90ffe1ff443687e3113a106c9a7861480833d1c7718f450b5a39ec0b880411e3e09cc06690b70d3a4ac4a8c410f9e7e3d2c2b58e7b02e23ac40a184771e96195c7a1859702ce475497b40cd84e63d1479f84471cf63cbc98190b710fe19e434e87e3075a446a020c0291e8a16b479f844702e2010477c81550b623a6441c883b10de205c20d849b0ae23ac4875942c80833d1479f84470b5a010479782ef08ee3d2c1d68f430cf615ac1f381490ede1ecc9d188fa80833d14981887910fe20dc3f185b11df20bbc7a583ad0cf6446a008d303214a4832006c00d002211bc7a04011801a3d347678e7f00223ccc0208f5d02963c440878e3d088644241b287f90ff6004c77388370fde3d642dd802f24663ad4011851d042a038c0fc80cd23d20dec791410f9e821a5c7998f4d289a117c01580fb021e3d84a588f590cfe134421d8d0282973d0434b8f331e9a029c23885d11c7a3d6477392af10f220dc0a580691ec1052e7a08dbd0b22143479185b10bd60782053c45f293d01060068f331e9a39fc7a080111d3a010471e8443003e0a0c7888f5d08e217447ac8ee7255e21e4440883710da1fd424780a72822106a053cf410b5206b4a7180a6808300347998f4d1d9e3d040088657289a117c7b080410d2e043ca0884b31eb210ec25e876f19e612e467e40419eba0036008800d1d9611bc0208ecd08763b22020ce711d96010476a846f1d9611c47688ecd1d9200e4a988879110220dc400814b1d8a060c716904927aa0cf40a090d11d19052e0a58eca83073b2c34b86570452174403a848d1d82427412b8267099101067388ecd1d9611447648ed500823b140a5c47100263b42020cecb0d2e1144764845f1c5a010425185bb250e087413887570cee0d82020cecb08be38b401184511d92366c7668ec100823b44a98887910fa220441b886d113a1fd40a58e8d03063b2c2b185851db22ef488994411d51060e34b865727be14d429b937709521d443ab90930305052e765849f091e106c2d481ad29c61322020c4711d9500360068439002201042c383f5002200340a58040836f11bc0d7c1af1c7610fc79841af889210ec71b4189850e0a2c779414d9c5e110c770414b9ea611bc092c43b1e7102a621d8ee080ef10ec79a40419cf63cfc02084491c7101662ca8ef8808336cc79f8db708720004a4f8e9908763cbca6680771dc63ac47a393b51e3e02a40ad40158cfe0b22006c041001a11c4742919b1d123a0473e85870cae11bca4e8e7926ee12f402c400d802201040068015024a161c32b846f08e2052c0a68697233652749bb94a701fe42d40c4860d1ead06260c4860d1ed2004c79e41899fae3c4c69f8f1a829b3d4c2388f6508de3c5c0098f388297195c238858705621a9407e8063293a12a4a53814b1b763d3c7a993df23361d448d4909f1e423d5c07f94e307ae53643b7818d1df60e0475982d105160d6c625414b88e211bca4e93770936053479c86a5294e161c32b84711eca12f493889e910fa220444188010296234c07f82da829b1a94a53865708e211bca4e9377095e12a42c380fd27be17448cd8751235241c407f814d030636bc7708f3d213e1dbc2b2818d29b232646a682d9035e2f0a0c1c4bd24e221e441b8d3f1ba63cb4778909f0b62538c783414d8d4a4f7c6e18f251ed2427c0c694e307ae536416c82d11dfe539c75b828b06b6310c62384df1881049671d846f1c6e11c471f927110fa22044418801024a38cc14392910282053414741259c7611bc71b865708e238fc25e85870d4a527424d9377294e04940a5c40723e21d3c0c780e3247e140438787d6824b161c32b8e4700b303fc69f4013a91e40ea006c015001a11bc02c80131cfa39b473c84710dd1004e02c80130b0e195c23881250d2e16ec326864f0eae424c13582a902963c3c1dd8f568297052c1438283133219fc753414b9e263c6c779876f0aca0a2c635412588e201642378f53024a3a5c7498417214a4422092c2831e2d0166009846f1c4e38ec7198e37050e11c471f8e4324e21a5c2dd887f0c9a23143ab8124802711bc238814b002639f473b8e6d1cf23a0473992af03f622043fa848e8027052c238846f00b203740b48189002602963b094a68027016406e80eb003e05a42c3801305ba060c0524189a7aa3ce20c1c14f28ad05a678983651dd1052e2388e271c7638a471f8e2f1c660094143849f1c8611bc71b927110f221fc43688c5083616a42cd81259c8e045633f912481ff161ca5382ab07d6063a06ecf0f06ca3b92052cead06ca3aaa02cce9306ca3a3a009cf0906ca3b7a006c587002a195c3528471002600349f780591d0a3d4c7218f651d7618e47948ea300bb03ac24f808d027603fc0524059a7de053c0a590d2801b195c00a85870d4a11c400982b100c64de40068e7d1cda) (q (ReplayFast.packedGroup 6 0xcc02a845f009639dc036808388de39f434b84711d02159c32b8e79087612f40418e8907d219fc3b78cd72866348a041c4710b0a1d5c67f93770a6501b6742804b88de015404180a9050e1a5c32b806d1dca3cc481187f90ffe20dc425804b07923c84879867f01aa3d5a036c47100da19fc06a8f3d1ed210ec00940d58b0a2032036c06d050e1a5c32b80d501ca3cd479e83e903690396143865720461fe43ff87fb106e212c42990f32a62049c1e48f2481ab1a5c2c28757042e166c29982570b52126c06a8f3502924c7c1f195191e3903568118d2b0ff21ff41f0886d113a1f543b680d50292159c2a640d580ee00a420d40a988de11c47898f0f1e160e5c8a3408388de3d4c78b807588e23ce409280131ec901b677080a900263ba202ac0551cee39cc2378e8303fa19f473e8e79088216b417884711d01015602a8f511e1e3b9433e81fd1ea6033414380392076020c3ff825704be212c79082cb0ec20fa49cb8f5680ab01b40b5846f00da01d4056867d050e3b840ed81fd0b5a03544ea89d11322257c34d8647152a015427b8f3c81ab11c424384851e6a159c4f840ad88de3c2a03ac0ab00db10ec030806d1e2901aea898f1680c3451ca8984711e2500ce005800d02e2195c158804f00663644030845f08de1a94114807500820cbc18e8329041101867398e7d02e23a0c2378e790882018473680290b5a11c4740852f10f221f4436889d083651f424d816d1cdd01860128e7d1d0611042d6849f083621ac43b84710a5d00ce005800d006600ac030845f08de1a94114935b00ea010c080938c80c305c4056806b1ea23b9406a8efb1ea6018407840ad88de076c79c869f27be11c479a8ee100523cdc2d6817101e23c7477b84c3053620e4982886f1d5e0e3420d406b815a1a7c9ef8471007205c407880f701ca3c9c7b1806b1e01039621d80e510f220dc8a38f250b623bfa07bceeb1db63ba4072828b02920e42078c4710d3e00ac13394e30bb24f143ae855d27820a4412590f709b2294205ec25d26e902b623886e31ed610847b24091a28e3ba2019c00b001a05c432b803308be11bc352822900ea53fc020c4eb06aa4e32019c00b001a02f401980ab0d3e11bc04893df0081024679b84711e6a1a7c32b82ef29c6176479e80ad25da1d7424280ba8067003400580bd006603c4048804081e311c434f841d04ce538c2ec875d0aba09f481187fb10a603947b181db228d03962209302806700340058033017b3d4477280bd1df6033406ac197051600e42e58f5308e23d3c0a491ff2522095c3ff918b118a43147ab40bd817a03362378f30817b3d4432b841d1ea61a7c23882ef29c617642928f4f1eae4bb43ae80ba815711bc79c409180661a7c9ef404180160034020846f1e6e133c2718ee11d2e3c7477b8839105607aa020c471012202ac7508f271e0203a424f8040815700a421d93030b5a21e443691470836127c74f40919dd63ba40a4842080d70974aab40618d3e0f22019c43b27b202ac7b5400b801a39ec79f80331e1a002c71c8035008b01fc884400b808a39ec78682870016071c797903b0ff220dc03081091df201ac183910b1e8d01ae1438f1f019a51ec05e406190da20dc4028f3f038e3cbc21d8e7b007200b41118e9901d2127c030802708363ac47a385a926ce189477c824523ee1f72022cf0d1e7e39ec77180451c7200d488480ed004207ec8bf40459dc63c340058f3f1cf6024403592130ff21ff47a38837104a4c6477c80d51e5e1164022847703ba3d0c071856728c605f47a583e3038a3c7a06ac06b1e8e484c3fc883726323be43fd88530ffe212c4368029050e10eca988f4301ca43cc78f87610c3a035429c40e58cf219fc7a5916301aa4732048cee31cf63c3479f80911df209642fa8a6f1e5e05240ad40919dc63a640748e7b1e1a0a1c32b849f00c23ac47a381351e3e04f417c800310064074aa7903b074a3d0a03fc2eb0ff500ce00680330c26002a030c1430942145c03f4033801a002c73d8ee300663d1c34c806b00c2039477c809114dd0396177847701b702847a540619cf601ac34c8f2f0072018477c819723fe024612b825d216e3c7a035c14102860aca030c6991b6636dc32b85d927c2120c3a8909f095245ec2a8853480673b8c79f8e9901d23d1c34c849f00663be402093df1e3d010609e82f9042216c2019c49f004a03a417783c91e963c7c050813d05f211dc0018f2f08760182005ce7b1b663cfc6db86571e8a010422380f1005a002c786867d050e4c94797804500d63d1c01982a913320e7c3ab899d012206f429b891f1e3e1f3c1d1898e81233be475880cd028609d418380db127e139497083bd27a20dbc83c4033808a00b445490f10c5e09ac04883d50d6e1424019406b82e200b47a28f3f088e36cc73d8db71d3203a424f92091d623d1c07282a913322644482899300d6525407b83c512ae266ca0085370bee044c0f28997063a144207bcf1f027a247a072c8a921e20ddc07240f19e8a3cfc2238e7b02e238e4236802301da42f4484814102860acc08840cd9e3e05c47588bcf02860d6c07b807e8017010473d80cd1e8e09c4022802d043636cc79f8db711c6038c00580f10202142477c828b086a3d2c2b581790296043c78f414b87ce052a0bcc36921a2449c0cd93008297) (ReplayFast.packedGroup 6 0x2447b38ea51eda3dd479d849f0e2205d20d2c091035605a20cdc14d01223cec9388f6682d305a40a6c06b0299060e0008e6282fb21cc43587e310ee54c477482a51ed105d6a989201294505b6048816d1dae11cc765816d82da05f4237847102e905f60488f4882db01ac0b6417981223d7a0bac0911ece556479d416d82da05a205fc093240e02fa0b7c3b10a95031e063888d26ad05b60b684711e8d05b623c8f652ab23ce20b5c43b088e3f8a0b4c0911ee105362398f4681eb09bc07a400f85c6003c174414b88be143a09ac021003e3a3a05fd0d7076e02fa02ac97500aa25c2089c31b0225010e2388042824f16ec34c86d4812301e404840b79076205ca1b40958cfe0982021c02f09aa09ac878862f033a0e641ea86b70b76010c156940b03a20cbc18e81f12aca55ac8608095016e16d42448a72824b00bc13590f10c5e06748d683d521b20ab4182832f066207c429a80b724b501b62e8806c821f513422f86970b76088c86e8aed205a1932084c26b21e218bc0ce91ad07aa0c3202ec02300b9040601483f281bb15a406e40f78a7a0282078c6cf064903b60d0919e81cb1a2c04f400f801e069206ec67f284d035617a859c819b09f411740c38b221a9c0f040c1a9c6099c24b40a9a13e40d203fc4d500fe0b3c060409ba5b6525a048c4d5001501be2c384d5005603ec22f948b289a01bca878fd103921372041c58701fa11c403680d3005603ec283818b0e1a0ccc196816e80ff23349be80c280ef19fc19340758b0e1232038c2670cb901b62c3869f2a7501ae239809e80c30f8c12f82c4808b3c7c022829280ab4eac1e783108097008401a81fb2301011618986f70dfa14e2020cf8d044a392a019c0230896072a009c175242500362378f328017002c7a68e7f1e8200340098f59029211bc799803908764e4a009c4711e81002e006800b006601040098e7d1c4e11bc2388e790046409c740401380aa01040b88657009611c40098e3b1e1e3d3c143910902921fec3f78853008a3d44067869708de0e0c0d780231e42542496b83e31d3607e401791e90552017e49f90f5131d01169ed80cc80270104025847108de011427d81af0025012e02a85d108e20154138869f0082195c02f811700963d5c7a8938f1e9d012e237804a80bf09c404d404b8d3e012c048802301c90156742846f00a9004e00991471e2601fc81d40139c66004c71f404589f638dc0228f0a80ab3d4c020847100aa38dc1c48f3480ab06bc8a38f6480874cdc2e390d880830104021845f00aa39dc0418e8500ab11bc0b880410086117c02a85bb0d2e088c576838300be02a414384710cae4d9c154802d00c23cc477d8f4f1e4200e40a4825b221e40fc759819506721a1a030c697050e0184238817100ee05242bc82ff23521932030cc5b16de0b0c626405f8d2e103c3e2864c80ab11bc7a9807500823c5a021c041005a010c73b8e8508de3a0c73e84470cfa195c73c85cb08e23a0429784bd10fe23143218e75033a09ac26883ab1a86121c8d040438082010c787846f1ea23cc40ed9324808711bc021404f829203c2021c0430082076c2388055009e3c2c79b8f350cfa553c2b387ff112227c42c28f3d07d21c443b787b280ab19e434d804f1e163cdc79a8f3d2a9e159c1f487110ede1ffc44887b2809f0154a89804e80ab018478a404388de01040218f6a809f004c7b1404380d63ce2020c02d0cae086c9d8804100861a7c138847105d20b8c1d5918b177e50cc13e804f0ada10e402f80551cf23a049de8e8880bf3cc47a793bd1ead013e138821b0d3e0b8c17483cf0562013c6e380cf00be538c1574055966a015479a83c11e79015601c93031102200404081491ed219ec38883a880873a1432b804100aa3d4a020d3b1043600b422f86a526b64e9c021804080ab4ec423881db00da00b435383b308e24ec402a8f371e6a3cf42b3871125dd015632b93b108e21a9c01683b300e219e402a91471ec501c6158804f043600b40b88263063e436436386cd0efe4b2c897842307aa1034038854508720dd479e406da76201b406a80dd1e6e3d8c78080390292461c14582a081bb3ce401c88fd1102200478186e30516020206ad3b11ed63ce401c88fd10fa3a8c7b2888301d2127c2b3927480db0ac4027821b005a098c0ce831f21b20ba417186c7068607041e7912280ab172c2e28f028067002c006803300aa39f47398e2708de11c473c85e91d01015603680551c7606dc06e405580da0354076846f08e2015401081af27ae05a206ace3308de11c471b8e3f035e004a036c06d01aa39f471382e1088611c474084bd255e21f4441889d057e51f424d8e6f272a127c736923b21a20bbc0a091131d11035603680d51c763b9434f84711e9e1fa40a487f9106e03dc77d8a6f0b62095c85b8f2081ef1fa43fe889d02920bbc7ab856924e50356036846f01a903c60a18eb681ab1a7c06a847100aa00840d780e581da05c432b93d7236a42f479a87eb0282050c80e887706763adc811920d25a6434477f865f02220bbc13381171475035671b84711c7e06bc8a340919c6e13ec0258e4111fa21f4440889d100211c471f814922264a44723828b05de38c2036ce851ea611c472183891ec901560a680911dc1012e0258e37089a3cda025c44308823902019c00b001a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d840998189055205f422d84710d2e11bc1dc909304ae01f43ff87fb1096214c0268f3d087e05cc7ed8c5a809b076433f8c79009a31a20eccf131e161dbc21f8c5e837719fc279417d806a3c547808f6f1e4e19fc1f2825b06bd04ce00880cf0d3e407a07dc26b176a43c40ce94e30c790046029857f029a01e4008826b176a43c44d583d501f61adc1568331026504d613589ab176a43c41ea82ad066215fc35b8133863a45c424040fb829a11c4878915d033a09ac2f280790d3e538c17785d901da11bc24b865d0ea200740ef80518b6e09ac4d5819d0266425c96e801b03760142008c5e500a600440ec8ef3086a11bc2388ef71e0e19ec0ff401188e204d4019828b006a3c4c00880fb039104d6238828b04e200448c5846f006a017407d8f3c8027004c2388ee280273b8c01d8eed1dca3ba4773814d1dde04d476080130d3e53b42378e2f1dc21fa43fd87ef10a64f6c775845b041214749bd8e8f01c65552009c1351d82052401d8ee5029a3bbc773857f00f23b741e5954f0ffe1fec3fe884b10a620941088e8f02963b7c1f1813d06f2004c77880e70eae1a3434d8e2f1dc2051c3288eeb04ae05f2108c03b1dca538477341359dce00ec77282111dba041409a421180763b9420f8e2f006a05347778ee70afe1a7c18480eb08de3bac21c8ee111fa22044008211252209f41458edb29c6176413386f30ab90846773803b1dca050429a851b031504d601d8ee5083e38bc09a814d1dde3b9c2bf8da11b3e44243fd88530422116c34b846f1dc210fc0b982150b9207e48b9863e8423053477780331dd5017e0a483e300bd034629481f90936034431f420d88b60fd2104c027087e53f20bbc03529fa039c21c94b902ed081e1ed9219055907c60fd806083d71dbc63c41e58cfe0f9462941e38d42173a0f0c4bb26f5077621f805a83b74bac78941758b9605d20ecce3100663c020eac76f0cfe061a048c71f013643fc82784bb0926109c048926883a7391c7788365087e07462378f3c83970a649ed8f1d04be3b820e4cf1b0d1a3c2a0e3c69b04da4cba0e2c3cf07ba1f5209fc69b0c5e43c413587130a7e12743ac874d21ee0074099813e8383231432141b78d2e4d32061c0c3036d06f60a68f548377131c96440c981924f6a0dbc4710d3e1764a7186f304ce0c242c693c10aba0f5439b876501ae0fec0c784e70325030e1339151018506d613e828b03c63be20d2c1a51e1906be1458ef8835b3d1479785e10b9631d416a8bd082d70be40b541a5850e4424909919d1c9a0004219419ba2ce4654329418d849a1b620bec2c503f2055a008c445002105e613f90230ff6214c01c825b07c637e4695860b0be505d614591fb241905be0a68f491e1a40ec1d2416d828e3d120b5cee300f23c3414381fb12b214b44c5416984e2099c77185b11df1058623784ad08e248f404e415f86924d5c9dc4109805a04fc0ce8109076a50d20a5c57f2a3104fe317819d0a7e006c0f882ac81e7501ca0581e701e504963b09470821b15a409640f98d4a08a42d282e305d203e40868523079e13040a5411d88ba5322087c4a5066d02ee37980ba82071a6c8b140ff894a4b1a07ec26b229503ee33d930e81d71a7c9d040df84ba3b8a06cca1b0be22ac2069c0eb1f0903169ea8f42814f201441b8826800b081405380051069029e140867d040a0b1c41a88490012423a023c03f21a20da4903815f034217e2017c02f040e011c0ec409d88ba040c01584ad0afe517499488cd01be031204dc41f00010246269822b2619020e11e81ba80ff1174081813e80eb15a41f48b3a80df11bc74b406d889653f202ec46f1e69010e787841f1d8900ee021803b006a06940a680910892008c02e806d013a3bbc78c81fb25061fac238901d2406122a036c03b00da06940a680911d4a3cec9ea81aa80db11bc0d2405d808605a40d2814d02da024426a807905621a7c238806308de01747af8dcf1ece3cec2c3808301a6527425e8f2b09524ddc07e919b294e03fca6091971eea1d440c68565213e02a41ce94e302dd0176048814d034a11bc0218f5f0076112403681a502da05a4238869f0046053404884d50b0e034c03a8f671d4a3cec795805d023a0582036c16d034a11c401d805309aa026c0ba40438076014c0d28169029a05b404884d500f23d7c03684491e3201bc75280431e0a11bc79d91590ff6214c238819a80df11240b48035029a024488c87eb203a479c368807c807705340488e45014e00ec015816d01f60694a7780d902d205340488f5f1dde3cec78c858700de11c40b5802923363db47ba807f0b5a1a0424d817d0835029e0d2816d007603640b484d500f2029c041814d02f1036601d814d012239140b680fb034a53bc0b4814d0122135403c8f5f1b9e3cec2c38507233604940c584711e323dd4154840b23de3d9c2b284bd18c100ee0a680911ebe043c0a680911c8a0694237814d01223a9479d843b035a3cac06c8ebd011a04ec01d81ab88e23d9a06cc09102da05347778ea5035a3cac17c81a508de3cec21d858702d2135429a80d902724ddc7b381ab097a117c64441ad82da06940528168821f05340488f5f034a05b40b4814d01221354722846f021e11c40d5c091029a05ac752849f004e06940b4819b02ea21e434d875710da03443264175829a) (ReplayFast.packedGroup 6 0xebc0f9809d85ae52b203ac05b1e8205347a4803b1e7e013478f862f04d601e476580750b4e16dc32783af25e60a2409382d71c723d2c7a2946108960f9c21589be80eb3b2c7a0814d1e9200ec79f805b009a18bc13e8db71b6601e444a8f4b012a14dc2b78f4300fa01d204ac26b0eba1d44a3786d9212e18c419b848280fb028433c91f880eb3d0c0a4805b298e18ba026c62f21e20f540ce8db71b661d8496a80f302f601f47588e99212e013405691f30ac616047658f43025a3d2a02dc03b1e7e3d046db8db31df2016c786809d1e3e09d403e80ad012a01d406794d4812b3b2c0a68f4900763cfc7a08f432a9e1ffc4628095019102b62c183ec813b016c77c8f4100763cfc04e8f43015a032644a8f4a80bf3d0c1c28f0d00f2017c76540ad9e1a096c0a68f4900763cfc1f2867f0ede0c040c38ecb013638e204ecef900b63c3412d838500763cfc7a0814d1e9236cc2ff80751e8a033c2ad8f4b013a38e401a81ba813b1184111829d2042532c8f592aa80eb05347a4867d02ea0e9202dcef90ba23d147a0827100763cfc8c58f4b029a3d24145867b02ea3cbc1078e39207a47e40ad400d801a004a026d0970a6500463fd8853007210fc212937b0b9212ec01187f90ff621b43f791b300b6038c068400d807600347a98f5d0afe004478b846f1e7201347b5845b06121a94a488ed52976390c7b28023087e1fa410493d70ff63a8c071885303c24ca2026c00d029a00ec7a98f5d00223c5c2378f391ee2172c0a3887f118a01d47218471023a53b47b28f730cf21dbc026866680eb0034019800d029a3dc401d8f531eba004478b846f1e72051c44088010afe1fa476a835d1ee6101c02692910282063a026c14d1ee209f4145859e80230034055800d00763d4c0268f730022520c7b5404d801a01347218033029a07547b840518ffe231433f828722490136006814d1ee219fc143803b1ea6107c76a804d1e7211dc7b291f924450136006814d1ee219fc143903b23f200ce2388f64803b05347b8867f0f120a1c01d8f531eba15fc2378f39003a3dac22d94bd1eca1dbc6aa828d0ad210fc76a841f1c8500762378f39002305349758f70801b00ec03c800d001f002c0de400d829a00447af86cb001a19e434f869b0d2e3c447b08f5b006638f420f8ecf001e3d6423b92eb1e65003e1f4876f244615a43ff884b118a224416586e104f50036008814d1ebe1b2c0078f11001a3d6c067847101fa3d6477e801d1c7a00d401191090ffe1fec46287ef012a3d8434693f91e6607e40ee401d80f2053400780111ebe1b2c788800d1eb603f4154841f0772520c13a8f61081e0794791400d829a3d7c0198e3d08ba107ca5d8ecf1eb2488c3fd8853028e0032007c011029a3d7c3658dbf04e200740218e3d0436003ca694043829a3d7c0218f610d1a0132021c44b029a3d7c33d8043089e01360648f3280871e240a68f5f29760a343b78f58803b09c400883b91eb500460a6803b00f215fc026801d0022117420f8051008601d4237813529763c2c0c482a91e26488c3fd8853028e033c1c19163081e179c78d856918a101d600e8051002201340a680790cf21a5c0668f151de605d405640518022107c00e804d00a201d433c869b0d2e4bac04e8f6e819b11740b08108813b0a1c0a68079019e3b4c13c83e91e0234ac12d84111e4d01d6028804d050e004420f845d003a15fc0a68079026a52ec154903b0ff21ffc40988371096231403a8c69019a027409980cf0c9e193412b90931aae1e7463c41338b9609ec0ed40cd883a1d5c8b181b7019e4bb4375409da0761fec42987ff10963b6478381472856033c1c18f2c80eb00b433f867d019e193c1c1916304ae3cb476c8f071ede18ec81782231d7e065457681d7238a0732028c04d00a219fc33e846f1e7a033c0814051809a0a1c008841f08ba00740a6807900a211bc09a94bb00ba3b2477b92230ffe212c0a5942b1e39014634d81d108e21a5c34d8011083e117400e804d029a01e42378ec9013a3cd4aa781090ffe13c477b4011803a01340088e3300a21a6c34b8e4700ea073a03ec5b7082101d672085cb028e21fc462847104f638fa028c01d002238cc026814d00f211bc09a8e371c62014408180cf0cfa05d2028c01100f2053400e81351c620aa42378e37009a38cc1438e470cfe05d47208471036e38fc84981ea803b013400880790d3e09c4a76846f0772462c6bf8e37003a390472385cb087a14ac718404d802205347229501029a0044722841f1dae373c03c8f19009a1d5c346869b027e040c79d86511e0a033c0bc82751e5501360a680111c8a107c76b857f00f23dd402881b708e23d9c026856902920664a19833f0c8206fc2994051829a3dd40088e45083e15fc3b0840f08e2013676b8f1907d201e47b38569029201d4103862f08163142008c57f029a01e400880511e32013422d84710d2e11bc2dd81b70b36424c07e8f3b1eea0aa4205843f18b631543cc8c5e80a305340088dcf0d3e15fc6e6827122e2193a00ec271033a193c2ec80ed00e21d4400e8050809b05340088f6d0896008c102804d04d603345da404d829a3db4102840b045d00460a680790022033c07d804d036e040c03e869f082205f203ec0cf07061954138817c809b01e40a68011019e03ec01a857f0eae)) (q (ReplayFast.packedGroup 6 0xa40a4805b1e121e243ab869b22c648f40e485a9093612b43288e9304ae04f417c90490ff22014414829680bf01c402d805f1e463c9402888951e590146028954e80bf01c41438031001a097c1f1805f00c23da433f8d2b00b9018602f8f5900e200c4006868d0d36458c91e8f350b52126c256903b04423a7a02fc3e3001a097c038828700b6053401881a70292553c02f931f0ffe19e433f867d109601840f881f900ea3d847ad8e3d0b161a34a44815703c61c7c22d85b309d6402c0f7824e80eb00c42bf820d006201c41f1800d04be0a1c0a4931f2a9e1fe441488050cfa19fc7b781032a4648f42d486091d4101c6018846f029a00c476b805b1e7600e42388f6723921ff4412814d1ece3d7c7958ed700e222547ba4071829205347af837929c23a9202fc079055209dc2058b1b21ea2f7a02dc14d0062016c0a58f5e80b700c402d814b1e21016e018846f050e00c4006805b1e6640ec3fc883726323bf40e38f610cfe47e4091405b829600c202ccf35028e3d8a02ac4710063003401d814d1e823d2479f8f4700623c3402d856f00b23b2c0b787f9106e4c6477c84771e5e015406b81251d62196c74c405580b63d040a68f4900623c3401d8f3f00b205bc23b87ff109601e4765856f050e3c7c12f83e303e243cc03080551c7219fc33e81f91e96055c7a2405b829a3d240188f0d050e00ec79f8db71b663d040d38f4300b63ac40d287f9106e4c6477c805f0b06026c7d68e391d3234b40258f1f01c60f2430e926b22e60e7a02fc14d1e923d0c018805b034a1ff444e87f910263ac401d8f3f1e823b2c1b187391e96548c74c405b9e8605347a480311e1a0a1c03c803b1e7e0164765954f0ff21ffc41b884b26323be406b84831e3e097c1f181f100be018402a8e39048e081c0fc84570cd901667a0803b1e7e00c40a68f49034e160c04d8fad2a3238e474c813902d63c7a018cf4100763cfc0a68f49034e0164765858300b63d2c018814128da3a640388f430ede03dc34c85372a323d1409c90930c8e3c7c2d68cc680e300c40a0805b1e8200ec79f80591d96160c6d9814d00e214dc29a82a301320f641be85610a0a4d12038c03b1e7e00c40a08f4100b23b2c0d3946d1d324efc78f82f900ea17fc0128db71b663ac404686051df201c400c819503461f6c07886d910061d441e986a880e3099c076858300e2093c14892ce8063016c7a58f4100763cfc02c8ecb0b0636dc0a68f491b66069c01885ff277e554c1898f1f1d32009417c8075017a3be4133847701da01f404c8eb1010206540d48071049e094c27a924117021a6413e900d16fa1e3c0d64081829a3d24046813b0fbe1fec40a808102420d5c0da407d963a2fc40ac815d0abe0cd45f984010f3a2fba03ac0390749016e02c8ecb00763cfc0a68f491e820bbc3ab835906823be4a3985a91e3e131474c40319e863d0401d8f3f00b23b2c2c18db7029a3d246d98f4b0ede03dc03a8ef904ce03b40c2803100b614dc29a834d02a61d74252809d031901d67a0803b1e7e016476580f70cf205347a4810704c23c7c46394a91002234c71c40319e863ac40a68f491e961dbc7a0803b1e7e01647658db71b66069c03c8267030a016c85d80311e3e041474c830b02760be454d4031aa1a02b4a5494dd034600c4341405b84ce03b42c18db71b66069ca368e9900b60feca6e92cc80b7069c78f82f903362cda02cc14d1e9201e40b8805b1e5e0164758814300fa3d2c04a80751df203b40588f4302ce06141b8876f1e8a17842e58b52816301d477c809500fa3d2c02c8eb1028605c47a0803b1e7e36dc6d985ff01623c7c1f380b7095a129c1bf91f2816f2f3c78f8f41034e01e474c813905f22a5c1a88a4081633d0401d8f3f0ade546203ac0591d62050c02d8f2f007205347a4803b1e7e3d040d38197051640fc94880df0ff23c7c03a8f430ade04943498e98812b0164758814300b63cbc01c814d1e92095c13393751df101f602c8eb10286016c7978039029a3d247a082ef23163be412b937480eb05347a48f4104e60d047a583631136214c85b869902d9016602d8f4100763cfc0a6807900b254642b7848280b3016c7978039029a3d2478f80591e3e3d0402d8f2f00763cfc6db814d1e9236cc03c826705de03b47a5848307ce17fc08780750bc201f432991bb22e901f66d98db7021e01d47a2856f0bfe0bbc7a582670a6e172c33d8751109a06346728d4f03ee07b46b78795075101d634c817e80b705c47a0814d1e92069c03c805b1e3e01d423b8f43029201f477c826705de06147a583e70ede025486882ff03d2272204acf43029a3d247a5876f1e3e069c03c8e9905f2066c6438323166d01f60a680b11e9101d60d3805b1e3e05c47588bcf08ee05347a48f411e8601d47a582ef23163be405b816880eb3d0c0a68f4900763cfc065810d1c720dcc74c405b9e8200ec79f814d1e920d047a5805b1d6201d474c812508ee158c1b98f43023e38e202dc14d1e92035c0d7805a80eb05347a4810d02b5016e01d8f3f1e820d047a58273029a3d24a8c93952a5215bc25585031e8602840a4807d0d32535446985c31c721684a554013881e2a5a006c00d00263d1c01d8f3f1e8201d403c814d1b6636dc02d8f49009a032404a87028193160c31790f107aa09ac2d385b70c9e) (ReplayFast.packedGroup 6 0x473400a403b9e8e00cc7a580398eae14e201acf4b006719fc3014015806200547a540319e1a0fa47a54029801a39ea010c2fb0835007634f845d00fe409410d802d04e2005c07a84e1231d003e0078011801a39fa007c4751e810036018803b001e3d4c7ae857f0042116c00683090d4a11bca488ed5297a3ce472184fb1eca00448e4400d801e00c4055800f029a3dc478b803b1ea600c40068e43083e3b54010801d0d423dcc0288032803b003c78b803b1ea600c4010801d29063dca006c00f029a3dc4006843f06c90086007814d1ee23dac0108f170cfa00a415a8f38805311bc0184021801e00c4055800f1ed605347b88f5d00763d4c018800d034e00848ed8e4280433dac2bf847108ba107c08e8f651daa04646168f73087a15a4684400f806201e4014869f001e05340108f5f006a107c18480c31c7a3d6c77e828b008500d6007814d00423d7c01880290d3e0034767847108de3d647998149007200d471e845d023a12347b0804b01f2193c3288f5b25da02ea025c26704e63bf405e8f22806b008476780310052003c2388f5902921a7c2378f33029a3d7c00691db006a3d6c22d94831ec2045c3b7843f13b500d612b826714de3bf2010c00f029a00c4014869f001a53b401a94e10296012c7228f2b1d4a00840278ed7027a053434f847102ee3d9a027c69f29da39140108dcd029615fc0d380eb061214d421c8f6d0936146c9ce814f0326080c2d68401083601644398f05038620bc217404b806a00c4007814b29c200a434f94ed08de13ec2bf814d056200340d3804b01d60c2423880630a6e14d43ab909322ce146c28c939d029e064c0c584010282013c02c80551c6a3c9c796835d1e49015605e805505f23c1c051811a80b3538c13380ed04160cd202acd951d220cd413380ec809f00c40068f351e3a3cdc0378f3d0cf60be43b78c9e809700c4007857f041a00c42388031001e5384014869f08de53b4006804b1d923cd471b8f3700de0084036404b8062003c0a594e100521a7ca76814d001a012c71a8e411c5238fc0aa8e310182099c1778185277a391a025d1db1da63d8c1048ea0806b00a4018800f0d3e53b40a6800d006a10e422d93df0096013c238810500c1012e006802900621a7c007803508b64f7c21c846f29da012c238810500b201547938e411d721aac7b140599e6a38dc7578f1d05ba01ba02ad30323b621e471a84291c5638a471f88132541013e7228ebd1eda18d476b404b801e00c401a845b087200a434f94ed08de15fc006804f08e2012a027ce2d1d92476c769404b89f605340d38079009e01ec3fc87fb106e214c02c804b05de462c2678257260629bc780404b834e0864027807b0ff61fbc03c8167009602d48238f6e806b00c4014800f0d3e11bca76857f029a003403c80eb08e2059c9ef805b095a018429b88952126012c02e8055006a476c16f405d9da23a3475482dd1d8d016e0189083001d0156237857f009e234c02a80b51ec6004402e40559ede004479e404b80f2059c7168e3f1c8e013c05a4035a3b63b2479a8f1d01963cf2007c03b00f2003a014c03b00f2003c01880290b1a00d4a8c8055006200a420f814d001a3d7c71e836508de10fc799403580aa00c4014841f029a00340d3805b1ebe10dc71e8299006a07ec025836522123d6c98980e308721fec238869708de19fc4298f3301223d8202dc055006200a420f814d001a041402d805f08e211bc030828708620d94038825f087e3c72038c031083e11bc27d90390ffe212c00681fb050e1a5c98982c50cfe0f84038875722c101c6018800d034e074a030cf2b1c8a3a9475e82dd1ecd017e02d8029020a00c420f814d00be3cac7228ea51d7a0b740d5405f80aa00c400681a7050e017c88487fb10a60184793846f0395018602a828700be00c4014800d00b6041412f82991d423ae423882dd1ec5017e0188029083e016c08284710861016e00681a70052041402a8031083e16340a685370eae459c02d80830462017c0308e351c8238a412f85ad05f22d6c3258b7e80c300c400681a706ca44243fd885308de072c21f8f3680bf3cac7228ea51eea3db412f82f908961bfa02dc029029e00c42c68535094a00340d381050a6e459c3ab875127a6015420f814d08e2116c23784d30216016c6e78f2b1c8a3a9479d9097213e02a40fd82f9087e09dc5bd842d2375016e0188029083e11bc27d8055001a0a1c81c87ff1096016c71a80771c8d016e01880290b1a107c23784fb00aa40e43ff884b050e116c00681a703f6012c07184190152095c163867f03a501560188029083e16340a6800d034e3c44719803500aa3c4c02d869708b611bc0528f0b020a3c240af8011087e3a4c03d916d05f205047568c8b025e04c429a85430a82025c07f915d1a0d016e0188f11029600c4014841f001a069c118808300aa3c4c788814d1e3216340828f091d260be429b87572126459c78d876f170500a6018847100e2016c018800d034e00a47678ec51d8e15fc02f8ed90eae1a3434d9163247a3b2425680b90ca23a348ca8ec305f2018433e820d1da50186006825f050e30fc12383871a55017e006825f050e00c41f2867f1a560212014c07100b60534018805f1e223c4c2bf81490052103c2f38f1b0ad21dbc59d929319c500a600680311e22))) (q (q (ReplayFast.packedGroup 6 0x1a7ca76806500c2003c006804f23b6018a009c0290026018c012845b00aa1a5ca788010804b0084005806c804311cc01440138052004c00dc00b003311cc036401588e20142009c05500ba004402781fd0b5a003c006843d005201ac03685cb0cfa04043088471093622cc028923d101e19843b7805e801f11bc0144003805211fc7a184151e92006c7718e39005200f4786800f0026000c78f8f471e82035c44a80351df1003e00d8415002638e4014803d002a000c78f800f095a00ec7a48f0d1dc63ac474c8f4300321ce477c8819107a4c6200dce39005200f478684151e92004c00a849b00063c7c7a38f41009a517c2088ef91d3216a42dd80cf004e011423d841b1e5e070443940139c7200a420a8f3f1e82004c0018f1f02e23a647a48f4700420094797843b003622fc41c889b00563ac4a3e808e805736cc014803d1e1a36dc01f80d71df2190c98c8f451dc6088c2dd802d04ea01cc070936f02c5009623d8028804300a423d8f4700063c7c0108ee304ea3d043b084630b76194a010c4391c7200a420a8f49007a3c340098e991e7e3d040018f1f2a561164797801b10724c6400c8ef8803738e40148f4701d2005424d80031e3e21eca8c856309fe12f404740139c72000c78f8171082a006c014803f0056005424d803d1e823cfc6db8f0d1e923d1c23f8f43004a45940098ee304da3be498c8197006620e47a5882b10de40ac7a2859b0b5211ec01040258ec209d41838411216e54641df87cf0465006e014803f005600f400a8257082a3d046db8f4729aa42dca8c801304661f3c18380b280273d0425484af218e535485b847f2a32165c3e78e550166170c1818b2b2a89000e71c8003001e3d1c771803907c600b40148015093600fc1c2809f004a004c00d84391d323d2409e8027008e3be414080450b76088c03980e326ca029c0eb86c3108e067c16486790c7e11ec0fa4045808a00a2023c02926ce011623d92848037006c009c025013e00e41f1802d005200fc01e838502e2095c00990f126ce18bc74c8f4908f60f547a283ab027a3cbc1a385cb1565006e04f803907c600a401f803d070a05c47a4801b21e24d9c317826b08f60f547a294611e5e0d1c2e58c0480373be4012801509363a64013809f1e9200e40168029007e0e1423f8f4308f63cbc022902f032a006c24a80471e8a19f43314047805a16ec11181d726ca1bf446184b4808b027c7a48281107220dc43788bd0836190c7a285a90b3604547a540259b6e027c01c802d00524fcc01f855708fe3be47a48f43221e3ac4860809321a24a0488a40139e1a096c77c40039e82004c0228029007e00f400a81a7070a05c4012800300563d1c79f803907c611fc7a18567008e43ac86090d108f647bc79784bd009614c42cb80571806092413b4057817e1f3c10b81650ca5012e61080bf19b5011e014847b0052005401f802b218e36dc23f8f43007a3cfc1c28f2f26ee012c25e82cd08c63ac4023827714f1012e797843b26ee3d0c25e8aba800700a401e8f0d005211fc79f801509363a6409e82f901d2000c403882306a63d0a022c0570026397c02581a7070a05c423f8e6308f6396425e806f008204440228e4a80df434469e846523de273202bce4d0026397c025847f1cc6015c72c8d3d0485015e23d804a8027003c00984ad002a38e2009c0131c960be409e800f034e2484725813d070a4cd48b3830b06260d0c15e831b0d7a14ec2b785811cce1e0c1f385d28027004c09e8e988027003c01481711e8e0e140d38015057a00f411d8012804b097c7864013912a178c00940098e7205142b48810800f0be409e802504be07ec0738007000606c440480090fe2015a003c0e7105a20bc40487f31a8a001c0dc400d801a39e2036c00d1d0d018e0068e8280c30034713405f801a3a2202ec00d1ced016e0068d9080b3003473a4055801a3a12028c00d1d01013e0068e72809700347244043801a363a00ac415002900ee23f8028803300a47a3826d1e9200f40008ecb08fe035c1e4861d1e863ac433c85a90e72043440c8f4b0fc6085c7a281fd08f63d14797928528a5005600a8f47272a3d0200ac00f008600a401e80011d9600e478f83e31e8e005477c801908fe48f47a5803b01423b8c9b3839e808700a401e80011d9600e478f83e300323a6409e8f3f01d2127c06c403b9e3e3a6417c81a71d9604f42078139152d00667a08029007a000476580291e8e00f400080150076010c0448ef908fe00646db8f431d62012c80c881f009e3c7c5e7814500720c8418a82011e7d013e13684bf01a9012e0a291dd02522f3c1ab83de8087005477c8db700523d1c0158f41007e006c0d0819d111a431ca0c9103066a0dac0638538807700a401f802b06d2024c4468f411e8e52949ca8571237a06748384039805200f47864015805200f47868f411e8e005491e8f491e9619fc014803d00023b2c01882811e8e3d049ca8f1f08fe3d0c09588ae802b00a47a0803d1e8e005401c8f4b073e11fc0504015802a3b8c7a38f410b76166c014803d1e7e3d241408f4700023b2c7a08239006200ec2b893951d32103c074849f144a313ca7f832b02260a9a01dceb11e9619fc014803d00023b2c7a3939504823c7a00acf4100523d1c7a48281007a0004765825926324134422803b1e86) (ReplayFast.packedGroup 5 0x18400b80210036009c78f83e30016003404f805d2a4e16048ae80490fb10086010801b009d008600d80f71e96466c76540178eae0182009c1e70065004600d80110016027c02f8757001a004c2c492370fa20c3c202915d0d9e1af423580190ca20e8401a84b5007a00bc01684ea8027003402f87570016027c00886510c9a16ec8ca8035002e006400940179e3e09443e940138026012c0268319008a00ec1e683d104aa005c02140118036017c00d8f1f0016027c03180110b12160479f805b00a200844878911004e3d24765865907c601743e089168023006c78f87570016027c21c800d0ca21934187853304ae16a42dd86f90d9e126c25a80110046009c02b8ee3083607ec0d940638c36458c030c01b00bf3d2c006801b0141017600181710016014402c890680b7000c765403f863a0c6c01f405380363cfa028c053022100ce0298032805b014c016402b80a600aa008c461002100be017801080270d3c0094009826e0022002c00500a1015602a903080431354010405980163e32007c00d001d00f601e94e480af002c74c4055840a0142010c00b00a60082028c01b004d002e005803180323cba005c02700623d1c765800b1e82000c81987f31122027c0118f49001a3d0c8138f3f095a48f47a591e301b9002e7718f4100623d1c04f8ecb0006008c6db8db31e92519c067800b001a3d0c8138f3f095a48f42b88395004a00e45e7892480633d1c7a081051e7e466c018404f801a3d0a018cf47013e00060008011001a3d0c7a480691e9500960128030805f009404d400b805e002a026c0250ab1012e0128554808f00948d74045a206002a021c08700150106012839e807f0094153403d853e002a01dc025081100e6012840e806b009413b4033804a08d2016c025045900ae01282308053054400540279e1a009600584751e8e3d0400c8f2f004e009400680ae804f002c0068f43013e3d2401e80110d3a1a647a5835d1e890096045800a80430104069401d9222241c1618900803711d4005401988f6002a00ac6d30d7e12d2009c31d069613aa008c00b08ea38e2006c47f001500060068000801f060c731800d807a00a2002c44b0009002e008800f0086016c014801300c60084036800b00aa0034016845d003a033402e805905520a0400d841d0b9610f462c92890bc1003602a800f00520084036801300c601842378019001a10d402f835d00290066014805d0032006e237800c8033004c031802100da19f4102800f0052112c9ed85cb0a1621fc02c87e3248a03ea009c029004a15fc239806d0016083402a400f8052006c014801900220154014857f0026)) (q (ReplayFast.packedGroup 4 0x6043074017800603941a2935104a9004e00180e50a6e00a484982fc8023000c0028697001a3d0c00486951e96015c765802501ce15a448689c12a2e00e2004c00301ca001434b8f4900323cbc01b86951e96015c01386790ac6001c79f800d0b063d0c765876f087e0094073800923623ac43f987f1118a2094a02946300ce3be40a093a51e3d001e00180050d2e00640068f2f018a015a002c0190046000c072801b1e923d1402a8f2e8007006c00680db000a0ff47658007000a0f2400880270006027c005805d00b20144009891104ea0b044814011804e000c0029163000e027c3b095270b0200443ec82750e3e003401593c50f0e071415b4013804e000c005805d00b2014400e89110576241401f81e70059001e00283ff1d9622540034011a16e0012003c00507fe0e1400183f10f12027c00583c90ec20164028891512221ad447588e511b2219ca8c87cd0f82244c48b91e1217e24040238904800b005c01081710036002c001800d00c21e24019800500b2014448a8911000e1f343e080111226245c36e872f0e8223ac47288d910ce23e485f8901120a0d2c009400782e2000c005805100b23cfc48685671e85001601080610036009c0018f1f013e005c2c092290936458c32882571e92015c0038ee30e26033c0028ef88067) (q (ReplayFast.packedGroup 3 0x4002800301ca010402d800d0b12006400393772451001e7a280531e5e110402d800f097a015c7a4800b08c6127c8d08cf3002a176a000c0030d2e00c4029800500061a5c34a805b01ca0002002c003000a1a5c00480071e7d002600180050d2e0064797843f01ca3d2434a8f4b001a3d0c3b78009004e004400980e3002e50cc9498190802f17944fb89db0c521884319863714022824509896f0dbe173407781fb0a4d004e0088003000a1a5c00c8f2f087e03947a486951e9600347a1876f001200dc02b801f004e19e428e87f30fd6231443b940524c63be425d80131d6202343ed8195002e276c48b82fd0c66) (ReplayFast.packedGroup 0 0xd8f4100363d1c0028001005e006c02d40018036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32654 : (runProg 6 (evenMask 217) (s32654,get4 s32654 0) p32654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h78 h98 h103
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R (R Z4893 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1649,Z5453,Z1649,Z1649⟩,⟨Z2661,Z6478,Z2661,Z2661⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3651,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1152,(R Z5099 u78 78),Z1152,Z1152⟩,⟨(R u103 (R u101 Z2000 101) 103),Z5587,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2877,(R (R Z6896 u6 6) u70 70),Z2877,Z2877⟩⟩,⟨⟨Z605,(R (R Z4735 u8 8) u72 72),Z605,Z605⟩,⟨Z1344,(R Z5189 u78 78),Z1344,Z1344⟩,⟨Z2247,Z5763,Z2247,Z2247⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6967 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z809,(R (R Z4808 u8 8) u72 72),Z809,Z809⟩,⟨Z1498,Z5350,Z1498,Z1498⟩,⟨Z2473,Z5958,Z2473,Z2473⟩,⟨Z3259,(R Z7159 u46 46),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3470,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,Z4945,Z1030,Z1030⟩,⟨(R (R Z1786 u33 33) u39 39),Z5481,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2679,(R Z6702 u54 54),Z2679,Z2679⟩⟩,⟨⟨Z471,Z3756,Z471,Z471⟩,⟨Z1187,(R Z5129 u78 78),Z1187,Z1187⟩,⟨(R u34 Z2137 34),Z5651,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z2902,(R (R Z6913 u6 6) u70 70),Z2902,Z2902⟩⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4755 u8 8) u72 72) u78 78),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1382 91),Z5213,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2267,Z5784,Z2267,Z2267⟩,⟨Z3098,(R (R Z6985 u6 6) u70 70),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z868 65),(R (R Z4826 u8 8) u72 72),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1514,Z5379,Z1514,Z1514⟩,⟨(R u121 Z2516 121),(R (R Z6048 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3276,(R Z7384 u46 46),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z5060 u78 78),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1826,Z5524,Z1826,Z1826⟩,⟨Z2697,(R (R Z6727 u6 6) u70 70),Z2697,Z2697⟩⟩,⟨⟨(R Z507 u78 78),Z3822,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1216,(R Z5152 u78 78),Z1216,Z1216⟩,⟨Z2193,Z5698,Z2193,Z2193⟩,⟨(R u121 Z2933 121),(R (R Z6932 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,(R (R Z4772 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1404 27),Z5275,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z5824,Z2389,Z2389⟩,⟨(R (R Z3179 u46 46) u54 54),(R (R (R (R Z7010 u6 6) u40 40) u46 46) u70 70),(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩,⟨⟨Z920,(R (R Z4852 u8 8) u72 72),Z920,Z920⟩,⟨Z1553,Z5401,Z1553,Z1553⟩,⟨(R Z2590 u98 98),(R (R Z6082 u6 6) u70 70),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3300,Z7581,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z176,Z3602,Z176,Z176⟩,⟨(R (R Z1121 u6 6) u54 54),(R Z5082 u78 78),(R (R Z1121 u6 6) u54 54),(R (R Z1121 u6 6) u54 54)⟩,⟨Z1864,Z5559,Z1864,Z1864⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z6857 u40 40) u46 46),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,⟨Z1249,(R Z5172 u78 78),Z1249,Z1249⟩,⟨Z2230,Z5735,Z2230,Z2230⟩,⟨(R u57 Z2949 57),(R (R Z6950 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z764,(R (R Z4790 u8 8) u72 72),Z764,Z764⟩,⟨Z1467,Z5318,Z1467,Z1467⟩,⟨(R Z2431 u109 109),Z5857,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3204,(R (R (R Z7026 u6 6) u46 46) u70 70),Z3204,Z3204⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4872 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,Z5421,Z1606,Z1606⟩,⟨Z2645,Z6276,Z2645,Z2645⟩,⟨Z3323,(R Z7783 u46 46),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1011,(R (R Z4897 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1653,Z5467,Z1653,Z1653⟩,⟨Z2665,Z6586,Z2665,Z2665⟩⟩,⟨⟨Z406,Z3710,Z406,Z406⟩,⟨Z1161,(R Z5105 u78 78),Z1161,Z1161⟩,⟨(R u103 Z2045 103),Z5609,(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨Z2887,(R (R Z6900 u6 6) u70 70),Z2887,Z2887⟩⟩,⟨⟨Z609,(R (R Z4741 u8 8) u72 72),Z609,Z609⟩,⟨Z1353,Z5193,Z1353,Z1353⟩,⟨Z2255,Z5768,Z2255,Z2255⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6971 u6 6) u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4812 u8 8) u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1502,Z5359,Z1502,Z1502⟩,⟨Z2477,(R Z6018 u54 54),Z2477,Z2477⟩,⟨Z3264,(R Z7230 u40 40),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3489,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1034,Z5013,Z1034,Z1034⟩,⟨(R u103 Z1796 103),Z5493,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2685,(R (R Z6714 u6 6) u70 70),Z2685,Z2685⟩⟩,⟨⟨Z480,Z3773,Z480,Z480⟩,⟨Z1197,(R Z5134 u78 78),Z1197,Z1197⟩,⟨Z2150,Z5668,Z2150,Z2150⟩,⟨Z2906,(R (R Z6917 u6 6) u70 70),Z2906,Z2906⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R (R Z4759 u8 8) u72 72) u78 78),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1387 91),Z5219,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2271,Z5789,Z2271,Z2271⟩,⟨Z3102,(R (R (R Z6989 u6 6) u54 54) u70 70),Z3102,Z3102⟩⟩,⟨⟨Z884,(R (R Z4836 u8 8) u72 72),Z884,Z884⟩,⟨Z1520,Z5383,Z1520,Z1520⟩,⟨Z2541,(R (R Z6056 u6 6) u70 70),Z2541,Z2541⟩,⟨Z3281,(R Z7426 u40 40),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1073,(R Z5067 u78 78),Z1073,Z1073⟩,⟨(R u34 Z1833 34),Z5530,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2792,(R Z6740 u40 40),Z2792,Z2792⟩⟩,⟨⟨(R Z511 u78 78),Z3829,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1225 u8 8),(R Z5156 u78 78),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2207,Z5702,Z2207,Z2207⟩,⟨(R u121 Z2937 121),(R (R Z6937 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z733,(R (R Z4776 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1424 91),Z5295,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5838,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R (R Z3183 u46 46) u54 54),(R (R (R Z7014 u6 6) u40 40) u70 70),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩,⟨⟨Z925,(R (R Z4858 u8 8) u72 72),Z925,Z925⟩,⟨(R u27 Z1566 27),Z5405,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R (R (R Z6090 u6 6) u54 54) u70 70),Z2594,Z2594⟩,⟨Z3306,Z7629,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z183,Z3620,Z183,Z183⟩,⟨Z1126,(R Z5086 u78 78),Z1126,Z1126⟩,⟨(R Z1868 u98 98),Z5568,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2832 u39 39) u53 53),Z6865,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z578,Z3875,Z578,Z578⟩,⟨(R Z1253 u72 72),(R Z5176 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2234,Z5748,Z2234,Z2234⟩,⟨(R u57 Z2954 57),(R (R Z6954 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z773,(R (R Z4795 u8 8) u72 72),Z773,Z773⟩,⟨Z1473,Z5323,Z1473,Z1473⟩,⟨Z2445,Z5862,Z2445,Z2445⟩,⟨Z3209,(R (R Z7030 u6 6) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4876 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1626,Z5429,Z1626,Z1626⟩,⟨Z2649,(R Z6340 u54 54),Z2649,Z2649⟩,⟨Z3341,(R (R Z7803 u40 40) u46 46),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z4901 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1657,Z5471,Z1657,Z1657⟩,⟨Z2670,Z6636,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z434 65),Z3727,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1176,(R Z5113 u78 78),Z1176,Z1176⟩,⟨(R (R Z2086 u33 33) u45 45),Z5616,(R (R Z2086 u33 33) u45 45),(R (R Z2086 u33 33) u45 45)⟩,⟨Z2892,(R (R Z6904 u6 6) u70 70),Z2892,Z2892⟩⟩,⟨⟨Z613,(R (R Z4747 u8 8) u72 72),Z613,Z613⟩,⟨Z1357,Z5199,Z1357,Z1357⟩,⟨Z2259,Z5773,Z2259,Z2259⟩,⟨Z3069,(R (R (R Z6976 u6 6) u46 46) u70 70),Z3069,Z3069⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4816 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1506,Z5366,Z1506,Z1506⟩,⟨Z2481,(R (R Z6032 u6 6) u70 70),Z2481,Z2481⟩,⟨Z3268,(R Z7268 u40 40),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3508,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1038,Z5022,Z1038,Z1038⟩,⟨Z1801,Z5501,Z1801,Z1801⟩,⟨Z2689,(R (R Z6718 u6 6) u70 70),Z2689,Z2689⟩⟩,⟨⟨Z484,Z3787,Z484,Z484⟩,⟨Z1201,(R Z5139 u78 78),Z1201,Z1201⟩,⟨(R Z2164 u98 98),Z5677,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2910,(R (R (R Z6924 u6 6) u40 40) u70 70),Z2910,Z2910⟩⟩,⟨⟨(R (R (R Z668 u69 69) u78 78) u109 109),(R (R (R Z4763 u8 8) u72 72) u78 78),(R (R (R Z668 u69 69) u78 78) u109 109),(R (R (R Z668 u69 69) u78 78) u109 109)⟩,⟨(R u91 Z1391 91),Z5231,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,Z5809,Z2367,Z2367⟩,⟨(R u57 Z3112 57),(R (R Z7002 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z904,(R (R Z4842 u8 8) u72 72),Z904,Z904⟩,⟨Z1528,Z5388,Z1528,Z1528⟩,⟨(R Z2563 u54 54),(R (R (R Z6069 u6 6) u40 40) u70 70),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3288,(R Z7475 u46 46),Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨(R (R Z1092 u69 69) u117 117),(R Z5072 u78 78),(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,⟨Z1850,Z5535,Z1850,Z1850⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z6800 u46 46),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z544 91),Z3841,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1229,(R Z5161 u78 78),Z1229,Z1229⟩,⟨Z2221,Z5707,Z2221,Z2221⟩,⟨(R u121 Z2941 121),(R (R Z6941 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z752,(R (R Z4782 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1428 91),Z5305,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u103 Z2413 103),Z5845,(R u103 Z2413 103),(R u103 Z2413 103)⟩,⟨Z3192,(R (R Z7018 u6 6) u70 70),Z3192,Z3192⟩⟩,⟨⟨Z930,(R (R Z4862 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1585 91),Z5411,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2619,(R (R Z6098 u6 6) u70 70),Z2619,Z2619⟩,⟨Z3311,(R Z7674 u46 46),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3637,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1134,(R Z5090 u78 78),Z1134,Z1134⟩,⟨(R u103 (R u101 Z1986 101) 103),Z5577,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u103 Z2842 103),(R (R Z6886 u6 6) u70 70),(R u103 Z2842 103),(R u103 Z2842 103)⟩⟩,⟨⟨Z593,Z3880,Z593,Z593⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5180 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2238,Z5752,Z2238,Z2238⟩,⟨(R u121 Z2976 121),(R (R Z6958 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,(R (R Z4799 u8 8) u72 72),Z777,Z777⟩,⟨Z1481,Z5331,Z1481,Z1481⟩,⟨Z2463,Z5866,Z2463,Z2463⟩,⟨Z3233,(R (R (R Z7034 u6 6) u54 54) u70 70),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4885 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1636,Z5436,Z1636,Z1636⟩,⟨Z2653,(R Z6390 u54 54),Z2653,Z2653⟩,⟨Z3355,(R Z7818 u46 46),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3447,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,(R Z4911 u78 78),Z1026,Z1026⟩,⟨(R u38 (R u34 Z1729 34) 38),Z5477,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2675,(R Z6678 u54 54),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z450 65),Z3752,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1181,(R Z5117 u78 78),Z1181,Z1181⟩,⟨(R (R Z2112 u97 97) u109 109),Z5637,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2898,(R (R (R Z6909 u6 6) u40 40) u70 70),Z2898,Z2898⟩⟩,⟨⟨Z617,(R (R (R Z4751 u8 8) u72 72) u78 78),Z617,Z617⟩,⟨(R u91 Z1378 91),Z5206,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2263,Z5779,Z2263,Z2263⟩,⟨Z3076,(R (R Z6980 u6 6) u70 70),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z849 1),(R (R Z4822 u8 8) u72 72),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1510,Z5375,Z1510,Z1510⟩,⟨Z2487,(R (R Z6040 u6 6) u70 70),Z2487,Z2487⟩,⟨Z3272,Z7346,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,Z5039,Z1042,Z1042⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨Z2693,(R (R (R Z6723 u6 6) u40 40) u70 70),Z2693,Z2693⟩⟩,⟨⟨Z499,Z3800,Z499,Z499⟩,⟨Z1208,(R Z5147 u78 78),Z1208,Z1208⟩,⟨(R Z2169 u98 98),Z5688,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u57 Z2929 57),(R (R Z6928 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z674,(R (R (R Z4767 u8 8) u72 72) u78 78),Z674,Z674⟩,⟨(R u27 Z1395 27),Z5248,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R (R Z2380 u78 78) u102 102) u109 109),Z5815,(R (R (R Z2380 u78 78) u102 102) u109 109),(R (R (R Z2380 u78 78) u102 102) u109 109)⟩,⟨(R u121 Z3144 121),(R (R (R Z7006 u6 6) u54 54) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z909,(R (R Z4846 u8 8) u72 72),Z909,Z909⟩,⟨Z1539,Z5394,Z1539,Z1539⟩,⟨Z2578,(R (R Z6074 u6 6) u70 70),Z2578,Z2578⟩,⟨Z3294,(R Z7541 u40 40),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3591,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1096,(R Z5078 u78 78),Z1096,Z1096⟩,⟨Z1854,Z5546,Z1854,Z1854⟩,⟨Z2811,(R Z6848 u40 40),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z554 91),Z3860,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,(R Z5168 u78 78),Z1238,Z1238⟩,⟨Z2226,Z5716,Z2226,Z2226⟩,⟨(R u121 Z2945 121),(R (R Z6945 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z757,(R (R Z4786 u8 8) u72 72),Z757,Z757⟩,⟨Z1449,Z5312,Z1449,Z1449⟩,⟨(R u103 Z2417 103),Z5853,(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨Z3199,(R (R (R Z7022 u6 6) u46 46) u70 70),Z3199,Z3199⟩⟩,⟨⟨Z934,(R (R Z4866 u8 8) u72 72),Z934,Z934⟩,⟨(R u91 Z1592 91),Z5415,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z6154,Z2639,Z2639⟩,⟨Z3316,(R Z7772 u40 40),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z300,Z3644,Z300,Z300⟩,⟨(R Z1145 u70 70),(R Z5094 u78 78),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u103 (R u101 Z1996 101) 103),Z5583,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2859,(R (R Z6892 u6 6) u70 70),Z2859,Z2859⟩⟩,⟨⟨Z600,Z3885,Z600,Z600⟩,⟨Z1324,(R Z5184 u78 78),Z1324,Z1324⟩,⟨Z2242,Z5758,Z2242,Z2242⟩,⟨(R u121 Z2980 121),(R (R (R Z6963 u6 6) u40 40) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z800,(R (R Z4804 u8 8) u72 72),Z800,Z800⟩,⟨Z1493,Z5339,Z1493,Z1493⟩,⟨Z2467,Z5871,Z2467,Z2467⟩,⟨Z3240,(R Z7060 u40 40),Z3240,Z3240⟩⟩,⟨⟨Z989,(R (R Z4889 u8 8) u72 72),Z989,Z989⟩,⟨Z1643,Z5446,Z1643,Z1643⟩,⟨Z2657,Z6442,Z2657,Z2657⟩,⟨Z3384,(R Z7831 u54 54),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1005,(R (R Z4894 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1650,Z5456,Z1650,Z1650⟩,⟨Z2662,(R Z6482 u54 54),Z2662,Z2662⟩⟩,⟨⟨Z343,Z3699,Z343,Z343⟩,⟨Z1155,(R Z5100 u78 78),Z1155,Z1155⟩,⟨(R u103 Z2009 103),Z5594,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2881 u54 54),(R (R Z6897 u6 6) u70 70),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z606,(R (R Z4736 u8 8) u72 72),Z606,Z606⟩,⟨Z1345,(R Z5190 u78 78),Z1345,Z1345⟩,⟨Z2250,Z5764,Z2250,Z2250⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6968 u6 6) u54 54) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z810,(R (R Z4809 u8 8) u72 72),Z810,Z810⟩,⟨Z1499,Z5351,Z1499,Z1499⟩,⟨Z2474,Z5966,Z2474,Z2474⟩,⟨Z3260,(R Z7161 u46 46),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3471,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1031,Z4981,Z1031,Z1031⟩,⟨(R (R Z1787 u33 33) u39 39),Z5486,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2680,(R Z6704 u54 54),Z2680,Z2680⟩⟩,⟨⟨Z472,Z3757,Z472,Z472⟩,⟨Z1188,(R Z5131 u78 78),Z1188,Z1188⟩,⟨(R Z2140 u46 46),Z5652,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z2903,(R (R (R Z6914 u6 6) u54 54) u70 70),Z2903,Z2903⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R (R Z4756 u8 8) u72 72) u78 78),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1383 91),Z5214,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2268,Z5785,Z2268,Z2268⟩,⟨Z3099,(R (R (R Z6986 u6 6) u46 46) u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z875 65),(R (R Z4827 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1516,Z5380,Z1516,Z1516⟩,⟨(R u121 Z2523 121),(R (R Z6050 u6 6) u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3277,(R Z7387 u46 46),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z5061 u78 78),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1827,Z5525,Z1827,Z1827⟩,⟨Z2698,(R (R (R Z6728 u6 6) u54 54) u70 70),Z2698,Z2698⟩⟩,⟨⟨(R Z508 u78 78),Z3823,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1219,(R Z5153 u78 78),Z1219,Z1219⟩,⟨Z2197,Z5699,Z2197,Z2197⟩,⟨(R u121 Z2934 121),(R (R Z6933 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z726,(R (R Z4773 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1421 91),Z5282,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z5828,Z2392,Z2392⟩,⟨(R Z3180 u54 54),(R (R (R Z7011 u6 6) u40 40) u70 70),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z922,(R (R Z4855 u8 8) u72 72),Z922,Z922⟩,⟨(R u27 Z1560 27),Z5402,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u98 98),(R (R Z6084 u6 6) u70 70),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3302,Z7586,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z177,Z3603,Z177,Z177⟩,⟨Z1122,(R Z5083 u78 78),Z1122,Z1122⟩,⟨(R Z1865 u98 98),Z5561,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6858 u40 40),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨(R Z1250 u72 72),(R Z5173 u78 78),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2231,Z5737,Z2231,Z2231⟩,⟨(R u57 Z2950 57),(R (R (R Z6951 u6 6) u40 40) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,(R (R Z4791 u8 8) u72 72),Z765,Z765⟩,⟨Z1468,Z5319,Z1468,Z1468⟩,⟨Z2435,Z5859,Z2435,Z2435⟩,⟨Z3206,(R (R Z7027 u6 6) u70 70),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4873 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,Z5424,Z1620,Z1620⟩,⟨Z2646,Z6298,Z2646,Z2646⟩,⟨Z3326,Z7792,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1012,(R (R Z4898 u8 8) u72 72),Z1012,Z1012⟩,⟨Z1654,Z5468,Z1654,Z1654⟩,⟨Z2666,(R Z6590 u54 54),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z408 1),Z3716,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1164,(R Z5109 u78 78),Z1164,Z1164⟩,⟨Z2054,Z5610,Z2054,Z2054⟩,⟨Z2888,(R (R Z6901 u6 6) u70 70),Z2888,Z2888⟩⟩,⟨⟨Z610,(R (R Z4742 u8 8) u72 72),Z610,Z610⟩,⟨Z1354,Z5194,Z1354,Z1354⟩,⟨Z2256,Z5769,Z2256,Z2256⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6973 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4813 u8 8) u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1503,Z5360,Z1503,Z1503⟩,⟨Z2478,Z6022,Z2478,Z2478⟩,⟨Z3265,(R Z7232 u46 46),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1035,Z5014,Z1035,Z1035⟩,⟨(R u103 Z1797 103),Z5494,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2686,(R (R Z6715 u6 6) u70 70),Z2686,Z2686⟩⟩,⟨⟨Z481,Z3776,Z481,Z481⟩,⟨Z1198,(R Z5135 u78 78),Z1198,Z1198⟩,⟨Z2155,Z5674,Z2155,Z2155⟩,⟨Z2907,(R (R Z6918 u6 6) u70 70),Z2907,Z2907⟩⟩,⟨⟨Z656,(R (R (R Z4760 u8 8) u72 72) u78 78),Z656,Z656⟩,⟨(R u91 Z1388 91),Z5221,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2272,Z5793,Z2272,Z2272⟩,⟨Z3103,(R (R Z6990 u6 6) u70 70),Z3103,Z3103⟩⟩,⟨⟨Z894,(R (R Z4838 u8 8) u72 72),Z894,Z894⟩,⟨Z1523,Z5385,Z1523,Z1523⟩,⟨(R u34 Z2551 34),(R (R Z6058 u6 6) u70 70),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3282,(R Z7428 u46 46),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1079,(R Z5069 u78 78),Z1079,Z1079⟩,⟨(R u34 Z1834 34),Z5531,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2797,(R Z6756 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z531 27),Z3830,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1226 u8 8),(R Z5158 u78 78),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2217,Z5703,Z2217,Z2217⟩,⟨(R u121 Z2938 121),(R (R (R Z6938 u6 6) u40 40) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z737,(R (R Z4777 u8 8) u72 72),Z737,Z737⟩,⟨(R u91 Z1425 91),Z5296,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z5840,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R (R Z3184 u46 46) u54 54),(R (R (R Z7015 u6 6) u40 40) u70 70),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩,⟨⟨Z926,(R (R Z4859 u8 8) u72 72),Z926,Z926⟩,⟨(R u27 Z1571 27),Z5408,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2600,(R (R (R Z6092 u6 6) u54 54) u70 70),Z2600,Z2600⟩,⟨Z3308,(R Z7663 u40 40),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z187,Z3632,Z187,Z187⟩,⟨Z1128,(R Z5087 u78 78),Z1128,Z1128⟩,⟨Z1869,Z5571,Z1869,Z1869⟩,⟨Z2837,(R Z6870 u46 46),Z2837,Z2837⟩⟩,⟨⟨Z580,Z3876,Z580,Z580⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5177 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2235,Z5749,Z2235,Z2235⟩,⟨(R u121 Z2973 121),(R (R Z6955 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z774,(R (R Z4796 u8 8) u72 72),Z774,Z774⟩,⟨Z1475,Z5325,Z1475,Z1475⟩,⟨Z2454,Z5863,Z2454,Z2454⟩,⟨Z3210,(R (R (R Z7031 u6 6) u54 54) u70 70),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4880 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1628,Z5430,Z1628,Z1628⟩,⟨Z2650,Z6342,Z2650,Z2650⟩,⟨Z3351,(R (R Z7804 u40 40) u46 46),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1021,(R (R Z4902 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1658,Z5472,Z1658,Z1658⟩,⟨Z2671,Z6640,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z437 65),Z3729,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1177,(R Z5114 u78 78),Z1177,Z1177⟩,⟨(R u121 Z2093 121),Z5624,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2895,(R (R Z6905 u6 6) u70 70),Z2895,Z2895⟩⟩,⟨⟨Z614,(R (R Z4748 u8 8) u72 72),Z614,Z614⟩,⟨Z1358,Z5201,Z1358,Z1358⟩,⟨Z2260,Z5774,Z2260,Z2260⟩,⟨Z3073,(R (R Z6977 u6 6) u70 70),Z3073,Z3073⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4817 u8 8) u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1507,Z5370,Z1507,Z1507⟩,⟨Z2482,(R (R Z6034 u6 6) u70 70),Z2482,Z2482⟩,⟨Z3269,Z7295,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z88,Z3512,Z88,Z88⟩,⟨Z1039,Z5026,Z1039,Z1039⟩,⟨(R u103 Z1808 103),Z5503,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2690,(R (R Z6719 u6 6) u70 70),Z2690,Z2690⟩⟩,⟨⟨Z485,Z3793,Z485,Z485⟩,⟨Z1202,(R Z5143 u78 78),Z1202,Z1202⟩,⟨(R Z2165 u98 98),Z5678,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2911,(R (R Z6925 u6 6) u70 70),Z2911,Z2911⟩⟩,⟨⟨(R (R (R Z669 u69 69) u78 78) u109 109),(R (R (R Z4764 u8 8) u72 72) u78 78),(R (R (R Z669 u69 69) u78 78) u109 109),(R (R (R Z669 u69 69) u78 78) u109 109)⟩,⟨(R u91 Z1392 91),Z5233,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2376 u102 102) u109 109),Z5812,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨(R u57 Z3118 57),(R (R (R Z7003 u6 6) u46 46) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z905,(R (R Z4843 u8 8) u72 72),Z905,Z905⟩,⟨Z1530,Z5389,Z1530,Z1530⟩,⟨Z2568,(R (R (R Z6070 u6 6) u40 40) u70 70),Z2568,Z2568⟩,⟨Z3289,(R Z7504 u40 40),Z3289,Z3289⟩⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨(R (R Z1093 u69 69) u117 117),(R Z5073 u78 78),(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨Z1851,Z5538,Z1851,Z1851⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z6821 u40 40),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z546 91),Z3854,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1232,(R Z5162 u78 78),Z1232,Z1232⟩,⟨Z2222,Z5709,Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R (R Z6942 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z753,(R (R Z4783 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1429 91),Z5306,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,Z5847,Z2414,Z2414⟩,⟨Z3193,(R (R (R Z7019 u6 6) u54 54) u70 70),Z3193,Z3193⟩⟩,⟨⟨Z931,(R (R Z4863 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1586 91),Z5412,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,(R (R Z6100 u6 6) u70 70),Z2621,Z2621⟩,⟨Z3312,(R Z7676 u46 46),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z191,Z3639,Z191,Z191⟩,⟨Z1136,(R Z5091 u78 78),Z1136,Z1136⟩,⟨(R u103 (R u101 Z1987 101) 103),Z5578,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u103 Z2849 103),(R (R Z6887 u6 6) u70 70),(R u103 Z2849 103),(R u103 Z2849 103)⟩⟩,⟨⟨Z595,Z3881,Z595,Z595⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5181 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2239,Z5753,Z2239,Z2239⟩,⟨(R u121 Z2977 121),(R (R Z6959 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z781,(R (R Z4801 u8 8) u72 72),Z781,Z781⟩,⟨Z1482,Z5333,Z1482,Z1482⟩,⟨Z2464,Z5868,Z2464,Z2464⟩,⟨Z3234,(R (R (R Z7035 u6 6) u54 54) u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4886 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,Z5442,Z1640,Z1640⟩,⟨Z2654,Z6402,Z2654,Z2654⟩,⟨Z3357,(R Z7819 u46 46),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3456,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1027,(R Z4912 u78 78),Z1027,Z1027⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5478,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2676,Z6682,Z2676,Z2676⟩⟩,⟨⟨Z455,Z3753,Z455,Z455⟩,⟨Z1182,(R Z5126 u78 78),Z1182,Z1182⟩,⟨Z2117,Z5642,Z2117,Z2117⟩,⟨Z2899,(R (R Z6910 u6 6) u70 70),Z2899,Z2899⟩⟩,⟨⟨Z618,(R (R (R Z4752 u8 8) u72 72) u78 78),Z618,Z618⟩,⟨(R u91 Z1379 91),Z5208,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2264,Z5780,Z2264,Z2264⟩,⟨Z3077,(R (R Z6981 u6 6) u70 70),Z3077,Z3077⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4823 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1511,Z5376,Z1511,Z1511⟩,⟨Z2488,(R (R Z6042 u6 6) u70 70),Z2488,Z2488⟩,⟨Z3273,(R Z7347 u46 46),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3522,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1044,Z5053,Z1044,Z1044⟩,⟨(R u34 Z1820 34),Z5507,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2694,(R (R Z6724 u6 6) u70 70),Z2694,Z2694⟩⟩,⟨⟨Z500,Z3818,Z500,Z500⟩,⟨Z1210,(R Z5149 u78 78),Z1210,Z1210⟩,⟨Z2170,Z5693,Z2170,Z2170⟩,⟨(R u121 Z2930 121),(R (R (R Z6929 u6 6) u54 54) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z677,(R (R Z4768 u8 8) u72 72),Z677,Z677⟩,⟨(R u27 Z1396 27),Z5261,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5816,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R Z7007 u6 6) u70 70),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z911,(R (R Z4847 u8 8) u72 72),Z911,Z911⟩,⟨(R Z1550 u78 78),Z5397,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2580,(R (R Z6076 u6 6) u70 70),Z2580,Z2580⟩,⟨Z3297,(R Z7545 u40 40),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3593,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1097,(R Z5079 u78 78),Z1097,Z1097⟩,⟨Z1861,Z5547,Z1861,Z1861⟩,⟨Z2813,Z6849,Z2813,Z2813⟩⟩,⟨⟨(R u91 Z555 91),Z3861,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,(R Z5169 u78 78),Z1242,Z1242⟩,⟨Z2227,Z5725,Z2227,Z2227⟩,⟨Z2946,(R (R Z6946 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z758,(R (R Z4787 u8 8) u72 72),Z758,Z758⟩,⟨Z1455,Z5314,Z1455,Z1455⟩,⟨Z2418,Z5854,Z2418,Z2418⟩,⟨Z3200,(R (R (R Z7023 u6 6) u46 46) u70 70),Z3200,Z3200⟩⟩,⟨⟨Z935,(R (R Z4867 u8 8) u72 72),Z935,Z935⟩,⟨(R u91 Z1596 91),Z5416,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,(R Z6158 u54 54),Z2641,Z2641⟩,⟨Z3317,(R Z7776 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3645,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1147 u70 70),(R Z5095 u78 78),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z5584,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2864,(R (R (R Z6893 u6 6) u40 40) u70 70),Z2864,Z2864⟩⟩,⟨⟨Z602,Z3887,Z602,Z602⟩,⟨Z1327,(R Z5185 u78 78),Z1327,Z1327⟩,⟨Z2243,Z5759,Z2243,Z2243⟩,⟨(R u121 Z2981 121),(R (R Z6964 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4805 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1494,Z5342,Z1494,Z1494⟩,⟨Z2470,Z5872,Z2470,Z2470⟩,⟨Z3246,(R Z7099 u40 40),Z3246,Z3246⟩⟩,⟨⟨Z1001,(R (R Z4890 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1646,Z5450,Z1646,Z1646⟩,⟨Z2658,Z6458,Z2658,Z2658⟩,⟨Z3385,(R Z7833 u46 46),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1008,(R (R Z4895 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1651,Z5459,Z1651,Z1651⟩,⟨Z2663,Z6486,Z2663,Z2663⟩⟩,⟨⟨(R u103 Z346 103),Z3707,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1157,(R Z5101 u78 78),Z1157,Z1157⟩,⟨(R u103 Z2042 103),Z5604,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R Z2884 u40 40),(R (R (R Z6898 u6 6) u54 54) u70 70),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z607,(R (R Z4737 u8 8) u72 72),Z607,Z607⟩,⟨Z1347,(R Z5191 u78 78),Z1347,Z1347⟩,⟨Z2253,Z5765,Z2253,Z2253⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6969 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z813,(R (R Z4810 u8 8) u72 72),Z813,Z813⟩,⟨Z1500,Z5353,Z1500,Z1500⟩,⟨Z2475,Z5978,Z2475,Z2475⟩,⟨Z3262,(R Z7194 u40 40),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3472,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,Z5003,Z1032,Z1032⟩,⟨(R (R Z1788 u33 33) u39 39),Z5487,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2681,Z6710,Z2681,Z2681⟩⟩,⟨⟨Z475,Z3762,Z475,Z475⟩,⟨Z1189,(R Z5132 u78 78),Z1189,Z1189⟩,⟨Z2144,Z5659,Z2144,Z2144⟩,⟨Z2904,(R (R Z6915 u6 6) u70 70),Z2904,Z2904⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R (R Z4757 u8 8) u72 72) u78 78),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1384 91),Z5215,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2269,Z5786,Z2269,Z2269⟩,⟨Z3100,(R (R Z6987 u6 6) u70 70),Z3100,Z3100⟩⟩,⟨⟨Z878,(R (R Z4828 u8 8) u72 72),Z878,Z878⟩,⟨Z1517,Z5381,Z1517,Z1517⟩,⟨(R u121 Z2529 121),(R (R Z6052 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3278,Z7394,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z5065 u78 78),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1828,Z5528,Z1828,Z1828⟩,⟨Z2699,(R (R Z6729 u6 6) u70 70),Z2699,Z2699⟩⟩,⟨⟨Z509,Z3824,Z509,Z509⟩,⟨(R Z1222 u8 8),(R Z5154 u78 78),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2198,Z5700,Z2198,Z2198⟩,⟨(R u121 Z2935 121),(R (R Z6934 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z728,(R (R Z4774 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1422 91),Z5283,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z5829,Z2401,Z2401⟩,⟨(R Z3181 u46 46),(R (R (R Z7012 u6 6) u40 40) u70 70),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z923,(R (R Z4856 u8 8) u72 72),Z923,Z923⟩,⟨(R u27 Z1564 27),Z5403,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2592 u98 98),(R (R Z6086 u6 6) u70 70),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3303,(R Z7608 u40 40),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z181,Z3613,Z181,Z181⟩,⟨Z1123,(R Z5084 u78 78),Z1123,Z1123⟩,⟨(R Z1866 u98 98),Z5562,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6859 u40 40),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z566,Z3873,Z566,Z566⟩,⟨(R Z1251 u72 72),(R Z5174 u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2232,Z5743,Z2232,Z2232⟩,⟨(R u57 Z2951 57),(R (R Z6952 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z771,(R (R Z4793 u8 8) u72 72),Z771,Z771⟩,⟨Z1469,Z5321,Z1469,Z1469⟩,⟨Z2441,Z5860,Z2441,Z2441⟩,⟨Z3207,(R (R (R Z7028 u6 6) u54 54) u70 70),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4874 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,Z5426,Z1621,Z1621⟩,⟨Z2647,Z6314,Z2647,Z2647⟩,⟨Z3327,(R (R Z7797 u40 40) u46 46),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3420,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1014,(R (R Z4899 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1655,Z5469,Z1655,Z1655⟩,⟨Z2667,Z6594,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z411 1),Z3718,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1169,(R Z5111 u78 78),Z1169,Z1169⟩,⟨(R (R Z2063 u72 72) u102 102),Z5612,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2889,(R (R Z6902 u6 6) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z611,(R (R Z4744 u8 8) u72 72),Z611,Z611⟩,⟨Z1355,Z5197,Z1355,Z1355⟩,⟨Z2257,Z5770,Z2257,Z2257⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6974 u6 6) u40 40) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4814 u8 8) u72 72),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1504,Z5361,Z1504,Z1504⟩,⟨Z2479,Z6026,Z2479,Z2479⟩,⟨Z3266,(R Z7265 u40 40),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5018,Z1036,Z1036⟩,⟨(R u103 Z1798 103),Z5496,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2687,(R (R Z6716 u6 6) u70 70),Z2687,Z2687⟩⟩,⟨⟨Z482,Z3784,Z482,Z482⟩,⟨Z1199,(R Z5136 u78 78),Z1199,Z1199⟩,⟨Z2156,Z5675,Z2156,Z2156⟩,⟨Z2908,(R (R Z6920 u6 6) u70 70),Z2908,Z2908⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R (R (R Z4761 u8 8) u72 72) u78 78),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1389 91),Z5224,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2274,Z5799,Z2274,Z2274⟩,⟨Z3105,(R (R Z6991 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨Z896,(R (R Z4839 u8 8) u72 72),Z896,Z896⟩,⟨Z1526,Z5386,Z1526,Z1526⟩,⟨(R u34 Z2557 34),(R (R Z6066 u6 6) u70 70),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3283,Z7439,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1089 u69 69),(R Z5070 u78 78),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z1838,Z5532,Z1838,Z1838⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z6771 u40 40),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z534,Z3833,Z534,Z534⟩,⟨(R Z1227 u8 8),(R Z5159 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2219,Z5705,Z2219,Z2219⟩,⟨(R u121 Z2939 121),(R (R Z6939 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,(R (R Z4780 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1426 91),Z5297,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2407 u39 39),Z5842,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3186,(R (R (R Z7016 u6 6) u46 46) u70 70),Z3186,Z3186⟩⟩,⟨⟨Z927,(R (R Z4860 u8 8) u72 72),Z927,Z927⟩,⟨(R u91 Z1580 91),Z5409,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,(R (R Z6094 u6 6) u70 70),Z2606,Z2606⟩,⟨Z3309,(R Z7665 u40 40),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3633,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1130,(R Z5088 u78 78),Z1130,Z1130⟩,⟨(R Z1870 u98 98),Z5572,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u103 Z2838 103),(R (R Z6884 u6 6) u70 70),(R u103 Z2838 103),(R u103 Z2838 103)⟩⟩,⟨⟨Z583,Z3877,Z583,Z583⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5178 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2236,Z5750,Z2236,Z2236⟩,⟨(R u121 Z2974 121),(R (R (R Z6956 u6 6) u54 54) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,(R (R Z4797 u8 8) u72 72),Z775,Z775⟩,⟨Z1476,Z5326,Z1476,Z1476⟩,⟨(R (R Z2461 u40 40) u46 46),Z5864,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3211,(R (R Z7032 u6 6) u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4882 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1634,Z5431,Z1634,Z1634⟩,⟨Z2651,(R Z6370 u40 40),Z2651,Z2651⟩,⟨Z3352,(R (R Z7807 u40 40) u46 46),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,(R (R Z4903 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u38 (R u34 Z1724 34) 38),Z5473,(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2673,(R Z6660 u46 46),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z441 65),Z3732,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1178,(R Z5115 u78 78),Z1178,Z1178⟩,⟨(R u121 Z2100 121),Z5625,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2896,(R (R Z6906 u6 6) u70 70),Z2896,Z2896⟩⟩,⟨⟨Z615,(R (R Z4749 u8 8) u72 72),Z615,Z615⟩,⟨(R u27 Z1363 27),Z5204,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2261,Z5775,Z2261,Z2261⟩,⟨Z3074,(R (R Z6978 u6 6) u70 70),Z3074,Z3074⟩⟩,⟨⟨Z830,(R (R Z4819 u8 8) u72 72),Z830,Z830⟩,⟨Z1508,Z5372,Z1508,Z1508⟩,⟨Z2484,(R (R Z6036 u6 6) u70 70),Z2484,Z2484⟩,⟨Z3270,(R Z7312 u40 40),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1040,Z5029,Z1040,Z1040⟩,⟨Z1811,Z5504,Z1811,Z1811⟩,⟨Z2691,(R (R Z6720 u6 6) u70 70),Z2691,Z2691⟩⟩,⟨⟨Z488,Z3794,Z488,Z488⟩,⟨Z1205,(R Z5145 u78 78),Z1205,Z1205⟩,⟨(R Z2167 u98 98),Z5679,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u57 Z2915 57),(R (R (R Z6926 u6 6) u46 46) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z4765 u8 8) u72 72) u78 78),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1393 91),Z5234,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2377 u78 78) u102 102) u109 109),Z5813,(R (R (R Z2377 u78 78) u102 102) u109 109),(R (R (R Z2377 u78 78) u102 102) u109 109)⟩,⟨(R u121 Z3132 121),(R (R Z7004 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z906,(R (R Z4844 u8 8) u72 72),Z906,Z906⟩,⟨Z1533,Z5390,Z1533,Z1533⟩,⟨Z2571,(R (R (R Z6071 u6 6) u40 40) u70 70),Z2571,Z2571⟩,⟨Z3291,(R Z7506 u46 46),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z149,Z3579,Z149,Z149⟩,⟨(R (R Z1094 u69 69) u117 117),(R Z5074 u78 78),(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨Z1852,Z5544,Z1852,Z1852⟩,⟨(R Z2805 u102 102),(R Z6823 u46 46),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z548 91),Z3858,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1234,(R Z5163 u78 78),Z1234,Z1234⟩,⟨Z2223,Z5712,Z2223,Z2223⟩,⟨(R u121 Z2943 121),(R (R (R Z6943 u6 6) u54 54) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z754,(R (R Z4784 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1430 91),Z5307,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z5849,Z2415,Z2415⟩,⟨Z3194,(R (R Z7020 u6 6) u70 70),Z3194,Z3194⟩⟩,⟨⟨Z932,(R (R Z4864 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1590 91),Z5413,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,Z6118,Z2623,Z2623⟩,⟨Z3314,(R Z7719 u46 46),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3641,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1139,(R Z5092 u78 78),Z1139,Z1139⟩,⟨(R u103 (R u101 Z1988 101) 103),Z5580,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u103 Z2852 103),(R (R Z6888 u6 6) u70 70),(R u103 Z2852 103),(R u103 Z2852 103)⟩⟩,⟨⟨Z596,Z3882,Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5182 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2240,Z5756,Z2240,Z2240⟩,⟨(R u121 Z2978 121),(R (R Z6960 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4802 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1483,Z5335,Z1483,Z1483⟩,⟨Z2465,Z5869,Z2465,Z2465⟩,⟨Z3236,(R (R Z7036 u6 6) u70 70),Z3236,Z3236⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4887 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1641,Z5443,Z1641,Z1641⟩,⟨Z2655,Z6414,Z2655,Z2655⟩,⟨Z3359,(R (R Z7820 u46 46) u54 54),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3458,Z35,Z35⟩,⟨Z1028,Z4925,Z1028,Z1028⟩,⟨Z1765,Z5479,Z1765,Z1765⟩,⟨Z2677,Z6688,Z2677,Z2677⟩⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,⟨Z1183,(R Z5127 u78 78),Z1183,Z1183⟩,⟨(R u34 Z2126 34),Z5648,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨Z2900,(R (R (R Z6911 u6 6) u46 46) u70 70),Z2900,Z2900⟩⟩,⟨⟨Z619,(R (R (R Z4753 u8 8) u72 72) u78 78),Z619,Z619⟩,⟨(R u91 Z1380 91),Z5209,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2265,Z5782,Z2265,Z2265⟩,⟨Z3092,(R (R Z6983 u6 6) u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z862 65),(R (R Z4824 u8 8) u72 72),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1512,Z5377,Z1512,Z1512⟩,⟨(R u57 Z2490 57),(R (R Z6044 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3274,(R Z7377 u46 46),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1047,Z5055,Z1047,Z1047⟩,⟨(R u34 Z1821 34),Z5508,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2695,(R (R (R Z6725 u6 6) u46 46) u70 70),Z2695,Z2695⟩⟩,⟨⟨Z501,Z3820,Z501,Z501⟩,⟨Z1212,(R Z5150 u78 78),Z1212,Z1212⟩,⟨Z2175,Z5695,Z2175,Z2175⟩,⟨(R u121 Z2931 121),(R (R Z6930 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z683,(R (R Z4769 u8 8) u72 72),Z683,Z683⟩,⟨(R u27 Z1398 27),Z5264,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,Z5820,Z2382,Z2382⟩,⟨Z3158,(R (R Z7008 u6 6) u70 70),Z3158,Z3158⟩⟩,⟨⟨Z914,(R (R Z4848 u8 8) u72 72),Z914,Z914⟩,⟨(R Z1551 u78 78),Z5399,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2585,(R (R (R Z6078 u6 6) u46 46) u70 70),Z2585,Z2585⟩,⟨Z3298,(R Z7570 u40 40),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z165,Z3596,Z165,Z165⟩,⟨Z1100,(R Z5080 u78 78),Z1100,Z1100⟩,⟨Z1862,Z5548,Z1862,Z1862⟩,⟨Z2815,Z6852,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z557 91),Z3862,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1245,(R Z5170 u78 78),Z1245,Z1245⟩,⟨Z2228,Z5731,Z2228,Z2228⟩,⟨(R u57 Z2947 57),(R (R Z6947 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z760,(R (R Z4788 u8 8) u72 72),Z760,Z760⟩,⟨Z1456,Z5315,Z1456,Z1456⟩,⟨(R u103 Z2425 103),Z5855,(R u103 Z2425 103),(R u103 Z2425 103)⟩,⟨Z3201,(R (R (R (R Z7024 u6 6) u46 46) u54 54) u70 70),Z3201,Z3201⟩⟩,⟨⟨Z936,(R (R Z4868 u8 8) u72 72),Z936,Z936⟩,⟨(R u91 Z1597 91),Z5417,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,Z6162,Z2642,Z2642⟩,⟨Z3319,Z7778,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3647,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1148,(R Z5096 u78 78),Z1148,Z1148⟩,⟨(R u103 (R u101 Z1998 101) 103),Z5585,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2866,(R (R Z6894 u6 6) u70 70),Z2866,Z2866⟩⟩,⟨⟨Z603,Z3891,Z603,Z603⟩,⟨Z1329,(R Z5187 u78 78),Z1329,Z1329⟩,⟨Z2244,Z5760,Z2244,Z2244⟩,⟨(R u121 Z2982 121),(R (R (R Z6965 u6 6) u46 46) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4806 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1495,Z5345,Z1495,Z1495⟩,⟨Z2471,(R (R Z5954 u6 6) u70 70),Z2471,Z2471⟩,⟨Z3257,(R Z7110 u40 40),Z3257,Z3257⟩⟩,⟨⟨Z1002,(R (R Z4891 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1647,Z5451,Z1647,Z1647⟩,⟨Z2659,(R Z6472 u46 46),Z2659,Z2659⟩,⟨Z3386,(R Z7835 u46 46),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1010,(R (R Z4896 u8 8) u72 72),Z1010,Z1010⟩,⟨Z1652,Z5460,Z1652,Z1652⟩,⟨Z2664,Z6582,Z2664,Z2664⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3708,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1158,(R Z5103 u78 78),Z1158,Z1158⟩,⟨(R u103 Z2043 103),Z5607,(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨Z2886,(R (R Z6899 u6 6) u70 70),Z2886,Z2886⟩⟩,⟨⟨Z608,(R (R Z4740 u8 8) u72 72),Z608,Z608⟩,⟨Z1350,(R Z5192 u78 78),Z1350,Z1350⟩,⟨Z2254,Z5767,Z2254,Z2254⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6970 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z822,(R (R Z4811 u8 8) u72 72),Z822,Z822⟩,⟨Z1501,Z5354,Z1501,Z1501⟩,⟨Z2476,Z5986,Z2476,Z2476⟩,⟨Z3263,(R Z7212 u54 54),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3488,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1033,Z5012,Z1033,Z1033⟩,⟨(R (R Z1791 u33 33) u39 39),Z5490,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2684,(R (R Z6713 u6 6) u70 70),Z2684,Z2684⟩⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,⟨Z1196,(R Z5133 u78 78),Z1196,Z1196⟩,⟨Z2147,Z5667,Z2147,Z2147⟩,⟨Z2905,(R (R Z6916 u6 6) u70 70),Z2905,Z2905⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R (R Z4758 u8 8) u72 72) u78 78),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1385 91),Z5218,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2270,Z5787,Z2270,Z2270⟩,⟨Z3101,(R (R Z6988 u6 6) u70 70),Z3101,Z3101⟩⟩,⟨⟨Z883,(R (R Z4834 u8 8) u72 72),Z883,Z883⟩,⟨Z1518,Z5382,Z1518,Z1518⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z6054 u6 6) u70 70),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3279,(R Z7403 u40 40),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1070,(R Z5066 u78 78),Z1070,Z1070⟩,⟨(R u34 Z1832 34),Z5529,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2790,(R (R Z6730 u6 6) u70 70),Z2790,Z2790⟩⟩,⟨⟨(R Z510 u78 78),Z3825,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1224 u8 8),(R Z5155 u78 78),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2200,Z5701,Z2200,Z2200⟩,⟨(R u121 Z2936 121),(R (R Z6935 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z731,(R (R Z4775 u8 8) u72 72),Z731,Z731⟩,⟨(R u91 Z1423 91),Z5292,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5836,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R (R Z3182 u46 46) u54 54),(R (R (R (R Z7013 u6 6) u40 40) u54 54) u70 70),(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩⟩,⟨⟨Z924,(R (R Z4857 u8 8) u72 72),Z924,Z924⟩,⟨(R u27 Z1565 27),Z5404,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2593 u98 98),(R (R Z6088 u6 6) u70 70),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3305,(R Z7611 u40 40),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z182,Z3615,Z182,Z182⟩,⟨Z1125,(R Z5085 u78 78),Z1125,Z1125⟩,⟨(R Z1867 u98 98),Z5567,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2831 u39 39),(R Z6862 u40 40),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z576,Z3874,Z576,Z576⟩,⟨(R Z1252 u72 72),(R Z5175 u78 78),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2233,Z5747,Z2233,Z2233⟩,⟨(R u57 Z2952 57),(R (R (R Z6953 u6 6) u46 46) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z772,(R (R Z4794 u8 8) u72 72),Z772,Z772⟩,⟨Z1470,Z5322,Z1470,Z1470⟩,⟨Z2442,Z5861,Z2442,Z2442⟩,⟨Z3208,(R (R Z7029 u6 6) u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4875 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,Z5428,Z1622,Z1622⟩,⟨Z2648,(R Z6338 u54 54),Z2648,Z2648⟩,⟨Z3331,(R Z7799 u40 40),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3425,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R (R Z4900 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1656,Z5470,Z1656,Z1656⟩,⟨Z2668,(R Z6628 u40 40),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z415 1),Z3722,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1175,(R Z5112 u78 78),Z1175,Z1175⟩,⟨(R u57 Z2067 57),Z5613,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2890,(R (R Z6903 u6 6) u70 70),Z2890,Z2890⟩⟩,⟨⟨Z612,(R (R Z4746 u8 8) u72 72),Z612,Z612⟩,⟨Z1356,Z5198,Z1356,Z1356⟩,⟨Z2258,Z5771,Z2258,Z2258⟩,⟨Z3052,(R (R Z6975 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4815 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1505,Z5363,Z1505,Z1505⟩,⟨Z2480,(R (R Z6030 u6 6) u70 70),Z2480,Z2480⟩,⟨Z3267,(R (R Z7266 u40 40) u46 46),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1037,Z5021,Z1037,Z1037⟩,⟨Z1799,Z5500,Z1799,Z1799⟩,⟨Z2688,(R (R Z6717 u6 6) u70 70),Z2688,Z2688⟩⟩,⟨⟨Z483,Z3786,Z483,Z483⟩,⟨Z1200,(R Z5137 u78 78),Z1200,Z1200⟩,⟨Z2162,Z5676,Z2162,Z2162⟩,⟨Z2909,(R (R Z6923 u6 6) u70 70),Z2909,Z2909⟩⟩,⟨⟨(R (R (R Z666 u69 69) u78 78) u109 109),(R (R (R Z4762 u8 8) u72 72) u78 78),(R (R (R Z666 u69 69) u78 78) u109 109),(R (R (R Z666 u69 69) u78 78) u109 109)⟩,⟨(R u91 Z1390 91),Z5230,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2275,Z5807,Z2275,Z2275⟩,⟨(R u57 Z3106 57),(R (R (R Z7001 u6 6) u40 40) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z898,(R (R Z4840 u8 8) u72 72),Z898,Z898⟩,⟨Z1527,Z5387,Z1527,Z1527⟩,⟨(R u34 Z2561 34),(R (R Z6068 u6 6) u70 70),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3284,(R Z7467 u40 40),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1091 u69 69) u117 117),(R Z5071 u78 78),(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨Z1849,Z5533,Z1849,Z1849⟩,⟨(R (R Z2802 u102 102) u117 117),(R Z6798 u40 40),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z541 91),Z3835,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1228,(R Z5160 u78 78),Z1228,Z1228⟩,⟨Z2220,Z5706,Z2220,Z2220⟩,⟨(R u121 Z2940 121),(R (R (R Z6940 u6 6) u46 46) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z751,(R (R Z4781 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1427 91),Z5303,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2408 u39 39) u45 45),Z5843,(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3187,(R (R Z7017 u6 6) u70 70),Z3187,Z3187⟩⟩,⟨⟨Z929,(R (R Z4861 u8 8) u72 72),Z929,Z929⟩,⟨(R u91 Z1584 91),Z5410,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,(R (R Z6096 u6 6) u70 70),Z2616,Z2616⟩,⟨Z3310,(R Z7673 u46 46),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3635,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1132,(R Z5089 u78 78),Z1132,Z1132⟩,⟨(R u103 (R u101 Z1985 101) 103),Z5574,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2841,(R (R Z6885 u6 6) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z592,Z3879,Z592,Z592⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5179 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2237,Z5751,Z2237,Z2237⟩,⟨(R u121 Z2975 121),(R (R Z6957 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,(R (R Z4798 u8 8) u72 72),Z776,Z776⟩,⟨Z1477,Z5330,Z1477,Z1477⟩,⟨Z2462,Z5865,Z2462,Z2462⟩,⟨Z3219,(R (R Z7033 u6 6) u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4883 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1635,Z5432,Z1635,Z1635⟩,⟨Z2652,(R Z6372 u40 40),Z2652,Z2652⟩,⟨Z3353,(R Z7814 u40 40),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z4908 u78 78),Z1025,Z1025⟩,⟨(R u34 Z1726 34),Z5476,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2674,Z6676,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z443 65),Z3750,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1180,(R Z5116 u78 78),Z1180,Z1180⟩,⟨(R u121 Z2106 121),Z5635,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2897,(R (R Z6908 u6 6) u70 70),Z2897,Z2897⟩⟩,⟨⟨Z616,(R (R Z4750 u8 8) u72 72),Z616,Z616⟩,⟨(R u27 Z1377 27),Z5205,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2262,Z5776,Z2262,Z2262⟩,⟨Z3075,(R (R (R Z6979 u6 6) u54 54) u70 70),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4821 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1509,Z5373,Z1509,Z1509⟩,⟨Z2486,(R (R Z6038 u6 6) u70 70),Z2486,Z2486⟩,⟨Z3271,(R Z7335 u40 40),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1041,Z5033,Z1041,Z1041⟩,⟨(R Z1815 u97 97),Z5505,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2692,(R (R Z6722 u6 6) u70 70),Z2692,Z2692⟩⟩,⟨⟨Z495,Z3799,Z495,Z495⟩,⟨Z1206,(R Z5146 u78 78),Z1206,Z1206⟩,⟨(R Z2168 u98 98),Z5680,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2916 57),(R (R Z6927 u6 6) u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z672,(R (R (R Z4766 u8 8) u72 72) u78 78),Z672,Z672⟩,⟨Z1394,Z5246,Z1394,Z1394⟩,⟨(R (R (R Z2379 u78 78) u102 102) u109 109),Z5814,(R (R (R Z2379 u78 78) u102 102) u109 109),(R (R (R Z2379 u78 78) u102 102) u109 109)⟩,⟨(R u121 Z3138 121),(R (R Z7005 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z908,(R (R Z4845 u8 8) u72 72),Z908,Z908⟩,⟨Z1537,Z5392,Z1537,Z1537⟩,⟨Z2574,(R (R (R Z6072 u6 6) u40 40) u70 70),Z2574,Z2574⟩,⟨Z3293,(R Z7516 u46 46),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3589,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1095,(R Z5076 u78 78),Z1095,Z1095⟩,⟨Z1853,Z5545,Z1853,Z1853⟩,⟨Z2806,(R Z6833 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z550 91),Z3859,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1236,(R Z5165 u78 78),Z1236,Z1236⟩,⟨Z2224,Z5713,Z2224,Z2224⟩,⟨(R u121 Z2944 121),(R (R Z6944 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z755,(R (R Z4785 u8 8) u72 72),Z755,Z755⟩,⟨Z1447,Z5308,Z1447,Z1447⟩,⟨(R u103 Z2416 103),Z5851,(R u103 Z2416 103),(R u103 Z2416 103)⟩,⟨Z3198,(R (R Z7021 u6 6) u70 70),Z3198,Z3198⟩⟩,⟨⟨Z933,(R (R Z4865 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1591 91),Z5414,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,Z6122,Z2630,Z2630⟩,⟨Z3315,(R Z7769 u40 40),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3642,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1142 u70 70),(R Z5093 u78 78),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z5581,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R Z2854 u117 117),(R (R Z6889 u6 6) u70 70),(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨Z598,Z3883,Z598,Z598⟩,⟨Z1307,(R Z5183 u78 78),Z1307,Z1307⟩,⟨Z2241,Z5757,Z2241,Z2241⟩,⟨(R u121 Z2979 121),(R (R Z6962 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4803 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1487,Z5337,Z1487,Z1487⟩,⟨Z2466,Z5870,Z2466,Z2466⟩,⟨Z3239,Z7055,Z3239,Z3239⟩⟩,⟨⟨Z985,(R (R Z4888 u8 8) u72 72),Z985,Z985⟩,⟨Z1642,Z5445,Z1642,Z1642⟩,⟨Z2656,Z6430,Z2656,Z2656⟩,⟨Z3382,(R Z7822 u46 46),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3469,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,Z4939,Z1029,Z1029⟩,⟨Z1773,Z5480,Z1773,Z1773⟩,⟨Z2678,Z6694,Z2678,Z2678⟩⟩,⟨⟨Z460,Z3755,Z460,Z460⟩,⟨Z1186,(R Z5128 u78 78),Z1186,Z1186⟩,⟨(R u34 Z2132 34),Z5649,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z2901,(R (R Z6912 u6 6) u70 70),Z2901,Z2901⟩⟩,⟨⟨Z621,(R (R (R Z4754 u8 8) u72 72) u78 78),Z621,Z621⟩,⟨(R u91 Z1381 91),Z5212,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2266,Z5783,Z2266,Z2266⟩,⟨Z3095,(R (R (R Z6984 u6 6) u40 40) u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4825 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1513,Z5378,Z1513,Z1513⟩,⟨(R (R Z2511 u33 33) u53 53),(R (R Z6046 u6 6) u70 70),(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,⟨Z3275,Z7382,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z5058 u78 78),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u34 Z1822 34),Z5517,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2696,(R (R Z6726 u6 6) u70 70),Z2696,Z2696⟩⟩,⟨⟨(R Z506 u78 78),Z3821,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1214,(R Z5151 u78 78),Z1214,Z1214⟩,⟨Z2188,Z5696,Z2188,Z2188⟩,⟨(R u121 Z2932 121),(R (R Z6931 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4770 u8 8) u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u27 Z1403 27),Z5274,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z5822,Z2388,Z2388⟩,⟨Z3162,(R (R (R Z7009 u6 6) u40 40) u70 70),Z3162,Z3162⟩⟩,⟨⟨Z918,(R (R Z4849 u8 8) u72 72),Z918,Z918⟩,⟨(R Z1552 u78 78),Z5400,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2588 u98 98),(R (R (R Z6080 u6 6) u46 46) u70 70),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3299,(R Z7572 u46 46),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z175,Z3599,Z175,Z175⟩,⟨Z1106,(R Z5081 u78 78),Z1106,Z1106⟩,⟨Z1863,Z5550,Z1863,Z1863⟩,⟨Z2824,(R Z6856 u40 40),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z558 91),Z3863,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),(R Z5171 u78 78),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2229,Z5734,Z2229,Z2229⟩,⟨(R u57 Z2948 57),(R (R Z6948 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z761,(R (R Z4789 u8 8) u72 72),Z761,Z761⟩,⟨Z1461,Z5317,Z1461,Z1461⟩,⟨(R u103 Z2428 103),Z5856,(R u103 Z2428 103),(R u103 Z2428 103)⟩,⟨Z3203,(R (R (R Z7025 u6 6) u46 46) u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4869 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z5420,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,Z6166,Z2644,Z2644⟩,⟨Z3321,(R Z7782 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3649,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1151,(R Z5098 u78 78),Z1151,Z1151⟩,⟨(R u103 (R u101 Z1999 101) 103),Z5586,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2868,(R (R (R Z6895 u6 6) u46 46) u70 70),Z2868,Z2868⟩⟩,⟨⟨Z604,(R (R (R Z4733 u8 8) u72 72) u78 78),Z604,Z604⟩,⟨Z1330,(R Z5188 u78 78),Z1330,Z1330⟩,⟨Z2245,Z5761,Z2245,Z2245⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6966 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4807 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1496,Z5346,Z1496,Z1496⟩,⟨Z2472,(R (R Z5956 u6 6) u70 70),Z2472,Z2472⟩,⟨Z3258,(R Z7139 u46 46),Z3258,Z3258⟩⟩,⟨⟨Z1003,(R (R Z4892 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1648,Z5452,Z1648,Z1648⟩,⟨Z2660,Z6476,Z2660,Z2660⟩,⟨Z3388,(R Z7836 u46 46),Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32654 ok32654)
