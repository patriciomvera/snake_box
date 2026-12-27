import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s21767 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9150359765465805717532) (lf 548869) (lf 548869)) (node (lf 11745468579) (lf 846775148047990832) (lf 11745468579) (lf 11745468579)) (node (lf 15906480325) (lf 8707709960891962720276) (lf 15906480325) (lf 15906480325)) (lf 974935)) (node (node (lf 81000834017453136196747268) (lf 9298122870339612098590) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1532083) (lf 6493947543058389352456) (lf 1532083) (lf 1532083)) (node (lf 16644751512) (lf 8781713125362212110384) (lf 16644751512) (lf 16644751512)) (lf 70927023611969)) (node (node (lf 12416393353) (lf 9298122878036193493036) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026781) (lf 7231790286609372577804) (lf 35738222026781) (lf 35738222026781)) (lf 59930162274341) (lf 3506491)) (node (node (lf 10671595673) (lf 1135032458745249888) (lf 10671595673) (lf 10671595673)) (node (lf 12953559217) (lf 8781316789903305113614) (lf 12953559217) (lf 12953559217)) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 1409359877) (lf 9297996768450533867548) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 999902483382517820) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 8191201130125690634266) (lf 14966972615) (lf 14966972615)) (lf 8523833403)) (node (node (lf 3288457225) (lf 9297969753449839362088) (lf 3288457225) (lf 3288457225)) (node (lf 9002857884217955877012) (lf 7305703361494888349704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846119067) (lf 9445795918614033694780) (lf 16846119067) (lf 16846119067)) (lf 141304224686273)) (node (node (lf 33537051025429) (lf 9371756733043346669614) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472891) (lf 8117306059743079727116) (lf 139101174472891) (lf 139101174472891)) (lf 13208400238163494748198) (lf 3195211)) (node (node (lf 1859747) (lf 806234502379896840) (lf 1859747) (lf 1859747)) (node (lf 97926681115943859833552900) (lf 8781388847497343172622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129856946225) (lf 138546787188747))) (node (node (node (lf 13221666949) (lf 963856088607408156) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060943) (lf 6936606350433440595976) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 8191201135623248773156) (lf 14430134419) (lf 14430134419)) (lf 114852675792889672658288700)) (node (node (lf 99516071190661) (lf 1134999473396383784) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639465) (lf 8781532959386884407304) (lf 3825639465) (lf 3825639465)) (lf 995415378645057692) (lf 3293453)) (node (node (lf 121506572230797) (lf 9298276008120105762874) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 8781496932788888633356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 136355549839528) (lf 3318163)) (node (node (lf 8412526040113757855906) (lf 806222408020246540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489704943750) (lf 8117450176030667472910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 111830139851395718072385586) (lf 1143997876692123672))) (node (node (node (lf 1122313) (lf 9298275991627431346204) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 8190993954647226564616) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 8191237171017337569328) (lf 1761367) (lf 1761367)) (lf 140203773386943)) (node (node (lf 14429642899) (lf 8855301941074556616748) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 5460875833932270125068) (lf 1531963) (lf 1531963)) (lf 140202699579551) (lf 3293467)) (node (node (lf 10551816850382935736334) (lf 1144030862041055304) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325179) (lf 9445723834631716569100) (lf 17114325179) (lf 17114325179)) (lf 110016382146554406048989228) (lf 3211631)) (node (node (lf 1384489) (lf 1062947927746248716) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 9445795893325266255886) (lf 1794243) (lf 1794243)) (lf 8389566565) (lf 756690504137375772)))) (node (node (node (node (lf 548899) (lf 7822203199355556839452) (lf 548899) (lf 548899)) (node (lf 128655344124076) (lf 891811144321777712) (lf 128655344124076) (lf 128655344124076)) (node (lf 15906480269) (lf 9445723839029763080212) (lf 15906480269) (lf 15906480269)) (lf 2023639)) (node (node (lf 112161730035853) (lf 9298275992726942973982) (lf 112161730035853) (lf 112161730035853)) (node (lf 33538661720085) (lf 8191047997842755108872) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869907) (lf 8191237177614407335996) (lf 6241869907) (lf 6241869907)) (lf 70926889525345)) (node (node (lf 32437673631771) (lf 1116987273641721900) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 8781316788803793485836) (lf 68723570860061) (lf 68723570860061)) (lf 130307497681061) (lf 3350935)) (node (node (lf 105563720745112) (lf 1135043453861691488) (lf 105563720745112) (lf 105563720745112)) (node (lf 9445602264933595545776) (lf 7231817309306648477710) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 110621361578709332567834702) (lf 3416479))) (node (node (node (lf 4630618117) (lf 9371810766343270563868) (lf 4630618117) (lf 4630618117)) (node (lf 12684992677) (lf 1112510067393658948) (lf 12684992677) (lf 12684992677)) (node (lf 16040714383) (lf 8707745992987516633114) (lf 16040714383) (lf 16040714383)) (lf 16980598971)) (node (node (lf 10134659219) (lf 9297996775047603634216) (lf 10134659219) (lf 10134659219)) (node (lf 516119) (lf 8781442887394336833544) (lf 516119) (lf 516119)) (node (lf 68725718605853) (lf 8707863109667572662340) (lf 68725718605853) (lf 68725718605853)) (lf 1157563659344281792)) (node (node (lf 51131384569883) (lf 954858784957300782) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 6936768482219049484300) (lf 139100906021037) (lf 139100906021037)) (lf 9076870067985174806694) (lf 3342667)) (node (node (lf 55528894308389) (lf 1112492471180820488) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276495052932) (lf 8117360104038119899150) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194349) (lf 139646433230859))) (node (node (node (lf 1006706695) (lf 1026906483659112476) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155279) (lf 8190984947447971807240) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832804051) (lf 8707854084876131860516) (lf 14832804051) (lf 14832804051)) (lf 9445872513900345131228)) (node (node (lf 7822122132367603810436) (lf 783720899605282860) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705081) (lf 8707754990291166740488) (lf 8120705081) (lf 8120705081)) (lf 1135028616360984732) (lf 3293455)) (node (node (lf 14832345237) (lf 1080969471202164800) (lf 14832345237) (lf 14832345237)) (node (lf 4228341807) (lf 8191237151226128269324) (lf 4228341807) (lf 4228341807)) (lf 16846266603) (lf 3490145)) (node (node (lf 8412526040113757855876) (lf 1112473779751305228) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876621) (lf 9445615749340171108366) (lf 876621) (lf 876621)) (lf 2007219) (lf 6420178592157042720796))) (node (node (node (lf 79791760605869319544422404) (lf 756691605259616286) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362477609) (lf 5682263782215928414216) (lf 4362477609) (lf 4362477609)) (node (lf 14430134471) (lf 8117459201921619902512) (lf 14430134471) (lf 14430134471)) (lf 9445881518900173848766)) (node (node (lf 7895918115861830975622) (lf 954857684640268332) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909018) (lf 6936615359831718608908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1144036915530023070) (lf 3490079)) (node (node (lf 12819095707) (lf 139646433230920) (lf 12819095707) (lf 12819095707)) (node (lf 70922862567473) (lf 8781713105571002810380) (lf 70922862567473) (lf 70922862567473)) (lf 139104396091627) (lf 3457393)) (node (node (lf 10920724719606218145800) (lf 1153019920293822476) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1679437) (lf 7231817312605183361044) (lf 1679437) (lf 1679437)) (lf 16980582645) (lf 9150341751067296202780)))) (node (node (node (node (lf 1335429) (lf 9150368772665060474908) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 1112511165563125808) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302181903) (lf 7305703371390492999706) (lf 5302181903) (lf 5302181903)) (lf 1693419988264583224)) (node (node (lf 81605370723245044522893318) (lf 774711499716657192) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 101716973625493) (lf 6493992579054663139336) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967087323) (lf 8707755018878469062716) (lf 14967087323) (lf 14967087323)) (lf 70926621089857)) (node (node (lf 120409073901723) (lf 9298185928430976794668) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311901) (lf 7231817308207136849932) (lf 68723839311901) (lf 68723839311901)) (lf 16443547845) (lf 3195205)) (node (node (lf 12886196376) (lf 9372063014101892137072) (lf 12886196376) (lf 12886196376)) (node (lf 1614019) (lf 8781343811501069385742) (lf 1614019) (lf 1614019)) (lf 140203907735787) (lf 3383707))) (node (node (node (lf 9463472261) (lf 1134992876326420508) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 1112518865097424988) (lf 15906218125) (lf 15906218125)) (node (lf 16107815116) (lf 7231916400593078714404) (lf 16107815116) (lf 16107815116)) (lf 16846119099)) (node (node (lf 14161240211) (lf 92365419773992) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 8191201120230085984264) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 9445732873716808532038) (lf 68725718556701) (lf 68725718556701)) (lf 3514795)) (node (node (lf 51131384569869) (lf 1144013269854912564) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 8191147079233580695564) (lf 139101174472885) (lf 139101174472885)) (lf 16711999657) (lf 3195229)) (node (node (lf 99517413499043) (lf 1112510063367127048) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 9445525677347623534606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1974509) (lf 6346436649659320827928))) (node (node (node (lf 10134560903) (lf 1134992876326617116) (lf 10134560903) (lf 10134560903)) (node (lf 16040452239) (lf 5460875831733246869512) (lf 16040452239) (lf 16040452239)) (node (lf 16443482325) (lf 7305757426680649449520) (lf 16443482325) (lf 16443482325)) (lf 9335178535360133824700)) (node (node (lf 7822230220957885309060) (lf 7822257251347178405932) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 8781641045777941495816) (lf 12416622745) (lf 12416622745)) (lf 69825498701911) (lf 3277077)) (node (node (lf 121506572181645) (lf 9150666030031676768320) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341871) (lf 8117459182130410602508) (lf 8523341871) (lf 8523341871)) (lf 2056427) (lf 3408231)) (node (node (lf 6912598055) (lf 846753699786547212) (lf 6912598055) (lf 6912598055)) (node (lf 99740291233317385855844362) (lf 8781541969884674048014) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 2056419) (lf 711654509474201628))) (node (node (node (lf 92368171745412) (lf 774706003769131038) (lf 92368171745412) (lf 92368171745412)) (node (lf 132503030849705) (lf 7231790284410349322248) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 9445624775231123537968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023841393)) (node (node (lf 10268893333) (lf 1144008871808401452) (lf 10268893333) (lf 10268893333)) (node (lf 16845873339) (lf 8190993956846249820172) (lf 16845873339) (lf 16845873339)) (lf 193522637217886) (lf 3457321)) (node (node (lf 12819095695) (lf 1144052852273938504) (lf 12819095695) (lf 12819095695)) (node (lf 11806492703664571351088) (lf 6051198666989325418510) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 139104396091565) (lf 3252619)) (node (node (lf 11342766217) (lf 1062947927880466446) (lf 11342766217) (lf 11342766217)) (node (lf 7315628109) (lf 7231916391796985692180) (lf 7315628109) (lf 7315628109)) (lf 16980549813) (lf 6862963500321660567580)))) (node (node (node (node (lf 1335443) (lf 837755299040804892) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 1153018270220443696) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695943) (lf 8781442897289941483546) (lf 1695943) (lf 1695943)) (lf 17249018041)) (node (node (lf 113261375897743) (lf 9297933724652820332584) (lf 113261375897743) (lf 113261375897743)) (node (lf 6936804533563976614036) (lf 8707601867903835865096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070931) (lf 8707863105269526151228) (lf 14967070931) (lf 14967070931)) (lf 116061638510497148122693696)) (node (node (lf 981886983818403986) (lf 9372062976718496792620) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714816837451367415836) (lf 9445426597056309575692) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 134705543946405) (lf 3342661)) (node (node (lf 11208532131) (lf 806222407751811080) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 7305649321597894688782) (lf 1613893) (lf 1613893)) (lf 9372026984762365821102) (lf 1144000075715338268))) (node (node (node (lf 10000375941) (lf 8855392004271011168284) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 5460866824533992112136) (lf 130303739076749) (lf 130303739076749)) (node (lf 102157552558725185994768402) (lf 8707655926492527198244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 70926889492541)) (node (node (lf 83418980840616371454885892) (lf 963862685677174824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564839) (lf 7305793433487435923464) (lf 1564839) (lf 1564839)) (lf 105181121531399715726917660) (lf 3178765)) (node (node (lf 14832345243) (lf 1144016568389795898) (lf 14832345243) (lf 14832345243)) (node (lf 103915996946589) (lf 7231970430594467725324) (lf 103915996946589) (lf 103915996946589)) (lf 16712081577) (lf 3342685)) (node (node (lf 99517413499013) (lf 1112518859460280328) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575865442498) (lf 8707709957593427836942) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2105585) (lf 9371720692151699734552))) (node (node (node (lf 11208351879) (lf 9371972895929856196636) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 6936615357632695353352) (lf 1450033) (lf 1450033)) (node (lf 16443416725) (lf 8781496952580097933360) (lf 16443416725) (lf 16443416725)) (lf 115457138711704186634747966)) (node (node (lf 10671562903) (lf 9297996777246626889772) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 9445732839631948070920) (lf 16711688377) (lf 16711688377)) (lf 105785658228184424664186958) (lf 3162395)) (node (node (lf 1302559) (lf 9372062987713613070400) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 9445624755439914237964) (lf 12953575583) (lf 12953575583)) (lf 62129722662957) (lf 3260781)) (node (node (lf 15503532199) (lf 990890333708189708) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 8707863079980758712334) (lf 1925325) (lf 1925325)) (lf 8389599349) (lf 9297870667660967264284))) (node (node (node (lf 122891) (lf 9297942726354516951070) (lf 122891) (lf 122891)) (node (lf 132504104607913) (lf 8707529810309797806088) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711852185) (lf 9445723854422925869104) (lf 16711852185) (lf 16711852185)) (lf 70927023808609)) (node (node (lf 10268876937) (lf 9150539918246993887276) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 5682263784414951669772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8634112179769926238370) (lf 3424567)) (node (node (lf 122606218076303) (lf 9298185950421209350228) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575601) (lf 7305577264003856629774) (lf 12953575601) (lf 12953575601)) (lf 9298240007368015970476) (lf 3449251)) (node (node (lf 101716705222793) (lf 806241100657721370) (lf 101716705222793) (lf 101716705222793)) (node (lf 1810637) (lf 8707655917696434176020) (lf 1810637) (lf 1810637)) (lf 9298276040562678857908) (lf 774704904257503260))))) (node (node (node (node (node (lf 286731) (lf 9297933718055750565916) (lf 286731) (lf 286731)) (node (lf 12550791341) (lf 1112492473865175088) (lf 12550791341) (lf 12550791341)) (node (lf 13758931085) (lf 9445579723841686962196) (lf 13758931085) (lf 13758931085)) (lf 2040055)) (node (node (lf 94568470126724) (lf 1134993975838244894) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466531) (lf 6936669400828223897608) (lf 1466531) (lf 1466531)) (node (lf 16644735128) (lf 9445795912016963928112) (lf 16644735128) (lf 16644735128)) (lf 70926889590897)) (node (node (lf 1253513) (lf 9371909854331165917228) (lf 1253513) (lf 1253513)) (node (lf 68723839311931) (lf 8117234002149041668108) (lf 68723839311931) (lf 68723839311931)) (lf 13134604257418382426148) (lf 3277117)) (node (node (lf 12953313437) (lf 1117024657037197408) (lf 12953313437) (lf 12953313437)) (node (lf 17248559293) (lf 6051225688587089690638) (lf 17248559293) (lf 17248559293)) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 4630585349) (lf 9371783744745506291740) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723149) (lf 1112511166368432188) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714439) (lf 8707709964190497603610) (lf 16040714439) (lf 16040714439)) (lf 17114833147)) (node (node (lf 3288440841) (lf 9371756729744811786280) (lf 3288440841) (lf 3288440841)) (node (lf 516153) (lf 8117360100739585015816) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 9445804925813288452156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1157564759124410608)) (node (node (lf 51129237069845) (lf 9297996778346138517550) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399665325) (lf 8191093036038052151308) (lf 103916399665325) (lf 103916399665325)) (lf 15504007367) (lf 3244363)) (node (node (lf 1351717) (lf 1112479277041090568) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839618) (lf 6936768483318561112078) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 70926084202545) (lf 139646433034251))) (node (node (node (lf 13221798021) (lf 9150548916650155622428) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 7231754255613330292744) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 8707709969688055742500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139105067049149)) (node (node (lf 117110136316053) (lf 1144006672785342504) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 9445615746041636225032) (lf 3825639449) (lf 3825639449)) (lf 1135028616763703452) (lf 3326221)) (node (node (lf 121508719730843) (lf 9372080998813587701818) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564735) (lf 9445579719443640451084) (lf 1564735) (lf 1564735)) (lf 1925227) (lf 3342687)) (node (node (lf 8412490009117514285188) (lf 1112467182681440268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 8191237152325639897102) (lf 40136939708425) (lf 40136939708425)) (lf 2023669) (lf 1134990677303361560))) (node (node (node (lf 2751668233) (lf 9372062967922403770396) (lf 2751668233) (lf 2751668233)) (node (lf 4362477615) (lf 8707502788712033533960) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672278) (lf 8707746005082144538672) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445881521099734106334)) (node (node (lf 10671546503) (lf 9150449846254446313516) (lf 10671546503) (lf 10671546503)) (node (lf 11584834534455804051482) (lf 5682236762817187397644) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1144036915530088654) (lf 3326235)) (node (node (lf 10551960982613777399830) (lf 1144031961552699464) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 8707863078881247084556) (lf 12819226783) (lf 12819226783)) (lf 110016824881924623630434348) (lf 3260783)) (node (node (lf 26940786647049) (lf 1112518859728715788) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925315) (lf 9445804900524521013262) (lf 1925315) (lf 1925315)) (lf 8389566549) (lf 7822176177757792567324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7895990175650529263644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344107682) (lf 990890336124108848) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695823) (lf 9445732846229017837588) (lf 1695823) (lf 1695823)) (lf 2039929)) (node (node (lf 918828892453707908) (lf 6641602578033813061672) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 8707556831907562078216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255152219) (lf 8707746011679214305340) (lf 8255152219) (lf 8255152219)) (lf 70926889525313)) (node (node (lf 85232590831888008332066826) (lf 1135001672419639340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977645) (lf 9445399575458545303564) (lf 35738221977645) (lf 35738221977645)) (lf 125909316706469) (lf 3375425)) (node (node (lf 10604478616) (lf 1144050653250650208) (lf 10604478616) (lf 10604478616)) (node (lf 565315) (lf 7305604285601620901902) (lf 565315) (lf 565315)) (lf 110620845065368920025317422) (lf 3441021))) (node (node (node (lf 2483200005) (lf 954848888547246108) (lf 2483200005) (lf 2483200005)) (node (lf 11611185293) (lf 1112511166905303108) (lf 11611185293) (lf 11611185293)) (node (lf 16107815116) (lf 8191345245313766752282) (lf 16107815116) (lf 16107815116)) (lf 17114816747)) (node (node (lf 10403094675) (lf 864783493874843688) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 9445525674049088651272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 9445732872617296904260) (lf 68725987057749) (lf 68725987057749)) (lf 3162371)) (node (node (lf 33537050976269) (lf 9298113871936450363438) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 7231916387398939181068) (lf 139100906021021) (lf 139100906021021)) (lf 16175128805) (lf 3162451)) (node (node (lf 88253503491431971867082756) (lf 882803942382665736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 8191147080333092323342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974511) (lf 139646433230915))) (node (node (node (lf 4764803079) (lf 1035913683048071196) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 8707493781512778776584) (lf 11745419407) (lf 11745419407)) (node (lf 14295916741) (lf 9445732855025110859812) (lf 14295916741) (lf 14295916741)) (lf 9445872513900345131196)) (node (node (lf 7822230220957885309074) (lf 7084360466799689891884) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639529) (lf 9445624753240890982408) (lf 8120639529) (lf 8120639529)) (lf 1826911) (lf 3326223)) (node (node (lf 12684861581) (lf 1116998268757999680) (lf 12684861581) (lf 12684861581)) (node (lf 4228341791) (lf 8707745985290935238668) (lf 4228341791) (lf 4228341791)) (lf 1941739) (lf 3514795)) (node (node (lf 1368103) (lf 1112479277309526028) (lf 1368103) (lf 1368103)) (node (lf 745539) (lf 8117459183229922230286) (lf 745539) (lf 745539)) (lf 2056439) (lf 6862900449926877265948))) (node (node (node (lf 92919001325703) (lf 9150341752166807830558) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583703081) (lf 6051198663690790535176) (lf 7583703081) (lf 7583703081)) (node (lf 14967038151) (lf 8191246178216592326704) (lf 14967038151) (lf 14967038151)) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 94564443029548) (lf 1253401) (lf 1253401)) (node (lf 12819341499) (lf 7231763265011608305676) (lf 12819341499) (lf 12819341499)) (lf 1144036915261587614) (lf 3227941)) (node (node (lf 14966579355) (lf 1144039658134208584) (lf 14966579355) (lf 14966579355)) (node (lf 11806492703664705601592) (lf 9445795892225754628108) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 139104127639781) (lf 3482023)) (node (node (lf 92919941079177) (lf 1112485874513608718) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241755205) (lf 8117261028144852451348) (lf 6241755205) (lf 6241755205)) (lf 16712114357) (lf 9297915703657241051164)))) (node (node (node (node (lf 1204359) (lf 9297942725255005323292) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1062947930162167856) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8117360110635189665818) (lf 7449862223) (lf 7449862223)) (lf 1693423836756623416)) (node (node (lf 96217938911367) (lf 7895981175048344272936) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 7231862342004387381256) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853203) (lf 9445624781828193304636) (lf 14832853203) (lf 14832853203)) (lf 70926620958785)) (node (node (lf 837756402579759250) (lf 9298239971626505338924) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661785629) (lf 8117261023746805940236) (lf 33538661785629) (lf 33538661785629)) (lf 16443547813) (lf 3227973)) (node (node (lf 12886179992) (lf 9372081032898448162936) (lf 12886179992) (lf 12886179992)) (node (lf 1630403) (lf 6493992582353198022670) (lf 1630403) (lf 1630403)) (lf 132507192058031) (lf 3441023))) (node (node (node (lf 10000343173) (lf 1144000075715379228) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 1153043562411065438) (lf 97318390243469) (lf 97318390243469)) (node (lf 1966286) (lf 7305703376888051138596) (lf 1966286) (lf 1966286)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 1144006672785145896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515671) (lf 8707709954294892953608) (lf 1515671) (lf 1515671)) (node (lf 105181121531399715726983244) (lf 9445732885811436437596) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3547567)) (node (node (lf 10537361557) (lf 102261024423994) (lf 10537361557) (lf 10537361557)) (node (lf 106115557073053) (lf 8707655913298387664908) (lf 106115557073053) (lf 106115557073053)) (lf 16712081637) (lf 3244381)) (node (node (lf 99517413531813) (lf 999897532694511624) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 7231970431693979353102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177905) (lf 7084306412609045069848))) (node (node (node (lf 11208302727) (lf 1144000075715575836) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 5682236760618164142088) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832803989) (lf 8117414165925346115632) (lf 14832803989) (lf 14832803989)) (lf 9445872510601273245884)) (node (node (lf 2080579607) (lf 837764095133827116) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 9445723832432693313544) (lf 16711622837) (lf 16711622837)) (lf 53332690001951) (lf 3326229)) (node (node (lf 121508719730837) (lf 9298239982621621616704) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341855) (lf 8191246158425383026700) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 3178861)) (node (node (lf 11342766243) (lf 846753703746043916) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 8707854072781503954958) (lf 1695949) (lf 1695949)) (lf 2056403) (lf 8412426952121298173980))) (node (node (node (lf 92369178402950) (lf 9150359766565317345310) (lf 92369178402950) (lf 92369178402950)) (node (lf 132504104607919) (lf 7305577260705321746440) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868629) (lf 8191345257408394657840) (lf 16711868629) (lf 16711868629)) (lf 70927023841377)) (node (node (lf 84122774184073) (lf 954857685445673004) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393243) (lf 8707502790911056789516) (lf 138001394393243) (lf 138001394393243)) (lf 193522637217884) (lf 3473717)) (node (node (lf 14966579343) (lf 1026937269984690260) (lf 14966579343) (lf 14966579343)) (node (lf 106115691421873) (lf 6493920524759159963662) (lf 106115691421873) (lf 106115691421873)) (lf 139104127590573) (lf 3375481)) (node (node (lf 101716168319113) (lf 1112518859862933518) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241755149) (lf 7305703368091958116372) (lf 6241755149) (lf 6241755149)) (lf 16443547861) (lf 774704902646890524)))) (node (node (node (node (lf 873787397950718084) (lf 8412553052910864777244) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 59926672416781) (lf 1153019922709741616) (lf 59926672416781) (lf 59926672416781)) (node (lf 1827023) (lf 9445525683944693301274) (lf 1827023) (lf 1827023)) (lf 2039993)) (node (node (lf 927837191354310790) (lf 9371720700947792756776) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9002857885867424759972) (lf 8781388844198808289288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846151899) (lf 8781650081564498575420) (lf 16846151899) (lf 16846151899)) (lf 141304359002305)) (node (node (lf 981886983952621714) (lf 9372080991117006307372) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 95509714830349899516968988) (lf 6493992581253686394892) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 9003074083391570215076) (lf 3162439)) (node (node (lf 1351843) (lf 1112467182413004808) (lf 1351843) (lf 1351843)) (node (lf 55531042054213) (lf 8117306060842591354894) (lf 55531042054213) (lf 55531042054213)) (lf 9372022478413690945710) (lf 86866250678283))) (node (node (node (lf 11074117765) (lf 9150539909450900865052) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 5682227753418909384712) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 8781442902787499622436) (lf 14430150867) (lf 14430150867)) (lf 70926889361469)) (node (node (lf 83418980840616371656237060) (lf 9150548923247225389096) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564823) (lf 8117450172732132589576) (lf 1564823) (lf 1564823)) (lf 105181121517887267174711324) (lf 3195149)) (node (node (lf 103914386186389) (lf 9298122885732774887482) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905971885) (lf 8117414146134136815628) (lf 139100905971885) (lf 139100905971885)) (lf 136355549855972) (lf 3162463)) (node (node (lf 125906229502117) (lf 1071955126732570632) (lf 125906229502117) (lf 125906229502117)) (node (lf 963883583311200390) (lf 8781496933888400261134) (lf 963883583311200390) (lf 963883583311200390)) (lf 17248952497) (lf 810731502253277208))) (node (node (node (lf 13355835527) (lf 9150666010240467468316) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365801) (lf 7231763262812585050120) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206597) (lf 9445579739234849751088) (lf 134705007206597) (lf 134705007206597)) (lf 115457138711704186634616894)) (node (node (lf 10268893319) (lf 864785691287486508) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 8781713103371979554824) (lf 12416524441) (lf 12416524441)) (lf 105785658228184424664121374) (lf 3195163)) (node (node (lf 17044242358287) (lf 9372081002112122585152) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114341567) (lf 8191345237617185357836) (lf 17114341567) (lf 17114341567)) (lf 68726792429613) (lf 3309933)) (node (node (lf 11745419427) (lf 1112510063635562508) (lf 11745419427) (lf 11745419427)) (node (lf 1695939) (lf 8781650056275731136526) (lf 1695939) (lf 1695939)) (lf 8121131109) (lf 9371657643955939688476))) (node (node (node (lf 221195) (lf 9297996769550045495326) (lf 221195) (lf 221195)) (node (lf 434227) (lf 8781316786604770230280) (lf 434227) (lf 434227)) (node (lf 16644751572) (lf 8707863098672456384560) (lf 16644751572) (lf 16644751572)) (lf 70927023808577)) (node (node (lf 12416393365) (lf 9298113870836938735660) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 6051198665889813790732) (lf 1548349) (lf 1548349)) (lf 1876069) (lf 3359035)) (node (node (lf 122606218043535) (lf 1135024762163822678) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559295) (lf 8117234003248553295886) (lf 17248559295) (lf 17248559295)) (lf 9298226494919463764140) (lf 3473785)) (node (node (lf 11879653513) (lf 1112485875318915098) (lf 11879653513) (lf 11879653513)) (node (lf 1941709) (lf 8781442893991406600212) (lf 1941709) (lf 1941709)) (lf 991351) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 286739) (lf 9371720694350722990108) (lf 286739) (lf 286739)) (node (lf 102266259734690) (lf 882803945067020336) (lf 102266259734690) (lf 102266259734690)) (node (lf 15906611405) (lf 8117450179329202356244) (lf 15906611405) (lf 15906611405)) (lf 2089207)) (node (node (lf 112160656171140) (lf 9298185920734395400222) (lf 112160656171140) (lf 112160656171140)) (node (lf 1466515) (lf 7231817306008113594376) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 9445804919216218685488) (lf 1794139) (lf 1794139)) (lf 70926889590881)) (node (node (lf 1515673) (lf 1026915279752134700) (lf 1515673) (lf 1515673)) (node (lf 68723570860085) (lf 8191020978444014092300) (lf 68723570860085) (lf 68723570860085)) (lf 15369789637) (lf 3309885)) (node (node (lf 12953313433) (lf 1135039055815114848) (lf 12953313433) (lf 12953313433)) (node (lf 12953526449) (lf 6493947546356924235790) (lf 12953526449) (lf 12953526449)) (lf 61030076833839) (lf 3375485))) (node (node (node (lf 1409392645) (lf 864776896805077020) (lf 1409392645) (lf 1409392645)) (node (lf 11879686309) (lf 1153024870713393212) (lf 11879686309) (lf 11879686309)) (node (lf 13893165199) (lf 9445579727140221845530) (lf 13893165199) (lf 13893165199)) (lf 16980599019)) (node (node (lf 1204243) (lf 837761896110571560) (lf 1204243) (lf 1204243)) (node (lf 466967) (lf 8191147077034557440008) (lf 466967) (lf 466967)) (node (lf 1810525) (lf 8707755023276515573828) (lf 1810525) (lf 1810525)) (lf 1157564759124410560)) (node (node (lf 33537051025421) (lf 864786790799114286) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 8707601870102859120652) (lf 139100906021045) (lf 139100906021045)) (lf 16040911047) (lf 3260747)) (node (node (lf 29140078338083) (lf 806241099449761800) (lf 29140078338083) (lf 29140078338083)) (node (lf 954875284410613892) (lf 7231916388498450808846) (lf 954875284410613892) (lf 954875284410613892)) (lf 70926084186161) (lf 1144030862041055243))) (node (node (node (lf 7231862348606289805445) (lf 9298122869240100470812) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702671) (lf 7305541231908302716936) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 9445579732637779984420) (lf 1744981) (lf 1744981)) (lf 139104664395965)) (node (node (lf 117110136348821) (lf 9298275998224501112872) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 8117459179931387346952) (lf 8120639541) (lf 8120639541)) (lf 1135028616763637916) (lf 3162383)) (node (node (lf 10537312397) (lf 105559559307328) (lf 10537312397) (lf 10537312397)) (node (lf 4362592315) (lf 7305793435686459179020) (lf 4362592315) (lf 4362592315)) (lf 7449976939) (lf 3375457)) (node (node (lf 8412526037914533249156) (lf 1112470481216372748) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 630851) (lf 8707745986390446866446) (lf 630851) (lf 630851)) (lf 2056437) (lf 6198817663272125448220))) (node (node (node (lf 4899151881) (lf 9372080982320913285148) (lf 4899151881) (lf 4899151881)) (node (lf 3288703017) (lf 8781289765007005958152) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856248573974) (lf 8781532981377116962864) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445881521099734106302)) (node (node (lf 14429708439) (lf 9298023798844391161900) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751533025091634) (lf 6051171644292049518604) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1004422578034032798) (lf 3408159)) (node (node (lf 10671579287) (lf 136347495694408) (lf 10671579287) (lf 10671579287)) (node (lf 17114325167) (lf 8781650055176219508748) (lf 17114325167) (lf 17114325167)) (lf 110016824868412175078228012) (lf 3285391)) (node (node (lf 10920724719606218145828) (lf 1071955127001006092) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925339) (lf 6493947549655459119124) (lf 1925339) (lf 1925339)) (lf 7852564565) (lf 7895963154052764991516)))) (node (node (node (node (lf 1106053) (lf 783712103512260636) (lf 1106053) (lf 1106053)) (node (lf 128655344124066) (lf 1112510066051481648) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989319) (lf 6936768489915630878746) (lf 6375989319) (lf 6375989319)) (lf 1693423836756623476)) (node (node (lf 1171471) (lf 6862963506918730334248) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 8781343808202534502408) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869851) (lf 9445615774628938547260) (lf 6241869851) (lf 6241869851)) (lf 70926889394241)) (node (node (lf 85232590957988797898440714) (lf 1144008871808598060) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221912093) (lf 6493947545257412608012) (lf 35738221912093) (lf 35738221912093)) (lf 15906676933) (lf 3522881)) (node (node (lf 105563720745112) (lf 1144052852273938528) (lf 105563720745112) (lf 105563720745112)) (node (lf 581699) (lf 8117261024846317568014) (lf 581699) (lf 581699)) (lf 110621361578709332567638062) (lf 3506557))) (node (node (node (lf 4630683653) (lf 85768350007324) (lf 4630683653) (lf 4630683653)) (node (lf 12684992653) (lf 1062957276212330564) (lf 12684992653) (lf 12684992653)) (node (lf 1687756) (lf 9445732849527552720922) (lf 1687756) (lf 1687756)) (lf 17114816731)) (node (node (lf 14161191059) (lf 9298023796645367906344) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 7231970428395444469768) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 8781713136357328388164) (lf 53332555767837) (lf 53332555767837)) (lf 3227907)) (node (node (lf 51129237020685) (lf 1135002771931267118) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557138605) (lf 7305703363693911605260) (lf 106115557138605) (lf 106115557138605)) (lf 16712081639) (lf 3424599)) (node (node (lf 88255274378863047984037892) (lf 1112496869227397128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8707655914397899292686) (lf 1630279) (lf 1630279)) (lf 17248952559) (lf 1144052852273938499))) (node (node (node (lf 4764852231) (lf 1080949679992864796) (lf 4764852231) (lf 4764852231)) (node (lf 12819226767) (lf 8781280757807751200776) (lf 12819226767) (lf 12819226767)) (node (lf 14295916693) (lf 9445795905419894161444) (lf 14295916693) (lf 14295916693)) (lf 9445872513900345000124)) (node (node (lf 7822230218758660702340) (lf 8855247897879028072492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 8191345235418162102280) (lf 12953526453) (lf 12953526453)) (lf 53332690034775) (lf 3178773)) (node (node (lf 14832345229) (lf 1135012667535917120) (lf 14832345229) (lf 14832345229)) (node (lf 8523341883) (lf 8781532961585907662860) (lf 8523341883) (lf 8523341883)) (lf 1958123) (lf 3391845)) (node (node (lf 3154452519) (lf 806241099718197260) (lf 3154452519) (lf 3154452519)) (node (lf 876611) (lf 8191246159524894654478) (lf 876611) (lf 876611)) (lf 2023635) (lf 7822131141761518780444))) (node (node (node (lf 756688309476966532) (lf 9297915704756752678942) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7583834161) (lf 6493920521460625080328) (lf 7583834161) (lf 7583834161)) (node (lf 14967038103) (lf 8707755012281399296048) (lf 14967038103) (lf 14967038103)) (lf 2105473)) (node (node (lf 1261038683667218452) (lf 1116987273641525292) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 105016045559963) (lf 7305550241306580729868) (lf 105016045559963) (lf 105016045559963)) (lf 70925010329693) (lf 3309861)) (node (node (lf 10671546511) (lf 1135043453861691464) (lf 10671546511) (lf 10671546511)) (node (lf 11806492703664705601584) (lf 9445804899425009385484) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 139104396091621) (lf 3506547)) (node (node (lf 11342766245) (lf 882803942785318926) (lf 11342766245) (lf 11342766245)) (node (lf 7315497029) (lf 6493992585651732906004) (lf 7315497029) (lf 7315497029)) (lf 16980549861) (lf 9371702679952213475356)))) (node (node (node (node (lf 1335431) (lf 9371729701549977747484) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 1112518862144634928) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 8191147086930162090010) (lf 6375989263) (lf 6375989263)) (lf 2040053)) (node (node (lf 113260302033030) (lf 774711501327269928) (lf 113260302033030) (lf 113260302033030)) (node (lf 103915996881045) (lf 8117306057544056471560) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846135515) (lf 8191345264005464424508) (lf 16846135515) (lf 16846135515)) (lf 70926084087873)) (node (node (lf 981871590655615122) (lf 9372026947921477763116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570810909) (lf 8191048000041778364428) (lf 68723570810909) (lf 68723570810909)) (lf 15369543845) (lf 3260741)) (node (node (lf 1335331) (lf 806221308240166920) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 6936714440123032567822) (lf 1728707) (lf 1728707)) (lf 140203907735759) (lf 3178881))) (node (node (node (lf 11074084997) (lf 954848889352650780) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 1153057309192093790) (lf 103915728511117) (lf 103915728511117)) (node (lf 1966284) (lf 8117360116132747804708) (lf 1966284) (lf 1966284)) (lf 68727732019293)) (node (node (lf 1220629) (lf 954855486422417448) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 8781496930589865377800) (lf 1564851) (lf 1564851)) (node (lf 105180088500219139439820828) (lf 9445795937305731367006) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3383707)) (node (node (lf 10537361549) (lf 1116994970222919738) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472877) (lf 8781442889593360089100) (lf 139101174472877) (lf 139101174472877)) (lf 16175112361) (lf 3277149)) (node (node (lf 99517145063557) (lf 1112511162878771208) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 8117414147233648443406) (lf 127008023109831) (lf 127008023109831)) (lf 17248952557) (lf 774702703623634968))) (node (node (node (lf 13355786375) (lf 9150611967044938924060) (lf 13355786375) (lf 13355786375)) (node (lf 131404458745999) (lf 6051171642093026263048) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416773) (lf 8191201142220318539824) (lf 16443416773) (lf 16443416773)) (lf 2089087)) (node (node (lf 5838725143) (lf 8412553061706957799468) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 8707863076682223829000) (lf 12953526441) (lf 12953526441)) (lf 69825498701855) (lf 3424537)) (node (node (lf 121508719730829) (lf 9372026958916594040896) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575611) (lf 8707754992490189996044) (lf 12953575611) (lf 12953575611)) (lf 68726792478821) (lf 3195245)) (node (node (lf 11745435815) (lf 1112496869495832588) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 8781641049076476379150) (lf 1679555) (lf 1679555)) (lf 2056371) (lf 8855148809891132719132))) (node (node (node (lf 92369178402948) (lf 9297933719155262193694) (lf 92369178402948) (lf 92369178402948)) (node (lf 106114751766697) (lf 8117233999950018412552) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150809) (lf 8707854091473201627184) (lf 14430150809) (lf 14430150809)) (lf 70927023841345)) (node (node (lf 10268893321) (lf 8412670155297269645356) (lf 10268893321) (lf 10268893321)) (node (lf 12819325083) (lf 8781289767206029213708) (lf 12819325083) (lf 12819325083)) (lf 6913040483) (lf 3522869)) (node (node (lf 14966841503) (lf 1135023662652194900) (lf 14966841503) (lf 14966841503)) (node (lf 12953575613) (lf 6936642382528994508814) (lf 12953575613) (lf 12953575613)) (lf 9298240007368016167116) (lf 3408249)) (node (node (lf 12416524453) (lf 806241100255068180) (lf 12416524453) (lf 12416524453)) (node (lf 7315496973) (lf 8117360107336654782484) (lf 7315496973) (lf 7315496973)) (lf 16443547829) (lf 7822194192156302082076)))) (node (node (node (node (lf 1089541) (lf 8855274910680699322396) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 1153018270221000752) (lf 33538124849165) (lf 33538124849165)) (node (lf 1958095) (lf 7231970438291049119770) (lf 1958095) (lf 1958095)) (lf 8523849851)) (node (node (lf 1006739465) (lf 783718700582027304) (lf 1006739465) (lf 1006739465)) (node (lf 9002857885867424759956) (lf 6936768480020026228744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070875) (lf 9445732868219250393148) (lf 14967070875) (lf 14967070875)) (lf 141304358969537)) (node (node (lf 1286173) (lf 7896017207143898185774) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 6936714439023520940044) (lf 106115557187765) (lf 106115557187765)) (lf 1892455) (lf 3211591)) (node (node (lf 15235063971) (lf 806229004821676040) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 8191093037137563779086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1974385) (lf 107213658783784))) (node (node (node (lf 13221601413) (lf 9298113862040845713436) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 6051162634893771505672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 9445525689442251440164) (lf 14698586323) (lf 14698586323)) (lf 68726792364093)) (node (node (lf 99516071190675) (lf 9298122875837170237480) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023591) (lf 8191237149027105013768) (lf 2023591) (lf 2023591)) (lf 105181121531399715324264476) (lf 3244301)) (node (node (lf 121506572230805) (lf 9298185936127558189114) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905971869) (lf 8191201122429109239820) (lf 139100905971869) (lf 139100905971869)) (lf 136354878750888) (lf 3211615)) (node (node (lf 125906229436549) (lf 1112519958971924488) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 9445579720543152078862) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1974449) (lf 864774696171208728))) (node (node (node (lf 13355901063) (lf 9298239962830412316700) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 7305550239107557474312) (lf 3288719405) (lf 3288719405)) (node (lf 121510330671253) (lf 7305793455477668479024) (lf 121510330671253) (lf 121510330671253)) (lf 141304358887647)) (node (node (lf 14429659287) (lf 864785692898099244) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 9445795890026731372552) (lf 16711622825) (lf 16711622825)) (lf 105785658223678075989245982) (lf 3244315)) (node (node (lf 52228882915351) (lf 116554675683400) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 8707854071681992327180) (lf 12819325103) (lf 12819325103)) (lf 110016824881924623630630988) (lf 3342701)) (node (node (lf 11745419399) (lf 999897532962947084) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 9445732842930482954254) (lf 1794255) (lf 1794255)) (lf 8121131093) (lf 6346436651858344083484))) (node (node (node (lf 1155085) (lf 1134993975838048286) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 9445399573259522048008) (lf 483379) (lf 483379)) (node (lf 14363033752) (lf 8781650074967428808752) (lf 14363033752) (lf 14363033752)) (lf 70927023743073)) (node (node (lf 1253525) (lf 963864884700430380) (lf 1253525) (lf 1253525)) (node (lf 35738222026805) (lf 6493920523659648335884) (lf 35738222026805) (lf 35738222026805)) (lf 59930162520133) (lf 3391803)) (node (node (lf 122608365592719) (lf 9298185951520720978006) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953559225) (lf 8191020979543525720078) (lf 12953559225) (lf 12953559225)) (lf 1957999) (lf 3506553)) (node (node (lf 12416524425) (lf 1112496870435356698) (lf 12416524425) (lf 12416524425)) (node (lf 1679501) (lf 9445525680646158417940) (lf 1679501) (lf 1679501)) (lf 1040503) (lf 8486276978811053899804))))) (node (node (node (node (node (lf 548883) (lf 6862972507520915324956) (lf 548883) (lf 548883)) (node (lf 128654538801314) (lf 1112496871911751728) (lf 128654538801314) (lf 128654538801314)) (node (lf 14832738445) (lf 8707745989688981749780) (lf 14832738445) (lf 14832738445)) (lf 2023655)) (node (node (lf 112161729912964) (lf 9298194927933650157598) (lf 112161729912964) (lf 112161729912964)) (node (lf 1482805) (lf 8117261021547782684680) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 8117450201319434911804) (lf 6376104027) (lf 6376104027)) (lf 70926889590849)) (node (node (lf 1269787) (lf 1080958476085887020) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 8707529812508821061644) (lf 68723570860077) (lf 68723570860077)) (lf 15369789605) (lf 3326269)) (node (node (lf 12953297049) (lf 1144046255204073568) (lf 12953297049) (lf 12953297049)) (node (lf 17248559289) (lf 6936669404126758780942) (lf 17248559289) (lf 17248559289)) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 2483134469) (lf 9150449837458353291292) (lf 2483134469) (lf 2483134469)) (node (lf 11879686285) (lf 1153057306910392380) (lf 11879686285) (lf 11879686285)) (node (lf 14966972559) (lf 8117450182627737239578) (lf 14966972559) (lf 14966972559)) (lf 16980599003)) (node (node (lf 1812111379) (lf 9150422822457658785832) (lf 1812111379) (lf 1812111379)) (node (lf 516135) (lf 8707655911099364409352) (lf 516135) (lf 516135)) (node (lf 53332555816989) (lf 8707854102468317904964) (lf 53332555816989) (lf 53332555816989)) (lf 1157564758855909568)) (node (node (lf 51129237069837) (lf 1144009971320029230) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399599773) (lf 9445471633052583362572) (lf 103916399599773) (lf 103916399599773)) (lf 15503777959) (lf 3293515)) (node (node (lf 55528357437477) (lf 1112485874110955528) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878448541828) (lf 7305703364793423233038) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1657395039200706608) (lf 138546787385411))) (node (node (node (lf 1105927) (lf 9371909845535072895004) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 8117197971152999383048) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 8707745998485074772004) (lf 51132995510293) (lf 51132995510293)) (lf 139104127525053)) (node (node (lf 6641530511650192507012) (lf 9372080988917983051816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543145) (lf 8191246156226359771144) (lf 4362543145) (lf 4362543145)) (lf 9298154428528259072156) (lf 3211535)) (node (node (lf 12684861589) (lf 1144019866924679232) (lf 12684861589) (lf 12684861589)) (node (lf 4362592303) (lf 8117450174931155845132) (lf 4362592303) (lf 4362592303)) (lf 16040960235) (lf 3440993)) (node (node (lf 8412526040113556504708) (lf 806229005090111500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745549) (lf 8781532962685419290638) (lf 745549) (lf 745549)) (lf 2007251) (lf 6346391615862070296604))) (node (node (node (lf 4899282953) (lf 6346436652957855711262) (lf 4899282953) (lf 4899282953)) (node (lf 4362477613) (lf 9445372551661757775880) (lf 4362477613) (lf 4362477613)) (node (lf 14967038163) (lf 9445615768031868780592) (lf 14967038163) (lf 14967038163)) (lf 9445881521099733975230)) (node (node (lf 14429642887) (lf 9371810775139363586092) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 6493893502061884063756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1144036915530088606) (lf 3440927)) (node (node (lf 10671579279) (lf 138546787385416) (lf 10671579279) (lf 10671579279)) (node (lf 17114325151) (lf 9445732841830971326476) (lf 17114325151) (lf 17114325151)) (lf 110016824881924623227781164) (lf 3309935)) (node (node (lf 10920724715757726105608) (lf 1112519959240359948) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1053962173398220994) (lf 6936669407425293664276) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 7852564533) (lf 756690505747988508)))) (node (node (node (node (lf 1204357) (lf 8412499009715336232988) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 999897535378866224) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 7231916395095520575514) (lf 7449731143) (lf 7449731143)) (lf 13872528070710259515448)) (node (node (lf 3154370575) (lf 7084324435803647606824) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447573) (lf 9445426594857286320136) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 8191246184813662093372) (lf 6376087579) (lf 6376087579)) (lf 70926621089889)) (node (node (lf 102815008792731) (lf 9150611975841031946284) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311917) (lf 6936669403027247153164) (lf 68723839311917) (lf 68723839311917)) (lf 15906676901) (lf 3178821)) (node (node (lf 12886196380) (lf 9298276037806919712880) (lf 12886196380) (lf 12886196380)) (node (lf 680003) (lf 8707556835206096961550) (lf 680003) (lf 680003)) (lf 110621361578709332299202606) (lf 3359103))) (node (node (node (lf 4630814725) (lf 1116978477548503068) (lf 4630814725) (lf 4630814725)) (node (lf 15906349229) (lf 1112518863486812228) (lf 15906349229) (lf 15906349229)) (node (lf 16107815116) (lf 6936768495413189017636) (lf 16107815116) (lf 16107815116)) (lf 17114816699)) (node (node (lf 10403111059) (lf 9371810772940340330536) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 8117414143935113560072) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 9445804930211334963268) (lf 68725987057693) (lf 68725987057693)) (lf 3326211)) (node (node (lf 51131384569877) (lf 98962489540660) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138589) (lf 8117360102938608271372) (lf 106115557138589) (lf 106115557138589)) (lf 16175128745) (lf 3178845)) (node (node (lf 88255274414894044227608580) (lf 990890333439754248) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687899719) (lf 8781442890692871716878) (lf 56630687899719) (lf 56630687899719)) (lf 16175194289) (lf 6346382606463792283672))) (node (node (node (lf 9597689991) (lf 1116978477548699676) (lf 9597689991) (lf 9597689991)) (node (lf 16040583343) (lf 9445363544462503018504) (lf 16040583343) (lf 16040583343)) (node (lf 14832804037) (lf 7231970450385677025328) (lf 14832804037) (lf 14832804037)) (lf 9445872513899808129212)) (node (node (lf 7822230220957683957892) (lf 837764093523214380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 8707854069482969071624) (lf 12416622761) (lf 12416622761)) (lf 53332690034719) (lf 3227925)) (node (node (lf 14832607389) (lf 1144019866924875840) (lf 14832607389) (lf 14832607389)) (node (lf 4228243487) (lf 9445615748240659480588) (lf 4228243487) (lf 4228243487)) (lf 1925347) (lf 3359079)) (node (node (lf 6912548903) (lf 1112485874379390988) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 8707754993589701623822) (lf 876635) (lf 876635)) (lf 2023603) (lf 7895918118056491204636))) (node (node (node (lf 83572078723204) (lf 7895981169550786134046) (lf 83572078723204) (lf 83572078723204)) (node (lf 106114751783081) (lf 6936642379230459625480) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430036119) (lf 8781541988576371720240) (lf 14430036119) (lf 14430036119)) (lf 70927023841401)) (node (node (lf 1261038683667218440) (lf 1135001672419442732) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12685107355) (lf 8117206980551277395980) (lf 12685107355) (lf 12685107355)) (lf 1585337444088922204) (lf 3326245)) (node (node (lf 14966579351) (lf 1144050653250650184) (lf 14966579351) (lf 14966579351)) (node (lf 11806492703664705568816) (lf 5682263785514463297550) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 132507057823917) (lf 3539315)) (node (node (lf 97318121824393) (lf 1112496869630050318) (lf 97318121824393) (lf 97318121824393)) (node (lf 5167947789) (lf 6936768486617095995412) (lf 5167947789) (lf 5167947789)) (lf 16980549845) (lf 6420241642551826022428)))) (node (node (node (node (lf 1597575) (lf 7822257242551085383708) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 1071955129416925232) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731087) (lf 8707655920994969059354) (lf 7449731087) (lf 7449731087)) (lf 2105593)) (node (node (lf 113261375774854) (lf 9150359772062875484200) (lf 113261375774854) (lf 113261375774854)) (node (lf 134702322458773) (lf 8191093033839028895752) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853147) (lf 9445723861019995635772) (lf 14832853147) (lf 14832853147)) (lf 116061638510497148659695712)) (node (node (lf 981886983952629915) (lf 9298276000423524368428) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95509714830349899919622172) (lf 8781343810401557757964) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 134706081079461) (lf 3293509)) (node (node (lf 2617548835) (lf 1112466082901360648) (lf 2617548835) (lf 2617548835)) (node (lf 1859779) (lf 7231862345302922264590) (lf 1859779) (lf 1859779)) (lf 140203907735727) (lf 1080949679992307723))) (node (node (node (lf 13221568645) (lf 8412670146501176623132) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 5239505895649074839560) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 8191147092427720228900) (lf 5839167571) (lf 5839167571)) (lf 70926889492573)) (node (node (lf 83418980732527781374738436) (lf 9298113868637915480104) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466535) (lf 9445579717244617195528) (lf 1466535) (lf 1466535)) (node (lf 105181121531399715726983196) (lf 9445804944504986124382) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3178761)) (node (node (lf 12684861595) (lf 1135009369000837178) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472861) (lf 9445525676248111906828) (lf 139101174472861) (lf 139101174472861)) (lf 16711983273) (lf 3293533)) (node (node (lf 125906229469349) (lf 1062947927477813256) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 8191201123528620867598) (lf 127008023044231) (lf 127008023044231)) (lf 16175177905) (lf 9297933715856727310360))) (node (node (node (lf 10134610055) (lf 9298185919634883772444) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 6493893499862860808200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295802005) (lf 8707709976285125509168) (lf 14295802005) (lf 14295802005)) (lf 70927023726687)) (node (node (lf 10268893331) (lf 9150422824656682041388) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 8781650052977196253192) (lf 12953526425) (lf 12953526425)) (lf 69825364418591) (lf 3490073)) (node (node (lf 8117414155484147122316) (lf 9298276011418640646208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 8781541968785162420236) (lf 12953575599) (lf 12953575599)) (lf 68727060930661) (lf 3244397)) (node (node (lf 11342766215) (lf 1112497969007476748) (lf 11342766215) (lf 11342766215)) (node (lf 1794253) (lf 9445723835731228196878) (lf 1794253) (lf 1794253)) (lf 9224480056518695862450) (lf 9150296715071022415900))) (node (node (node (lf 106507) (lf 9371720695450234617886) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 8191020976244990836744) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868569) (lf 8781641067768174051376) (lf 16711868569) (lf 16711868569)) (lf 70927023808625)) (node (node (lf 1253527) (lf 8855392013067104190508) (lf 1253527) (lf 1253527)) (node (lf 16845856923) (lf 9445372553860781031436) (lf 16845856923) (lf 16845856923)) (lf 15504023779) (lf 3359031)) (node (node (lf 87421577519247) (lf 1144030862041153620) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744829) (lf 7231790287708884205582) (lf 141300197744829) (lf 141300197744829)) (lf 8855504637150434525356) (lf 3424633)) (node (node (lf 11342749833) (lf 1112485874916261908) (lf 11342749833) (lf 11342749833)) (node (lf 1679557) (lf 8191147083631627206676) (lf 1679557) (lf 1679557)) (lf 16443416757) (lf 7895981168451274506268)))) (node (node (node (node (lf 872488965) (lf 9150422815860589019164) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 1153057306105086000) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695887) (lf 8117414153830718210074) (lf 1695887) (lf 1695887)) (lf 8389615675)) (node (node (lf 3288457229) (lf 810740298346299432) (lf 3288457229) (lf 3288457229)) (node (lf 9002839869819446395028) (lf 7231916385199915925512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569883) (lf 8781713131959281877052) (lf 14698569883) (lf 14698569883)) (lf 141304358904001)) (node (node (lf 15944730714125) (lf 810743596881182766) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187757) (lf 7231862344203410636812) (lf 106115557187757) (lf 106115557187757)) (lf 13208400242012121219110) (lf 3162443)) (node (node (lf 1368227) (lf 1112473779482869768) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 8707601871202370748430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 70926084202605) (lf 6443040779))) (node (node (node (lf 11074183301) (lf 9371900838335818137628) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 6493884492663606050824) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7231970443788607258660) (lf 14295916691) (lf 14295916691)) (lf 114852675792889672658419772)) (node (node (lf 99516339658901) (lf 1116985074618466344) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361316282518) (lf 8707745983091911983112) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1135028616763703500) (lf 3260685)) (node (node (lf 103914386186381) (lf 9298194943326812946490) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 8707709956493916209164) (lf 139100905906333) (lf 139100905906333)) (lf 136355549855912) (lf 3277151)) (node (node (lf 6641602578041397330052) (lf 1153019920025387016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 7305793436785970806798) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1007699) (lf 83569326751768))) (node (node (node (lf 13356032135) (lf 9372026939125384740892) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 8117206978352254140424) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 8117450194722365145136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304358756543)) (node (node (lf 10671546515) (lf 8412580083304722071596) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 9445804897225986129928) (lf 16711622809) (lf 16711622809)) (lf 140202699612319) (lf 3277083)) (node (node (lf 52228882915343) (lf 1135023662652096584) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 8781641047976964751372) (lf 12819325087) (lf 12819325087)) (lf 110016824881924623630630956) (lf 3162479)) (node (node (lf 15503581351) (lf 1112511163147206668) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 8781713106670514438158) (lf 1925327) (lf 1925327)) (lf 8121131061) (lf 6862945485923151052828))) (node (node (node (lf 3020136461) (lf 1144001175227007006) (lf 3020136461) (lf 3020136461)) (node (lf 1482931) (lf 6051225685288554807304) (lf 1482931) (lf 1482931)) (node (lf 136353804877976) (lf 9445732861622180626480) (lf 136353804877976) (lf 136353804877976)) (lf 70927023743041)) (node (node (lf 10268876937) (lf 9150548925446248644652) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026797) (lf 6936642381429482881036) (lf 35738222026797) (lf 35738222026797)) (lf 64328745918533) (lf 3440955)) (node (node (lf 8191210140077751713934) (lf 9298276023513268551766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728441) (lf 8707529813608332689422) (lf 141300197728441) (lf 141300197728441)) (lf 69826572574823) (lf 3539321)) (node (node (lf 6789194545579406164104) (lf 806241101328810020) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832738501) (lf 8117414150532183326740) (lf 14832738501) (lf 14832738501)) (lf 974951) (lf 8855211860285916020764))))))
set_option maxRecDepth 524288 in
private def p21767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8e38486e28da71c2436946cb8e121b2a38fc7830e3d1cee3c487868e571e243a646fd8f121bf2382c7410e091ab63b886ac88731e0421c46af8f021aba355c7810d551c9e3c0875e8e4b1e0439d45c18ede1702391c76d0b8110e6395843887a31c941e847218e460f4238fc72107a11be639383d08d5f1c7c1e842ab8df20aaa005c6af00151ab6356800a8d571aac0054583806e0e9a1a8c3510b0519ae3028d0689d70e4427543c187260f021dcc3930771198e30286628cd3181433546658c0a1992221c39508850e961c883a48a53181433440b3850a02ca14ec27f053913e63038528877f0e4c1df43bb87260eea1cbc39709f10e8e1c883a287570e441d543a987220ea21d3c391074d11c6304847088b70e4422d42538852094a6efc41f1aa932e61c88cb89bbb016c2128245012d1d962c684db0ec71d8c39fc7650e7d349603b811f014e34940404ddb844a34026ecc0551baf03e4019806e9bab0afc07d8291018d116e02183ff08b614641d54dbd892a36f26b0c3ff1ac1374e1e983dd09811d9e3a087669ba3195c2c64dcf806e0ffc1c8844f074937361c28dcb80a2014c15f4dc98a8a16326e3cced0ac13716018808499f3101c0a68227011107ee1ff8cf880eb07ec039c073001a01d26e1c39107fe113c02183a49b8318f425c41c983ea0afa0e0c1c900220702129c05904a6025a328c5ed0ca136fe21e84a29b7b124c2eb4dbb83fa0afa6dcc61709051b6e3c186da9b2309446c84db7845635626bec54f1af936d61c883f707491d2e0b3874a8d771e0c35d4db38722010c1d34db1990e18dc6464cbd850232f239ac7350eca1c526d7c491098136b60518a66985730ac5ad8129162930ae0928131185536ae31686669b5318f42b14da787ee10b26d2c0a316cd368e0188d4e918b23144608679118d368612682be85f30a041af82f89b3f0ff42184d9d85020be26cdc2510a9a081a5ebc6390c7a2f5a6ccc5510bad365e08181909b2b066c1054d93831e062c16b83889b2315342cc4d8f802a070a6c6c11b002602526c1c2510a9a360a3a5c25101311ba63a586e89b1709446614d8987ee34ba367c7710d9d1d1e3bb87468db31b643c0870e8e5b1de43964d87833607126c2c5510a9e175a6c1c20d002a026a6a8c16b1aa136061fc842c9aff127408b4d7d834208326bdc035020207cc03a4cfd87fe33f26bcc03b0456022a6bbc54d07cd35d60cd81be9ae70ff40424d65826a35940424d7189da12e26b7c287035d35b600a8d529ad709446b4c04f1985359e69f81909acb0f5c08a4d6387f210c2381c22b19e50c5e3ac83170eca1c0a361c7090d85358622784c09abf114c26047318f061cc26aec6170d4d356e00680949ab309442a68d009aaf17bc3254d55809e02526a9c54d0419354624e81149a9f101c0a680849a9b0f641258d4b833e081a36fc7650dbd35260cd823c9a8f066c1064d4582e613a26a1c2290336070a6a0c75b0e6d34fe1bd8387057d34f614282830035331e66385629a7705b40b882be9a730fd40128081198e15823adc7410eb513ae02183a889cf13ac1ee84e68b2b0f7c1f284e48b2316542c883e68def18141b086f68ccf18143334d37865234d6314864a8b0718742fe86710b061962699c27f017e0b4414e4d318b5a10c2697c5b9086134b607e81928e531ca41e84d2b813a2a8a3c7c09d154d1dae3b5878e8eab1e0c3aa4d298a721202173c27d02120b9a3c8c7910f1d349e247815f02151c463c187109a4b042c691cccb0d71348604e8aaa9a3f1b0c38487189a3b03fc03746fb8f221bea5f4c12717d1346e22485d69a33040c037464d8ba6193237ac12f16251ace35986f49a2f181431186629a2b09fc19882cd0be20a723b5c7910ee51bc63b586f08ae315c432747778ef21dda689c5ed0c990a8613f82a097ff1bc43b5877a97cf2f9c0938bfe9a2317c4326470d8d661c3236ac7790da903b605a80ec9a1f018c07746f78c5e199a35ac6b50dee0aaa3a7c7910e9d1da63b587689a1b175415f4d0b8bea0a7a36bc5bd085d1ac635886d69a0b17fc27a8d04853709fc14d429f84fe0a7a684c61f05cb09f41724d078c461992682c3af0a41340e07e8149032534060cd820699a702dc38a86d18eca1b42329c49702290a6613f82988c9f194c2e2864e8e170aac669870a99ff253c4c38691131533f60a4845d098133ee055811499f3053467bc03d010933d646e867b121933ce01d8cc499e3051401cc039010933be23583ba847308e4204803b010d33b63ab87138ee21c4a232c60108c932e601e8cb8877b0e4c1de4ceb807a100c04342db85aa0b6c0c842338466021a674c3fd19cf10642164ce58972338e35f8ce18eca1cd266fc38b07da1404017839e8b6f16dc2184cdd8e2e1bb63a086ec8aef16a42a3857699b710742d5842e99b3089c6624cd7802208c4662471b8f021c6a66ac5a10ac1334e3c886f699a307dc0384ccf87f616a4666c41d085d1b163c086c481eb03d415f4ccb8f021b62664c6db0f061b1a663c75b0e821b02662c3fd010d1bae3b886ea9987107c04b443587b20f7c216443388660f4c21a4cc1854a0aa41b54cbf8956178c32047498e961d2221bc43708c5076630381d9057d32f61b0862f05f132ee214809a9973100c1d3452983be14a2306c5fb0c19) (ReplayFast.packedGroup 6 0x3aea776c3f707453bae0cd82ef04153ba6025828a9dcf18cc2ae4ee583360812259c39d0e6a12ca771c0950322015c02c8d3e9dc30ff42164edf8b3a10ca76ec40b08593b6e1eb842c899313240404ed982e61db221bc0d5086d3b5e1fe8dc4877f017c1df4ed58c2e1202711c05d1c453b4e20183a49cb7050472d4ed18832106c2384ecf8cae16221d5c03d07553b3607f848297ff07945ff86109d97066c0e34ec99b0e08f2763c46b08f53b1602d842507753b0e20d842c9d83104474c4ebf9a76377a75ec0a70cb13aee1ff83a29d67107c04a4d63883e358a0a9c1530195348e1b38528821b029c012810d1a4602022cccc431665159e65e85988abf030c75940db82b2063a06bc0db01ae006a1e4c55f0792159a66ec28916ed06be1cf8cdd035d11fe304860308fd3ae6024804d14893ade070801a9d6b0a0c0d08dbc9d6717dc14f4ead9d5a2ca2758c223044230ba621cc4318ae087461c4c43842e084c6214b2584222c92359c4511b79170635985c08e8b1e443a24b1d809a104404845df8436085410c8b1c858b177c1624eaf809a01245504ead843e2c6a755c05d07793aa601f80c69d4f02a406340e9801e00340744ea5843616842b14ea3806201ba264cce30969130e26183d709913a86037807103aa03d274ec04f1d393a7e20f842c89b7195c26d4e9d848a330a74dc00f0109331e1fa8cc70101194e09c86529d3301341d84e97893a05ac2724e959a4a02e418284ba9d2718f425d42f9891a0be2748c23119d50606027803107fa377c042818100dd1ce639a84ba8e0f1c1c39c4e8f8706064a678c3fd19e13a3637187389d171ae40404e89873a1cd425a4e878cae214a742c41f02ce0252741c22d01113a060b38dde851f0a3c0634e7f87b20f5c17781191cfb00641054e7b80960ec273cc0ab05de046273bc5db0c19076e00d8d3d03b60afa313c0d301dd1896312862707cd39d60068015038d39ce12a8171013139c61c883ff07cd39be203814d0981376e2a68dda9b3b0d546ce4e0d80b63832736c0d509a611921d9c61d076534ce2c886648b070fdc2c1433d867a34ca2a3c5470af1188e31186669cd716c41fd842a9ae3121c6b846298c52082a734c3670cd1399e01d8d4e9ccb130426484850c66398e35787530ac508ce01d82329cc30f7c2ca84e306ce1992379c6f10de5397e0b981909cbb04e472dc4970981396624b81189caf041407b82be9cab0f4467084b299f704cc0b58cfa9ca7109c0b980948ddf1bbc3ae4e51891a1c7a22ac0a708a937f60b98dfc9c9f11141ce41bb8bea06ea708c54d1c2134c669886f89c9b18a46ce4e49842a3922725c457074939262a28e471c6105ee0bd80949c8f1d6c37c4e4589360f9a721c02f0a020e82720c46f077506ee0dd829a9c7f01542ff4e3b806238ea71ec4071c77050404242c5858a183a719c0311c6538e61f6839c9c6f131426085ef0c4a175a2ffc3930bfd18be31783610cc91c8e3a487229c1700b47054e3599c20f42364c7670d9138ce11380869c63140466ac54519a936ee0f88dba9c5f104c3574e2d85a20a7270bce17010136861258da09c570e941d38505020138a6247810a9c4f015c02c82be893f010c1eb84a1093e14641d54e258b3214ac2cd4781827a1e02711c05f057d110e23384429c4315142c085609c3f06841cb4525840e082c0ea835d04ad108e21185249c3b13b425943bf8a4e0efa70dc15f0e811006200850d0b0535560b984271aa9386622980ca9c2f347c1cf4e158bea0a82709c0a7023e19626b7c445073635bc0654e1184a20832707c4a105ee0462068c0190385032e068800f01951d4608281928e57059c04d45038ea21cac2814dcd82ce37326fac11f1be9382e1f58e0a9c1b109404b4e0b888e0e72704c6170d51381e35486a71c0b188c3344e0386c218bc3344e01812a015c15f4dff8dbe0f42052c0a5021937f621384e888ab123c39486e30215040622584550bad03d608080f49bf70ec41ce8df98e361c3a6fbc35d1b390be605381230215038e31882f881bf037c071801a9beb029c0854df3829a101c0444df187e218dc2d285668aab111c01683f10dba332c389872f1a92155425d4def802601ba6f6c70f091a1aba6f5c02b035e02e427d8445075537a61f886370b4a158a6f3c46b077137961e1839c9bc7040c039422b807608ac0414cf7880633da6f0c22719d537562ad84ba9b9b04cc67d4d91890e1ca26c1c12d004a020228cc50b0a32175a6a4c447074134e601f8dd49a631d9c2c54d279996123408680070d5d34962468d07814e0432677c3791b991e261ff804108ba0eaa3c3c48f0e811e0e07880fb057d1e0605580c88927124c24a850b0bad1de62a68d531a9208223b8c54504821632292c52507791dbe0f781f9057d1db6212805b01291d7e2148d828e9b01dc69c4741804a349232dc41d1a61196603d8d268bff108467745218bfe148228fc5ff0a3d0e761c5839c87430e2c1d0439f87160e7a174c27d05d10b8e13e82e288c7180423144378c0210da309c5fb0c25183e2fd860e8c2317ec30845fd8bfa196a1d9c5fd0cb1043603d810c85170e341d9410b80f6042a13dc27b0515024603c809087630e341d8408180ee0202384c4291b210aae3bc82aa80171c2400547078e121c1a377c7090ddd)) (q (ReplayFast.packedGroup 6 0x55404440ad815a110a7bdcda1040d06760ce8396862f0da418b451f8a8a158a281c0cf0032071a27ac4f50a06147a2cdc4290c0a181c128854d0b353dd62a285a11ee93de638b875b0791115603d84549b8f14046e34f778a023b2a7bac02f0a0208546e3429983660b3c19c82988cbb197435340f3806603cc05480c883e707cc0f582be9ee704ec08c4f7181b20afa7b7c19b045231127b6c2291ab13b2e2a28dc697cb38ec5f24e6384523b2a0a9c29502a50f0621283c09b5308646d44d8d884e05e46c64e498a8a168473143178432169431c83170ac507b61c58e48839307b40e44f6b8282125c2634f69805e140421c86ef03593d9e3ad8564827f08b409f4f65892e045a68ec07b1a393d8e28082150ac13d861288e0c9ebf1acc26086451b791ace26286b30985034600780d089730fbc014812709723d76671808082f7015c0bd44b9891a049c25c43c18c0e182402d83c09eb7059c08b4f598102347c1ce4f57891a121c54446d99c161b6417c4f559c16347c6c14f538c0e0f027a8c40f1cf5347624786ae8c8f0a141408118880b053c32384051a393d3e055813b007e0a540674f4d809e375a6fbc20b1bee081a650c54b19413d2e00c81129d9700fc14a8eca9e6b109c0b98098851b0a340e04f338bea0a6a700cd3b1c013c5630480e5057d37462098dd09def107c735452184461482693c07b1a4d0d0668b83409d4b0fd47524e1b891e386a086c11f021915561e785548ee316843b84de78822379a758c5db0c212ef610d8eb088730fb45de438f871e10e26a4c02d1a9135961a68d649dd708a47754e4b8082392a769c3fd0111390e1f68e429ce710a473944438932110a6c1c3f31b0534960918d249b8f0fb46e3839e8117101c0454e8786623c5273ec03d1da50eae20183aa9c3f153c70f455f85a2157a19ec5f1067916363b0858c8af7152c2bd4ca5880a3292718c4191cd5347624b84c499a3125c09c84c4994716842c54ca185de39f40894c9789da3a1a646c4ed09b5316e2d5843280eb03fc03a4c45807e3bda601c3f91d3d2ef610a8e309687124425f4ab7826e0bb40b48112944b00d46684401993a316c79a8ab7144a2d0c7a581f7188a32346018401192e0fe474f8bbc991b28945a18c9d18b63cd455b80331a3a013c5dec09f177910065128b43193a316c1098401191a0fbc6c184470d7a1c4c7218f328803327462d8f35156e28945a1803707ee160c2008dcf19b6392c27d8ca1192e328c60185a10a8a04b43a64f4b9e6a378c55b47118e221d827a4c4190775289679a8a25156d3d1e3bb86fe9e8b01447a1ced109013cf608a83dd01293cd679e8b431e6a3c6c5de4f41882634c279ecf3d086516de1fd85b68a2b14546d94f3f8b5e3332217c41f085d3cf605185bd18b53cee1c68487081a1aba1d1c4fb074533ee24e8cfa8a1b14347774f39892e04e46b04e99890e12ea72dc54b040d04462038e5a81c704440714de787863a62215cde70a5610aa79bc46b08f910c620d84309e6b10cc2de80a118b53cce6508e2f8b6210ca64ec5bd0865324e1fb8e9e984b121c7174a25806233645124a2784823322512cc5b144a289c0188c25177a301e0278ddf180e35a2612c3fd19b6328c1208ed7023a0ff46748ec3192632746788135180630940538cc89e63107c04c4d5b9ae6107c6ad4f2f8156044a796c12d02562aba6edc46d09c90d0629486f706b60d02123c2471bb53cae30f86408c7f178431f443789a610da716c5f7018638b2794c2cb0c1d18fe2ad861f060e18fa656c34d19593c9e072817e9e4b2f940938afc9e2b0b3477dc5f105353a861b285288c3b18742fe4e7f8e761dd26b5c3650c45359631085fc836f0b3c2fa81b7053d32b631084d50bf932a616985eb05353296323857899170fd40404c298e261c82042c167026a3594042801307a60252603c3631d411d8e2c7876309b128b673f8abf0b7a318c6528b4b013e2f140278a2d1bae301a516ce7f157e16f46318ca51696027c5e28e8118523554654848f083e013c04a8159145a28bc6c08ca707e61d041078213042e311c77d8c8a994b35ac6568e7f157e16f46318ed707fa04746788135180e30a40538f15009e01545e28ca5048233247618ca89993057c32c8cc916393c5673f8abf006234626b5c5bd18c610746b58bc5013e3b845a54d6b9cfe35ac55f408b82aa022a73fc5bd18c639fc78a4f238c8a175a789c49702863c4a790c2bf1b420bac1024f1f85de044a73cc13b1cf13c4e17781169cff16f46318f1b1e2504fe09f8e7f0111022e01d808a9e3b00ec11b8086814b0b84052408b846e022a78dc41f1dc13c661fe8ec29e2f1a840c94f1581462d2a789c0a117893c4616882989e1f10846f34f0d801e0462785c3d904150f8e1f1801a9e1308740404f0781fe01ca6c7c00d1b1d3c1607a80729e07106402a83bc9e0310646c04eff81d6064277ec03119893bee01a819b020601bc21a8d7b04160bac6e54e3b880e38ea057c0af02ca045277cc14b01053bde14a81be8a2f08a468045098a2e14242eb4765812a025c0ac823f0ec9148631e8545198d073e0e785209a7300fc14a81c500320a0c0cc8d388a4313d42904db387ee36ca11dc40904760222119c3fd04653bd60188ed29de708b46624ef187de00a41ce4eef889e) (q (ReplayFast.packedGroup 6 0x288455880a11ad1288662a8c411912142c0718a231442355c5db809f167a3a9402a8c8f071a401c64a902b1842123477e820f00f2160c27d842d0ade107464c8c9b07e2391e2a28e4719a93a9601b8d189883142c6208d699d3e2eda6a9c2711ad1310607180a11562040c62a8c950a16038c04f8b3d01422ac48158c21091a00c403c83eb00de01cc02a90070866336c2d881f7193632640f68c408adf10cc2b78cb88aeb151475243df87be15d2285c0e307fa2cf40518ab104e235a46a941018a16040259dc041167531560718c551562368c59e83f91d3e354e04f8bb698ab300c5db80a101c7327462a4017883e362c2a68251002a005c1f3809901c6354a81cc4451cc940de2388d28a06b00dc03750338c6e18f420046d9805a1b626f7c00f1bdd36561148d94a063088c10b8c8299cb04b46728d829887303c630815f17492ef65de8c429f8b084c10d8c489d0f0d5c1b181909b2f19bc33c894c84df09bc16a8f889a1b00a468680809863088410d8c3084e3040c039843304e207546cb85390b5614bc240848304ae3c0c21d8d551bbe05b42384d9786ae0d8c6cb4b3b88ae36d209ec45302791bce04a8099001a07743c181891c0104f624b813d09810bce25082f28cfb340c0a48e191d0e3f1213dc54507e216846d4417982f213a20f3c27b0de6079a10ec21d042e084c61f421d989e087461846778cee19f44a5867f131519f633e869512b119de348868f0cee253a0e3c03f052a071a587c09f0146294a57fcb3b15fe048c587489da062225412e889ca063098413288c88c43025c1b1809485cb18841724145828a3712220c3fd0861038622080e10165109602d84249c33052407e8e18a05f0a0414281670266044a814c49d05020a14814502d850609fc01f81c48477052c11d46478272191a815c1351b8940a60b5811aa04f0a0c1408e10a04b19a43515023845a33aa810c2b7056a0a0c14082050416153412b4f73879e12ea6c6c49d1b1934f60278d3c8c8f125c32342f381560bcc7b9501f87ea088c1c242938526144c0e04e4b8806392a7c7c2d11f1d343668686bca03b195c4024ff987e23fe280dc6371fcd1bbe37785609a7b0e4401b8d3ca0330494784c0271e113c8e3b386e08e871b8c3a14d57806e301a0bdc42702f5271e4e489c7057d343638983a0983f047c60f47118e2237425f5cd0d1aad06360b3818c8c9b171c3264be797ce04940988bea8c87190c791501786420462686c5cb1a19355e1ee83d31ba6355c2624eff8ff21f1c26987f68a070a5401f850285db05a41768f648a070e7c1ce84fb088a140a0a9c0fd02a51b6670587150da2111c36c80a702b23bfc05b5015888a374a7a4c0551e91404e05881188c53076c0ee82be81e718a46fb40cf806603cc0678285057d404624881490981403e20d8e6a9ebb0fbc01481311eba402a806c1470702064a805c63b1ae140260cf820c8b6716cc21950078822105464744db882e123c0af84daa00b0d9c271500387f2336a7ebc0cd1f6b09fc7da4e5f85020a0c10643858c723f5a124cf35049205cc7d08e5300b2109c1c24bff85962ffa1c2ce571c020e1472f5001848a3cd27ffc07f1065347e1f78d831a3e35227fec16b0a7d3fee20a86ae9fe3104c7f84ff98c6e3f5a05dc7150da202ea7fbc015002201ba7fac3d11c27338425d4dff80ee123c6ff8e129fe705d42724ff18c6e15141f78077071613b42438e55984a39543a98fef87363f9a7f6c5d30c913fae2838fe8864b0c941054fe98a46387a6f6cded1c153f9e2a2859f0ab93f960a48fc49fc70fe42624fe1870234b27efc1471a593aa614a8ea918893f762cf85451fb13f6e2808f7919bd3f6631c812b198d3f5e2cf851e9fab1404765c59f1d953f4e09580809fa305ac09b82ef1afd036606c81929f9f388c2ff40d981b2063a254c0770e2e1c3c38c875b0d5e1b0c2b284a9010115060b58fae81b7047406d45218262148229fc46b0842139227bc4f70bda150227bc5410a7e13dc28d45bb8b7610ca68dc4511a353f3601484bf098a111408e8f589f9716e42194fc9892e050c2624d9994f6111c56845f98066301a14bc615052e11642fc4d7d841a35f46cc4b4387f22d0a69cc1471a713f1e08f8fb11d153d9609c8f649d27111c2438e92831b04dc0c64fc588a6130a7e1c14909853f0622684709f7f04b431b8cc69f7b103468e4745809e28922e0c5c104f503a623680e889df1d142774fbb829e130a7dcca8b1f6f059c7d74fb5859a0afa7a0c61b09013cf603d848f1e8108de01d8236810b3cf40424fb38e5e12ea7d8c4131a393ebe77582ef1f5b04dc1f281169f5716842a28e0b19da36a27d4c5451a613e9e77c8e8d05f13e966a083c89f4711dc0c84f3d801a003c0b381351e79062604a8013018e0b340c44ef9891a111c09184b4846f08dc77c4fa18c1218142734f9f843218f41e44f9d84a23cd2782cdbb1e093e6e38f87608ebf059c177875e9f3303f40a382950195109621283bc9f2f0834103823d064f0c7c19381929f2b1a6c3354f93843239227c8c16d1b413e3e716829d0be2130a7c6c1471f170df40c94f8986ae0e227c3c60309013e162a28c249d5300647544f838a8a103c3574f818a8a103c38f4f7f843218f47244f7d86b614a2056c44d0159054e22981528887) (ReplayFast.packedGroup 6 0x1dc0438bfd19f6306c24684911906288c62d8c8489230ec48078c7e88bb0ec463f845d201e320a22ec08717fa2cdc1da8c67080a027455580f907fe00a404083b118fe286c50f855308ba088c61e84011932051c0c5816f02ea07ca202c3b118fe021c2028bfc88bb2cdc1da8c6700520ffc1d88c7f010e2ff41108081080b049c67d8c1a87ff0ec463f808717fa0fbc1fa83f318ce320c63c845d0f12124420d8b430ad639c21dac08716762ff21d8c40518f2121c1d88c710726021c5fe854119062cec633838b19e22cdc03b83ff176210947628e9f086610d470683d70b3a14ac2c98fe9190a104c2a283b48a830ffc77b8bb087ff0ec4638808717fa0ffc6ec8aaa87ff021c5fe809d07fd10161d88f0118e10ec60438bfd07620ffe6788b3687630ffc555809d1762021c5fe8b3b18ce0ec41f7801f00ee300c74f843318f20fec2ce8487190616ac642852114461004387839f19be13ec7318c3c87ff0eb4265808717fa03e47838dd70866014429c8ecd1f8212021d8c08717fa0f0c7a68aaa860b064404a8099002600340ee80571d0e3f5a08dc3590711021e043811b18ce00de01b8582810f046c633808718f20c140fd8b36860b021c63c811b18ce0ffc74f815b9a422ec2043c11b18ce0fdc2e08aab0236319c1fb8e9f176201241c68087013a2cda043c11b18ce0fdc74f8bb1143a286401e8e7d010e35cc62084450ade083c08e814b1836320c200848d07e2145431e8c3d02b612ea145c49d1ff9046e08d8c7905162aac1828b37080e18d408d8c79060a2cdc016814d1ae637cc01d820f187a10cc2ce90030b6232147bb8c82860b0a2c555830512050e3e053802d023e334c77843058236300c63c42ed8206062a145c2ed051631fc08d8c2118f10bb608d8f0118f10a2e176828b1996132c08d8c7918062ec41828ebd18350c1608d8c7907f2125c09c81031cba10cc0578073089240da176c11b18f20fe408e8ed7166e04ac08f840118363f2424b8103032637bc80b428b823631e41fc8a1b143e1c3c145811d1dae2cdc095811f0802306c72e840505da125c2228c83015e390c61e8dbb006a0c12145c6b9023631e40168a1b143e0a2c60d84971c762cdc1f78081027202bc21985b1020640c4039819308020dd46dd428b814e123c145838f02150a2e247807b0d72046c63c802d07161b7c1458b3707de0204780820f18e210341e88543076210042a08c830a8a400c64245418b6232921d8c20f203230f41388d008517046c6d18c78823700b41f584470a8231fc08d8b37051600c476b811d1882052c60d8401014e0ec436e8ccb0d9e1cbc05c8e930512320c11c8c3c8763029c17c838f8cb205646ef8bb08517150463f811b166e0ff45558487088e0fac016838b0c6a382c387871519c20a2c62a838f1d110a2e38d86c51d3e10b45d8840b083a106403c8eaf0d5e321463883b10516161426980908c6b0f0c2e0cce718e1150678c811b166d0e3e0978c1b027e100208dc12d00ee111c1f5838b071e2aac04e8bb1023631fc24384331d3e0fec64185ab190a104c2a286af0d721c3c3978d831baa2ee21c7c07d071d046e08d8ec287230884644438f871e30f40fb8de2871f2cdc0818ff7071e347c2808e2f19050e3e59b820f0442320c1388e5a8633341c7468c54858f0f5c163430580e601c402980f4858f0e447228e2a823704b41eb83f707f6319c2238305183605ac08d82c715563d541e1853f18e10c161fb8c67088e0fec641812d004a0f6450e8a19091a029c182820f206208842008c3d1b2a340417082711a0e2aac36e86cf0e2602dc0328e0a860b029c2468447025a00941eb83d307e6360c644810d0e821ae435e86bf09fe140427e81590d9e338427280b7017212ec2308305058618d41c785c08237106c50d8a1f02d612742748ec307f6320c1638c890a0230f45128d7b0026372c1b0811a858f320c81882210802150461e4037806e36d422581031b4e01cc81a85371e89095612a8cba832f10fc21e811882b70a24053802b00f61cdc39787330dda1c1466586ab0d9e0c6418d82f9032e37ac1a582c706de056c3854c99a0623dbc2004903813a2ec20f4c1cd04c2019c0f444f9859e3bea1dac23f0afa147427c8d31076a0fa41f3487786ca38121b8c34b1a110db61b882a306d919fe33f898c85ef0bdc6be486f90de23f443884d7121921be481886f09a221da481c4d309aa240a64ac1450bbe2ef45944c9187d63e9a647c67b1b2d32261f78d0c8a270fc480d42978a260a5a62bc38d1f7931561f58ef8984708bc6504771882e1dc2510c41d14410d361fe8f3e85cb0d341724c2187f23b0a149c1f50525300669e8d5697730fac6a4476588261d9259fc02f1add1d8e209876295670f9471b4145828a2cfc6a98ab2967f051420f8bb91dc22cfa5dcc0a318a92ede31583e6828b05141fe8b3f176e2ee20a2cbb9028a2cfc5dbcc9d176d289e76180e2828b2ee46738c91028a30046448c5718422acc6e2811d1d86038c815842d184610740538a27193d32266108e33156505165dc8c21028a2aca62acc9d18ad308664e8c20988304d46b94c218142315a5dbc09f18ad2cf61eb84e48ea310a41298e731c010e1e1c38750956315142098ca294470e347c14a2187220fdc6bb450b87ee3b0a071c0e30a16)))) (q (q (ReplayFast.packedGroup 6 0x3592417c6f501a215041ac8f2f1a8e3c42415c03b01051f6e3ed84ad095e25e23edc973096226023dfc01904191cae2a083590dea09dc06880fd023a3c44115811d1f1e070c089811700260f7439581030f7e1f6c5518a47013e297a3edc7db026204b453747db947204bc52047bf8fb620ac41780a10f7e04bc570482f801604bc57e482b8262028c00547db8fb6002c5fa812b165d1f6e05180a11e622bba3e7ca87148e049455747bf948202847988ae88edf002c098812916191cce45a84b111811c2e1e983d709d11c1661580e28a830b442a046f585a20d5c2a0c5411f691bb64ef89b501462842182c35703ba3ed205ec2d1017a0c12355c3070ff1069e43088031026069c35546e38cf2219236cc84f10a21b163378852838704747c78402833306640e143e187aa0f84260440388061b145f3812d183d1b162018afe8d5707345ff46598fd6019c4184277886603f4139827701a23b947884653905a20bc34288308c6b1fd440b8307107918c63188db1028918c631d8639194d160e4158831095620b22b7c60506b63ed22b5c3570c0e077c7da45558bea146a2a0c5c30a3703f414e44038806146c57c81291605146e09086f4880704ac5f3438f8cde230a182c29d0b8e02ca172c819103e19e4411426f90ae206c18387fa81a3034407e8f1081a303f40684225844a09bc42084d710a509be26a84d3108d08963e887cf09a21f6a0fec0591d65075e5958aeb0142290a0e9c09f0146296a068c0d1044a0d540c281871f96364a0c0c0a1149903461aa82d1053a170c2fa827f030207240684181830a061c168829d06aa170c7da85c51b3a17ac2e38e2d022a0f741f2849d1a02077c0ee818108f506fe0508a4a834b1fe440184ab0fe906061de847082cb075c0e9406b8df60b92005c165189e01ac7258bef19ee04d460680a700f6002c07181fb18a6121c08e8ceb0806369c74f840b083210745d1856f18a2316432c8145071a151437183f10e5101ae5948165189e01ac54e83f71d3e06920b4c4191b4d05960b28c530016038c0358a9d02d20f0c628841919ce10cc2dc8e6b07fa16ac20081450b062ca20b4c06b0302146c1fe8168830306fc0c08c2f00d62a740b28c53165202745d1841f086639ac2ce8145192a18dc7ed418180d62a7400580e302ca314c594809d1746107c5018a0104de2fbc07e8181088a0c140b8816d1f96100427681c91162018c3df418180d62a7400580e302ca314c0c083eb090e008c0fe426f80d62a7400580e302ca314c594818107d6121c011844703fb3a2427681bf9f9610020c0c16518a601ac54e811d024e04b46068bef01fa062c0b381a482cb01ac0b28b290a36101c0b4cce718a105960358a9d18060692005c00b00d62a74678841b165202745d181651b02314a0b2ce531e6a07740bd817302ca313c0058cf116520fbc0b4841b00d62a740118cfb181a280c500848d024e03f41828d67088a10041ce871519c212ec31b900f0289059659d800b97de106c2a0806b153a0594628851b1652060400581a5813a2e8a0c0c4471842314a005ce53002a003479a81dd02f605cc035816518a2146c59483ef00ee2a740258169071600845018a011de21c3c38a87190e361b443618181181a0e3c053811f01d6002c05c80810322359c14381a5041e09bc0df8c2e83033cd420d806b153a3a5c2308f5104a231620b4c06b153a0f0c62881659db215aa035c06b0a1601ac0818181189e10cc7178c2100e605146298fcb03ee14d43279033185e08f464a8501122101ae6f181f700d5015602a8d1880d701ac5018a011bae2fbc7e581fd03e200dc62781651d7e2e8a0b2c18116520fbc61780e3020638bc6f78145192a140470d8d1f181a314c6c08653027205a40b28bea80d70154028806b0ba211c421d85550905174624085558a7210ca0c0c181189e369c0c08c4f020601cc65c90350a6e014477a844b1e8506062aa8181174515566d18c5307d60e2c018807907fa3b5c6788c41023a2fbc60680a7091a33a476190071c5e038c0a286590dbe15541e845c18c6e35c227cc46b0bfe14fc0ba84f88b0b195c27689688b073fc462c456b9d8638fc54e8ba307fa027459445419b4e313a28dce2f07fa05145138a9d078633c45f785410e1e1c6c1fe8cdb0a3515067058cdf18a6399c617451b8786103473d83ed19e22fbc1fe80231f9610b474f83dd174601e428d870f073a382c2228e6f18a5146e62c84010cae151420684cb071a288c68e8f3b099a303462989690282345c26244f9877e388c248ce571e8111760d984f883a7074c00d44058b5a10ca1c8c62b0cc50de6280839083f30fdc66d41ef82461b62074c1031bc607e40f780e902ea05bc78a8f870edd03a66f181031f420644677837900de03a43b743ff8a9608221dac6311bed0ec67098758855f17142e8851a818b0ae415781fe810f021c5fe8cf10189056e235842101fa02b42ff8f371e1e120422c85230c36175c711849b1fe503160628c790762308463f40c5876231fc59b80c518e238fc76c815a818b11745d88b37080a0ec463f841b166e0ed4633802907fe021c5fe8a1b143e17e455583c302e603f47298f3503160c140c8800d002a051c22280c504de100477887190d860204784820f037e30f222ec3b118fe2cdc22e86b907fe) (q (ReplayFast.packedGroup 6 0xcbc7698b2f13b63ed4081843683a3069c0f582e900d60cb419783311dda07440d28ed316b907461ba8381065a0cbc18e833103a20b96041808900223c2a139c273096212b44b3427392be12bc4ae41d193c62d745a58b0716663ed4223826504ba0d440ea83b7101106e60968378834f01ac197832d0662069c0d2837b063a06e448888f511aa243c48287fb0d0a178c0d884f30e921e320dcc06b065e0cb419881a7034a0dec18e82fb037223ac46788e911de23b430f85e50d0a19043c587770c1906e6035832f065a0cc40d381a506f60c740e8839b070207ac77681b8840b0b9473b41d1834a23cc47d88d111f21a142f08e770eee1fd43c581b08373317c051809f030a2aec6ef8bc0834f0dec174806b065a0cbc18e833105a209fc10280d100fe160c18383a903a20e6c0dc825900fe03441c9855b0ab2069c42e41b980fe07441cd83a909560dca0d3c1b904f209cc0d3835083a320f440b883b03a218fc73f8e7689570e4c10d8a071b2a3b942758d42872728b4219437386e601fc1c9839b1862311a1c9c83d0ab607447e58c4c86e701fc109822118c60e6c41e81d11f96320a183c06b065a0c740088435041508161bd807d03d60ba40358307002208141c08393006a11ec0c283750c12090e0fb8fb4840b0cb418e8213044228c463a820506e6090c7da430783d60ba40358307042608841c08c74860f01f40f582e900d60cb418e82d104fe12ac1c983430146130c10d8acf060e0dd40f94343941a0d0c6ca8ee509d715341ab81d51b42095a1c9c393186912ae1c0806a86f703f4035832d0bd603fc30181eb05d20cbc19882d104fe0a7c1c0818506ea07242758fb503ee0694068835100fe09942c18067154e2a7c2ad839b107907de255837b154503fe16880ff03ee0a7a261ca310436276a255c0a3013e07f452f4437948e02840fe8aee87ff170c4d8829f014608dc4ed43e383aa3b921dbc3b7125a12b449543b7896212bc494437b813a07f45d4434398ea08846a18c3481a31f6c06841dd86f6067c0ee8204834b06941db834312150ede25884af11e50d461db8351095e12ac3f143b7916e230425687ea87671a14339891887273f145ae821516410dee0cf83e304150d4639987e6868712b447d41eb80d60cbc1988fe307ba36020ccc1eb03310c2620a8dfe81670384059843f08f507de0fb83079b1e2892174c06b06620cb41fd857a85cf1a1415cc265010d09de13b812702462c2a13bcb61023e30220aec0590129034642b883709562122035c0d100d605740ea80fd1e2206cc77241c386960b9a0aec15d01fa03440c281871e2209bc11581c284df045c0f4c3dd1db506c61848f2a82bb0b4413b806b05720e243368187030a0344716826f03d218cc0ae88170f9a20d441d87e30bb23ca43b9877b0f221da4656883f0d3e20e4135800b0b4e18d42ab81bb106d0576168827700d60ae40c381e904de0e240c281cb01a2057434f843282bb18cc4b9866d02ba1f2c4118819103e0d4c0d8415d8c6625cc13e861f05d21f4442788530fce0d2c2fd82cb1e521dcc37d87910d6a05742fe42e989560ba43eb886309aa13bc65642e9895618cc4b9860d05cb1df43a484f283d309bc168827700d60ae40c38185071203447168edf03d2208441e885d12e61a7c17441e98d361a8441c885b103a1f54426885f0bba135418340bd8e8e13c2035c06b01fa3452035c1870e5615041ac856f01a238b4168806b037609bc05e81e8836313540d841e990361f4c42c883710aa212426a8973060d02f613781870e5615041ac856f01a238b40dc80bd05ca0ba445a86c5109d074641a8685107502f6716872b030e09bc05e81b98bb6179441d41b18c1a0c1c3b988210f22187205ece2d01a209dc2b7854106860d64395882f030e01ac37a82d10376074413781e9017a0dec07e80871e220a740dc81b10366171c1d9835107250ece13087de86a30d4429e439384c21fb418387e886a3132c112847107260edc00d41e9906a213c42888530bca18343b9877b0f221bc41a883b3105a21342c3884b0a5e1f9c16581e885d321944588851060e2182137c2d10bd6146a0e8c8090f92201c40a8813101e20342f284d50ce61874183879310221cb421b8477101505760ae82e880d7240c0c3872b0a820d6437a856f04ee0344137806b03a238b431a85e509861aac27a84ab07fe1f1c40287f109aa0c1c4bc880087ff156c1ff8c7489eb208443288b1060e25e443041d181a21bd43958903030e09dc2b7806b12ea09740e843078cf220c20e8c26f1c5a03443958903030e09dc2b786f500d618d42f2854106b20d0c3e381d1060e1fe440188050cde13543b5406b9c5a25e427a88030fea20143f888010c3e19bc0358785197e1fe227ac3ff1dca32520e8cca9034638b440187f5100a1fbc2f182610fba14c429c87fd0ffe15fc0e8855709e909be0c3872b0dea09dc068826f0aa925e67728ca88aab002c1688555101e09743fd45559dca3cca137c1870e560344168855504dd0c1e40f8861060e20024bac80710260c1c3f749738bba178c430476b90062014400861d0ed61832481c18701fa08ac78848b58d0a19cc43148b190a21f6426a88648d5720643558850905f15041ac80d1105e0f940c38116905f061c4174847888e25d2418c60d0ed6) (ReplayFast.packedGroup 6 0x140450283f7074e01044fa8fbf1dde282a07fc27f205a07044fa8fd90452002a047c5b9010e0fd403b85ab142e034420f859d0a5e1094504840f1b02282c31b808e81ab052c74140d18b560adc15a825701830a0c1408435041902f64ff8501140902ee14488a08167107477040b1845a002a047c38d0ac61d4c79d86af141e123481489f8810713841b380e50cce174c238406b811e01ac196832f05a202c411b80830182342a058c06b07060dd40c2838103d6040c068808f065a0cbc18e833105a203f468581b7017a182423a8fb5016602ec080835103a202c407f40bb80d60dd47da808f036e0b446858383030a0e040f5810301a213ec196832f063a0cc4075828704fe03540fb8199034a0d441328067150229b408b80bb093e2a7a059c08f05a203f468581bd00d60344196831d020e02cc0ee40ff81fe04041a8826500ce28fa080c437165d02f605e80d108f503fe0d287f91002065c40140b18162021c5b08265034903561ba8381065a0cbc198807f034a07dc7da83ff141902c613f80b104ca069406a40b1939e2bf45978123161a044c6bf811701622cc4250849f09da142459581b5108d03564ed8272817b023c16880fd1a1606f40db806b07060dd40c2838103d6040c06885f5065a0cbc18e833105f609fc05e81650202058403f8163021206c406a879d07ae045c0598b0d139203fc44e416390d221b40e7886a81ab0bec0b0807f069606c445c879d1182035430f81c30e021ba40b184cb054a36ac1a08591199906c61a58243117a073c45d41978d0a2d820b0c89511260b94433410182c206c41658101032e21d408481d8832f187c34285d910e218447a381c28203099403f89cf15fa2cbc0918b0d032e045c22f84a1020106c60d8826500fe069c597806712ca12bc4b641b1921223fc172887282c3021c13b826503b206c448488ff02c221ca0d8c2cb03610766485890102c221d20d8c61f0bb2183c3b987750df61cec0e181b1095e21c20b2c16503b2099446788d911ae234c03384af0d0a2b4a0ecc8a5111a229c454807f039f1a142578b6082cb021c0b281a700ce229445386851151069e5518a3f025a29b20b2c933126a1a1449b40bd834e059405e87f11032207c17387de834f1f643eb87d10f8a0b9c3e340bd84fa06641a580bc83331fcc3f08653057102f60b280bd10021fa4421884f04ca019c26982a282cb214440187eb0cb221142698265054502f605e87e510820b9c3fb40bd81aa17640b287e70d0a134c05e860c82cb17ec03382cb0c221dcc35a81cb0ade3ed42738225136905861a5824281ff0d5c18281da817700b45dc84470175034604785330865030e5888b4702462c02047c0d108f201ac1c080d10abe030c0f582e900d60cb4197831d06620bec168882b033203fc23a818506ea0e0c047816102ca069c0ec884910a2156c0e7825d96c62b540518c7a83b3194c12e82a300ce076411f8ee485472a94761841b16790976132825d03b3076434288b50fd220440ea856e83b321843f588130cf207542b78864834f021c0d381cf8b2a36520d3cb67043632d20b2c32f0bee132c11286670ba607620b0ceff0ff21fec40188010d0a02f473b408f9056073c25782a30396059443888d311fa2424084834b04fa187c30080d503861bfc38082ab0dd20b2c0b08895011e07544644165895e17dc03f8db302ca117c2e9843d0cce106c2724165836a139c0b281a6836b2cdc31b8b3282cb17dc1328db308be0e5421f82a5036a0592152c8691172135c46142a38bee3ed42e681d99b66117a0e7c82b04fe073c4858981110625ec4c485db03b215bc7da84e7131a135c37641d983460af40e581d917fe072446041d984ca097446081d51259073e0e781d9024e048c57e8a39138a02847da81fd15c1073e15182a506960d4c1a78937128224ec49e894312463ac42b7856b0ee6075449f874f11520ebc0e742a5854e0a8c442888910fa21ec4408eb106921dcc43c874f0ad6341444341d984fe0c1c442888910fa21ec44081d90dfe0b8a0ecc7770e5a3ac473b82a5059613b4436846503b20ebc443430784fe0c1c49b8941127624f406a84d302c61b9c3bb872d1d6239b416583af1152076449f4307848625fc4be82e30dfe1c043bb86e91d6239dc15284ed02c5090e06a84d304850b96269810906960354121c1630dce1b9439686fd08c616fc0e140ff80d60cb406885f701fd0666035832f065a03442af882b0332040c12180d103d601ac1968475030a0dd40fb856f1f6a21bc27386ec833301ac197832d01a2157c41581eb165e276c0cc818506ea09ce21b8fb483330cbc196882b13b606641ba8fb4833300d40cc424381a2157c0f5806b065a0c74168827f04862cbc4ed8ee506ae36847da8aef03aa02846a18035148d090e068855f03d60ba4035832d063a0b4413f82730686283401a818506ea090a139c21b013e028c5e98acf030a377a0e8c2730b05069e5b1863716cd034607e81d1034e01ac196832f063a0cc41688381030a0dd418381a501a2156c1728eed06f60854132825d06a20e4c4ea8b1f07c63ed21c9c37504fe0e4c4e281c915f50e4e1ba832f0662111c41e892b024607547da89c71f5e272a1bdcb2b15fa14042238b1b107a3ebc1b9c12316190c1e0358375030a0e040d381eb065a))) (q (ReplayFast.packedGroup 6 0x134c26a896283b3180c23d41cd813e36b20ddc09f153d06ce3df811883330fc473e8cb9088a13ec7d284ba82f3093c2a6820d040e0bac11e410f823e0dcc59740ef893a109c0bc40ed86b20d5c04c40d38ae6194205fc96f128e0b24131893104ea1dec37880d301da23c407782fb021e25c41888303106624e405f829903b222cc0d181cd03e1043e16882fb05920cf41388efb106622cc0d1830103e503be07688f104c624c406982d112de251c4b4869301de0cf419d88331c5a06ec4b0896b095a0812077c0ed11e225bc131893104ea1dd439d894712d21a4c4b886a50bb210041918339127220cc2578f2a81db034c4b78263126209d43bf870d128e25a434980ed061e0c344b8833d1065034e06988b312d2251c3e0896f04ea1dfc386877d0d621a4c164826906de0aa468740d392d2251c3e0896f04c624c413a877f0e1a1df43588693059e03bc0d988f101a603b6133836c81a70b2417d830f021e25c443f85f101a603b414e40ef84c624c41678969128e1f044b782750efe1c343be86b10d260b2407782fb053617dc24140ef86d60db4660834704b203bc4938061033109d64a389690d260b24309426392de25a44a38693058a251c4b4877f0e1a25bc131869306da25bc16482630efe1c34349836b068e0d1449389390406099c47842638d260b2418582fd11e224e41018927058a1dfc3868262821f0c3c4b882ff061a24e4419810f06be0342138c33b08b9098e131834706dd07f616a8275071107ce0e6893903e3080c49341e7976e34ca04dce27013506a62f381a903cd040e166832d071103a630381df057d01561fc8d5e8083123460a4037820609c40fe80731fee10cc21a8041006e064416d827900aa09f46e5806f1d4600d42d88f9680ab10cc08181f100e500de08180730ba210cc020843502063fdc03981fd04e2039401b85c71da210b473583fd00aa3e5c2198041020601cc074847103e314bc781405581ca00d40f9805502ea11c2028c3f9097d00de07284330082040c03981fd006e14e4241843b1da20a046c0847108be05d4019805083d707c40f542819e02376422f427d83d210cc15d819106b634a413e843b0a72120a13ec4711da213a20fec6091f0d054e08f811d14d2054c543813115063f8421982a7086609f41438a85023a047c5348153150e04c454183f300ee0a041418a530716267c4ce829f151a3fe42a28753184a2a240b981fd031e062c1ba8782853f107c4cf899d053d0a1e08f8b3b14d10a0e04f8a8082a719f464e8a8105460a945458153150632745408217133a267c1438a8507de0fe403b84531f8640446e983e109822a24141848505562a342d6864b0be23862155c38b0826392431c82a78b722a3a152c5b1193a2a04151cd63161d0a1e3c48cfd08b6124a141c4950c4a131a140c21b050108de4c189850d0e252208fc237023e04b405a807d023a0a0c2018a870206354c0c98b8d0702027c6094283823e0474141828707f23a7c587429f9ce6094c13b428787f2040c1768c031d8601cc0c9843306b23c9c694428387f2047c11b812b023a02f41408c9d001627ec081827300e63fdc21a84330a5e14d41cb4281993a2a0213ec5b1151508de08f8237013a09f213fcc9d001509f660180a3193a2e1213bce011cae3e2a139c6b31ebe1124321425f8c12181c1dc42438c6615d211bc11f025a32740518c1283ff262c4c68687129d07c60f888e50cde238a0f8c67b0cea245a0f5c91b11ce1a1c48c41e5859a0b540e241dd890e18dc70e419f833e092c72d41db814e12342238e0b0e1e1c5466586d119c23a520ecc0bf1e2107360e6825f03c9073e09b8c228203121c08041c387e218dc7d285c0837b11141d141b7842a002a0d8c0f30af1069634e8664833307540ff419788c20ee20b2c55105e236520b1c163104e20a433c882482c7058c4318681109d058e33d869310a5058620a82410cae163a08ac3fb0aed04261fb83a6820301e47fd40ff8fba018c3d740f586c63dc2073c5eb05a60a7a06bc0e71d6d01ae06b806a81a30cac7264053801e0452028c0d100a6014478240d180de01c40f880f4819f0f0c77440c18a8a105c39440bd808210ca047c637010d01062de8041041e0a0c1409021017a082a020c5bd0b620104068808f018227846a980a3136d03062dc80cf008203440608d53014626fa060c0c1019e16ac02080ff04e2028c4dd40ff847e034415a85d50b561994020841f0b3a151407f87611ba2107c21683d704e2351405189b281ff15143aa80a31bd2360413889ae819f16ac15a85d50cca023c02080d10b3a27944f48545019e08fc07f89dd1ba21d843aa8de91806276207fc1730e163a7a067c0d11cbe02f61ec8e9e811f3c6c06840418b56034404780411e362732047ca170a8a023a020c0d10b3a010405e8d3d140a0fbc0678561011d033e69e8a0500520fbc15b82b5055a173c13f87570eba1c4c36183a10102111408e80cf13ea047c74089f8817b010403b85ab142e034420f859d0baa172415a89a5003e16e42d88665010e284c1fa85610ea602f450283f71d86360450786491416195c31b87ad184902f620f838b1d960f0c6c08a0914163b646128a0e80830104047c5b11425010606880411a7a1d1405e40418b72021c27d859d134a007c04780ff13fe) (q (ReplayFast.packedGroup 6 0x3f8c14f82fd031d15be0508b2a8ad7131468b89688acf25a468b89668abf2cb40508a44837f06fc599455982963b4a2abcda31a9e00ec54c451b814228f21e0c3c113ad029610580a5003505062038140879f002c28d80868283125c0a0421f843e111c09783ce8aab177c7564141828213122a8cb9719ba2eca1acc48d1f510d0e2478a7e81bf050424b80531c7900660a48d0308a603f433e803f0192062c3c0801906b2037a17ac1670686373409982f507ba1bca07dc095001a03ea295c52b0849153e3648dc88a83087c7ed44b38f9e049c0948a40884306dc28084b282b7108412f815a8a63083c6ac42938336059411482931e41134e11184d289233ec43a9445d820a359a103c4a5021e3c920d0c1a1040d0b1e21085ff08d6097c02f82c702ea124422e42c7884217fc235853f001a1654163451f820a3d02149c2930bad0f3e31e83eb0a02390c28f8717079e3d9a28fc3eb0e72390a28dc6390c7631d2178c2f11c85136e090815f014e136c3a18e288a13085c10d814489eb186c06b44f397ae2ed224acced1f3d11fe2e185cd08be11fa1b8c12d0c6e360c17286bf079e384a179c44507c90a46148867c8597053c24b82ef092a3bac2a782ca8587193c1798648854b0a942f78fec8173123405382f91a4a12ec05b80b906e20b0c37f86d50c4d13be1be8375057d04de09b818e89d7123451144e58a9a159c3bc44e1804e084c04044d784261d0214cc299190e0494613429982620a621adc35b204904fe09f800a89a700947e944c9842a086c58f44c7847e145a18ec5450639130e222863309673de472140d78906035c240443b85c61cd4705435b8d520d6c35140d78876035a258c133031512be19b8112895b0bbc08b44ab888a0eda215c42b0cfe25321c8c3910cc618b410444a9890e3e6c6e8434f825a360c671834e893f04bc58043e78cee0f9c24f86930d02264224fc3e70cee255433c89508523052470c80fd0522046a1ffc3ff08b9125609b901287bf11a41dc4117826e045a1e9c3d307bd119e233843c869f0fac1a743a79e5a0e9a108c25904210d1e1f8834685ef174c17b418980f6062221ec427092910ae345843c87cb0fbc21542c187e60b021a4c3e5069106be01781ae85ef172c17b4189871606220bfc66d0c6105862d18160818301e406040df81be05fa24ac17309c9124e48688dd0cea242a06bc0d708e110fe344843e88cb008c01680291471118e4c389850cea252222ece231c820afa22dc805100219e43fc443f8d1e1a544ab4237846e10fc4c48691129910fe34586890d06252a21ec6710d12253a08dc18b0236064a21bc90b12121a1c46e438f918a0e3c45f436786ce0cea215c0291eb110a636c8409916a1b8c43041ff83fe323c4c4867512950ffe3048f5287cf19dc67f89830cf625221f0c3e111550f8e1b3862287c3230433a88c287b703f474743d5825e402a1e6c2171eb903c601f8295028e03c475342e989da121c223802d05d10c3e1f7830e877b0fcc2468127099108ee12887091b1632f46b6423183b6002a0d8c23b081208c40d88135011106c620481b0863704bc1b4863b1ae21c1c18d43b787e63a621dac16706850ea62e985c508bd0e9e537813114e90e8e111821b0015054e0938152872f13ec0e3409b86aa026a1cac44508f90e4e24b835284ab0d9c12a4273829e09ca13ec63b121503de08280f704f9073e0b381ce85731d54398863d057204bc7b9437b87063822160c131201508460db82c0805710a41298e731cae3b8a002c02b025e0844144800504220a246f541b18462152c66b81b086e704d46a8436f842a08440a2436d85de36321b5c487056d0d8e09f8b9486bf1954385431b84220a2431d831a86af01ec728428786a2128a0f3c28703cd037e14380de86ab0a1c314406b850e01aa06bc28701ad0d4e1438d7686a30a1c3124209850e0f9a00dc287003506b6175824d041102a600c80a91ef5002600483cd0dde06b21a7c44709690d2e10c863d03310d261da820a868f04c46e04345826e0bbc7ad434382663cba1a0c51d0cae168c2308762867b008c1d0433b850e36ac5db86668673009408f808086570fdc32d432585de04dc7a5820c8583086461f41b7843e06da0ecc60903b106a616081a886470fb428f431d9c8633b415e43118b7216c4327430f8052385a186c145177a2c942cc425783aa031412b430b87ca3982173c22305cd0b8e09782e283bb0fc40ee430787e21702162c02505890c0e20d8d88860310641de41a586b6069217fc3f91b5d0bf61ad8f9485e30fc4254418987d637b207dc0fb03110bb60128fc685d30fac74442e7804a3f62172c0251f7d0b8e1f88e92859f0fc47d541ed87da07b2165c3d915650b261f98ce4858b088c7ee42bd87da3d8a15cc3f11b510ade1c68f80856b08547b442ad81fa3e32155c41908550aa60b78dda854f0d54166831d0711081664e8bf48187081406142a58bde117a151c33b06490a7e1b3866a8537027454f421d843a2ce45958211163d0a660938c1c835717dc1504005800a06aa143c3d507b610b20edc12103b50a0e051808683b70fac01681da85030fbc7e6427d9b42026a13cc13702d635fa13ac3fb0b6a10ba138ca4d04c7028459a424f87d6121c27684b2840b047c5f48c0483e7317c0518aba83e3) (ReplayFast.packedGroup 6 0xefe1c5809d032e0fc403c8545048202845278091095229220cbce2f013a122a0b0c4870832105c32b816109da14740cb84d886f738bc04e837b09150e7e64e8b3286f7316c04e837b149a3274131437b8a1605a404e8c9d0abe32741bd854507e20fdc03c8f3b037a3f2c2d641bd8e5e1d4c28981bd03b90e563d58d170f4d0dee04e8a4901420dce64e8b3086bf0274050803714910d662d8850f07a639aa186c54508950aa624383eb0716151471a82e2850b14045dc41a19b0a06842eb41438a8a0fc438b87150eb633847fc83c70ac903061f583c3073d024678c841b028602740488023193a0a1420b900f01422ccc2a280c1165a0f0c1548b0d19f63a5c57e84611c1637e46f342a987d60e2c04e8079091a0d5c0c487210e3a2bf43898ec101fa0e541ce40c1813a2ccc2a28143017a105c1f5838b00f211ac145815b161a081c57e848d088e029c06086af0da61cbc05b84bb01d63b540da4285993a02440e4cc5b013a098a048cc9d013a316c01b8a4d082e050c1f5838b00f228fc120900f14961684048828b1e1e28ec28e8358812302745268241082e0fac1c580791d7229140e480c1056e1b2c3b080910ee23b0c0ac835e8393027452685a1083612142468a3b19f605ac51c84e9088e19543b88761050a3f2c520862f04f1050e28581428293105c2a7809082873b0c04e808d006e0ff464e81d6826704d474d8372813f3274595409d813a00dc8078132813b027c01b81330292027401b857e813f327401b8143013a027c536837b006e0efc64e809d0266106c01484bd061a151405e89a71f9610cc0f48cfb01fa021c2ce82a902a618dc2908cc70016083c11081471fbe2a441ba81c91d510efe01b81330a1632742a3430d993a00dc186429b85360f5c218437b98b60dea14dc41b08d614fc802846b077e0a6a1bdc037013a0dea14dcfcf0f063d020ddc5b91ab904ce04e8132827b121c6464133826604f404f85c8827b04f471885c6827b050c2ba813d013e3274552413d895606ec046801907de00a41c58c9d013e151420b8079097a04f407e871f08661cf42ce85210016051c2bd41bb8a322cec14d84ab011a06ec07e8b3b157a006480685bb0b222aea28cc1330286146214dc13302860a6c28cca7102d229ca14dcb3b157e16cc14d4133826615fc59d809f0a3115fe0a18575993a15fa099c143193a15fc7178c9d0b0603f42558c9d07de0e3420b80790a8a027c552813d0e3e288c39e872f09fa12f42ba81330af73f2c0c5808702b232322bacaa502a60c1c184413d890e123c25e813d1501146664e8a9e895702742ee413d87f204f2225c59f1ba1050e04e814285ef171417b4325808614642258db486070bbc7d68324828738bc01b8303028617721bdcc9d0b81050e1fc81430b8e0fd404f8545193a06ec79c8dc3089e047c540857b1dda088427d8e1b0e9a2a942ce84308607327425e85dd0b06050c0dd812d004a0fcc28a857b0442020436086bf0eb633847fc83030c6618f404f808706f6002a181cff90a8a0fcc2ba8565010e13ec1818eed09562a9222fc6330c6e18f456f8ab506f716e41bd41a598b62b6a0a1cc9d028505be15f8e5702de11b4240847d0322139c30a845f0ba606920a1ce2f006e027c2ef8aa70286002c16283099f96021a0a1c5df013e00dc5538545082e0fbc05a807d02862a8c0d3844706f22a447e58435010e3654775863705c22a04693848d1f65050e2ef8545013e00dc1f7838b07f2053c7e584331d8607a421a80870b3a2a942608309088a2a042a289a70596050c548823f0e22390a2efc0370bbb027c62d8c9d15510d1e09883470445176e28e8ab08bb30e3415c45d580f6123415c45558436088454842919c3219f414a82908a8f00dc14d430d813e1e3a17fc555061905260a4845305fd13fe397830689fb023400c429788b23d3c327829689e30e2c1f58d90822b16a408a8d130a8d0e562308394891732740df43c789fe13f41e34489993a2fda1e3c3c7097613c424584890e450dc610d83708ba3166407145cf8b3205122e4cc9d154106ce2d584308287050c17781b28b8f32742c143718b4a0dc22e0c09f155116fe0508c648b7b028461d45b595a229ec54d821f156912ce0e484b28b5b021c04f80a1149d16562d680a10b2916b66958b2e8b4f0284567459987fa03520a0c3fd026a0224620800f0281091e1238a92868f338c1a3428f828e0a3a143c2870411165604f8a4687270fe420e839287570fc466a40a599960292150ce15054217dc1d545198a3236ca0d8c5b1036108d60a582351da515be2b78a428b232b0c55682c11a82407a14dc09f05350ec61f8827b0c7a0ec205cc123017112ce0788d38878b00bc7ea42f5a05e0bd2083c10709650b2e32382ca8633123418c4009878a002217bc5d505ed119e24c84668a8f0fec2a342b987e23dfa142c3f1057102a614280a885e3345c331862d097d03061f880c0804f0e2c01385450442140417841b997ee06e463d458f8b6a10ca004c001001112f604f8aa2896f1a9c43b86a8878f12f41e384b68b07027c553457f813e29b22bdc09f1521134e1fa84d28447088c6454577880e0a842f885f71ed5110e1078443036d150662f8c7500160f3c2a04573814229d218ec5a10639050672c832902810a7e0508b2c831f))))) (q (q (q (ReplayFast.packedGroup 6 0x15462d804115a22b4c5518ac50cae167c120804d03d205240ac815f150e04d40298c40819f185c1ad40af993a316c04e803704e2027408c8c9d006e3ae40cb80b1082a01542a28141139e2cb451f838d004203cc59583ed0786054458d80af161a057c22a8d1d023a1c3c6c090151c7102be1e180b1004201542a283f9082a132c24b81391cba334405782cb088a11242288633001638e406f84710e2e1c3c416851f0eb61d9c38d829d0202033c497858106260c8a0a8c037013a28fc1e1805507da065c1c6854507f210542808cdf0e2e1c3c3ad87670e363ec408080cf161a16047738cd081e7027405e89cf032e0fe402a85531b86113c7778f390a0a36d42888273002236f411e84bf086a03ca0a0c037032e027475c80550b4209041fc8553013a02847e58a4f0cae05240ac815f147639746688f651e26114469a4119993a3c040cb40df80aa0fb41c5841500f237ec71c84cd185102c606f81191cce02c408c8c5b02a22fb45fd81fb02822fc20a8ccf9023102c605081191b46399c6f98a6b041e02c208cc041193a04620a0c055080e3c045f98fcb0866021c2ce84430a8a14041f68561078a1d4c1e18c5717ca29b2090cdc3089e039c75d848305a2342a08ccbf5006e15ca058cc5b023200dc058411981be101c20a805500f215142d080a103f60464538814d07160fb481c831c8233368c06fc09d006e28e405080c5993a2bf2058c0a114f5015602a81b102c101560208c9d00aa31d401b85a680ab3c0464e8055016200dc55340b180aa058462d83fd018a068c058803719e23c646a7814d1be6069453c8ad5001e090408c8a8b092e050472e80df015e396470781450aee1124734847104060a2448e892109a2247a08cc161014e3324090822d028902c602a80371591015664e8055014231b202ac16103f632740508c63078606dc63d815107ba058473784511be6353c007814d1fc6327402a8bf918b632047e58087031e34dc32b81191066305c09080b082a33b840b0405582a201520dbcf1902c106d620d86d6832f00dc0208594818b065c06241a18832097a0cbc70302c30274717839f013a38bc12c8037037d034e020809d014200dc52340c5818a027464e8b1b013a00dc28d40c5808232740d88c39189202842ab40918616138c02ec49b0c560822020c05d19d233c4048803718b601e402080c501a62b1c53b8ad7071a10447178fcb03d22b5456c85d10a8a0fc409782b9062e3d5c1708c41026a3c32069c05d0362058417d80d3018a024462d84a5034a10cc7e5831115ba195c27683690c7626347be894c82c3034c02e8e2f0b9d034e062841500ba33a4678809118b601e42198fcb03d2167406981610b322ad20b0c3f1090e105403c82410a8a058456586370cae13b46e883951f3505861f8848700ba01e415b86c70ec22c74186815902be10045478ef30296014a069c48701a629ec2ec8a7281a7086431e82fb090e1294097819901a62b0438185b481a7121c15c82a9071a2ae2062cc9d00ba33a4678809118b601e45528aa9154229b424380d31f962a9c04383f11446166439783d50015010601b80a101a6058402e809118b6129464e84331f96167404386370b321c0c188804109da259c03280670f86230408280c50a720e2429481fe8083002c6788bf7186e04bc0db821f18c200f40cc8c410081058602e809118b632742198fcb190231ec2cc808709da01746788bf9094a051418883cf025e136c4288135182d034e0d8805d806e0172034c1bd0e4a04f202ecc9d00d202740698a3f036a02741bd8a430716106402f899500ba065c62d8a4d0a8a105c12f83f100f2121c15c83d10df2290439f876709de05843b88a4f0caa06ea069c37b013a02340eb806900be106412f819707e20dec7178c5b013a01e41c580d30392105c2a280a1017a01740488b31090e1be43b38181010e167c767405d85660aec02e83fe80bf017c2938300830316e430b8d2f1a7e382425b8e0707b235741b08d47018a13da069c069032e316c04e82630a3a0c0402f801508320ee423083df1d563c3c1c5825f07e2129404e8079082e151405080bd1662121c1e886f90e7e1d9c080823f0b0e136426e84ed02b2057c0438b0d0b72185c69f830305ee382429d80d30bda0682080c30d061101a60cb83f118b6027403c8101071601a428e8181149a28fc20b85450b4209046988487036906061ce810100d2147420880cf0e3a02840cb83f118b6027403c8b3501220dac5984101813a0dec2b7406988660e2c2dc806909f60a7c0cb8c5b013a0602034c5b9071602740cb8c5b020214e4034829f030306041df8752853f027401183c70e1e030414f43c78716027462d83d280d307841c5809d1d72065c62d8501078e01a41e9c263032e0fc404e80790a8a0284612809116610e7604e829e80d30fc404e806907860a7a034c70f0d6e008c1ce8069088a03ac24143c7871602745278a3d077e1cbc3a98197013a28fc62d8a4d011a09ec7fc8a41041e398c0cd8a390a4a111c1ec81dd1d8629221dfc197013a316c526854507e201e41df41018b72167429e860b02010efe61281b5812229220c0ca4d0a26293a080c1810716065c1f88e2f18b6027459a8087036a15140488b310cae13b408087950d2d06060c08417077d060604e8c5b0301) (ReplayFast.packedGroup 6 0x8f4144888b0a6a2332034cc9d05a214f41548b3b09ea0fdc28d837b071a05246d384331d8607a4205841d04e20c2c2d88fcb051a0bdc1f8854500d206f418d8fb102b20e7c25683d48a7b327462d82d10a360dec0a4830b1c5e0a347ba83c30a7700dc18145279f960bda28dc4191cd63c0425481690552052401b828d1f960bdc64e86370a020c0c05082d103c608542d28df11fb61d5c3ac86eb0e263384721828509ea056c07e8b3f04e2146608e830689f3028416583c309f20dea24ac495067914460cb8307010d090e154861718b6090c0e4838304f6080a121c65d0d52090c0e443cb890e0ec2085c3f11445001e00383cb0215003e007855089e7003c2794363801e0d8a287c00f13e113f600789f289ef003c4f744f5801e2b82271c00f14c513760078a6489b7003c5e944d1801e2f3a266c00f1789130e0078bac897f003c5d444bd801e295a255c00f13d512a60078aee892f003c4f6448b801e2dfa239c00f16f5112e0078b7c8887003c5b74421801e2dca20bc00f16e910560078bd08823003c5dd43ff801e2e1a1efc00f17110f560078ae287a7003c5c843c7801e2e121e2c00f14a50efe0078b8a875f003c5c1439f801e2ba21cec00f17690dee0078aec86d7003c5bc4369801e29721b0c00f17950d7e0078b9286b7003c52f4345801e29621a1c00f13350c960078b968647003c5ca4317801e2952189c00f16e10c2e0078af48607003c51b42f7801e2bda168c00f15cd0b2e00789c28577003c5c742a9801e2baa14fc00f16ed0a760078b80851b003c5794271801e2bc2131c00f17b509660078bae8483003c5f1420d801e2f52101c00f1765075e0078bc88393003c5e341bf801e296a0dbc00f174906960078bcc832f003c5d54195801e29820bac00f178505be0078bd882c3003c5ee415f801e2e9a0abc00f177d05560078bde82a3003c5284149801e2b920a0c00f174104e60078b9e8233003c5cc4101801e2e6a06fc00f17c1034e0078a66818f003c5e040b1801e2e72057c00f1331028600789c0813b04140c8818b06fa055a048c013001a031a045c037003b007464e8aa280f30594192401d801e00dc7178acf003a168452f841f135e26c46498abb1f963a7c0f48ad307fa291c014808b158a103c0488acd00f21d84186823f19860264006801500b205c469d8e5709e901e6007803714be26c44d7841f1c5e2b3c2d0801d19262aec0f48e9f07fa291c014808b158a103c0488acd1f9601e4569409182e63cd46fe815d047e19541b28dc91cae1d840c586bb023a322a045c00f006e297c6498abb1c5e2b3c1f6838b0b42151402d8e0d06023b64742823f0a3a2b3479e8a8680f3003c01b8e2f159e0fd403b801d14be1d5415b8385090a123c5578345150d01261fd842e8083107c6cf402183ea0a3200ec20f043608545238cf31529003e0108041006e012400e800f1e322b3200ec04901a60072024cc2100910156239853c8093012400e800f06bd012678c800f18b60084024803715ad01260108407003a003c02a84170a8a16840fd807901c605540458ed7152e2af410a804880f307ec010800f00f200dc55e4079803a015410c801d00aa16842a284170042101c0078da3029a399c0248a968043028400ec02100f237cc048800f013a01e401081fb18c2015410780af1cce10cc00e8c36815f01e40a68020813b008467c807881233c6403c408d8122082203cc09d193a00840078c2116610086020809d004201d664e8b2e809b147c0ba816e8043327400780411e3231ca007c04d01423274010800f0996010404e808d00322cba026c021009a003c020809d00f22cbc03a8a4680f3003c26584fc809b096400784cb011a008400c8196804333c4007cfcb004202bc62d81fb009a003c03c8c9d0b7d01e60268079015e0084733800f18b632742de4079804202bc6f9820f029a0154219801d8b3a14046c081e91ba6130c7f1400f804202bc6f9820f029a0ff420a80550a8a003c00e8edf0093015428083ed071601e40808e64803b02c40268079015e00840a68055082a003c1f6838b19d215140248df3041e353c00e8e6707fa132c62d8c9d0866021c619859d03d2195c1e18e650ad6111406f40b181420132007c04d014202bc0108cf9017a02bc046804d009200846a78011001e05340fd8df3099601542a98087140e195c2cf8d8103d2374c7f1844908a234dc72c8c43029208fc6be404d804202bc6f9820f029a399c6d181fb009a02c408c8cf9153d046608c8c9d1521046602a83ed0a8a14046c084331ba61674080c4450ac233b472140f3993a021a058cda318b633e4554404d815e00846d18ce91be6083c6a7800f029a399c0fd805518b6154c12c8d81086607a46e9859d1fc6111422886331a6e39640268ac115361664210404d882a015403c8241009a0e2c1f6831d06863922026c05515862a1455c865702be01340a44053864633b471c4021815e166464e804101e610d402a8c5b18ee3f2c043859f0cae02bc6748c69071a151405880530042012420a84cb0aa601e41e7864f0202047409a8c1302be123c0538ebd02921b8436e86db047e1d9c356873d0b12065426e820d075e380c4b8410180aa316c0208c77010e167c2a9822b19ee30d462f83c30a8103ce0508053815e33a401b8fcb193a)) (q (ReplayFast.packedGroup 6 0x28c0ca411183620426051804a81b30acc158845c81a30e0c1758e030d4a03441948f17070e036472b8da11a9504062a286370b3e0fcc03b8ff9198e1d4c2538a22817713b420d841d083e098c05d804b018f06c4001816e8177106c276841f006e06540518c9d032d02c624988e50d02246a050c36506750156734866900a30d9404c403b81162b42017ccf10539001645786731159000e0028003007a3102001c00507fa04d4044822707fa001409a8089041e310401d813319e2003c1f88037005e10840a88055053e112c0f182b50a020e2c20984870006391a017cc4100760ff4099800f07e200bc0db832502ea1664101831b1f96075a017cc4100760ff4099800f005e04fc0078447188200ec18e8362805f111c097821f06be0f2c0584005801e0fc41fe8545000a00bc03d848d00a233c4046863d0252327421081b70716111c76e8ff4811b166413f4051801e00140178051204637840054051801e18f41f8854519d6083c0288edf0ac5014600781290c7a00f424683f10eb2338425d84451b6900be1e3802f046608d41d783ff043e37841ef40098e060c5a002c5a1001e1c0c2cc808d01420854004863d000a00bc2468129033233c414f402f99e2110a002c00f0e06166404685a10142002413d87570dd61b3c1fe8037005e0f7c1e2803d03c60012004c2150b42003c01b83450406078c01e810909f60024028402f801e048c246807b042a16841f8863d04f61d4c5118199005d02861d78325064604a4246834a811b1664381800f0142111c18e83af064604a404640a18e0600dc02a8f7519e233a40a883c306d5003e00780a10e060402050c14d018e028405d40c783f6003c115832481773b7c1fe8d790176008c0078ce91b0207a408c8dd31fc60f0c222863300a502ee01b800f1cce0c5a050c20f1be500be6748156801f3274017800f0116031c25f803d1c9604240f18e7d08e6068c2198ef31f960c4429a839d09e606ac05d400f83460ff401b85530afa07ec0db81bf09ee125c0f18cf11a9e37cc0a68f191f9610b40f4818f002213140ba81d71ba617bc69b8657089216646be81ab001e095c451402f993a02841fe842d006e0f7401784bd1cde111418e402f8832106c01785450222057c1e18df30866083c2ce8dc682230fb41c585450b420c747ba82bd088a0f0c3a98111034a3ec41df40a1993a022c25f8f75078633a41b0408d891a0ec2034c38d081e175202accf1062501461f88545064608546208f1907560ffc24880e28097316c185805506f6103c1c68e2f051a151402884a907e201a401b83030096023428a8c9d05520b441e1802301420f5403d848d0312288c15c84f50e1e0e7c7278f988143106c62d830b00aa0dec2078051095238bc14683f119f63a5c27a8461088e37ea046c037060601541bd80690a2a0aa41e180a080ab01540b482a880ab0234235805501433f2c1388c5b061638bc146805109520bdc31b865709da159a046c0551e920c0c20c83b91f9638bc146805109520bdc31b8c5b0616167c01183bb07e201a40468e3900a61c5c107875b1fce13ec6c7852f0865023602a8f49060610641dc851d1f9602341388051095202841658445088e3b1c27a852d05350236717828d00a212a417b863718b60c2c2cf8023071615141f88069090e104c32b824f0b12111c3b084f506ae1c7c1ea87a1052e0b0a02acfcb083204841dc851d1c5e0a3462d830b0a8a014425483f105ee167c31b808d07ee0aa40a482710826195c2c480550ec1052601b8303011a0fdc15483d709f1023617b841902420ee428e83bb002a003462d806901420b2c0a482710862023424d84990556148c297852d038a175c2fb8ec6829338bc1468051095218dc62d830b0b3e15141f884130cae16243b087270e621d540de81dd1fce0e6c154412182d2316c235827100a212a42378461006e106471780a10596017c64e812109da0522090cc5b061638bc14682a9193a09c402884a901420b2c090814983020bda090c413090e0fc431b865709b21cf402ac7310eaa3fbc0ee405187f23b0c64e80690a2a0aa401b830320060c2c138805105a204840a482fd1f960bdc32b805506f60f0c031826504c21f044788927020a0cd47c441498a4e01a428a82a907160d6414683ed20060c2c20983f919a20f5403d8545091e1be43ad871f0ec2168402880a10596195c186858904b61474710838509f60e7c70f827280ab400c1858e31051a1514034851505520fb420c86570b46104c02881e107160fe405082cb0c660d4402a8e5d07aa01ec247871f1c921d8412d8dc880ab346c283852300aa0ee2090c03705a20c0c138900306160144034851505523c047e5837b05ee0f0c32b826104d22494750894680a314ec034851505520fe405082cb00a2053c13985071e0210cc0f4843506f606741e1852f07f2336c1858ec31f96063c13882f70cae22ca028c39f07f2336c1858c9d05a201a428a82a9004601442228f0108663f2c717837b0b3a0bdc14683c30c7208640294051873e0fe472e83d500f6336c1858c9d05a201a428a82a907163b0c21681e91c5e09c42058051051a123c31983ed1f2501a605082cb029214f415483f7167613d401b8303193a0b440f18069095204842278eed0a1a400c282828d061609cc10a85a1073e) (q (ReplayFast.packedGroup 6 0x2b40e38147052a00fc7cc85f30a0602446c280a50e1d01a609384c3094a3d541f2830f0842111428080fd06be017c6dc8f99079e12e2016c047193a009400084c307e2142c0db8cfb01ee10840258447005a01a46c186bd0e2600dc14584bd1bca057a034c02501ee012c64e8fd107450006012800101ee012c034812081ef0ff40994069808e000467d850b004a01f410d8069053e360c360875b021101a667d8047004a01a47e58c5b07e20a74120844706e101a6014821b008e15f42a285a10a423f2c24e841b02d613a467d8047004a18bc07b827905ca105a000c02500020aec0348037078901a6012806100d22c3c0254069804a110400185ab07a50006012800119e2012c051802500f6011c246800100d233c402581270436142c08b802919161ae401b80af07e6056c0884117806e06fa034c025000233c4090804a80030094034802500020482084c0250096086c28580470212075c7fc8c5b039104262858047004a16e41214001804a000478c810880030094000803702a10006023850b006e0004223802d006e02f4023812307e2123403d80251e32012c10d83bd1916040435c811198b60da451184dc81ef1004317811681df008c39c8de4811700a400f8000808f308402340699e32012a023c02500d20ff40258c9d008d01a601281b500d2022c66d820c80d3009425f806909b606cc1068003021101a620d80250b6e01a40458ccf041901a608884be808f12fc01b80a306b500960b98d551f3a03dc05e8ed91806324c72980ef02f63cd47d08013001a00540238f1908ce40046d0802505b6041404e803b03160644147811d060a033422284591d3e36141f483d707f61c2c21e862f08c2082c1078ec909f601a45a38b5f16a2103c0c44069991207ca012cf191ca60054006801302e63e8479a817b1f3a03dc0778c03017a109c6d08105013a009414783491bfa18bc028862b04150096107817302f63cd405e8fa11b420b6c12682451e32394c023800d00263e7407b80ef1926300c76c8d550996041404e818b03220a3c08e8103019a111474f83e907ae0fec21e8ec908c210cc27d859d00d232240128a2d003e322c360875b0ac20f242a28637195d01a62ce8069028606645228b2d092a2d520a1c401028a274c5a08a4113a218dc0a1833c833306645268b35092a2da20ccc40f0312292c51d848d076228fa0c4c023078637ea034cb4516562c4459c8a2d00d22d3207bc0bd01ee05cc7d08427031203dc0cc8483020a11b40b98fa11b423cd20ccc0f702e63e8421384771dc503de0b98fa1084e3b8c0b984e70cbe109c7d080f6831311d477141758bd219220b4c0d3032a195c26e4161810e096432b8196829306c40a284db025e33c42454119829232c40b08119189605d456c841f193a38bc6d38c5b010e32d46558cb707863dd20a4c1610232312c0b48c0b00b63c043b68e85196605646168149091a33a464e8b6709ae021a08cc189196e05d456c8169181604645b383fd046608e478e8087196a100428a8cab19d232c41e182cf1cce32ca08cc17502322b620c4c161031209442a687090dee351a0c4c5af010e05d456c81611b6e36920bac16102ea3bdc65a417582c228d46008cab1d3a021c0b48c0b14661d146038c4b0062140410a8b671a3e300c659416982c228d451981690bf22b620b4ccf102322d9a0a4c3eb07e20fcc6558cb51d222d9a08ccc9d05050016002868d0d02231a06dc0db0006137206dc1b109c501060df80db009200060df800101b60102000c119150a2afc0b480db004a2af40008ac1037e26b44d58a4307ea05246b18751055a29c43c38159013905260008ac1043608840a4416981b6000456081bf023208ea0a4c247153d04660008ac1037e107c3a540db800216ac560402580022b047ce81be800300040ba8a428003000408c8abe8003052404583f300ee05a406d8a9f037e168413d85210ea600040128f8514e22af467d8ed9150a13ac55c4169955a05a40d885b1031206fc13a83fb037e107c55e80db153e15f44d689ab15860e442d186570a9608bc0cf81ad122a3804133837d12a906260df836d02f605244d689ab02e63cd46d082ad013904661fd811882fb08fc1a04169955a052404580db153e2afc0b48abd02ea290c03b821b02fa1d4c35c8ff91b062b0c538818187063f7a0bec14901160fc42a280db153e06fc3938f3b15723834212823f0bb505d678d81be82d305a478c8a4282d305240458abf07e2036c54f85a10a8a06fc03b81e906da2a142468f351db237f411f8ab90caa103c15b858c8293300c0df40db837e036c4d5824881df363431780ee81b7036c08cce9f037d036e1fd8abf07d22af41fc808b090e0ff452180770826046455c8a230e5e0adc39e85bb1586164409e83070702036a08ccddd037d0146332817d00a1040608080370232052412f84a5058e0132080c4ed006e3f2c0e6405f993a3f2c01b84bd003e12ac05e8149094a021c27681970866316c6d384350b3a09640db85450a42002c026815f081e04041e1820f04420d7c7e8819b078e14940c48f6f084101360f48c5b02b6017c235804d0a7d055e0db803703a5052671780bb883a107c05d8c9d1f96021c12080df006e000c08480d2827f00dc0df84bd1676086c6c18150824300dc05184e28233) (ReplayFast.packedGroup 6 0x7405590270b3602be1568750815700a41fa8e2f1926022c10d80810d7e3384183801d03022b7a02ac01d004e3e6400e8f6d014a300c01d8229192601041c58e2f011600a41fa80770002327402a80ab088e29b453b821b1f0a3a2a055c3f5004e000464e80db154a29dc10d85a106e223dc2dc8ad880ab00747b68c0300760594649804100520fd420f8001193a2aa46cc8a7b06e22b7c1c180550375029660180af007501a651082510a9a0fdc20f832b1dda0e94712800d04aa36aa014c01d193a38bc00489b7137200a456d804d9eda362c129801500ae366c7088179057e041419340299c5e300c567801d005238bc4dc82f502a6051c2be80011c5e2b5464e8aa7004e3e6407e8fdf15323a3c0658f7d04262b74196901c805338bc6018acf00022b542be8a79192601042238487003a009c7e5843515ba13b432b834f12ee083c0d68528803b013460180a5003a000464e8e2f00120e2c0148a4b132e292451f8a41090e104c13d82b90eb201ec6708a3b05c60bd451c40299806029400e857d00ee01a401480ab016e322c057c1530262033c05740b787d60e2c0008c9d0d821ae43ad8f85154a09ec07140ab9806029400e8001193a38bc5538ad5028a0f3405b40a5809a300c05280091c5e029e64e8251083e02640b385ab09c902960008c9d001200ec56b8ab5149a2aa41e68fcb15bd01a664e8e2f0a120e8c55340539de21c3c1f7807700a6288c31984850501009e05280270156086c06a804107de38bc045806907f2029c1c68c5b088a0004068819509ba15142d0831d08a60c5c0a882ed078a33443198cc7025610d47758344815738bc03483f9015503562278068814f029c1b480d1980601a2053cf0100d1029600480a500d30024053804b00d20132067c3b505ea0bbc4d440af8076054c08e80af074e02e6742816700263c7a053cc5b0076029c034804107ee3a7c22b80ae814f01a402083f71c5e029c055ce9f09c5029e0538c5b00760fcc03b806900820fdc01384450002327474f80bd032a04fc24386b90d7e288c6708369020212d2053cc5b00d201041fb8e9f09b901a662d803b004e11140008e2f00120fac0538adb15ae2934014821b00d2020435f8ce108be0eda034c4dd137a0024526803b025a01a40a940a798b600ec7178009014e292c27189b9015603c405580091c5e029c52589b9136e009c22c844d017214241098a991cc6059428385d68173316c01d80011c5e029c56a84870012292c01483eb088a020435f8ce1017212d2055cc5b0076000471780a715aa121c0048a4b14f202ac1a780b989da02de21985b915b902ae71780a718b600ec53c80ab0a860024525812d00022b54271841f137226dc013820f0a12084c0d68a991b2a340477582e104962a2c18c84ed08662b74700861901a102ae0048e2f149604b40008ad50826121c014807709c60fac1c58027088a30941e886b90d9a1cbc36f8d8309c2142410b8a9901723ee2053c39918b600ec0138445000200242a285a1015603541d48465014e086c06d8cc70c6618dc56c85b9019d029e00480d508ca02ac2a28445004e0c7462d803b0002292451e8a39090e104c1d88a410012012c20f80bd18b600ec22280a71f6e28ea053c00100122924243899700960fac1c5807b1a3a029c22a8ff50d9a02dc0ac863701d63b8c52740d581561514222802718b600ec000800901aa2924243841307622904025814718b600ec00080091492121c4cb83eb0716111417a8a3b00f63fd431b83db149d035605580270b4215142228c5b00760004014821b01b6331c31b8fcb15b102ae2228027063a316c01d8001001203540558a49032a26d4078c2f502a5035662d803b001202bc06a8a3d1472048c0978a3b1f6e290206ac03b015e04b40a983a71f6e29aa057c009009604b40a840ab8826316c01d8487004e1684222831d07d60e2c00480d5068602bc025831700ee00a410d852102a6391c1a280ab09f603c455b84b281ab104c2a280d50012265c62d803b07d60e2c22282f51476041c68e872f03ba060452740d598b600ec0a98dcd07ae3a7a013cc5b088a000464e8e2f00122a9425e89a7147e02f45538aa9083e104c06a803b01ee0424020802701b62a4408e81a7026200fc055800b02ce2adc07880fb0135042664e83f71d3e12f207bc001193a2a947178aa7001228fc25e8153009a036e24384130a8a0fd403b838b005213c47c28ff50d861c3c040855b0741035664e8c03097902b6801835a814b300c025408f87b20ddc1bf82bf1b42353418f900880d30bd453d404d99260102023c549002d00b64868267129d0096209813c802f107c10440099e36002425e834d01b5002600b8f1b0011005e00b8407004a336c06d40259806005e1fe80171e3603541a2401787fa0bec012835b002e00ea012cf1b19e200041fe81b109c6036c0ca815107e2196c18d80d28003403c0128001193a00b40af850b095602f402384a5009900b60008c9d004a00dc25e802d078e142c0db8047078601a40258cf10b3208c42104069800232740128037097a142c0db83c3008e00b41e3848d09860fc4093806907460294210844703de03bc1c1808e814b000464e80250986011c28581b7005a0f1c034822106be066c1d1820f024e00dc25e8023091a0fc425580bd01fa)))) (q (q (ReplayFast.packedGroup 6 0x19c3de400f993a003a043c2df01e901e6001805903aa330a02fc00306ce028404c4055912a2264342889680a707fc02986850cf21a4c4ad405380a61a04346899280a7255c33989588097324c00140478eda000a021ce0d0005010611b843f00821a343428950808310fc4a98693131d00f63ca8698807310ac23140378c7618dc0a2402f8006015c0bb8094804f000c1fd84a1008d006619084ae802308a4010400f977a0bfa005cc030007316c01c804b0006002c01b8018801706c4106800f09b5000e00181f90006373c0fd800b0095000e64e80110006055c0254003836213340019003039100460138011098600bc0258003007900be008802f007b400c12c402f8afa00e2008c02f002100e601b800a805f028c00ec03700110046013800107f2012c00e816f0a1e13f46f98d4f1b4605347338011001204e40f1900302aa33a426883c31f96037c21681e90cae374c7f1818f0892114469b88b304ae35f200ec0031b46400c00e4027806e06c40258ccf001738bc00480a3003e000400c801d005e009c1fc8c9d1f96130c0af808702c20a440f4859f08420b14005814f1ac213040c781b7088a0f0c7ff8052804f006400480a3004d00be00480a31e02009e64e84be803300640138c9d0002065a013c027009600240518009003a009c025802f0072327424384cb07e601dc0db8b3b084204b401e86b90d7e288c670815f0a2210646c4403d9676108425580bd09a6360c005822100f20d7a01cc48707e6007c03b838b1f0a1c3c64e805f068e002c01c8ff1007732741844039803e327466f8e391c160d7c2228f99084100be7178019193a130a00cc0270032012a013c02719ee009c1fe80390362007400184cd0012009c24583fd000606c4252800119d2031c04484d1078608b47e5814905d2037a013c01d000606c4004814b028a33c409a848b0576009c26681db078633a42684027836200740018cf1091600240a58145007a3364261870302720a8414481e3197210cc6d385350176227a00ec027041a00740258009008200bc01d81c903620554000814b19d2098c2088415078610ea01dc1b102aa0fc401e8e4b0a2a0a740a08001193a3bcc7e5826304b200ec2084041803a012c020801d0096009c10681b102aa0ff46bc803919ee050414e821f039100ee18d8240804f002400e804b004e0a7401d8e67028100ee01d80418b32104201dc1b102aa07ec0e48501193a096410a81e307da0a240d783c319d21052013c01d19e2012a00ec019193a096200cc0a300133f2c00e8009009638bc2718c9d097a086c000819501a600641a2803b0082009c1ad84870c6e13b425c82c9078a05440f48e78804f007400c83450686009c1fc8043083a15341a98fbb0c8a3ad415180551c32054202ac01d00320d140138e2f193a12f4004804b00760104069804307260f147dd8633083a0fe41a984850a9a138c2d2821b07ea0ce408686c105c21d6c6ca83c90a020c5a021c3f9007601041c5801d00320d1471784e3193a12f406985a50012012c10d807707ea00040ca802709ba151420980428077000400e819503f21374209816901a600240258e2f09c6327425e821b00ee0fd401d805506b6121c31b83951c91015601d8001003a06540fc84dd082638bc271854502d20fdc00c8345193a12f406985a50012012c10d807707ea009c17887ab0087053c732403b800200740ca81f909ba104c71784e30a8a05a41fb8019068a327425e80d30b4a0024025821b00ee0fd401384ed06b62cec72e82f1029e054408f87991cc90066717801d09c6034c00c854509ba00ec0fc80408077007471784e301a600642a284dd193a12f4004804b043600040ca8f5d0159006600e8001032a00240258e2f09c60fd431c8c9d097a086c2d285630eb23384160835b05ce00640a8402982ce04da00ec009003a00a44cb8995007604740218a3900aa0034034c41f1a5a330c04a837d1f2101560148009004e00744cb803b023a010c51c8e9f07b203f469680cb01920df419680a8808700ec08e8009180600a4523801d024602e451d403b800200240148a490076293464e8a3f1c5e292c2d08c03148e107c013805500820fdc77683a509f6010c51e8215038634bc5274055801232740148a3f1c5e292c01d8a4d0b4215146018a4707e200045248995132e0074013838b00aa05940348a4f0cc618dc18386570e6e1cbc3ad8f850aba1e941cd87a280d3107c6dc85b90c2e34bc23d83d901ba145c04784b680ab00040048a490826327451f8e2f149616842438a3d042a0c740f68501088e01ec0e18a391476293c09d85b90f2d00ee0048c030052291c64e8a3f000229247178a4b003a009c7b68a3d042a01a402085011f96293c2d281c2805300746018c9d1c5e002401489af1362013401d4029803a00a40a9875f014900a60148055016e324c020838b1c5e022c1fa8077003a000464e800901021ae40558a97134626847c2804d153502ae067802907ea38bc649808b00aa02dc04086bd0e261b043ad80411806140421c8379050a37c40558a7d080a3662067c02907ea38bc649808b00aa02dc04086bd0e261ae4020838b00ee000464e8aa515223e1414280ab14d902de64e85548157007400080ab136626d40578ad68157007464e80ab134e02f40578aa88157) (q (ReplayFast.packedGroup 6 0x5e0148cf1002d00ae02e8050805300ac667802b005204c4017c0bd009a029a015c029001601d4003808f00020dcc1e1808b01423f2c079801f0b09005e00b8029004a0312014c03b0052005c0008489000e002c1028487020201f401180bd09da00bc07d8ccf027e0d1c015402f802e00a4005820500021224276866d000e02ec1e1808b0afa195c00f89688053001c03b8023000200a401780c7026a048c1e181a7028612340938e2f026e316c088810b0d721c3c64580c119be067427d8e63016d00be7178029000e0fbc03b838b01fa01fc0178141019e04e40938c5b1f9603240798f8509fd00be07e807f000e0fbc03b8023011602f41e1802f024204f4075848f0102029404d808d024a09fc05781891d1e045c02c80f3056e02b43b0823f0619023604d8121011602f4046818900b201a2046c13d000e0fbc03e80770119026e09e800707de01f403b811d028e023613f8223014e1ae45118116810303f40458007017a025404c818b0322004c00680571d0e0d5408e8147059a067417980cc80ff02ac258402f800201f4045802f01e2049c03f80a7028a00ec01bc66d09da00dc32b864f003e263203fc12b01fa000405e81471fbe02bc7478f7d028a325c079402f890e03f403e808b017a00bc08e8177024e34b4747813306ea03cc057818909da037c02c85450b3e195c0a8402f800e0f0c1f78023005e3794222807f04fe06747ae803a80ff03f40a38fdf01960cc40e8402f8e2a1c6467086c3060e322c0798181033900a60b881b51fca1a846814017802e00a40058001026900a600b80290016033a014c029007500ae026827e805319b4012840d000e0f0c265801700c2022c1c5800b00ea0fbc7178c5b027a045c2a282c50cae09fc00f802902b202ac087845501d500a64b48121011602f40bc809510fe015c0f884ef1f4602fa00fcd231d42026200bc08b000e000400b83c3018e3f2c73580f30272054c62d83fd01923fc40474017800e382c3878ccb0002022c05e8017003e050c09182f903b607bc0ac827f06ea0df40ae8156803f001c00b801f05d200ea00fc0b5033e04bc0464017811602f40b98085015600bc009800d00b2026400b811d025a04bc089813104fe0d74277809b020a059a00bc085000e02d400083eb088e007c06383731eaa00a41fd858f01e6069413f863b01de121400b4029810a00041b9800700c206cc0bd80b702ca067200fc00705d203cc1f584471c161c546708487097618cc25280b5011602ac04c802f000e0e6405e801f0c12180c302847f0d4a061c112401f815603640a640078096001c0058108800f000400f805b00860c0421980070b2603da00fc025013e047c01583f300ee0434243801f017a02e4717813b144600a407b402b804a027c0868487003e332c252808b023e02f4083802b01ea37d40ac8099012a015c04e814c8057009404f83f300ee0434243801f011605cc055805b013202e4717813b1446036c07b402587fa054a00fc72f023e02f4000810d004a007c667816d005604ec08280f30a32062a012c03b004a38bc09d80f7001a0004086872f0ea60c1c7fc811d1ae601fc04f4025811602540b98159003e03d407b807b000e02e40128e6b02750096000810d090e0fc415b873d004a00ea003c001021a104c0b980f500f602b411f808b012a05642438ce719d20c0421983e907f6027c28e859d0276049c7d48545000e3c8c2c5401f8d72007c059809e803f06f4004801f07e602ac07a8ccf024e04ec04081ab02dd06f6027815a83770fec00bc54b002d00a605780a6800b00141f040038052000a028c051000501360018c9d009906e62128002802f005c001406980d2000a057c0af0005029e0538002836f14ac00140498092000a0dacc9d0521026e04d8002836732740dc41af9ec2000a0d6c3c1000506ae2988002834f0bd400141a5839e000a0d1c2930005067e64e82068237327408d419d993a0e8a0cccd9b000500ae0158002832f06b40014195993a0a9a087cc9d021d063e64e821c831b10bc0014103993a040a0c4c277000503b6076800282bb0574001417b993a09720bccc9d03ed05de64e876e82e73a1400141719ac6000a0b7cc9d186105b63a8800282d73b6400141698c42000a0b3c18d000505967db800282c33b14001415f8b36000a0adcd8b0005055e700800282ab356c0014085810a000a0a9ce9f000505463b28002829f39cc001414d9b42000a0a5cc9d1b25052669d8002812f025c0014145993a32020a1cc9d1829016602c800280af015c0014141993a304209fcc9d17f104f664e8c74827732746314139993a31b209bcc9d18f504d664e8c72826732744fd4131993a273a095cc9d1429048e64e8a1082433274506411f993a281a08bcc9d18ed044664e8c7c821b32746304109993a317a083cc9d17e1040664e89f681f732745fd40f7993a319207acc9d181d03c664e8c1681d7327460940df993a306206ec24b0005024e049800281b7094400140d5993a0e22069cc9d047903461268002819f327463440c9993a31ba063cc9d18d502ee64e8bf28173327462e404f809e000a05bcc9d186d026604c8002812b025400140ad9986000a055c167000502a60b68002814b05c400140a1993a2cd2047cc9d1659022e20f800280b7016c00140898f66) (ReplayFast.packedGroup 6 0x9e01b80070002009c045866d005a053c00f8033121900b601b80070002009c05e808b0cda00ec01688dd0c0a007c311826902da10dc16e88948077000401380bd011619b401d86850d1a1a2447188e711c2180c00f853902da0b7c030403b806e001c00080270cda00cc31188e504da1a4c1348913122e14e444c403391ce09b43498269122a246429c889a80370004013808b0cda03b400d837d05b20b5416b80330076013c31187b9008a226a027c8990f6e0116031801c8077002c01b80010096022c33683b302fe0fec02f4033801600dc0038001004e012c045866d112a2434019826b003e05fc2d489068067242c311890c8037002c04580370002009c05e804b0cda006c4ea8b47169205b4276801f1219006e04580ed006e000401380bd009619b402a804f012a05cc0c281830066055c0b68079003e006c40240338016180c30289fd00a228a2013c00b017a012c0458655006601140138037003200ec02b81730852030c02c837d00ca01540044065806e000405e804b13aa2d240b68657169901660058299168e2c440948b3880af002c076805700b2013c02a89d5168e055c2778fb505aa0b5c59c8091093e03fa01dc00b0066006401b8001004e02f4025808b030602540ae8057009e01544ea8b47169213bc276827d167100660458cc51da600340c18094802702540098018804f002c019804b0cda000401b803b010a05cc0558013009e006402a864f1692009c32b8115169900ee00080330cda019419b803a80cb002c01b8001008a022c01980ed0caa02f4025866d010e00ec1be859902ae27f451489d500a3049c22d403b8016022c327864d07f6152c1434031806e02f4025808b012a05740aa8057009e01f415f401b801600ec00d803101850116019808b05b203b405e8603010e055a019c4330066011401985390caa0192022c6810cf614e4484403380661a04030804508f2225447588f304d214cc003839b1209011633d8681121100ce0308655111e236c0338045006600d4028806591c619e467a40518016022c46d8067009e02540288655017a012c336806d01ce072c46588dd02a619cc1fd80b102ea193c15782fb0352237a030c073001e01840318269011101863d88065112100ae02f808b005619840c681e70b2e137c04c405b833200540ad4043815609ba01ec00700c22d2c1098c46807700cc038801a806f00740408025002100be05e81d90906186c0a44009806601c40044011801e0004008402381a2029404c402182be00ba008c01100420e2c717843302a6316c0058fcb0b3a0fa401b802316be2d745a8854500b6010c0dc8173047e147479e8b12806f2db45ac8b6b0a8a016c02181b902e608fc28e8f3d1631008e008848718b6022c7e5801f02a60fa4717802109da00dc011803d16ae00ec58b403d8c6e13b4243838b0826161432b85450f52395201bcb6916aa010c0dc817d02c1008e03d801109da121c62d815307d210cc2ce8e2f00420e2c31b8023006e104c32b806f007a392201bcc5b035a02f45ab804700860564054814d055a3244584402389da3f2c005808b0c9e00dc4b38b5700ce06e429788c0802300840d680bd01162d4c02d8f01008e010c7188c5b02d205cc5ad80a901ba05345b18b65162a12342198e570c3606dc2418445063a2c8c00880e30e0a0ec2010cc5b0786008c05e808b0042279c5b2800b16be38bc7e58b6916da13b431b824f12ce111c3278b09010e3f7c1be80ed02ad00860058e2f0786008403a8b5d07da276c0458fcb003e2d8432b87a312d2023c15b808c811f123c2678b13015621fa046c4350e3a1d847a8830d08c208fc28f808c80eb38bc1e1838b01160fac24384331f9610d42ce801f0b0a01d45b5808f012e01ec3cf8b1909aa02ac3cd40978a8a066c24383eb081e0f0c011838b184a0ae438784011c16030411483971615023e20787a3056e0ae43b08401098e372203ac3c3075a01d47ba8b26804338bc1e18b5b16c6277c7ba8b231f9610d408c80210786008c3a987570e361c4c7a88e391c1611842228b0501fa11f2010c087017a022c13d8ff90a26038c10784fb032e00840ab403d84ce00f2046c0870116026472f8148810f016406e80ac8053052401481568103015400e407d80aa275203bc0430b2606e203ac01701462daa028c08b009e025a004c0510011011602280088037006c004407380e60022038c0f9001100c60188008806700cc0044035806a0022027c04f0011013605e804c80d302f4034406f87e23e12015c02b072101b6301808680c31324003405d8422001a02ac0a3001d0146027806e808b013c038401b809e01b2007c017035e0174028801719d23c040d0805b011605a402181b903be02f40b0846f057e006c15680d3001e10cc0b580471f96186c297831101e6348c02a401b802e10cc674805b011605a40d080bd008606e40ef8e5702e601740b0846f057e3c040b58051008e0184003839901c2011400d8fcb0c3614bc10080f31a46120c152805300aa0df4007405583d6015403182d700ce1ed202ece31002d014600b8e31002e016c04581690086108c06e80bd008e058478a81f501ca3fac38181a102d63c047e584690c3603cc69181a30c9e10cc02981b71f6a361c0b98183007e100c214403b80b605ca014c0d10131))) (q (ReplayFast.packedGroup 5 0x46a000c009041e33cc336819b0036002c0098035006e000400180048027002c3368009041e066c00d8087000602f404580131aea008c02980198c060b4c0ab4013801619b4004820f0336006c001853700a5002e00580870012083c67980bd0096022c33680ed0026006416a8001006e055c06a800713aa172c2e681650436128c0dd8a2e8033022c076866d0012083c0cd8d75059a01ac06a8c45065e0062009c66d0012083c0cd80130037016c015862f1e15004e004820f19e6021c006803f00260b6400ac00b01160254001804b006e05cc0c180c30851004e005808b012a03b405e804b030a11fc0ab40038012083c33680150ab2002c045866d00120054001804b00263f7c00d82b1020a027471782a5005d006e336808b0002006c0048013003e02f40438028803f19b430180270b620f9a009c00b011600540018001003600dc05e804b01da0cdc198837d0026061400c80cb012201a42e580271b7e06ea00cc00b0116012c05e847f0091004e005800102ba062c0ab80fd0c1228ac0618224800702ac0098002802b002c01b8001041e012c045864d0c9e0fec0c683510ada15a46888287036205cc73a818e801319b400c80090042005419a802c802b002400c866d011603b4081801f01fa000405e8015028e0df40c580cb012202a422680ad01d206e423884810c0601a200ac0090cda022c076801f01fa01fc67880370002012c06a805905b210a40c18047002a0252004c01f19e200dc0008009003219b47ef8021005a001600280528057022c015401f803219b40008037003a00ec00f802d0042014c0128004803f002c01d8037000e007400080190096022c336822d0006030c00f801b067e064c0828163086614e401c803304d21fb201cc193020a0074414803380aa019200fc00b0076000c00c822d000202f4045866d0072014c020801f006601dc082809d0106120201cc03700760064116801d0002022c3368603000a017c00f83fb0099001600580070096028c5a38b4909da00e429c800504d2019c4a2403b801600dc00c80bd0096022c33680ed007601141be8335063e08b402180c3006610a43018049810e0622019c0010c0a00ca022c00b00760064336808b01da040c01b8007003a012c06a81fd005a052c16c82d7015600840228429071e018c06181e30f861eec1fe8d79062a30fa022c00b006e012c204802501850086000808b00be007c1fd83fd004100ee04580ed0002006433683330306061c06a8047012a0b6400ac00d002a035a019c16d003d00b600585710092193a013c00b0b86172c324401b9ad60f8c04c401980360064013401b8036) (q (ReplayFast.packedGroup 2 0x160258037000e06c42cc805d06de311a000c0010012083c05e808b010e008c00286030032055c16e81c0800b19b4004820f0336006c00180530116008c0cd80010012083c3368005001a39d40f2819501aa3b94049832f006100163368009041e066c00d800119e6022c04a8015030a060c01f8e6303ca) (ReplayFast.packedGroup 1 0x74001801701463f2c01280008007003c0518ce91f960006008804b169e00240018001041e012c01b8005007a0fec2a585b10af1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21767 : (runProg 6 (evenMask 217) (s21767,get4 s21767 0) p21767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h80 h85 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s21767 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5099,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1069 85),Z6450,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1937 101),Z7245,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z272,Z5290,Z272,Z272⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6767,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z7685,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,Z3274⟩,⟨⟨(R u80 Z608 80),Z5486,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1503,Z6907,Z1503,Z1503⟩,Z2560,Z3595⟩,⟨⟨(R u80 Z804 80),(R Z5841 u112 112),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1646 80),Z7051,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2813,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5136,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z6514,Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z7348,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u8 Z359 8),Z5350,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1358,Z6820,Z1358,Z1358⟩,⟨(R u101 Z2322 101),Z7731,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3305⟩,⟨⟨Z677,Z5520,Z677,Z677⟩,⟨Z1530,Z6953,Z1530,Z1530⟩,(R Z2618 u52 52),Z3663⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5974,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1737,Z7093,Z1737,Z1737⟩,Z2863,(R Z4581 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5165 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1158,Z6720,Z1158,Z1158⟩,⟨(R u121 Z2106 121),Z7517,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3181⟩,⟨⟨Z499,(R Z5401 u112 112),Z499,Z499⟩,⟨(R u27 Z1396 27),Z6846,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2377 u112 112),Z3378⟩,⟨⟨Z706,Z5705,Z706,Z706⟩,⟨Z1550,Z6990,Z1550,Z1550⟩,(R u116 (R Z2699 u100 100) 116),Z3756⟩,⟨⟨Z931,Z6030,Z931,Z931⟩,⟨Z1817,Z7131,Z1817,Z1817⟩,(R u57 Z2929 57),(R Z5020 u100 100)⟩⟩,⟨⟨⟨Z141,Z5190,Z141,Z141⟩,⟨(R u8 Z1207 8),Z6743,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2170,Z7647,Z2170,Z2170⟩,Z3257⟩,⟨⟨(R u91 Z554 91),Z5460,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z6884,Z1447,Z1447⟩,Z2427,Z3447⟩,⟨⟨(R Z745 u16 16),(R Z5760 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1592 91),Z7026,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2776,Z3820⟩,⟨⟨Z989,Z6090,Z989,Z989⟩,⟨(R u101 Z1898 101),Z7171,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2951 57),(R Z5078 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5106,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6458,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1941 101),Z7282,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5310,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1324,Z6774,Z1324,Z1324⟩,⟨(R u37 Z2281 37),Z7692,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3278⟩,⟨⟨Z621,(R Z5491 u112 112),Z621,Z621⟩,⟨Z1510,Z6915,Z1510,Z1510⟩,Z2574,Z3613⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z5850 u112 112),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1654,Z7058,Z1654,Z1654⟩,Z2827,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5147,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1126 85),Z6548,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z2000 101),Z7359,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z434 65),Z5361,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1372 27),Z6827,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2339,Z7760,Z2339,Z2339⟩,(R Z3316 u112 112)⟩,⟨⟨Z681,(R Z5552 u112 112),Z681,Z681⟩,⟨Z1535,Z6971,Z1535,Z1535⟩,Z2646,Z3670⟩,⟨⟨Z898,Z5988,Z898,Z898⟩,⟨(R Z1762 u100 100),Z7112,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u104 Z2888 104),(R Z4669 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5172 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1182,Z6726,Z1182,Z1182⟩,⟨(R u108 Z2144 108),Z7554,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3205⟩,⟨⟨Z507,(R Z5424 u112 112),Z507,Z507⟩,⟨(R u27 Z1401 27),Z6853,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2381 u112 112),Z3388⟩,⟨⟨(R u80 Z710 80),(R Z5734 u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u27 Z1564 27),Z6996,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2734 101),Z3762⟩,⟨⟨Z935,Z6040,Z935,Z935⟩,⟨(R u37 Z1876 37),Z7136,(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u121 Z2934 121),Z5059⟩⟩,⟨⟨⟨Z165,(R Z5201 u112 112),Z165,Z165⟩,⟨(R u8 Z1218 8),Z6748,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2198 108),Z7654,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3262⟩,⟨⟨Z560,(R Z5464 u100 100),Z560,Z560⟩,⟨(R Z1473 u21 21),Z6890,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R Z2432 u112 112),Z3465⟩,⟨⟨(R u80 Z753 80),(R (R Z5773 u100 100) u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1621,Z7034,Z1621,Z1621⟩,Z2781,Z3829⟩,⟨⟨(R Z1014 u52 52),Z6098,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1905,Z7178,Z1905,Z1905⟩,(R u121 Z2973 121),Z5085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5112,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,Z6476,Z1106,Z1106⟩,⟨(R u37 Z1971 37),Z7334,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z326,(R Z5317 u100 100),Z326,Z326⟩,⟨Z1347,Z6794,Z1347,Z1347⟩,⟨(R u101 Z2304 101),Z7702,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3282⟩,⟨⟨Z660,Z5497,Z660,Z660⟩,⟨Z1516,Z6922,Z1516,Z1516⟩,(R u116 Z2581 116),Z3633⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z5870,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7066,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2834,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5155 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1131 85),Z6664,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u112 112),Z7502,(R (R u104 (R Z2061 u72 72) 104) u112 112),(R (R u104 (R Z2061 u72 72) 104) u112 112)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z5375 u100 100) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),Z6834,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z7790,Z2348,Z2348⟩,Z3337⟩,⟨⟨Z691,(R Z5616 u100 100),Z691,Z691⟩,⟨Z1539,Z6977,Z1539,Z1539⟩,(R u116 Z2682 116),Z3743⟩,⟨⟨Z914,Z6008,Z914,Z914⟩,⟨Z1787,Z7117,Z1787,Z1787⟩,(R u116 (R u104 Z2897 104) 116),Z4937⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5176 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1190 85),Z6731,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2155 108),Z7634,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3209⟩,⟨⟨Z511,Z5445,Z511,Z511⟩,⟨(R u91 Z1423 91),Z6872,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2388,Z3417⟩,⟨⟨Z715,Z5747,Z715,Z715⟩,⟨(R u27 Z1571 27),Z7003,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3786⟩,⟨⟨(R u27 Z954 27),Z6057,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1888 37),Z7143,(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u121 Z2939 121),(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z5215 u112 112),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1234,Z6754,Z1234,Z1234⟩,⟨Z2222,Z7659,Z2222,Z2222⟩,Z3266⟩,⟨⟨(R u80 Z592 80),(R Z5472 u100 100),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u85 Z1482 85),Z6896,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R (R (R Z2460 u16 16) u40 40) u44 44),Z3512⟩,⟨⟨(R u80 Z758 80),(R Z5788 u100 100),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1632 u16 16),Z7039,(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2794,Z3854⟩,⟨⟨(R u116 Z1025 116),Z6158,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1913 37),Z7228,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z2979 121),Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5131 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z6489,Z1110,Z1110⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7341,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5325,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1354,Z6803,Z1354,Z1354⟩,⟨(R u101 Z2313 101),Z7724,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3288⟩,⟨⟨(R Z669 u69 69),Z5507,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1525,Z6931,Z1525,Z1525⟩,Z2587,Z3641⟩,⟨⟨(R u65 Z859 65),Z5958,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,Z7086,Z1712,Z1712⟩,Z2856,Z4187⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5161,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z6714,Z1140,Z1140⟩,⟨Z2086,Z7509,Z2086,Z2086⟩,Z3173⟩,⟨⟨Z484,(R Z5390 u112 112),Z484,Z484⟩,⟨(R u91 Z1387 91),Z6839,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2353,Z3372⟩,⟨⟨(R u80 Z701 80),(R Z5671 u100 100),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1543,Z6982,Z1543,Z1543⟩,(R u116 Z2691 116),Z3749⟩,⟨⟨Z926,Z6020,Z926,Z926⟩,⟨(R Z1812 u100 100),Z7125,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u116 (R u104 Z2902 104) 116),Z4965⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5182,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z6737,Z1201,Z1201⟩,⟨(R u108 Z2159 108),Z7641,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3233⟩,⟨⟨(R u91 Z544 91),Z5452,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z6877,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2403,Z3441⟩,⟨⟨Z724,Z5751,Z724,Z724⟩,⟨(R u91 Z1585 91),Z7008,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2766,Z3814⟩,⟨⟨(R u91 Z971 91),Z6078,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),Z7164,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2947 57),Z5071⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5233,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1245,Z6761,Z1245,Z1245⟩,⟨(R u108 Z2265 108),Z7677,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3270⟩,⟨⟨(R u80 Z602 80),Z5478,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1496,Z6901,Z1496,Z1496⟩,Z2537,Z3575⟩,⟨⟨Z765,Z5805,Z765,Z765⟩,⟨(R u80 Z1640 80),Z7044,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2803,Z3861⟩,⟨⟨Z1032,Z6246,Z1032,Z1032⟩,⟨(R u104 (R u101 Z1933 101) 104),Z7235,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,Z2998,(R Z5095 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5100,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1070 85),Z6452,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1938 101),Z7247,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5296 u112 112),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6768,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),Z7686,(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,Z3275⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z5487,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1504,Z6911,Z1504,Z1504⟩,(R Z2563 u52 52),Z3602⟩,⟨⟨(R u80 Z806 80),(R Z5847 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1648 80),Z7054,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2815,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5137,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,Z6516,Z1115,Z1115⟩,⟨(R u101 Z1996 101),Z7350,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u8 Z365 8),Z5351,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u27 Z1363 27),Z6823,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2325,Z7732,Z2325,Z2325⟩,(R Z3311 u112 112)⟩,⟨⟨Z678,Z5530,Z678,Z678⟩,⟨Z1531,Z6954,Z1531,Z1531⟩,(R u116 Z2623 116),Z3665⟩,⟨⟨Z883,Z5976,Z883,Z883⟩,⟨(R Z1759 u100 100),Z7107,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2868,(R Z4585 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5169,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1175 85),Z6721,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2112,Z7519,Z2112,Z2112⟩,Z3194⟩,⟨⟨Z501,(R Z5402 u112 112),Z501,Z501⟩,⟨(R u27 Z1397 27),Z6847,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2378 u112 112),Z3380⟩,⟨⟨Z707,Z5707,Z707,Z707⟩,⟨Z1553,Z6991,Z1553,Z1553⟩,Z2700,Z3757⟩,⟨⟨Z932,Z6032,Z932,Z932⟩,⟨Z1822,Z7132,Z1822,Z1822⟩,(R u121 Z2930 121),(R Z5040 u112 112)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5191,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u8 Z1209 8),Z6745,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2193 u44 44),Z7649,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3258⟩,⟨⟨(R u91 Z555 91),Z5461,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1468 u21 21),Z6885,(R Z1468 u21 21),(R Z1468 u21 21)⟩,(R Z2429 u112 112),Z3449⟩,⟨⟨(R Z747 u16 16),(R Z5767 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1596 91),Z7028,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2777,Z3822⟩,⟨⟨Z1001,Z6092,Z1001,Z1001⟩,⟨(R u101 Z1899 101),Z7172,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2952 57),Z5079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5107,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6470,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1958,Z7286,Z1958,Z1958⟩,Z3052⟩,⟨⟨(R Z298 u69 69),Z5314,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1329,Z6776,Z1329,Z1329⟩,⟨(R u37 Z2284 37),Z7694,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3279⟩,⟨⟨Z640,(R Z5492 u112 112),Z640,Z640⟩,⟨Z1511,Z6916,Z1511,Z1511⟩,Z2577,Z3614⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R Z5851 u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7059,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2829,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5148 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1127 85),Z6552,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u112 112),Z7383,(R (R u104 (R Z2058 u100 100) 104) u112 112),(R (R u104 (R Z2058 u100 100) 104) u112 112)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z437 65),(R Z5366 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),Z6828,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z7762,Z2341,Z2341⟩,Z3317⟩,⟨⟨Z688,Z5557,Z688,Z688⟩,⟨Z1536,Z6972,Z1536,Z1536⟩,(R u116 Z2674 116),Z3697⟩,⟨⟨Z904,Z5990,Z904,Z904⟩,⟨Z1763,Z7113,Z1763,Z1763⟩,(R u116 (R u104 Z2891 104) 116),(R Z4671 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5173 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1186 85),Z6728,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2145 108),Z7560,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3206⟩,⟨⟨Z508,Z5432,Z508,Z508⟩,⟨(R u27 Z1403 27),Z6855,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2382,Z3390⟩,⟨⟨(R u80 Z711 80),(R Z5735 u112 112),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1565 27),Z6998,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3763⟩,⟨⟨Z936,Z6048,Z936,Z936⟩,⟨(R u37 Z1882 37),Z7139,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2935 121),Z5061⟩⟩,⟨⟨⟨Z175,Z5205,Z175,Z175⟩,⟨(R u8 Z1220 8),Z6750,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2201 108),Z7655,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3263⟩,⟨⟨Z565,(R (R Z5466 u100 100) u112 112),Z565,Z565⟩,⟨(R u85 Z1475 85),Z6891,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R Z2433 u112 112),Z3491⟩,⟨⟨(R u80 Z754 80),(R Z5778 u100 100),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1629 u16 16),Z7035,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2784,Z3830⟩,⟨⟨Z1018,Z6124,Z1018,Z1018⟩,⟨(R u37 Z1910 37),Z7182,(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u121 Z2976 121),Z5086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5113,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z6482,Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z7337,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z343,Z5319,Z343,Z343⟩,⟨Z1348,Z6796,Z1348,Z1348⟩,⟨(R u101 Z2307 101),Z7704,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3283⟩,⟨⟨(R Z665 u69 69),Z5504,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1517,Z6926,Z1517,Z1517⟩,(R u116 Z2582 116),Z3635⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z5872,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7083,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2839,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5156 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1133,Z6686,Z1133,Z1133⟩,⟨(R (R u104 (R (R Z2062 u72 72) u100 100) 104) u112 112),Z7503,(R (R u104 (R (R Z2062 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2062 u72 72) u100 100) 104) u112 112)⟩,Z3158⟩,⟨⟨Z455,(R Z5381 u100 100),Z455,Z455⟩,⟨(R u91 Z1381 91),Z6836,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2350,Z7836,Z2350,Z2350⟩,Z3339⟩,⟨⟨(R u80 Z698 80),(R (R Z5665 u100 100) u112 112),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1540,Z6979,Z1540,Z1540⟩,(R u116 Z2684 116),Z3745⟩,⟨⟨Z920,Z6010,Z920,Z920⟩,⟨Z1788,Z7118,Z1788,Z1788⟩,(R u116 Z2898 116),Z4941⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5177 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z6732,Z1193,Z1193⟩,⟨(R u108 Z2156 108),Z7637,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3210⟩,⟨⟨(R u27 Z518 27),(R Z5447 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z6873,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2389,Z3420⟩,⟨⟨Z716,Z5748,Z716,Z716⟩,⟨(R u27 Z1572 27),Z7004,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2753,Z3810⟩,⟨⟨(R u91 Z964 91),Z6059,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),Z7160,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2940 121),Z5067⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z5219,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1236,Z6755,Z1236,Z1236⟩,⟨(R u108 Z2252 108),Z7673,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3267⟩,⟨⟨Z593,(R Z5474 u112 112),Z593,Z593⟩,⟨Z1483,Z6898,Z1483,Z1483⟩,(R (R (R Z2461 u16 16) u40 40) u44 44),Z3568⟩,⟨⟨(R u80 Z759 80),(R Z5796 u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1634,Z7041,Z1634,Z1634⟩,Z2797,Z3858⟩,⟨⟨Z1029,Z6160,Z1029,Z1029⟩,⟨(R u37 Z1914 37),Z7229,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z2980 121),(R Z5092 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5132,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1111,Z6490,Z1111,Z1111⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7342,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R Z352 u69 69),Z5326,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1355,Z6804,Z1355,Z1355⟩,⟨(R u101 Z2316 101),Z7725,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3294⟩,⟨⟨(R Z670 u69 69),Z5508,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1526,Z6947,Z1526,Z1526⟩,Z2592,Z3642⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5960,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1726,Z7089,Z1726,Z1726⟩,Z2858,(R Z4213 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5162,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z6715,Z1141,Z1141⟩,⟨(R u121 Z2093 121),Z7510,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3174⟩,⟨⟨Z485,Z5394,Z485,Z485⟩,⟨(R u91 Z1388 91),Z6842,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2354,Z3373⟩,⟨⟨Z703,Z5685,Z703,Z703⟩,⟨Z1544,Z6986,Z1544,Z1544⟩,(R u116 (R Z2694 u100 100) 116),Z3750⟩,⟨⟨Z927,Z6022,Z927,Z927⟩,⟨(R Z1813 u100 100),Z7126,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u116 Z2903 116),(R Z4984 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5187,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,Z6738,Z1202,Z1202⟩,⟨Z2160,Z7642,Z2160,Z2160⟩,Z3234⟩,⟨⟨(R u91 Z546 91),(R Z5454 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),Z6881,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2406,Z3443⟩,⟨⟨Z735,Z5752,Z735,Z735⟩,⟨(R u91 Z1586 91),Z7022,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2771,Z3816⟩,⟨⟨(R u91 Z973 91),Z6080,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),Z7165,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2948 57),Z5072⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5256,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6762,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z7679,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,Z3271⟩,⟨⟨(R u80 Z603 80),Z5479,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1500,Z6903,Z1500,Z1500⟩,Z2541,Z3589⟩,⟨⟨Z768,(R Z5821 u112 112),Z768,Z768⟩,⟨(R u80 Z1642 80),Z7047,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2804,Z3862⟩,⟨⟨(R u116 Z1034 116),Z6248,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z7236,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u57 (R u27 Z3003 27) 57),Z5096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5101,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6454,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1939 101),Z7251,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5301,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6769,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z7687,Z2276,Z2276⟩,Z3276⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z5488 u112 112),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1507,Z6912,Z1507,Z1507⟩,(R u116 Z2570 116),Z3603⟩,⟨⟨(R u80 Z809 80),(R Z5848 u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1649 80),Z7056,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2819,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5141 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1122 85),Z6530,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1997 101),Z7352,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z406,(R Z5356 u112 112),Z406,Z406⟩,⟨(R u27 Z1365 27),Z6824,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2329,Z7738,Z2329,Z2329⟩,(R Z3313 u112 112)⟩,⟨⟨Z679,(R Z5532 u100 100),Z679,Z679⟩,⟨Z1533,Z6956,Z1533,Z1533⟩,(R u116 Z2626 116),Z3666⟩,⟨⟨Z888,Z5982,Z888,Z888⟩,⟨(R Z1760 u100 100),Z7108,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2874,Z4617⟩⟩,⟨⟨⟨Z87,Z5170,Z87,Z87⟩,⟨(R u85 Z1177 85),Z6722,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2117,Z7521,Z2117,Z2117⟩,Z3203⟩,⟨⟨Z504,Z5415,Z504,Z504⟩,⟨(R u27 Z1398 27),Z6850,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2379 u112 112),Z3382⟩,⟨⟨(R u80 Z708 80),(R (R Z5710 u100 100) u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u27 Z1554 27),Z6992,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2703 37),Z3758⟩,⟨⟨Z933,Z6036,Z933,Z933⟩,⟨(R u37 Z1874 37),Z7134,(R u37 Z1874 37),(R u37 Z1874 37)⟩,(R u121 Z2931 121),Z5057⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5192,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1213 8),Z6746,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2195 u44 44),Z7650,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3259⟩,⟨⟨(R u91 Z557 91),Z5462,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1469 u21 21),Z6887,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R Z2430 u112 112),Z3462⟩,⟨⟨(R u80 Z751 80),(R (R Z5771 u100 100) u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1597 91),Z7029,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2778,Z3823⟩,⟨⟨(R Z1011 u52 52),Z6094,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1901 101),Z7176,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2954 57),Z5080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5108 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6472,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z7332,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z300,Z5315,Z300,Z300⟩,⟨Z1344,Z6777,Z1344,Z1344⟩,⟨(R u37 Z2285 37),Z7696,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3280⟩,⟨⟨Z643,(R Z5493 u112 112),Z643,Z643⟩,⟨Z1514,Z6920,Z1514,Z1514⟩,(R u116 Z2579 116),Z3619⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z5852 u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7062,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2830,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5150 u100 100) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1129 85),Z6558,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u104 (R (R Z2059 u72 72) u100 100) 104) u112 112),Z7391,(R (R u104 (R (R Z2059 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2059 u72 72) u100 100) 104) u112 112)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z441 65),Z5371,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),Z6829,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z7766,Z2342,Z2342⟩,Z3321⟩,⟨⟨Z689,(R Z5570 u112 112),Z689,Z689⟩,⟨Z1537,Z6973,Z1537,Z1537⟩,(R u116 Z2678 116),Z3719⟩,⟨⟨Z906,Z5992,Z906,Z906⟩,⟨Z1765,Z7115,Z1765,Z1765⟩,(R u104 Z2893 104),Z4731⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5174 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1188 85),Z6729,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2147 108),Z7565,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3207⟩,⟨⟨Z509,Z5439,Z509,Z509⟩,⟨(R u91 Z1421 91),Z6869,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2383,Z3412⟩,⟨⟨(R u80 Z712 80),(R Z5736 u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1566 27),Z6999,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨⟨(R u27 Z941 27),Z6054,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1883 37),Z7140,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2937 121),Z5064⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5206,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1221 8),Z6752,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2203 108),Z7657,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3264⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5470 u100 100),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1476,Z6892,Z1476,Z1476⟩,Z2438,Z3495⟩,⟨⟨(R u80 Z755 80),(R Z5786 u100 100),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1630 u16 16),Z7036,(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2790,Z3840⟩,⟨⟨(R u116 Z1019 116),Z6130,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1911 37),Z7203,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u121 Z2977 121),Z5087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5114,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z6484,Z1108,Z1108⟩,⟨(R u37 Z1973 37),Z7338,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R Z5320 u112 112),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1350,Z6800,Z1350,Z1350⟩,⟨(R u101 Z2310 101),Z7718,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3284⟩,⟨⟨(R Z666 u69 69),Z5505,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1519,Z6927,Z1519,Z1519⟩,(R u116 Z2583 116),Z3637⟩,⟨⟨Z830,Z5954,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7084,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2840,Z3887⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5158 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1135,Z6688,Z1135,Z1135⟩,⟨(R (R u104 (R (R Z2063 u72 72) u100 100) 104) u112 112),Z7506,(R (R u104 (R (R Z2063 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2063 u72 72) u100 100) 104) u112 112)⟩,Z3166⟩,⟨⟨Z459,(R Z5383 u112 112),Z459,Z459⟩,⟨(R u91 Z1383 91),Z6837,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2351,Z7847,Z2351,Z2351⟩,Z3341⟩,⟨⟨(R u80 Z699 80),(R Z5669 u100 100),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1541,Z6980,Z1541,Z1541⟩,(R u116 Z2686 116),Z3746⟩,⟨⟨Z923,Z6012,Z923,Z923⟩,⟨Z1808,Z7122,Z1808,Z1808⟩,(R u104 Z2899 104),(R Z4956 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5180,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1194,Z6734,Z1194,Z1194⟩,⟨(R u108 Z2157 108),Z7638,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3211⟩,⟨⟨(R u27 Z531 27),Z5448,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),Z6875,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2392,Z3434⟩,⟨⟨Z717,Z5749,Z717,Z717⟩,⟨(R u91 Z1580 91),Z7006,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2758,Z3811⟩,⟨⟨(R u91 Z967 91),Z6064,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),Z7161,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2941 121),Z5069⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z5220,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1238,Z6758,Z1238,Z1238⟩,⟨(R u108 Z2253 108),Z7675,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3268⟩,⟨⟨(R u80 Z596 80),Z5475,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u85 Z1487 85),Z6899,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u57 Z2490 57),Z3570⟩,⟨⟨(R u80 Z760 80),(R Z5800 u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1635 80),Z7042,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2800,Z3859⟩,⟨⟨(R u116 Z1030 116),Z6186,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1915 37),Z7232,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u121 Z2981 121),Z5093⟩⟩⟩,⟨⟨⟨⟨Z35,Z5134,Z35,Z35⟩,⟨Z1112,Z6491,Z1112,Z1112⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7343,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u8 Z354 8),(R Z5333 u112 112),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1356,Z6818,Z1356,Z1356⟩,⟨(R u101 Z2317 101),Z7726,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3297⟩,⟨⟨Z671,Z5513,Z671,Z671⟩,⟨Z1527,Z6948,Z1527,Z1527⟩,Z2594,Z3644⟩,⟨⟨(R u65 Z866 65),Z5966,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1734,Z7090,Z1734,Z1734⟩,Z2859,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5163,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,Z6717,Z1147,Z1147⟩,⟨(R u121 Z2096 121),Z7511,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3178⟩,⟨⟨Z488,Z5395,Z488,Z488⟩,⟨(R u91 Z1391 91),Z6843,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2355,Z3375⟩,⟨⟨Z704,Z5696,Z704,Z704⟩,⟨Z1545,Z6987,Z1545,Z1545⟩,(R u116 (R Z2697 u100 100) 116),Z3752⟩,⟨⟨Z929,Z6024,Z929,Z929⟩,⟨(R Z1814 u100 100),Z7127,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u116 (R u104 Z2904 104) 116),(R Z5002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5188,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1204 8),Z6739,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2161,Z7643,Z2161,Z2161⟩,Z3245⟩,⟨⟨(R u91 Z548 91),(R Z5457 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z6882,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2408,Z3445⟩,⟨⟨Z737,(R (R Z5754 u100 100) u112 112),Z737,Z737⟩,⟨(R u91 Z1590 91),Z7024,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2774,Z3817⟩,⟨⟨(R u91 Z979 91),Z6082,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),Z7166,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2949 57),Z5073⟩⟩,⟨⟨⟨Z247,(R Z5275 u100 100),Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6763,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z7680,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,Z3272⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z5481 u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1501,Z6905,Z1501,Z1501⟩,Z2547,Z3591⟩,⟨⟨Z770,Z5826,Z770,Z770⟩,⟨(R u80 Z1644 80),Z7048,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2806,Z3863⟩,⟨⟨(R u116 Z1035 116),Z6256,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z7237,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u57 (R u27 Z3012 27) 57),Z5097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5103,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6456,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1940 101),Z7254,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5305,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1307,Z6773,Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z7691,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3277⟩,⟨⟨Z618,(R Z5490 u112 112),Z618,Z618⟩,⟨Z1509,Z6914,Z1509,Z1509⟩,(R u116 Z2571 116),Z3604⟩,⟨⟨(R u80 Z815 80),(R Z5849 u112 112),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1651 80),Z7057,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2824,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5145,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1124 85),Z6532,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1999 101),Z7356,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z411 1),Z5360,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1371 27),Z6826,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2333,Z7756,Z2333,Z2333⟩,(R Z3315 u112 112)⟩,⟨⟨Z680,(R Z5550 u100 100),Z680,Z680⟩,⟨Z1534,Z6958,Z1534,Z1534⟩,(R u116 Z2630 116),Z3668⟩,⟨⟨Z896,Z5984,Z896,Z896⟩,⟨(R Z1761 u100 100),Z7109,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2885 u40 40) u52 52),(R Z4667 u112 112)⟩⟩,⟨⟨⟨Z88,Z5171,Z88,Z88⟩,⟨(R u85 Z1178 85),Z6725,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2135,Z7528,Z2135,Z2135⟩,Z3204⟩,⟨⟨Z506,Z5417,Z506,Z506⟩,⟨(R u27 Z1399 27),Z6851,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2380,Z3384⟩,⟨⟨(R u80 Z709 80),(R Z5716 u100 100),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1558 27),Z6995,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2729 101),Z3760⟩,⟨⟨Z934,Z6038,Z934,Z934⟩,⟨(R u37 Z1875 37),Z7135,(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R u121 Z2933 121),Z5058⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5193,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1215 8),Z6747,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2197 108),Z7651,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3260⟩,⟨⟨(R u91 Z558 91),Z5463,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,Z6889,Z1470,Z1470⟩,(R Z2431 u112 112),Z3463⟩,⟨⟨(R u80 Z752 80),(R (R Z5772 u100 100) u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1598 91),Z7030,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2779,Z3824⟩,⟨⟨(R Z1013 u52 52),Z6096,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7177,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2955 57),(R Z5081 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5109,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z6474,Z1095,Z1095⟩,⟨(R u37 Z1970 37),Z7333,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u8 Z308 8),Z5316,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1345,Z6778,Z1345,Z1345⟩,⟨(R u37 Z2291 37),Z7700,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3281⟩,⟨⟨Z647,Z5496,Z647,Z647⟩,⟨Z1515,Z6921,Z1515,Z1515⟩,(R u116 Z2580 116),Z3632⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z5869,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7065,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2831,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5154 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1130 85),Z6560,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 (R (R Z2060 u72 72) u100 100) 104),Z7501,(R u104 (R (R Z2060 u72 72) u100 100) 104),(R u104 (R (R Z2060 u72 72) u100 100) 104)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z443 65),Z5372,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),Z6833,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z7768,Z2345,Z2345⟩,Z3327⟩,⟨⟨Z690,(R (R Z5610 u100 100) u112 112),Z690,Z690⟩,⟨Z1538,Z6976,Z1538,Z1538⟩,(R u116 Z2680 116),Z3742⟩,⟨⟨Z909,Z6006,Z909,Z909⟩,⟨Z1773,Z7116,Z1773,Z1773⟩,(R u104 Z2895 104),Z4906⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5175 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1189 85),Z6730,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2154 108),Z7633,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3208⟩,⟨⟨Z510,(R Z5444 u100 100),Z510,Z510⟩,⟨(R u91 Z1422 91),Z6871,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2386,Z3415⟩,⟨⟨(R u80 Z713 80),(R Z5737 u112 112),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1570 27),Z7000,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3784⟩,⟨⟨(R u27 Z945 27),Z6056,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z7142,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2938 121),Z5065⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5214,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1232,Z6753,Z1232,Z1232⟩,⟨(R u108 Z2205 108),Z7658,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3265⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5471 u100 100),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u85 Z1481 85),Z6895,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R Z2458 u16 16) u44 44),Z3496⟩,⟨⟨(R u80 Z757 80),(R Z5787 u100 100),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1631 u16 16),Z7037,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2792,Z3841⟩,⟨⟨Z1021,Z6132,Z1021,Z1021⟩,⟨(R u37 Z1912 37),Z7227,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u121 Z2978 121),Z5088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5129,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,Z6486,Z1109,Z1109⟩,⟨(R u37 Z1974 37),Z7340,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u116 (R u108 Z3095 108) 116)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5324,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1353,Z6801,Z1353,Z1353⟩,⟨(R u101 Z2311 101),Z7722,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3285⟩,⟨⟨(R Z668 u69 69),Z5506,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1524,Z6930,Z1524,Z1524⟩,Z2585,Z3639⟩,⟨⟨(R u1 Z833 1),Z5956,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7085,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2841,Z4173⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5159,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,Z6713,Z1138,Z1138⟩,⟨(R u57 Z2067 57),Z7507,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3172⟩,⟨⟨Z481,Z5388,Z481,Z481⟩,⟨(R u91 Z1384 91),Z6838,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2352,Z7848,Z2352,Z2352⟩,Z3351⟩,⟨⟨(R u80 Z700 80),(R Z5670 u100 100),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1542,Z6981,Z1542,Z1542⟩,(R u116 Z2688 116),Z3747⟩,⟨⟨Z924,Z6018,Z924,Z924⟩,⟨Z1811,Z7123,Z1811,Z1811⟩,(R u104 Z2901 104),Z4964⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5181,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,Z6736,Z1199,Z1199⟩,⟨(R u108 Z2158 108),Z7640,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3219⟩,⟨⟨(R u91 Z541 91),Z5451,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),Z6876,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2401,Z3437⟩,⟨⟨Z722,Z5750,Z722,Z722⟩,⟨(R u91 Z1584 91),Z7007,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2764,Z3813⟩,⟨⟨(R u91 Z970 91),Z6068,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1891 101),Z7162,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2945 121),Z5070⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5221,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1242,Z6759,Z1242,Z1242⟩,⟨(R u108 Z2259 108),Z7676,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3269⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z5477,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u85 Z1493 85),Z6900,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u121 Z2516 121),Z3572⟩,⟨⟨Z761,(R Z5801 u112 112),Z761,Z761⟩,⟨Z1636,Z7043,Z1636,Z1636⟩,Z2802,Z3860⟩,⟨⟨(R u116 Z1031 116),Z6188,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z7233,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R u121 Z2982 121),Z5094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5135,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,Z6492,Z1113,Z1113⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7347,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u8 Z356 8),(R Z5345 u112 112),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1357,Z6819,Z1357,Z1357⟩,⟨(R u101 Z2320 101),Z7730,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3299⟩,⟨⟨Z676,(R Z5514 u112 112),Z676,Z676⟩,⟨Z1528,Z6949,Z1528,Z1528⟩,(R Z2616 u52 52),Z3661⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5968,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1735,Z7092,Z1735,Z1735⟩,Z2861,(R (R Z4561 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5164,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z6719,Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z7512,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3180⟩,⟨⟨Z497,(R Z5400 u112 112),Z497,Z497⟩,⟨(R u91 Z1393 91),Z6845,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2376 u112 112),Z3376⟩,⟨⟨Z705,Z5700,Z705,Z705⟩,⟨Z1546,Z6989,Z1546,Z1546⟩,(R u116 (R Z2698 u100 100) 116),Z3754⟩,⟨⟨Z930,Z6026,Z930,Z930⟩,⟨(R Z1815 u100 100),Z7128,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2924 57),(R (R Z5014 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5189,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,Z6742,Z1206,Z1206⟩,⟨Z2168,Z7646,Z2168,Z2168⟩,Z3247⟩,⟨⟨(R u91 Z550 91),Z5458,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),Z6883,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2424,Z3446⟩,⟨⟨Z739,(R Z5759 u100 100),Z739,Z739⟩,⟨(R u91 Z1591 91),Z7025,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2775,Z3818⟩,⟨⟨(R u91 Z980 91),Z6084,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z7170,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2950 57),Z5076⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z5276 u100 100),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6765,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7681,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3273⟩,⟨⟨(R u108 Z606 108),Z5485,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1502,Z6906,Z1502,Z1502⟩,Z2558,Z3593⟩,⟨⟨Z776,Z5835,Z776,Z776⟩,⟨Z1645,Z7050,Z1645,Z1645⟩,Z2811,Z3864⟩,⟨⟨Z1036,Z6354,Z1036,Z1036⟩,⟨(R u101 Z1936 101),Z7242,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 (R u27 Z3014 27) 57),Z5098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21767 ok21767)
