import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s29742 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 8191327260602071187536) (lf 90119)) (node (lf 125356406513826) (lf 9297969747952281223198) (lf 125356406513826) (lf 125356406513826)) (node (lf 1613893) (lf 1135026961187029056) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 1022438074309378108) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 81605370723245044590043142) (lf 3277089) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 6936768500368374268044) (lf 8043591158634331406380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 9298185947122674466894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 57731273252903) (lf 6493974567954688507918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5972893717) (lf 3359055) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 927837188266770478) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132995510293) (lf 1022407284762116108) (lf 51132995510293) (lf 51132995510293)) (node (lf 1957999) (lf 8117504223624242528278) (lf 1957999) (lf 1957999))) (node (node (lf 52228882915351) (lf 3506557) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860085) (lf 1116994970222854202) (lf 68723570860085) (lf 68723570860085)) (node (lf 52233044189267) (lf 1022425977399590938) (lf 52233044189267) (lf 52233044189267)) (node (lf 16980549813) (lf 7674728330355460833316) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 106501) (lf 3162371) (lf 106501) (lf 106501)) (node (lf 126455515504802) (lf 1134993975837982750) (lf 126455515504802) (lf 126455515504802)) (node (lf 1630279) (lf 1144052852273938496) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 1044959921273897028) (lf 778333) (lf 778333))) (node (node (lf 3288604689) (lf 3457325) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155307) (lf 1135001672419377196) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 9371972926716181774420) (lf 44535523106831) (lf 44535523106831)) (node (lf 13282196226605860044840) (lf 8117414147233648443406) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 12550627467) (lf 3178841) (lf 12550627467) (lf 12550627467)) (node (lf 12416606359) (lf 9298276001523035996206) (lf 12416606359) (lf 12416606359)) (node (lf 134705007206549) (lf 1022401787338113038) (lf 134705007206549) (lf 134705007206549)) (node (lf 16040714415) (lf 7674674281662374150170) (lf 16040714415) (lf 16040714415))) (node (node (lf 105014166282391) (lf 112155286831109) (lf 105014166282391) (lf 105014166282391)) (node (lf 1135011022429913260) (lf 9371909862027747311674) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224371956933029675162) (lf 1022435873407041568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 7674674293757002055728) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1138699) (lf 3195149) (lf 1138699) (lf 1138699)) (node (lf 3959775243) (lf 963857189192777758) (lf 3959775243) (lf 3959775243)) (node (lf 1908935) (lf 9371909871923351961676) (lf 1908935) (lf 1908935)) (node (lf 729121) (lf 1022439175968505948) (lf 729121) (lf 729121))) (node (node (lf 12013756563) (lf 3211577) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 9298140892434703007788) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297806) (lf 8486529214475047567450) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 109412288176133264657432618) (lf 6936768486617095995412) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12684845197) (lf 3359079) (lf 12684845197) (lf 12684845197)) (node (lf 1107989973884518550) (lf 1144013269854847028) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 65427317907479) (lf 1022407285298987028) (lf 65427317907479) (lf 65427317907479)) (node (lf 679987) (lf 8117360113933724549152) (lf 679987) (lf 679987))) (node (node (lf 8191075032088930599054) (lf 1035944469373550597) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866543) (lf 981896874993221696) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103053766869) (lf 1022420480646676518) (lf 139103053766869) (lf 139103053766869)) (node (lf 1121531563521933528) (lf 7674737344151785357360) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7453250302387237781643) (lf 3227927) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 9298275992726942973982) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 1135019264605814860) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076773038304280644) (lf 8117450174931155845132) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 47830836371475) (lf 3178821) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170899) (lf 9297996778346138517550) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 9372081021903331885156) (lf 6107586627) (lf 6107586627)) (node (lf 8389533805) (lf 7674566193072293806102) (lf 8389533805) (lf 8389533805))) (node (node (lf 990895282853200012) (lf 3457393) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 94905178124558541550600218) (lf 9298140896832749518900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 1022413882503069718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 8560226086891635212320) (lf 2007157) (lf 2007157))) (node (node (lf 12013838499) (lf 6420241643651337650206) (lf 12013838499) (lf 12013838499)) (node (lf 4362575929) (lf 981901273039798336) (lf 4362575929) (lf 4362575929)) (node (lf 8523604055) (lf 1022438073504071728) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054703836) (lf 8560226100085774745656) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 286731) (lf 1040497) (lf 8191345279398627213400) (lf 286731)) (node (lf 56627600613411) (lf 9150422816960100646942) (lf 56627600613411) (lf 56627600613411)) (node (lf 11953868503918561476612) (lf 1117018059967332416) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140202699612319) (lf 1044959920737026108) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 95668115988618) (lf 3178789) (lf 95668115988618) (lf 95668115988618)) (node (lf 8707709974640019669132) (lf 7822257251347178405932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 9372081009808703979598) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266394310) (lf 8191075022739054264334) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269787) (lf 3490127) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 963865985285799982) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 846753702403866636) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584210991) (lf 8560289131788860375062) (lf 7584210991) (lf 7584210991))) (node (node (lf 34636696838159) (lf 3473791) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723839311917) (lf 918836586081779770) (lf 68723839311917) (lf 68723839311917)) (node (lf 50033349713947) (lf 1044959918455324698) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023543) (lf 8191345250811324891172) (lf 2023543) (lf 2023543)))) (node (node (node (lf 122887) (lf 3326211) (lf 122887) (lf 122887)) (node (lf 7046766631) (lf 918821192918990878) (lf 7046766631) (lf 7046766631)) (node (lf 12027736550504384708614) (lf 927853680941187148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6376071201) (lf 1022439174492110918) (lf 6376071201) (lf 6376071201))) (node (node (lf 1543675923) (lf 3457327) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221927) (lf 918828889500385324) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 1117009263874408532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712016103) (lf 8117504219226196017166) (lf 16712016103) (lf 16712016103))) (node (node (lf 120407194820755) (lf 3440987) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416508055) (lf 9297996781644673400884) (lf 12416508055) (lf 12416508055)) (node (lf 9003002018649834406036) (lf 1022418280012775438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584161841) (lf 8560226083593100328986) (lf 7584161841) (lf 7584161841))) (node (node (lf 122608365609119) (lf 119852807749637) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823350956091) (lf 8486529196882861523002) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 1022413883442593828) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 7010609521500759752752) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1812062219) (lf 3162383) (lf 1812062219) (lf 1812062219)) (node (lf 11611234443) (lf 981871587702292510) (lf 11611234443) (lf 11611234443)) (node (lf 1777873) (lf 9150566957436944203852) (lf 1777873) (lf 1777873)) (node (lf 827491) (lf 8117234002149041668108) (lf 827491) (lf 827491))) (node (node (lf 46732801122323) (lf 3326265) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879694508) (lf 1135001672419770412) (lf 11879694508) (lf 11879694508)) (node (lf 5436465229) (lf 1117012562409291866) (lf 5436465229) (lf 5436465229)) (node (lf 1941675) (lf 7674692292762348781588) (lf 1941675) (lf 1941675))) (node (node (lf 12684894357) (lf 3211625) (lf 12684894357) (lf 12684894357)) (node (lf 11511056563710483300376) (lf 9298077846437966217268) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038389123694614) (lf 1022420479438716948) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 7674674284960909033504) (lf 2007267) (lf 2007267))) (node (node (lf 2214846489) (lf 1035953265466703877) (lf 2214846489) (lf 2214846489)) (node (lf 17114325151) (lf 1117004865827602496) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 1022431475763118118) (lf 16980353243) (lf 16980353243)) (node (lf 1024123) (lf 8191291214212866113584) (lf 1024123) (lf 1024123)))) (node (node (node (lf 81000834017446539126980612) (lf 3162395) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 7527055302971760164908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 9372081008709192351820) (lf 13893198019) (lf 13893198019)) (node (lf 107598678076771388835266596) (lf 8560226075896518934540) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10256777031044749778950) (lf 3293509) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12550824099) (lf 954858784151830574) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 9298276032309361573990) (lf 14295916739) (lf 14295916739)) (node (lf 7315693645) (lf 8560009908611962896406) (lf 7315693645) (lf 7315693645))) (node (node (lf 18144022454295) (lf 3424627) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559963) (lf 9298194940028278063156) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973401685) (lf 1022431474689376278) (lf 5973401685) (lf 5973401685)) (node (lf 8389566565) (lf 8560280130087163756576) (lf 8389566565) (lf 8389566565))) (node (node (lf 55528894275619) (lf 9297933719155262193694) (lf 55528894275619) (lf 55528894275619)) (node (lf 35737953509409) (lf 1135023662652096576) (lf 35737953509409) (lf 35737953509409)) (node (lf 8523603999) (lf 1022420481854636088) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 8191291220809935880252) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389599297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 927828389891932190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565911115702276) (lf 1117019159478976576) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 140202699514015) (lf 1044959920871243838) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 927837191354310794) (lf 3162407) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 26941189316623) (lf 927836086473326636) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 981901274516242516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 6936768483318561112078) (lf 1908841) (lf 1908841))) (node (node (lf 10404224882845061103626) (lf 3424597) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 134702591025301) (lf 9298140893534214635566) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330785989) (lf 1022425976460066828) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523735119) (lf 8117288053041151606810) (lf 8523735119) (lf 8523735119))) (node (node (lf 86441664369572614550798350) (lf 1035922479140667397) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100906021045) (lf 927843785336537146) (lf 139100906021045) (lf 139100906021045)) (node (lf 104576584816600607743361050) (lf 1022418281220735008) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523800663) (lf 8117360117232259432486) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 139271) (lf 3178761) (lf 139271) (lf 139271)) (node (lf 3825606697) (lf 8486430102297896402974) (lf 3825606697) (lf 3825606697)) (node (lf 15503909063) (lf 8043735291414593568844) (lf 15503909063) (lf 15503909063)) (node (lf 6241853521) (lf 990906273875329104) (lf 6241853521) (lf 6241853521))) (node (node (lf 5570256915) (lf 3309873) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959783715651726) (lf 927836088755142700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 9372081013107238862932) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007725) (lf 8560289127390813863950) (lf 1007725) (lf 1007725))) (node (node (lf 8043618172539877081226) (lf 3318163) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12013854871) (lf 954862082686713908) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 1022424877082640398) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 7674584212968361459744) (lf 958563) (lf 958563))) (node (node (lf 105014032031887) (lf 7516717063) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 1116994970223247418) (lf 34638576082975) (lf 34638576082975)) (node (lf 51133398294605) (lf 1022421580024102948) (lf 51133398294605) (lf 51133398294605)) (node (lf 8120901689) (lf 7969840213335401267248) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 10403029131) (lf 3293455) (lf 10403029131) (lf 10403029131)) (node (lf 12550758563) (lf 9150611968144450551838) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 1026932872743518284) (lf 5302231115) (lf 5302231115)) (node (lf 1876195) (lf 7674566187574735667212) (lf 1876195) (lf 1876195))) (node (node (lf 83418980840614172431630340) (lf 3473723) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 7600869301964008489006) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 1035953266137808996) (lf 7583965261) (lf 7583965261)) (node (lf 1859787) (lf 8117540251321749930004) (lf 1859787) (lf 1859787))) (node (node (lf 14832607393) (lf 3359083) (lf 14832607393) (lf 14832607393)) (node (lf 16711622837) (lf 9298086853637220974644) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 1022431474555158548) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 8191201133424225517600) (lf 2023635) (lf 2023635))) (node (node (lf 4362346521) (lf 1144040757645852677) (lf 4362346521) (lf 4362346521)) (node (lf 35738356228145) (lf 963883575726948416) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353229) (lf 846773493613166640) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 8560289146082511536176) (lf 2072827) (lf 2072827)))) (node (node (node (lf 112711552835723) (lf 3408159) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511141) (lf 783720900679024684) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504331) (lf 8412679181188222074958) (lf 14698504331) (lf 14698504331)) (node (lf 9003074085041039229092) (lf 7674521152677973508110) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14429708439) (lf 3227975) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286629) (lf 95665028333614) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1144052852273938544) (lf 14430134419) (lf 14430134419)) (node (lf 7315497005) (lf 7674638250666331865110) (lf 7315497005) (lf 7315497005))) (node (node (lf 18144022421519) (lf 3252619) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150619963546) (lf 918836583665762362) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 1044959918186889238) (lf 8120901717) (lf 8120901717)) (node (lf 7852564533) (lf 7674638258362913259556) (lf 7852564533) (lf 7852564533))) (node (node (lf 88255274378863047984037892) (lf 783713204097630238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96716463925156082222497824) (lf 117655261069376) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 69825364451407) (lf 882808887701962812) (lf 69825364451407) (lf 69825364451407)) (node (lf 69826975227999) (lf 7674728344649111994430) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1335443) (lf 991345) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 1026907583170478110) (lf 11745419427) (lf 11745419427)) (node (lf 14295867589) (lf 138546787516480) (lf 14295867589) (lf 14295867589)) (node (lf 1144036915530023070) (lf 1022435875822960708) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 5435957263) (lf 3309863) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 1026915279751872556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 8486529211176512684116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642343) (lf 8191147080333092323342) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12550660251) (lf 3408215) (lf 12550660251) (lf 12550660251)) (node (lf 9002839869819446395028) (lf 9298194936729743179822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237781) (lf 1022439170599796748) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040911055) (lf 7674638252865355120666) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521357615247) (lf 98960341893125) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685058221) (lf 954865383100809274) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 1022424878290599968) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 8117504232420335550502) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 204817) (lf 3293449) (lf 204817) (lf 204817)) (node (lf 3154485291) (lf 954849989938020382) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575865442498) (lf 9150539935839179931724) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6241787937) (lf 1044959922079203408) (lf 6241787937) (lf 6241787937))) (node (node (lf 14161191059) (lf 3473717) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 963864885774172204) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606491791) (lf 9150611998930776129622) (lf 131406606491791) (lf 131406606491791)) (node (lf 909355) (lf 6493974571253223391252) (lf 909355) (lf 909355))) (node (node (lf 14832378011) (lf 3424613) (lf 14832378011) (lf 14832378011)) (node (lf 16577257623) (lf 1035926877187342388) (lf 16577257623) (lf 16577257623)) (node (lf 52232775720983) (lf 1022435872199081998) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 7010555469509138186272) (lf 974931) (lf 974931))) (node (node (lf 122606218043535) (lf 139646432968711) (lf 122606218043535) (lf 122606218043535)) (node (lf 11732417495893935505438) (lf 9372080998813587701818) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8389369941) (lf 1022438072698765348) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238745) (lf 7674701315354766327856) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11476787339) (lf 3293461) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350181) (lf 9371981904228622581790) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214723) (lf 1035940071998275660) (lf 5302214723) (lf 5302214723)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069))) (node (node (lf 14295670933) (lf 3350935) (lf 14295670933) (lf 14295670933)) (node (lf 3959840787) (lf 810743597954924590) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 1135032458745348196) (lf 5839167571) (lf 5839167571)) (node (lf 1663147) (lf 8117261029244364079126) (lf 1663147) (lf 1663147))) (node (node (lf 14832607373) (lf 3506539) (lf 14832607373) (lf 14832607373)) (node (lf 33539064422427) (lf 9371900851529957670964) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976533143) (lf 1044959918052671508) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 7674737335355692335136) (lf 1859795) (lf 1859795))) (node (node (lf 2617548835) (lf 138546787516423) (lf 2617548835) (lf 2617548835)) (node (lf 4362592305) (lf 1117005965339246656) (lf 4362592305) (lf 4362592305)) (node (lf 6376087631) (lf 1022424879364341808) (lf 6376087631) (lf 6376087631)) (node (lf 2072701) (lf 8560145035292481929272) (lf 2072701) (lf 2072701)))) (node (node (node (lf 25840603750411) (lf 3522847) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812916909) (lf 6862999537914772619308) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140421) (lf 981897975981359182) (lf 51132727140421) (lf 51132727140421)) (node (lf 61029942616135) (lf 5903651735997144842254) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3825410071) (lf 3375437) (lf 3825410071) (lf 3825410071)) (node (lf 93089501971846011145191444) (lf 7600977388355065577518) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1022398488668962828) (lf 1744981) (lf 1744981)) (node (lf 16980484301) (lf 8117414151631694954518) (lf 16980484301) (lf 16980484301))) (node (node (lf 52229017165839) (lf 3375485) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026805) (lf 981886979388473402) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711885015) (lf 846761398985261082) (lf 16711885015) (lf 16711885015)) (node (lf 16712114389) (lf 8117396144929766834212) (lf 16712114389) (lf 16712114389))) (node (node (lf 125906229436579) (lf 810734798640676894) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 1026940568519524416) (lf 14161584323) (lf 14161584323)) (node (lf 52232641437727) (lf 936852083230507068) (lf 52232641437727) (lf 52232641437727)) (node (lf 140203773386943) (lf 8191327254005001420868) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 155655) (lf 1040509) (lf 8191345275000580702288) (lf 155655)) (node (lf 1026919682631049378) (lf 9371756724247253647390) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55530505150531) (lf 1144034160575987776) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245099679) (lf 999902478013808700) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 96217938911371) (lf 3359011) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 810742498443296812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 1117005965339525198) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108203214782563847118798918) (lf 7674566188674247294990) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3825475609) (lf 3408207) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447603) (lf 9298086850338686091310) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974726248130400632900) (lf 1022408384273760268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211047) (lf 8191291199919214952470) (lf 7584211047) (lf 7584211047))) (node (node (lf 34636696870927) (lf 3359103) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 1135009369000771642) (lf 68723570860077) (lf 68723570860077)) (node (lf 52233044189211) (lf 1022431474957811738) (lf 52233044189211) (lf 52233044189211)) (node (lf 16443547861) (lf 8117459195324550135844) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 1144001175226941470) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 7896134317226884448332) (lf 56630687948871) (lf 56630687948871)) (node (lf 6376103969) (lf 1022431477910601798) (lf 6376103969) (lf 6376103969))) (node (node (lf 5436088337) (lf 3522861) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510351) (lf 1144008871808335916) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784527) (lf 1035944470044786772) (lf 52232238784527) (lf 52232238784527)) (node (lf 13282196226605860028456) (lf 7305766415188206534670) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 14698111115) (lf 3211609) (lf 14698111115) (lf 14698111115)) (node (lf 12819308711) (lf 837768491032854580) (lf 12819308711) (lf 12819308711)) (node (lf 134704470204565) (lf 1022407284896333838) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913489) (lf 7969930273233320935450) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 122606352326807) (lf 113254932676613) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564735) (lf 981886980865081402) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1022438072430329888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 8117396151526836600880) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1006739467) (lf 3244301) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 9150548917749667250206) (lf 11745468587) (lf 11745468587)) (node (lf 1712325) (lf 8412697194487219961932) (lf 1712325) (lf 1712325)) (node (lf 663585) (lf 1044959922884509788) (lf 663585) (lf 663585))) (node (node (lf 14161240211) (lf 3227961) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491159056) (lf 9371927868729675431980) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8781650092566125265038) (lf 1026940569324912730) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958125) (lf 7674638249566820237332) (lf 1958125) (lf 1958125))) (node (node (lf 14832328845) (lf 3408231) (lf 14832328845) (lf 14832328845)) (node (lf 1515577) (lf 7600977391653600460852) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 1022408384810631188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 8191147090228696973344) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8191210140627843104918) (lf 1144030862041055237) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866527) (lf 1026932871938015296) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853205) (lf 1022421580158320678) (lf 14832853205) (lf 14832853205)) (node (lf 1121531563521933496) (lf 8117459201921619902512) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1155085) (lf 3277079) (lf 1155085) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 9372062969021915398174) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980291) (lf 1144026463994773580) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280612) (lf 8191237151226128269324) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10256524826167014998022) (lf 3195205) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532083) (lf 9371783754641110941742) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 1117019159479058534) (lf 6107586579) (lf 6107586579)) (node (lf 7584194637) (lf 7969714098252183502870) (lf 7584194637) (lf 7584194637))) (node (node (lf 990895282450497676) (lf 3482023) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 94905178115550791936065562) (lf 1026919678603984948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061472918) (lf 846759199962005526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131109) (lf 8117540257918819696672) (lf 8121131109) (lf 8121131109))) (node (node (lf 8338730055520019054755) (lf 6862963501421172195358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738221944865) (lf 1026937269984591936) (lf 35738221944865) (lf 35738221944865)) (node (lf 6376054815) (lf 1022439173015715888) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054703804) (lf 8560289150480558047288) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 548875) (lf 1040449) (lf 8560289170271767347292) (lf 548875)) (node (lf 56628003282983) (lf 9297996769550045495326) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940561512599404548) (lf 1135032458745249856) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202699579599) (lf 1022424880303865918) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 113260302033034) (lf 3195173) (lf 113260302033034) (lf 113260302033034)) (node (lf 8707709976289488437388) (lf 837764096207568940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 963886876006727764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266394278) (lf 8560009904213916385294) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 50031738740763) (lf 3539279) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447589) (lf 9298122879135705120814) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 1022420478901846028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523735143) (lf 6493974574551758274586) (lf 8523735143) (lf 8523735143))) (node (node (lf 52228882882575) (lf 3506559) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570810925) (lf 9298077849736501100602) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825608357357961290) (lf 1022407286104293408) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817079) (lf 6789194543922755797030) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 9298077834343338311710) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504854511622) (lf 9150512914241415659596) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 778321) (lf 1044959921408114758) (lf 778321) (lf 778321))) (node (node (lf 1812111379) (lf 3506479) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 9298077842039919706156) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929432590) (lf 1135023662652325972) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712016101) (lf 8191291195521168441358) (lf 16712016101) (lf 16712016101))) (node (node (lf 102815008776331) (lf 3473755) (lf 102815008776331) (lf 102815008776331)) (node (lf 16577405095) (lf 9371783757939645825076) (lf 16577405095) (lf 16577405095)) (node (lf 9002984002601856041108) (lf 846754801915494414) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129454063665) (lf 8560289133987883630618) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87421577519247) (lf 125351036977157) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356146207) (lf 1026922977138868282) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241869909) (lf 1022418281489170468) (lf 6241869909) (lf 6241869909)) (node (lf 66528440295481) (lf 7231970450385677025328) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 5033385995) (lf 3211535) (lf 5033385995) (lf 5033385995)) (node (lf 11745452195) (lf 9298140884738121613342) (lf 11745452195) (lf 11745452195)) (node (lf 1908945) (lf 9298140910026889052236) (lf 1908945) (lf 1908945)) (node (lf 843875) (lf 5903651734897633214476) (lf 843875) (lf 843875))) (node (node (lf 46732801155093) (lf 3359035) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879694508) (lf 1144008871808729132) (lf 11879694508) (lf 11879694508)) (node (lf 62127843434573) (lf 1135026961187209306) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958115) (lf 8117450179329202356244) (lf 1958115) (lf 1958115))) (node (node (lf 14832378005) (lf 3260777) (lf 14832378005) (lf 14832378005)) (node (lf 11511308765289616048152) (lf 9371864822732938641460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110882003) (lf 882786897469407252) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 7231970441589584003104) (lf 2007251) (lf 2007251))) (node (node (lf 35736342749201) (lf 126451354222597) (lf 35736342749201) (lf 35736342749201)) (node (lf 140200551768223) (lf 1135019264605519936) (lf 140200551768223) (lf 140200551768223)) (node (lf 139103053717709) (lf 1022438072832983078) (lf 139103053717709) (lf 139103053717709)) (node (lf 1040507) (lf 8560226095687728234544) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9887797121270329483268) (lf 3244315) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 7822203208151649861676) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 954876378217087054) (lf 14698537163) (lf 14698537163)) (node (lf 130307766132901) (lf 8191345237617185357836) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10671546515) (lf 3342661) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 963865983540789294) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 9372081023002843512934) (lf 14295916691) (lf 14295916691)) (node (lf 7315693613) (lf 8117306065240637866006) (lf 7315693613) (lf 7315693613))) (node (node (lf 18144022454287) (lf 3473779) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911276699) (lf 1116991671688364084) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 1022435872735952918) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566549) (lf 8560289137286418513952) (lf 8389566549) (lf 8389566549))) (node (node (lf 55528894308389) (lf 6862972508620426952734) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362543153) (lf 1144030862041055296) (lf 4362543153) (lf 4362543153)) (node (lf 52232909938767) (lf 1022424879901212728) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089087) (lf 8560226102284798001212) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204363) (lf 1024113) (lf 1204363) (lf 1204363)) (node (lf 10847144904496058220550) (lf 954849988058808350) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747289283) (lf 1135033558256894016) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144036915530088654) (lf 1022425980218163268) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1140973581) (lf 3211559) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994319) (lf 954857684640202796) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 9150566961834990714964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454243941) (lf 7010555459613533536270) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10404368998033136959498) (lf 3473749) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 134702322458773) (lf 8486529190285791756334) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 1022431474018287628) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523735087) (lf 8191075029336124031002) (lf 8523735087) (lf 8523735087))) (node (node (lf 86441664369572614550765582) (lf 1144008871808172037) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107373) (lf 9298086856935755857978) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825607806998102042) (lf 846764697520144416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798679) (lf 8560081975002093977638) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 204807) (lf 3211529) (lf 204807) (lf 204807)) (node (lf 7046832169) (lf 927828392173748254) (lf 7046832169) (lf 7046832169)) (node (lf 118211393151171) (lf 8412670172889455689804) (lf 118211393151171) (lf 118211393151171)) (node (lf 761945) (lf 1022438075651555408) (lf 761945) (lf 761945))) (node (node (lf 10134659219) (lf 3326257) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 9371873825534146887724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945487) (lf 981902374027870294) (lf 122609573945487) (lf 122609573945487)) (node (lf 893003) (lf 5903633724897170210836) (lf 893003) (lf 893003))) (node (node (lf 10805797013) (lf 3375457) (lf 10805797013) (lf 10805797013)) (node (lf 12819161239) (lf 963869282075672628) (lf 12819161239) (lf 12819161239)) (node (lf 52232775721043) (lf 1022425976594284558) (lf 52232775721043) (lf 52232775721043)) (node (lf 958547) (lf 8191093047033168429088) (lf 958547) (lf 958547))) (node (node (lf 122606218076303) (lf 136347495432197) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216705583) (lf 1135009369001164858) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718605909) (lf 1022424878559035428) (lf 68725718605909) (lf 68725718605909)) (node (lf 66527500640313) (lf 8117414165925346115632) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 11476770955) (lf 3178773) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 9371972897029367824414) (lf 12550758539) (lf 12550758539)) (node (lf 5167996995) (lf 9150611993433217990732) (lf 5167996995) (lf 5167996995)) (node (lf 1892579) (lf 7969714092754625363980) (lf 1892579) (lf 1892579))) (node (node (lf 10182981059645284720644) (lf 3506491) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3959857203) (lf 7896017207143898185774) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226540220432) (lf 9150621013826612281444) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859755) (lf 5903651740395191353366) (lf 1859755) (lf 1859755))) (node (node (lf 12684796045) (lf 3391851) (lf 12684796045) (lf 12684796045)) (node (lf 16644513972) (lf 8412670159695316156468) (lf 16644513972) (lf 16644513972)) (node (lf 135804250415255) (lf 1022435872601735188) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 7674701306558673305632) (lf 2023603) (lf 2023603))) (node (node (lf 4362346513) (lf 136347495825413) (lf 4362346513) (lf 4362346513)) (node (lf 35738356228129) (lf 981897974504865856) (lf 35738356228129) (lf 35738356228129)) (node (lf 1135028616763703500) (lf 1022420481317765168) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 2089211) (lf 7674692312553558081592) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13758734477) (lf 3440927) (lf 13758734477) (lf 13758734477)) (node (lf 97318390243469) (lf 9150368781461153497132) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 963883577471844430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9003074083391570215076) (lf 7969669057857863204878) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117658348609682) (lf 3260743) (lf 117658348609682) (lf 117658348609682)) (node (lf 33538930286613) (lf 1116988373153087534) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 9372081032898448162936) (lf 14698569923) (lf 14698569923)) (node (lf 16980484325) (lf 8117360108436166410262) (lf 16980484325) (lf 16980484325))) (node (node (lf 34636831121431) (lf 3449251) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224218816401005428890) (lf 927843783054721082) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900403601495457816) (lf 1022407285701640218) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 7852433461) (lf 8117360116132747804708) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274414891845003001860) (lf 9297942726354516951070) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 1117010363385823296) (lf 4765294659) (lf 4765294659)) (node (lf 52232909873183) (lf 1022424880169648188) (lf 52232909873183) (lf 52232909873183)) (node (lf 69826975227967) (lf 8560226103384309628990) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1597587) (lf 8121098305) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 1035914782559436830) (lf 127005338427555) (lf 127005338427555)) (node (lf 15369609413) (lf 139646433361984) (lf 15369609413) (lf 15369609413)) (node (lf 1144036915261587614) (lf 990899676805562436) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 2214731789) (lf 3326247) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122169870) (lf 1035922479140831276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1026937270790029396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642341) (lf 8560081961807954444302) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14698143899) (lf 3424599) (lf 14698143899) (lf 14698143899)) (node (lf 9002857884217955877012) (lf 1116988373153480750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1044959917515800588) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040911023) (lf 8117360110635189665818) (lf 16040911023) (lf 16040911023))) (node (node (lf 105014166282395) (lf 1035926877187244037) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971885) (lf 9371900854828492554298) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245066907) (lf 1022425977802244128) (lf 122610245066907) (lf 122610245066907)) (node (lf 2040055) (lf 8560226090190170095654) (lf 2040055) (lf 2040055)))) (node (node (node (lf 335889) (lf 3326217) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 9150539910550412492830) (lf 3959791659) (lf 3959791659)) (node (lf 1630405) (lf 9298113888429124780108) (lf 1630405) (lf 1630405)) (node (lf 761889) (lf 1022438076188426328) (lf 761889) (lf 761889))) (node (node (lf 10403111059) (lf 3506485) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 9371909854331165917228) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297862) (lf 1117010363386036310) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811083) (lf 6789122476433113088020) (lf 811083) (lf 811083))) (node (node (lf 10403094669) (lf 3457381) (lf 10403094669) (lf 10403094669)) (node (lf 1107989974287270054) (lf 98963563216948) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 48934106488855) (lf 1022438071222370318) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 7305703374689027883040) (lf 974899) (lf 974899))) (node (node (lf 122608365592727) (lf 1035940071326973957) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819325103) (lf 927853678659469376) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 1022439172210409508) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238713) (lf 8117423173124600873008) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13624270987) (lf 3326229) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 1116979577060458526) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 9150621000632472748108) (lf 6107553867) (lf 6107553867)) (node (lf 59930430971973) (lf 8117360102938608271372) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 116560313360530) (lf 3375425) (lf 116560313360530) (lf 116560313360530)) (node (lf 1482931) (lf 837765192497971246) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 1144039658134306916) (lf 6107603027) (lf 6107603027)) (node (lf 9224444023323630321834) (lf 8559982887014198624278) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 846764701211852940) (lf 3285391) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576050203) (lf 963869283820683316) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571270) (lf 1022401787874983958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 7969930276531855818784) (lf 1859763) (lf 1859763))) (node (node (lf 87650737709102135901454371) (lf 139646433361925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4362592289) (lf 1135020364117164096) (lf 4362592289) (lf 4362592289)) (node (lf 8523604059) (lf 1022431476434206768) (lf 8523604059) (lf 8523604059)) (node (lf 8389369917) (lf 8560172056890246201400) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 43433863667727) (lf 3178785) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304007577741) (lf 810742495222071340) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 9298140911126400680014) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029942616103) (lf 6493947546356924235790) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5972893719) (lf 3440973) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 918829989012013102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133264076869) (lf 1022399588180606988) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980484269) (lf 8117423158830949711894) (lf 16980484269) (lf 16980484269))) (node (node (lf 52231030448159) (lf 3416479) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738222026797) (lf 1026922976333267002) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711885013) (lf 1022420479841370138) (lf 16711885013) (lf 16711885013)) (node (lf 16712114357) (lf 7674692301558441803812) (lf 16712114357) (lf 16712114357))) (node (node (lf 125906229502117) (lf 7822230222052832739358) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 1035947767908483136) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418591) (lf 1022431477239513148) (lf 69825364418591) (lf 69825364418591)) (node (lf 1148555360443678942) (lf 8191345268403510935620) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 548871) (lf 1040505) (lf 8560280156475442823248) (lf 548871)) (node (lf 125356406571173) (lf 837756396404949022) (lf 125356406571173) (lf 125356406571173)) (node (lf 55531042021443) (lf 1035953265466703936) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612367) (lf 1022439173821022268) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 113811198697611) (lf 3424547) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707655931444491223180) (lf 9297969755648862617644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 1135020364117442638) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108203214782563297027211302) (lf 7969714093854136991758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5972959257) (lf 3440975) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740197) (lf 954858786031042606) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 1022413881831981068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523751535) (lf 8560226081394077073430) (lf 8523751535) (lf 8523751535))) (node (node (lf 52228882915343) (lf 3383707) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977645) (lf 1144016568389730362) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232909905947) (lf 1022438072027676698) (lf 52232909905947) (lf 52232909905947)) (node (lf 16443547829) (lf 8117540260117842952228) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 7600977379558972555294) (lf 3288670247) (lf 3288670247)) (node (lf 12027664488512300269574) (lf 8043708269816829296716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6376071249) (lf 1022435875957178438) (lf 6376071249) (lf 6376071249))) (node (node (lf 5436219409) (lf 3408175) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155303) (lf 7600977387255553949740) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232104501263) (lf 9150621005030519259220) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835916005) (lf 7969849201842958352398) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14698373275) (lf 3359067) (lf 14698373275) (lf 14698373275)) (node (lf 12819308695) (lf 7822257255745224917044) (lf 12819308695) (lf 12819308695)) (node (lf 9003002018649834406084) (lf 1022408384407977998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 8117504225823265783834) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 105014166282383) (lf 116553870213125) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244527) (lf 9150566947541339553850) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224362949183415074970) (lf 1044959918857977888) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023655) (lf 8191183127821809025072) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1812045835) (lf 3260685) (lf 1812045835) (lf 1812045835)) (node (lf 11611234467) (lf 9371909846634584522782) (lf 11611234467) (lf 11611234467)) (node (lf 1777861) (lf 8486484170782192386124) (lf 1777861) (lf 1777861)) (node (lf 12986931216839938277408) (lf 1044959923018727518) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 7748434236364146507923) (lf 3277113) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645356941328) (lf 1026915280557473836) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8781650092016033906830) (lf 9150612001129799385178) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941731) (lf 8560081965106489327636) (lf 1941731) (lf 1941731))) (node (node (lf 14832607387) (lf 3424615) (lf 14832607387) (lf 14832607387)) (node (lf 35737953542169) (lf 8043699249423435006004) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151126) (lf 1022418280415428628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 8560081971703559094304) (lf 2023669) (lf 2023669))) (node (node (lf 8191210140077751713934) (lf 1144030862041055239) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 1035940071326974016) (lf 12819226783) (lf 12819226783)) (node (lf 139103053766861) (lf 1022424878693253158) (lf 139103053766861) (lf 139103053766861)) (node (lf 1121531563521802424) (lf 7969930285327948841008) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 9887652990688889487364) (lf 3293463) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421238059478307651620) (lf 6641611587432091074604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 9298276018015710412876) (lf 14698520779) (lf 14698520779)) (node (lf 107598382910851810972958756) (lf 8117504218126684389388) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 84023517438318590189256710) (lf 3227973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 918829986595995694) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 1135033558256975974) (lf 14430150867) (lf 14430150867)) (node (lf 7584194605) (lf 8117288050842128351254) (lf 7584194605) (lf 7584194605))) (node (node (lf 990895282853150860) (lf 3359091) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 94905178124557991190806554) (lf 9371972909123995729972) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 1022424877619511318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 8191327234213792120864) (lf 8121131093) (lf 8121131093))) (node (node (lf 1351717) (lf 774706001621647390) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 116555749425216) (lf 4362575921) (lf 4362575921)) (node (lf 8523604047) (lf 1044959919931719728) (lf 8523604047) (lf 8523604047)) (node (lf 1139548161054572732) (lf 8117450201319434911804) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 286739) (lf 8389599345) (lf 286739) (lf 286739)) (node (lf 56628003266595) (lf 9371783745845017919518) (lf 56628003266595) (lf 56628003266595)) (node (lf 11953940565910645915652) (lf 1144039658134208576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 122609976598687) (lf 1022431477373730878) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 113261375774858) (lf 3260709) (lf 113261375774858) (lf 113261375774858)) (node (lf 1433647) (lf 9297996777246626889772) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 8412697198885266473044) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076843046387410583718) (lf 7305658328797149446158) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 50031738707987) (lf 3178833) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973625493) (lf 981880383795314734) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 1022421578413490188) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449927759) (lf 7674566195271317061658) (lf 7449927759) (lf 7449927759))) (node (node (lf 52231030431767) (lf 3539327) (lf 52231030431767) (lf 52231030431767)) (node (lf 103916399665325) (lf 9371864826031473524794) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825608357357961242) (lf 1022408385615937568) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 6936768496512700645414) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 9371864810638310735902) (lf 3825541157) (lf 3825541157)) (node (lf 14430101703) (lf 9298086866831360507980) (lf 14430101703) (lf 14430101703)) (node (lf 6376005665) (lf 972891875365814352) (lf 6376005665) (lf 6376005665))) (node (node (lf 5570207763) (lf 3522863) (lf 5570207763) (lf 5570207763)) (node (lf 131404458762415) (lf 9371864818334892130348) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644899552838074382) (lf 1144030862041284692) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136355080093924) (lf 8560226076996030562318) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 120407194820747) (lf 3490139) (lf 120407194820747) (lf 120407194820747)) (node (lf 16577405079) (lf 918833285130879028) (lf 16577405079) (lf 16577405079)) (node (lf 9003002017000365523092) (lf 1022420479036063758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7583965233) (lf 6493992592248802672672) (lf 7583965233) (lf 7583965233))) (node (node (lf 105014032031895) (lf 126450682822661) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823350956079) (lf 9298185936127558189114) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869901) (lf 846766896543399972) (lf 6241869901) (lf 6241869901)) (node (lf 8121032793) (lf 7305757426680649449520) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 80396297311661228071944203) (lf 3244303) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12550791339) (lf 8486529181489698734110) (lf 12550791339) (lf 12550791339)) (node (lf 1908953) (lf 9371927886321861476428) (lf 1908953) (lf 1908953)) (node (lf 811075) (lf 6493974566855176880140) (lf 811075) (lf 811075))) (node (node (lf 10182836929063844724740) (lf 3391803) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1450158) (lf 9372080991117006307372) (lf 1450158) (lf 1450158)) (node (lf 7583965263) (lf 1144034160576168026) (lf 7583965263) (lf 7583965263)) (node (lf 1958091) (lf 8191291198819703324692) (lf 1958091) (lf 1958091))) (node (node (lf 12684894349) (lf 3309929) (lf 12684894349) (lf 12684894349)) (node (lf 11511308769138242289688) (lf 7822347327737772490804) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 119311441748119) (lf 1022424877485293588) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 7674692299359418548256) (lf 2007219) (lf 2007219))) (node (node (lf 2214846481) (lf 1117019159478976517) (lf 2214846481) (lf 2214846481)) (node (lf 1144019321196232862) (lf 1144026463994478656) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 14832804045) (lf 1022439172344627238) (lf 14832804045) (lf 14832804045)) (node (lf 1007707) (lf 8191345257408394657840) (lf 1007707) (lf 1007707)))) (node (node (node (lf 11610988683) (lf 3277083) (lf 11610988683) (lf 11610988683)) (node (lf 103915728511147) (lf 7895990184446622285868) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 9298113889528636407886) (lf 13893197963) (lf 13893197963)) (node (lf 134705812644005) (lf 5903633721598635327502) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 118208171532435) (lf 3162439) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 981880382318706734) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1135043453861691504) (lf 14698602707) (lf 14698602707)) (node (lf 8389501005) (lf 6936768487716607623190) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636831121435) (lf 3506547) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029098) (lf 1135006070466281524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901719) (lf 1022438071759241238) (lf 8120901719) (lf 8120901719)) (node (lf 8389566517) (lf 6936768495413189017636) (lf 8389566517) (lf 8389566517))) (node (node (lf 55528894341157) (lf 783713200876404766) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543137) (lf 981902372551442496) (lf 4362543137) (lf 4362543137)) (node (lf 69825364451415) (lf 855787289937690684) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523800687) (lf 8117540273311982485564) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1335435) (lf 8389533761) (lf 1335435) (lf 1335435)) (node (lf 10847144907794660253702) (lf 963857187447767070) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907840311491) (lf 1144040757645852736) (lf 125907840311491) (lf 125907840311491)) (node (lf 1004422578034032798) (lf 1022431477776384068) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 2214731791) (lf 3227943) (lf 2214731791) (lf 2214731791)) (node (lf 34637770711055) (lf 963864884029161516) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 9298140914424935563348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500755045) (lf 7674638246268285353998) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671579283) (lf 3490133) (lf 10671579283) (lf 10671579283)) (node (lf 9002857885867424759972) (lf 1026916380069101614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1022435872064864268) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449731119) (lf 8560009910810986151962) (lf 7449731119) (lf 7449731119))) (node (node (lf 86441664369572064459407374) (lf 1144008871808172039) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021037) (lf 9371873833230728282170) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610379350227) (lf 1022420480244023328) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114800375) (lf 8560118003799113007142) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 204805) (lf 3227913) (lf 204805) (lf 204805)) (node (lf 7046897705) (lf 9371873817837565493278) (lf 7046897705) (lf 7046897705)) (node (lf 127007486173379) (lf 8486457149184428113996) (lf 127007486173379) (lf 127007486173379)) (node (lf 6241853473) (lf 999913473130086480) (lf 6241853473) (lf 6241853473))) (node (node (lf 10403094675) (lf 3375413) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 954857686519414828) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 8486529212276024311894) (lf 122609439694991) (lf 122609439694991)) (node (lf 892971) (lf 6789077440436839301140) (lf 892971) (lf 892971))) (node (node (lf 10805797005) (lf 3514795) (lf 10805797005) (lf 10805797005)) (node (lf 16577454247) (lf 981883680853590068) (lf 16577454247) (lf 16577454247)) (node (lf 52232775721031) (lf 936826794463068174) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 6789194540624220913696) (lf 958515) (lf 958515))) (node (node (lf 122608365592731) (lf 138546787123205) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216705567) (lf 1144016568390123578) (lf 69823216705567) (lf 69823216705567)) (node (lf 68725718605901) (lf 1022425978070679588) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775456473) (lf 8191201142220318539824) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13624254603) (lf 3195157) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 1035914783230836766) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 9298185946023162839116) (lf 6107537483) (lf 6107537483)) (node (lf 1859779) (lf 7674584201973245181964) (lf 1859779) (lf 1859779))) (node (node (lf 12147925139) (lf 3522875) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 8043591159733843034158) (lf 3557187603) (lf 3557187603)) (node (lf 14027440332) (lf 9298194966416557129828) (lf 14027440332) (lf 14027440332)) (node (lf 2056395) (lf 6493947550754970746902) (lf 2056395) (lf 2056395))) (node (node (lf 14832279693) (lf 3441003) (lf 14832279693) (lf 14832279693)) (node (lf 1531963) (lf 8486457135990288580660) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 1022438071625023508) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 8117423164328507850784) (lf 2056419) (lf 2056419))) (node (node (lf 10625612834976808763408) (lf 136347495825415) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592313) (lf 1026933971449659456) (lf 4362592313) (lf 4362592313)) (node (lf 1826911) (lf 1130506872374657072) (lf 1826911) (lf 1826911)) (node (lf 2056411) (lf 8117414170323392626744) (lf 2056411) (lf 2056411)))) (node (node (node (lf 112161729912970) (lf 3473695) (lf 112161729912970) (lf 112161729912970)) (node (lf 130304007577765) (lf 9297942734051098345516) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 9298122896727891165262) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 8117243010447808053262) (lf 1892455) (lf 1892455))) (node (node (lf 1677910037) (lf 3293511) (lf 1677910037) (lf 1677910037)) (node (lf 31339638464533) (lf 1135002771931004974) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 138001326563388) (lf 14698569875) (lf 14698569875)) (node (lf 15906676941) (lf 8191147084731138834454) (lf 15906676941) (lf 15906676941))) (node (node (lf 52229017165847) (lf 3187075) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227823600260169882) (lf 954865381221597242) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384981) (lf 1022408385213284378) (lf 14564384981) (lf 14564384981)) (node (lf 16980582645) (lf 8191147092427720228900) (lf 16980582645) (lf 16980582645))) (node (node (lf 99517413499043) (lf 9371729702649489375262) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570650179) (lf 1135024762163740736) (lf 5570650179) (lf 5570650179)) (node (lf 69825364451359) (lf 891816086956720188) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457101795695841518534718) (lf 7969930296323065118788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597603) (lf 991297) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 86868935311390) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 1135043453861691456) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376104025) (lf 1022438074846249028) (lf 6376104025) (lf 6376104025))) (node (node (lf 3288473613) (lf 3375405) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 94565516705836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 66527500738601) (lf 7674674275065304383502) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12550627475) (lf 3473751) (lf 12550627475) (lf 12550627475)) (node (lf 12819308723) (lf 1135002771931398190) (lf 12819308723) (lf 12819308723)) (node (lf 119311307415701) (lf 1022398488803180558) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718415) (lf 8191147086930162090010) (lf 17114718415) (lf 17114718415))) (node (node (lf 122606352326811) (lf 98963563118599) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980091061) (lf 963872582355566650) (lf 16980091061) (lf 16980091061)) (node (lf 122610245001371) (lf 936836690067718176) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783975) (lf 6936804530807277813808) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335897) (lf 3457291) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 9371900839435329765406) (lf 3959808043) (lf 3959808043)) (node (lf 1712327) (lf 9371900864724097204300) (lf 1712327) (lf 1712327)) (node (lf 729169) (lf 1022439175700070488) (lf 729169) (lf 729169))) (node (node (lf 12013723795) (lf 3522869) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 981879284283686956) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191291231262545068174) (lf 1135024762163953750) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 811051) (lf 7674566191972782178324) (lf 811051) (lf 811051))) (node (node (lf 12684845205) (lf 3506533) (lf 12684845205) (lf 12684845205)) (node (lf 1107989974287270038) (lf 1116991671687970868) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 65427317907527) (lf 1044959917650018318) (lf 65427317907527) (lf 65427317907527)) (node (lf 811091) (lf 7674638256163890004000) (lf 811091) (lf 811091))) (node (node (lf 122608365592719) (lf 1144026463994478597) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 954875276826345536) (lf 12819325087) (lf 12819325087)) (node (lf 68725718556749) (lf 1044959919126413348) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905641107641) (lf 8560145030894435418160) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 11476885643) (lf 3162391) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 1134993975838375966) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214667) (lf 9371981929517390020684) (lf 5302214667) (lf 5302214667)) (node (lf 59930430971941) (lf 8560081960708442816524) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 7527109347266800336942) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 9298276031209849946212) (lf 6107619411) (lf 6107619411)) (node (lf 1941613) (lf 6493974572352735019030) (lf 1941613) (lf 1941613))) (node (node (lf 990879889287708812) (lf 3375473) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 94905178124558541550665770) (lf 9298122882434240004148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191327264458147414166) (lf 1022407285433204758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 8117504229121800667168) (lf 1728691) (lf 1728691))) (node (node (lf 11208532131) (lf 139646433361927) (lf 11208532131) (lf 11208532131)) (node (lf 35738222010417) (lf 1144027563506122816) (lf 35738222010417) (lf 35738222010417)) (node (lf 6376087583) (lf 936845487771353136) (lf 6376087583) (lf 6376087583)) (node (lf 114852565098911132447113276) (lf 8117504242315940200504) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 81604190059559036492267526) (lf 3211553) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915460010125) (lf 7527082324569524437036) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140365) (lf 1026933972255146062) (lf 51132727140365) (lf 51132727140365)) (node (lf 65427989127239) (lf 7674539167076483022862) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 2214797333) (lf 3457357) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 9371864819434403758126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076821) (lf 1022401787203895308) (lf 51133264076821) (lf 51133264076821)) (node (lf 15906480301) (lf 7969876227838769135638) (lf 15906480301) (lf 15906480301))) (node (node (lf 17044242358287) (lf 3441021) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311931) (lf 1035930175722225722) (lf 68723839311931) (lf 68723839311931)) (node (lf 136354006221012) (lf 1022421579353014298) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980549861) (lf 8117414159328276348964) (lf 16980549861) (lf 16980549861))) (node (node (lf 98967590576290) (lf 8412526032412612132894) (lf 98967590576290) (lf 98967590576290)) (node (lf 14161633475) (lf 119854284357696) (lf 14161633475) (lf 14161633475)) (node (lf 69825364353055) (lf 972880880249536572) (lf 69825364353055) (lf 69825364353055)) (node (lf 1148555360443678910) (lf 8117504250012521594950) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 155659) (lf 8523817025) (lf 8560289163674697580624) (lf 155659)) (node (lf 1368103) (lf 837756399626174494) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 125351842578496) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245034143) (lf 1044938474623098940) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 113811198828687) (lf 3457315) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 837764092986343468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 1144027563506401358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777063) (lf 8117288046444081840142) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5973155865) (lf 3457359) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740181) (lf 9371900848231422787630) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 1022418279878557708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211023) (lf 8191327228716233981974) (lf 7584211023) (lf 7584211023))) (node (node (lf 52231030431771) (lf 3408255) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723839311925) (lf 7600977394952135344186) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232909840411) (lf 1022439171539320858) (lf 52232909840411) (lf 52232909840411)) (node (lf 16443416757) (lf 8191327236412815376420) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 3825541159) (lf 8043699237328807100446) (lf 3825541159) (lf 3825541159)) (node (lf 12027736546106338197510) (lf 8412643151291691417676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 778329) (lf 1022438074980466758) (lf 778329) (lf 778329))) (node (node (lf 1204243) (lf 3440943) (lf 1204243) (lf 1204243)) (node (lf 97318524477583) (lf 8043699245025388494892) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465414) (lf 9371981933915436531796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638257893) (lf 8117423154432903200782) (lf 15638257893) (lf 15638257893))) (node (node (lf 102815008776339) (lf 3391835) (lf 102815008776339) (lf 102815008776339)) (node (lf 16577454265) (lf 837768494254080052) (lf 16577454265) (lf 16577454265)) (node (lf 8117540287063797563540) (lf 1022413881966198798) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161873) (lf 8191291202118238208026) (lf 7584161873) (lf 7584161873))) (node (node (lf 122606352326799) (lf 117653516058629) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356244511) (lf 9298140900131284402234) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956382669815962) (lf 1022408385884373028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023639) (lf 8560118009296671146032) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2885787659) (lf 3326221) (lf 2885787659) (lf 2885787659)) (node (lf 12550774955) (lf 8412697169198452523038) (lf 12550774955) (lf 12550774955)) (node (lf 1908933) (lf 981896876469731404) (lf 1908933) (lf 1908933)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683))) (node (node (lf 1220629) (lf 3309881) (lf 1220629) (lf 1220629)) (node (lf 11879694508) (lf 1116987273641852972) (lf 11879694508) (lf 11879694508)) (node (lf 1712209) (lf 1035947768579670106) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 7674674278363839266836) (lf 1941707) (lf 1941707))) (node (node (lf 10805747853) (lf 3457383) (lf 10805747853) (lf 10805747853)) (node (lf 66524816023605) (lf 918833287546896436) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215052822) (lf 846758100450377748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056437) (lf 6936804522011184791584) (lf 2056437) (lf 2056437))) (node (node (lf 1318945) (lf 1035947767908483077) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 112157702848576) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1022425978204897318) (lf 14832853197) (lf 14832853197)) (node (lf 9187586568371679461560) (lf 8117504237917893689392) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9887797105876965343236) (lf 3326231) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90673421238057828838834188) (lf 783720897457799212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 9372062994310682837068) (lf 13758980235) (lf 13758980235)) (node (lf 107598678058756990325784612) (lf 8191291194421656813580) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10256777027746147745798) (lf 3260741) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466515) (lf 927837185984954414) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 1144040757645934694) (lf 14698586323) (lf 14698586323)) (node (lf 8389501029) (lf 8191075027137100775446) (lf 8389501029) (lf 8389501029))) (node (node (lf 1302559) (lf 3391859) (lf 1302559) (lf 1302559)) (node (lf 105016045559987) (lf 1035926877858742324) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 1022425977131155478) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 8191345248612301635616) (lf 8121131061) (lf 8121131061))) (node (node (lf 29140078338083) (lf 774706004842872862) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362575905) (lf 1117009263874179136) (lf 4362575905) (lf 4362575905)) (node (lf 6375989279) (lf 846777891659677752) (lf 6375989279) (lf 6375989279)) (node (lf 1139548160517701820) (lf 8117504244514963456060) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548883) (lf 1024121) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 918821190502973470) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926681115943859833552900) (lf 126451354222656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140202699579551) (lf 1022439173955239998) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 113261375897743) (lf 3309861) (lf 113261375897743) (lf 113261375897743)) (node (lf 34637904994343) (lf 918828887084367916) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 8486484175180238897236) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870067985174806694) (lf 8117315068041846112270) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50031738707979) (lf 3375445) (lf 50031738707979) (lf 50031738707979)) (node (lf 134702591025317) (lf 9150566940944269787182) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 1022424876948422668) (lf 119311307530389) (lf 119311307530389)) (node (lf 7449927727) (lf 7969714100451206758426) (lf 7449927727) (lf 7449927727))) (node (node (lf 86441664369572614550798358) (lf 94562295316485) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107381) (lf 8412643141396086767674) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 1022413883174158368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800679) (lf 7674638259462424887334) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 7896134291938117009438) (lf 7046766629) (lf 7046766629)) (node (lf 15503843527) (lf 9371873843126332932172) (lf 15503843527) (lf 15503843527)) (node (lf 778273) (lf 1022435876628267088) (lf 778273) (lf 778273))) (node (node (lf 1812127763) (lf 3244337) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 8412643133699505373228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609573945543) (lf 9372062998708729348180) (lf 122609573945543) (lf 122609573945543)) (node (lf 893027) (lf 8191327224318187470862) (lf 893027) (lf 893027))) (node (node (lf 120409073901723) (lf 3539291) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819259543) (lf 927840484519837748) (lf 12819259543) (lf 12819259543)) (node (lf 9003002018649834291348) (lf 1022421578547707918) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111225344864161882050265136) (lf 6936714450018637217824) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 122606218076311) (lf 7516717061) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823350956063) (lf 1035930176393625658) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369947) (lf 1022420480512458788) (lf 8389369947) (lf 8389369947)) (node (lf 8121032761) (lf 7674692308155511570480) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 9597722763) (lf 3260687) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 1026907583976079390) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 811043) (lf 6789122472035066576908) (lf 811043) (lf 811043))) (node (node (lf 10182981044251920580612) (lf 3440955) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1450156) (lf 810743594733699118) (lf 1450156) (lf 1450156)) (node (lf 5436465169) (lf 9372063002007264231514) (lf 5436465169) (lf 5436465169)) (node (lf 1958059) (lf 8560226080294565445652) (lf 1958059) (lf 1958059))) (node (node (lf 14832377997) (lf 3342697) (lf 14832377997) (lf 14832377997)) (node (lf 94300641436780481642561560) (lf 927840486801653812) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 122610110881943) (lf 1022425976996937748) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023651) (lf 8117414157129253093408) (lf 2023651) (lf 2023651))) (node (node (lf 4362346527) (lf 1135033558256893957) (lf 4362346527) (lf 4362346527)) (node (lf 35738356260897) (lf 954876376337989696) (lf 35738356260897) (lf 35738356260897)) (node (lf 16980353237) (lf 1022418282294476848) (lf 16980353237) (lf 16980353237)) (node (lf 1007675) (lf 8560280138883256778800) (lf 1007675) (lf 1007675)))) (node (node (node (lf 13758472331) (lf 3293467) (lf 13758472331) (lf 13758472331)) (node (lf 103915460059301) (lf 8043564137036567134252) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 9371900865823608832078) (lf 14698504387) (lf 14698504387)) (node (lf 9003074085041039229124) (lf 6493929531958414721038) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14429642899) (lf 3211591) (lf 14429642899) (lf 14429642899)) (node (lf 29140480991253) (lf 1026916379263500334) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 1144050653250650224) (lf 14430134467) (lf 14430134467)) (node (lf 8389500973) (lf 7010555464011580047382) (lf 8389500973) (lf 8389500973))) (node (node (lf 52229017165851) (lf 3539315) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 1144013269855240244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401625) (lf 1022439171270885398) (lf 5973401625) (lf 5973401625)) (node (lf 7852564565) (lf 7231916400593078714404) (lf 7852564565) (lf 7852564565))) (node (node (lf 88253503491431971867082756) (lf 7527055295275178770462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362477601) (lf 1035945568885194816) (lf 4362477601) (lf 4362477601)) (node (lf 52232909938719) (lf 1022421581634715708) (lf 52232909938719) (lf 52232909938719)) (node (lf 8523604031) (lf 8191345264005464424508) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 1597579) (lf 1024065) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 981871586225684510) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 136347495825472) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144036915530088606) (lf 972885278296047684) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 3288473615) (lf 3260711) (lf 3288473615) (lf 3288473615)) (node (lf 61027123585063) (lf 981879282807078956) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898132620) (lf 9371927890719907987540) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 57731273498665) (lf 8117360104038119899150) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10671579275) (lf 3539285) (lf 10671579275) (lf 10671579275)) (node (lf 9002857885867424759956) (lf 1035923579323858990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007239381) (lf 1022438071088152588) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718439) (lf 6936768489915630878746) (lf 17114718439) (lf 17114718439))) (node (node (lf 88521357615255) (lf 1035923578652311557) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091067) (lf 8412670162993851039802) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350171) (lf 882793494539173920) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130791) (lf 8117423167627042734118) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 335877) (lf 3260681) (lf 335877) (lf 335877)) (node (lf 1400875) (lf 7896161313535881281566) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 954875278705459276) (lf 127008023109831) (lf 127008023109831)) (node (lf 761937) (lf 1022439175163199568) (lf 761937) (lf 761937))) (node (node (lf 12013707411) (lf 3424565) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622125) (lf 9371900847131911159852) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609439662223) (lf 1026938370301657174) (lf 122609439662223) (lf 122609439662223)) (node (lf 909387) (lf 7674521155976508391444) (lf 909387) (lf 909387))) (node (node (lf 12684894363) (lf 3375461) (lf 12684894363) (lf 12684894363)) (node (lf 16577454231) (lf 1026919677798383668) (lf 16577454231) (lf 16577454231)) (node (lf 65427317923927) (lf 1022431474152505358) (lf 65427317923927) (lf 65427317923927)) (node (lf 974947) (lf 6936768493214165762080) (lf 974947) (lf 974947))) (node (node (lf 105014031999119) (lf 139646432968709) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216607263) (lf 9372062984415078187066) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 1022431475628900388) (lf 6241820749) (lf 6241820749)) (node (lf 136905775325369) (lf 8560136023695180660784) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 10403045515) (lf 3277077) (lf 10403045515) (lf 10403045515)) (node (lf 24741897609229) (lf 9150620975343705309214) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 9371972922318135263308) (lf 5167996939) (lf 5167996939)) (node (lf 1859747) (lf 6936768482219049484300) (lf 1859747) (lf 1859747))) (node (node (lf 14295408787) (lf 3309887) (lf 14295408787) (lf 14295408787)) (node (lf 3959840803) (lf 8486313017503677579310) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 1117018059967430756) (lf 1728595) (lf 1728595)) (node (lf 2056363) (lf 7674539171474529533974) (lf 2056363) (lf 2056363))) (node (node (lf 14832607381) (lf 3457387) (lf 14832607381) (lf 14832607381)) (node (lf 34638710399003) (lf 954862084565925940) (lf 34638710399003) (lf 34638710399003)) (node (lf 118211661586583) (lf 1022439171136667668) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 7674728328156437577760) (lf 2056403) (lf 2056403))) (node (node (lf 1319070) (lf 138546787516421) (lf 1319070) (lf 1319070)) (node (lf 35738356162593) (lf 113257214492736) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376087639) (lf 1022421580829409328) (lf 6376087639) (lf 6376087639)) (node (lf 2056379) (lf 7674701319752812838968) (lf 2056379) (lf 2056379)))) (node (node (node (lf 25840603766799) (lf 3490079) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511117) (lf 9371729710346070769708) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 9371909873022863589454) (lf 42336231399437) (lf 42336231399437)) (node (lf 65428391796839) (lf 8559964868217642598414) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 2214797335) (lf 3342663) (lf 2214797335) (lf 2214797335)) (node (lf 33538661720085) (lf 1144009971319963694) (lf 33538661720085) (lf 33538661720085)) (node (lf 8043744303020015894674) (lf 1022395190134030348) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15906676909) (lf 8560081966206000955414) (lf 15906676909) (lf 15906676909))) (node (node (lf 34636831121423) (lf 3219847) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 963872580610555962) (lf 1548349) (lf 1548349)) (node (lf 136903762043093) (lf 1022413882771505178) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712114405) (lf 7674674287159932289060) (lf 16712114405) (lf 16712114405))) (node (node (lf 125905692565667) (lf 6862999530218191224862) (lf 125905692565667) (lf 125905692565667)) (node (lf 97322144410151951708749891) (lf 1144031961552699456) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364418639) (lf 1022425979681292348) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310257855) (lf 8191291225207982391364) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 106663500726410) (lf 925761) (lf 106663500726410) (lf 106663500726410)) (node (lf 15503581351) (lf 1116979577060065310) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276964839618) (lf 1144050653250650176) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6376104017) (lf 1022439174357893188) (lf 6376104017) (lf 6376104017))) (node (node (lf 5435957261) (lf 3440941) (lf 5435957261) (lf 5435957261)) (node (lf 97318524510375) (lf 1116987273641459756) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232238784583) (lf 9298185950421209350228) (lf 52232238784583) (lf 52232238784583)) (node (lf 13282196222757368004648) (lf 7231970431693979353102) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14698111123) (lf 3490135) (lf 14698111123) (lf 14698111123)) (node (lf 12416606375) (lf 1144009971320356910) (lf 12416606375) (lf 12416606375)) (node (lf 134704738771093) (lf 1022399588314824718) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114718383) (lf 8560081968405024210970) (lf 17114718383) (lf 17114718383))) (node (node (lf 88521357582479) (lf 102258876825605) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091053) (lf 9298122885732774887482) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 1022431475360464928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783959) (lf 7231952435987167510576) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 9740061028098951397380) (lf 3178765) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 3959775267) (lf 8412679154799943008286) (lf 3959775267) (lf 3959775267)) (node (lf 1777863) (lf 963882477960216652) (lf 1777863) (lf 1777863)) (node (lf 5973352481) (lf 1044959922616074328) (lf 5973352481) (lf 5973352481))) (node (node (lf 14161207443) (lf 3178809) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 9150566939844758159404) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781587041621250719886) (lf 1144031961552912470) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 614443) (lf 7674584206371291693076) (lf 614443) (lf 614443))) (node (node (lf 14832328853) (lf 3539301) (lf 14832328853) (lf 14832328853)) (node (lf 1107986675349635222) (lf 1135006070465888308) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232641372183) (lf 1022399588717477908) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 7969786161343779700768) (lf 811059) (lf 811059))) (node (node (lf 7010483411371519295630) (lf 1144026463994478599) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 963882476215304256) (lf 17114325179) (lf 17114325179)) (node (lf 121510733455565) (lf 846767996055027750) (lf 121510733455565) (lf 121510733455565)) (node (lf 136904835801273) (lf 8117450194722365145136) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13624369291) (lf 3211543) (lf 13624369291) (lf 13624369291)) (node (lf 59927477755949) (lf 1144001175227334686) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107521035) (lf 1117004865827897420) (lf 6107521035) (lf 6107521035)) (node (lf 57731139018789) (lf 7231970430594467725324) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 47830836387863) (lf 3359043) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 837765195719196718) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 9372063007504822370404) (lf 5839151123) (lf 5839151123)) (node (lf 7584194661) (lf 6789122477532624715798) (lf 7584194661) (lf 7584194661))) (node (node (lf 990895282853200020) (lf 3408241) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 94905178124558541550665754) (lf 981883682330198068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571222) (lf 1022408384944848918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056518695862450) (lf 8191291205416773091360) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476967587) (lf 1144052852273938439) (lf 11476967587) (lf 11476967587)) (node (lf 35738222010401) (lf 963886874261880896) (lf 35738222010401) (lf 35738222010401)) (node (lf 6376054863) (lf 1022435874480783408) (lf 6376054863) (lf 6376054863)) (node (lf 139104127525053) (lf 8191291218610912624696) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 81605370651179753903570950) (lf 3244321) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 7822230229749414133804) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458639373) (lf 9150611994532729618510) (lf 51132458639373) (lf 51132458639373)) (node (lf 65427989127207) (lf 8117261024846317568014) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3825410069) (lf 3490125) (lf 3825410069) (lf 3825410069)) (node (lf 93091568007182266614972436) (lf 8486430111093989425198) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972254741) (lf 1022405085738827788) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135037413527748780) (lf 7674737329858134196246) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 34636696870935) (lf 3473789) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064504365) (lf 102262098100282) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 1022424877887946778) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 7674701308757696561188) (lf 16980549845) (lf 16980549845))) (node (node (lf 125355869642914) (lf 810734801861902366) (lf 125355869642914) (lf 125355869642914)) (node (lf 8338874188302428700867) (lf 1117012562409111616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 990895278759051324) (lf 122610245099727) (lf 122610245099727)) (node (lf 1148555360443547838) (lf 8117540284307098763344) (lf 1148555360443547838) (lf 1148555360443547838)))))))
set_option maxRecDepth 524288 in
private def p29742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a36329868c8d17194c34546898ca61a221b6c7d706d90dbe3eb836e86e31f5c1b843738fae0dca339c6510ce51fa63e887e88fcf1f443f347e38fa21f8a3f0c7d10fc1406e3ea901aa16b1f5485a512f870644ba4a9c9530d8144be085904f203d2086410801080b7022402c805b0db53e6e394872d1f3529d68978a7515ea0ae45504a7585760afc53a512f98322c7415b8ac8a25b1d7c0629126a2571b4c12982510ebe44a627784f1003d449e36986d100c2422a7a3d1271e8e0fac79b512787da0fbc7ce447387fa11cc00984f6a24b05940af912380a201d2890c7490e9e1f0288fc05b01150a7e150829f0675447637581ed04c9446e17183bd0ac5446622884c9095119be3bb90370cdd445e3cc87790aee1f1288ac4e50a55444e21f844507fd44463bc84e70ebd3c467888ee502fa3a1a887c7790af61f02465c0ff20d520be41788caa21b1d2c2a687c4a217192449b88b50cc60bec34883430f8544263b486e70c921f2449b88b512f219a418085010fb9441e3ca891aa20b22e4450c9631141440e22d9020a2030fbc6e95029847a40a287fc26d0db5241e4b18906a1fb0b4c17d50fb85f624ee49d8963117143e649c8973113d41e611e82d320f20d7287bc8a911a141268248742a1eb07b46d750dfa1be00fa151c2a305560dd21f8c2f505ee0fc2879d073090143c63cd87c2928b25144b98904a1df0b8c19d50ed8aee156a875c963127520d64b88835007d43a64f683b31409439e49c897312f90a9615282209243248442ec97510b9259e4bd89670e8543968718a87070229ea871c38307162c8a42ac97710a9438601f806521bf21044194c9581520392625c5d70bb2176c63b4c3b989616ac2d68c3a9897312c2db8c94a1bb0b0c1a688c3115d436e3b8896992e625a43a1484992ea212286cc7930a8641f4341484192ee210286bc4490f814356420897710bd434e200850298e317b42f88c70a1a31f442e7901ca19f0d8446a8592a19b0d04297c0bb01e5149e293874b0a5d42f63ea85a30b421b3485e50cb8492091400f502582320e4c812509385d60ba4231491b8fa61c7c84948d591aa23744974873a19612ac31e86430a8e064c48d897310e5432e482890712e6258c48d88750a8e19040c950c98fa61e7438b87fca0eb1f5483a50c78fa21dfc2e787e0a15342a43fe50c592e6246a807c4e7201d242649a8908a187237446a4b3d96d6207c59e494792c6251a83cc6c120f22342860c71500f60adc14d50bfa08625e285ec751100142ee26e85d70b1542e63e7810b0bba163a85bc3a7203d24064c28900a0ff192c83f50b58da21d642d250b388461a0a858c413003d42be2308490a037119427385bf0b49405e3eb901706e6406c17482eb08cd21a64ba88689103220441bc837007d405e3eb86d904a2094c80b50ad90fe230e4b888c292a7254c4bd8902918f24c446350ab89ba1512417c82f113942a63a9836c92af255c36048ad85c622b2853c4630db5130604384c0a13b046484e50a38dfa428a852c2470726428e0398286924b261449250a18efe173c3f2509f872e1f5c37c85d10fcd42763eb82e3077a0dba84dc4e909d6007a84cc7d707862002844c7d7025e42222b1c7a701e20d022aec5630ea21572234c46d08d2007a342c64b0d09425e3298719086e1e8c347508788c2421a84ac79f0ff5424e1e087fca1230f1c3fe49518ca6195c110492d905e2544360482b905624b2847c073051142364bd892688cf11c4237801e88c7119c231801ea117195432b801ea11313b430185a691fb258c47e50878dfa415a842c4db0b62162a841c6510efa1bcc33848ad8f4e03c419e482d905a22b2840c97312890a6611c82b90531408e81186c0a0ff108c342507d928e258c48e507b8d8224ac83cc96312ad41de26c8542a0eb1dfc2e087e0a0e724944c288f89fa31cb43938fd0a0e324944c289789153258c454506f8f9608f41d9829d0fea22a44b18988a0db02cc06d506b869a00fc462883792b620da343c2e70ebe02fc19e42a98d0e0aa4110506983ba080243ec85512ee21f2833c4ed0b4102de05c80b70ebd00de01d8037008a0192832c2dd06d9418e3d380f2a0c30b6c19e50138f4a404a82fc0c30a1a166c27b505d83ba07fc0fe8785062d416e0ee81fea0b3415c36d87d50261415e3eb82470db5415638c84610db5414e11883dd06913d86394872d1ec1414613b82ce911725dc44548ed92ea23b2466c8cd12f621c2827c7c91196234c417882b12f224b42c6858f0e661acc3ee504d876201ec0c8504b8fa21bcc3be87e28d5f1abc35a874306ba41264b48973119d411e47f86c110562562822c4d90ad2150a262c7210989410e4c288ca838b03c40e25015a02a169a813c6490ee21bac8135041924a136c203882f121e140a81fc7d10df60e7c3ba87e2a07b1944337503b8f4e1d7a81cc7d508ca169281bc4450f8140d60858364a0671f5427685ff08d6167a818c651083a19ca815d02b19cd40be4c3902d92f62332815c80b181d40a6169835ca04f07b43345025848e0dc2811c97b12a540863e684db0b66162a80fc7cd02160d824c1c985130540763bf87e8a03716943ae8372a03316dc28150178b4a405627984f5003d404e329871b043e1a3a808c7a11001403e2e0859ea01b177c2288423094d) (ReplayFast.packedGroup 6 0x47de0858b88a3eb07b417d51dd877e0b8c3d091dd0ff947ce26d858ca3e3101c33451ef968e13245a751cd871e4732832c2dd225641928f6c45b0e2a12b28f5c14506e947a65eb8bc723922bc28f3c80f182d479640b8af0a3c7115485c51e1a2560dca8ddc7ff20221d4c8dd51a58e3246928efc7852079473e3b686ef239d47763678375028a0db28edc7950ffd4766027801ea3af16a42c5858d08aa042c2e68b88a3ab1bb483851d383f619c28e8c7a30d15473e1c587dca39b0b741b74c958e2a32528e5c07b0e2a0a6a440c88103a9472603d87152231471e36c8286a38b137426d8c8aa387116c03d87150951413e827835ea383118430a51bf8d861b244b751bd8e8a1d343fe91bb8d9e0db28dcc71f049a25ba8dbc2cb056e3f328dac6bf0b2545b620985249e0f0e4c8b64eaf9e0e05c475751b383f61bdc339519d88ca46728d8c6fb073e1fa28d7c37b04760d828d6c4450a5946ae23285c70b4946a616e875e80b3016404851a7848e41928d2c437097544de3529136a34718f48d0c4070901467e3ce87170ff5467637e8073092d466e3b98968a1a7434c24a51998d221f028cbc82b0b1946562738524a02f049480b519383c207f28c8c4210d1d16fe2df844d226d463e06c82df216214b28c6c6e90ad21dbc26c85b72317101c2818481231323f448951878f3a1aa48c187c0923f247c44351858ec613742b59174a3071c5c3ce843f089a1a228c0c4e50a4945fe83d894ea2fb15a4800517b8812236401f51798de61df43f0466f8d5619ba20dc6f5083640f28bbc82b110d45d62039156a2e7015c04451718eea42cc8b7c44d0f8945b61238372a2d70e3c1b951699066226410751678a8643144945165916220ca8b1c24d06d94586838858ea2bf07b44c2515d80ae024289bc6f5226d456e272841d0b9a14928acc69520df1ba483751578b62423c4a05071a0e21f722dfc4e70b7e10742925019880e15a426c876f203145563bd8316a2a71e0c81e51518df21f828a7c0570115453638f914b8f2a1fea8a4c6f3218d253e2d68455129d451e273859ea28b1c7c84a51438b5a42ea8a0c71f202144fe1698364a27b198489dc503122a24f289cc6f50f0644de20e903ca26b1be42e287e092cb13244b25133920e24aa898c6f90fc544be38e9094a2231be42e587e0a21b1744885c6f90fcd438e37c90d98ba21f82867c4dd0b6a42ee22a858aa1671dd43e150a989b6424622d858aa11f140c4888928a10b20cc45882c4a0df101c330505f8dce1f7281ac23d06c940a63ca90158e3a1fea806c905218a150a64ac239129912f636684bc81bf037c07088211051250622a8940930b1dc488548738bce21ca4bbc7cf219d25d611d912e92e7192c86c46b18faa4052357c6b10d5d19be328866e92e31e4c859496f8fa642a24b6c71320dd25ae3e7903492cb1c3480649638712438a4b0c7512219256e3ea911092b31f4c84842a38fae0a8a4abc7cf205125560158c94929f1f3485d42998e120a624a5c6fd211d25063e690848a97152c82f43618f9e0d82330c6490cc1033601180cc8d07192c34141f1804a07c20f9c02503e507be01281ee881f009c207440b804e102a204c02708111036013840c80d30084034406580420192033c02100cd01ae010806a81cf00ac07340e580560392074c02b01d1038e01580e281a3008c068407d805201f203fc02900fd02060148080842300b41084213805a084a107c02d041d085e016821681a7008c0694411804e104210ac02d0429033e01180ce884f00bc2134429805e10a2212c02f084910ae017842a9107261444143f7930a0fda41cc985107124d64c28940904f256c41348e792b6239a44bc95b112d22364ad888c908b256c42248f392b6252a427c95b109d23c64ad88f2904b25c441248e592e2239244ac971112921864b8886091bb25c447848bd91ba22f2451c8dd114521e646e8878923f24d448f4915926a245247fc93511fd21de49a8876929b258c4ab41db92c6076a026c963009924e64b18960907725cc41d48b792e622da488c973122123ae4b9893891b32364475493191b2253a47bc8d911ed238e498894c91af24c446b48b1926222c244cc9311131223e498888e904725dc41148df92ee238a410c975104122464ba88908e8725bc3a1488792da1d0a442c96b0e85220e4b287428d832564360483d92aa1b021fbc8df07ed076e44381da907722140ed48399106076a026c83d009900fe41d803e906720e401f4831906600fa414c831007d00464148010904f209c0084825904a0042411c823002125ee4c687f48d7317d41da810b06be1d043e583610d7e1cec35c87f5124f261c4bd89270b250d763e7835c86cb1f3c1b2435f8f9e0d7a1b1c7cf06c51f763e487dc8feb1f2c3fa458f8f9a163a2c9c7cd0b25162e3e6858a8b1b1f342c645918f9a1642331c6490cc5199e32486668ccb192433246698c9219a2889c6552225429637e90a4a04b1f5c81250958fa6425280ec7d1203942863e890a0a0cf1f5483350658fae41923ffc7d30ffd1ff63e987fc8ff71f4c3fd48018fa62002808c7d32021168e3ea85a28b431f542d043758fae0dd22d3c7d50b4d167e3ea859e8b4b1f542d2500f8faa403a3f2c7d10fc9078e32b81e287ff19541ff468f8ca61a3a338c6510ce1)) (q (ReplayFast.packedGroup 6 0x31400f5213847a0a6a907c1d903dd439613981fe94f30aac1634963a1ca258c1be838714f1481e1d8823d209a23341b0404d809a172490392099016200c60c5207809a17248ee91fca40b091c90286b6a0771f5c171903aa40b1d341b951e985c647a28fed21b183547de26c8506a3e31c6410e868e809b01348ee86b98d722ff28f5c0cd22ab215442f50d38e261fd2729c8b705f9393e3c0839105ba1f8c364837299df132461f476185c60cf23a9c80b103a33ba35cc80b19990dbe17183bf243a487a03bc36f06e21d4c36787fc809b16a403b91550b9e17448fb9155009a1ae40858e4b009a01dc8aa86b90216073c49289331256228447e90eb0ba22e2422a85cf1732136c2d492050de6412c3be8377073e0e740a8815702b22a2c59386f10ee61d843058b9d0ad2455c322840108f62074339903d1ca62ec40f287bf04d20fac7274761971213549118645090213fc75e46b9925e430c03b85d10b9e4554026857f02ce1d8430b8e4b0d72412c86946b986ee0e7c1ce86b9240d434e49590eb21a5392e4058bb48ec3455402691eb00ee17442e79155009a16a47258760a35f1ba48f851a1908a215a725c925126624bc86180770ba2173c8aa804d0b5205141cf839d02a2056472591af24162a0a725cb9917122c9c0e784db0ee6392c8fe860b173a15a48ab847b0c891d8649790c3125623f4875904b240a46bc8d087e30ec21dd43c0920b16d62d5c2b89208a4170b4c1bc835ea3431bec55a8aa9158a136c22a876f22ea46842b4860b1571468636e86fb156a2aa45588ac509924682902cb9917122eac26d86e90ede101c8ba920b0cc2159c8ccc7950eea46628fec4d524463c328f5c3ab074e256456f51e9877609341ba51b988aa12228aad1dd00ee01342bf81670c2e173c8aa880b2409455649590eb072e17442e7904b21a7202c8fe4921924215ca1e0c3c1237121e62b6856919511e1e3ca87750f811cd6895836c8d6f1bec1ca87e28b1f1e6c2c74663843e0d0203bc04d0b5201dc90786631766042c1d390b90b1a1afc35b845b0e721d0426e8365190a32f4861860b131a1fd46784663809a483c331880b19e1198e026920f039e0b8c1df80790cc629d41658b1d07563ce40a891e880ef013440580768d3b0eac11c91ca8cc709348f5916285af0d448aa4079848e0e4c1b64077809a486c869804d0afe059c8ee92130c2a1c7490c892f218621e449590eb0f4225643fe83a3102e27644eb8cbd17662c740e791af22ca08f40c8818f15921cd416882d305ae42dc03b807916da0ddc3c385cd01b2318418d831703ca07ec1a88cd919da1ba4331866908061a7406f5223972213245c452218e3a487e3d083bf0ff948763678374a1a70134869921b902e33c2869c04d23ba48642bf85d302ce484c30a84610e3a471402685a90f4225643fe83a321a6205c65550d3924a24cc49790c31252244440b8cbd17662c740e78569235e45943228ac90e6a131c03986fd21a5484e02692132433042c90bc8171765484e305892f10f201344ac8817190a2ecc58e81cf2099483e40b804c84bf0ed45bf404da41e013460d857f02ce185c2e7825ea3471bec3f1425f97ca468c4a0825ea3472f9426d85a9125624bc47e90c3100a305c3ba921316fe1ae41bb904b0fc6301c36e86f90ede2f1c22a91a322e9485631e8480a42724ac8758be509b61dd43cc85d1072e2f1c82587e3180e1b743b7840722ea1984908c5672331163e3bd858ea41f30640268803183548363c3875ea3ef47dc5cc91e3186d47de26d894123ee1632905cbb10ae2482a8ffc77323fd482e26d8b8922ea2eaa904c4db168e45d45b1505ba0b60cfa8feccad18c6336c26d876f22ea1ba42b891fd0eea33ba903cbb516de2b2c169823b23f147fe8ff8b56a40b32b44a085d118c5480e38c87a3086e1a22900c1ed0ee2198a8ffc76f16c547f66568c6319b6136c3b79175080e159c2b8866119de1a443cc87c0a3f71afc1b251e982720dba8f3c73b0fe946fe1c08956a2ab0b6c8aa51bd8f021f8a12fc5d1178d06568de91bf0fc5013602691dd0b5230645bf895915e206542e78be4832b08f41d8810b135e26c426d858d125e430c8b2901f0e6a0b4c0ca837716762f5c82587810c16301c3f18bf10df215a48ba8bc6832b24bc86191650e7e0ec411e901f10f224ac48388a90f9a116c0ca91cb04be32524acc7a10e3e25628ebc7750f8945961d8823d12d5163e1a887c4809b47740268b7f02161e848b287fd0e3a1c7c2c75165a3ba2dfc085804d07460f1c578823d0b1e182c5f884dd23ae24bc861896b203e0b44169837716761e1c06c831706a2479a2c7c5a917ae116c2c7892b0b9a241c8f4497585b60d4418a41958762065216cc2430db501368ee87a10b5226c44d78be516fe136c085858d125624bc454890710f201343fe871d0e3e2f5c57883b112ea0652026c5a902162f9426d858d124a24cc49790c310f224a486289111256241c454876b135e26c43ec857f07460f1c4ba8af1153a08f480f896b07021cec16c82d7032a2f5c3058bf10ba615a423a86fd00e611842a185070a0642ac07a840107e6033424a885310ae131c41088450c8a117c03c804d058b026c0354195847a042c38a807b238641348e58195053a028c11282c501ee45928fcc10b06c5) (ReplayFast.packedGroup 6 0x34442b88e724f611e423d8fb31cae053c9c7c63f1e6d497e05f801925320c1492f538b82964e2c7d9538d813e11ec033538b828e04cc72b8f17013e11f49c4c04500cd4e1e3188fb2a70b1e7c3059356a707190c79b53818b864dfe27385a4a65f03d4997537d8f421ff29bdcf9d26f30ca47c65377832e14ba9bac043012601fa9b9d29901e54dc61928fa8a65f033c429885d265d4dbe29f8424864f02cc0db80f2863b0c9c18e875ea6db139c2d053678e3a4042187c02f10690c1618783050ebd49760d7936681a7210492e400f81fe0bcc829928d01a5001e007800708fe49e4033536b88fe019a4a1c96712861a12183c0db060e0c443af53698e321a2a02ac0fd24b1014e02980550db54d9e2a7852ea6cb0a5403e5363894201fa9b0c17d24594a060119280a6bf0fcc3408426a6bb06c48b94069808611ec034535b8efe1f929acc8df11dd4d5e38e8800a6ab12f423084bb24e21c84993535386f20e944ab512f8c1644ba934c39b24d130ee1fc841e98634d4c61d85b90b7630c29a9c5af18754d46055850124dd4d3e27f8853019d4d360d7852ea69714ec072426981560bd4066426384c61ad4134466d8cda41a29a4c54f01e54d1e01686811066226410953458032036a9a1c555268302fc079533f844607640f9533d896e453a99dc027106d4ce6024807ca66f1bec3a48de9873e1f8a6e7cdcf1ba60fa46f44dcf87be0f8c6e7533580ae422a999c6d3266536ae1a893009a930ea41da89f89a8b35246d58de905ee351269bc0951a6d4cce980828899331a6464c533181ea4cbe05480e2a65b1d3c3ad81a5033e0d02995c6991809316e3498c5aa41f0bdc907532990ae033a993c04f01114c9604d9323808a0192990c1a7056535269908d4905e23502990c2f305ea36ba98fc027004a36ca98ec09b0146344a92ec85524b94c6e15582cca6330c349805317809e023271ece3d1c5e18a471b4e3d8c7e18b471e531590c60392652c94d11a20d8a64ec5831ad930d664e8693194930ce61c8c350d2a30ca989c69318214c4643d930f90ba038a986d04311694c2e32f8d98a61303dc072530791ce218a982c0a121094c0e017802b1acd4bce979863f0c7238ea979ce330c6a38ba977d2ef25e54c063288657040144f6374840722794be697c8d98a5ff13442038e14a5fb12cc92252fb8bae13742c652f98c86385297bc6431c714bd63218db6a5e7367c31e8da0a5e3238c41952ef8c82190c7174753903e1d4a976ce390e5a379286bc221067d04b63a787490896435a094c12d0252422a975c7710cbe0bea974d2e91b220fac6c752e987da0fbc6e752e79c5238f429d8d6ea5cb02d4971c05121154b863a487e0a5bf24bc861835ea5bb0e7c96dc77d0fd14b66091811f003d4b5e38e86112021474e3c291d292430d4c3d4892101cd4b5637b903ca5a707740fe51118efe44422a1c4dd0a852be626884cd15f14b4637a84150ce54aa637e82888ec71d8c95452cf89ba164a966c40725694836232859e8d6f1dd435b51bd872246f28eac4e52419433e86785b523a925c63258970a5971c9c25352c98e021ff2963c77522693d4e79e8f5307a23d22844c4ed0ab504be844812f0db20dd2962c5cb203941563299054a0631e0c81852c38c1a1576078855ca5830b8405b831aa57f0afc13250fd868e43f295ec2e306d94aee4a68884a5731e6435587c0a56f43ac49552b58cc21204959c8ff127940de2239036a563241c25352af8216482a4b9c42312e54ab63e987a124c54aae11d835ca5531a6c33052a785c2035418b50618f360d4483052a5824a406a951c41d0a59474e37b91d2a0cb1f5c83252a1817a03cc2a6832f0f694a7e1e480f2817b02f405f87b58f721ed43af529d852a083a94dc09507be05ac0ea5299817e02f43af529788c21c8416c52958aa203ca949c4ff0152034224dc6c30d9a1252249c49b0d8e124a948c2e904a20dca947c0cd06924a364638858a4df0fcc067926f08114a2e3408210a5131bdc338528790ba2244071820f02ce4a161468088a507008404f8828a503495c418527f861a036a93ec7850ce503a601e84a103121094074886791ee219a93dc4ff07e61022261c0c705ea13fc295831916a512f625e84c2a4f3102446c8846a4ef139c2e1811b0b4149d63a287510a5149ce38f83cb202149c636186cd092d0b6637e82d8a4df236442d523f85b648fa936c7a10ffd49ae3d2871b043e1a2a934c6fb24cf1e043f4451b820202a429d80e68a1b143428d875e818303043af52658152033a931c2db0ebd49860f082008627006405b831324bf19b4100525d819a001c032525b865a0c843af52598156033a92bc855019d495610988911111494e42e80e6a497010c925484b9082212a8aac0cd22aa0392928c2e7003d493e4078c20a49b48a4426524b80fe49244254861815e044c072886110d549264208066a48f0114032811310d220fa922c04f0115490e3ad874f067d490623586070b4d48fe3cd833aa47b2cfc550837f17052ca6594837b150948ee1c28379151948e60278074a46f13b42af523589ee1d7a2a1c78d0ada175c2a15233a092255a918c0af01c548be04b80951e7948b6024807ea457028c04c8e80a45321840715227844a0852912c4fd019d1a8e41988e30d454876894855ea433))) (q (q (ReplayFast.packedGroup 6 0x2cc77681e71e6e03dc05a8f1702d200ac01b80a701364cec431934b06563eb2145c28b061f079c79b830f004e3eac2228312861f03a40598eed03ce3cdc07b802b014600dc41480a701d202d478b80b31dda079c79b80f702d24c3a0f3c1e71f5e03a400c830f1f62113421f84451f6e3eb47d583f301aa052c0a3938b1f66395c421847d11ca1edc205430f83ce3ebc07480b31dda00ac05a8f17006e004c07d830f1f5a10ec7d580270622134c29c8fb512460cd441844d381663bb407d80a701ca217c19ac84127150c460b3818102fa4e42187c0e901663bb407d81e71f5e029c29d9253107e4e2a0f3c0e901663bb422484431f623eac07d844b087a3edc7d6853b07e6079c470818309f6052c7d941e781d202cc77680a724a5060e0748019081a196432f8f6d01aa0802074c037014e3b04269830f1f6203a40c1890d1f5d060e1878fb11d82375427f8fab030600bc49041839d82029c009857301763c5c188830f1f62375427f8fab09fa3ecc26983351f6e00dc0748023106e215c06682ed106221044148891109200640a7843b1cae3eb4022806504aa07f47b682f503ce3e749b881831d22067c044828d25164de20c1c18326c5375618880e909a63b0401b80a72502033c0178001000a215c7d6884511ce10ec7d5938d1f1a1022188c30f1f623cdc1888ec101d20c3c7d884d3006e029c486c4431f5613fc940802f0d5710f47d640e9861e3ec476086ab09fe13f47d58fb301d23cdc051828a81d3110c0a780e88d570c3c7d8890d1f5e028c04f8f370d56395a486c90d1f5a15cc1878fb109a63b04053801308863eac1f9934f11da3754212849d01d6022c748809503ae3cda6eac0131d82134c1878fb10ae602ec78b890d1f5a0fcc6ea8e570a6a3ed47d48e91012a3cdc0d181d69f5306e497e4dd58136024c92c8f371d22214c0cf808b11da127425984250a6a3ed2074c0e91cad24364918fb5061e3ec421e86251f5d15ce19a8fb7061e3ec42698ec1006e029c776802b121a3eac27f92810ae614e429d8fb51f5a248e21e8faf0146027c04c8f371cae3a4425b81a7248915ce3d68572921b0c3c7d8890d1e6e110c188490d921a248621d8fac921b3bb4015830f1f62134c7608037014e146c42f885d10aa033c27e8fb3029e395c941828a8f6f196432f82011ed90c3e18787b68aa71a0410a430fa706134c76084491f5e154c776802b087e3eb405384451f560c3c04f8e571f522432187c023006e029c1879281108614047d9814f0272395c78b8045271924360a7926f0a023eca2a9c553087e3eb22a9c4491f5e134c7608553088a3eaa2a9c02f01763c5c01180370aa6395c022809f21be4e322a9c0bb1e2e3ea49a8892289a70cd47db8ec1003203d408080ff1dda3ec47ce80bb017e3c5c2698e57008a11147d5843f1f5a0fcc2a987b788923eba2a9cdd31baa11ec9c6884311ca102c20486590cbe13e47b68201060a1edc2a9857c89a73b0407a8eed01fe3e740808fb101fa3cdc01c83351f6e004c21f844508923eb47d58faf12423ea492f88ed121a1c9c269525fa6be4de27d4c4791245248624e849f09423ed474881b901151aae0a793868517110c7d7428185021b2414543359d820cd42238fab09fe4c4219acec112421aac19a8f37006e029c22392811f5611042258fad1f5e49bc04f8f8d88f2395c491c14f1f65248608093108d5700bc92f4335a58218fc98843138c7e3ec2074c09f1f5d039e4338428806f00644918eed006e3e7411682351eda3edc220844d088e3eb47d88fab01ce3b0435582ed040219643dd40e792463bb401b8f9d046a3edc2208fad089a3ec429d84471f560fcc2258faf045a3db41138f8d007a029c0098dd31baa0c4c19a80e71f52218c07488f11d22109424e849f01163ed40d3938e8f7713fc1f9851b260e1032355c53b007a4a4c27f885310ae23b4473937a865718fc93d43118c7e3eba01bc0371eda08bc7db8441006e3db41118f8d065608bc7db89231dda00f40538dd31baa3eb418883510f761efc05b8fb11d8214ec49084ff0d550c4601b8f6d045e3edc2268fad06223ec29bdc3f3084a102426492c188963eba188c0a712463bb401e853b01ce217c42a8353006e3db41118f8d065608bc7db89231dda00f46e98dd505da4b04188937a806f248c776803d014e00dc195879b1f1a08a47db844d1f6211047d6853b01ce217c42a835305da0c349bdcec125261aae2238faa806f37546e982e70d5600dc3af830526f54e467da8e91096e022a9bdc01904021ddc1a9527b887a3eba01bcfb704523e341918fa912463bb401e80a700321d2c05c80c31d823c5c0bf80e310be215401b8fb1088a49ec997c1fd25aa080201bc03d12463bb405380e310be215401b927b85da033201bc03d12463bb405380e310be210400c81fd04aa49ec27e8fb3272600dc0a78e56a4f7248c77680a7265d1aae3558dd31baa0c4c93d5311889a3ec292fc4411f591aae00c82010d560d4a92bd31103a9248e6e98dd512463e74194832d1f1a08a41118fb724be3db2491d37b1ba63754113822d046a3e347b68fb706724e422b9c57324ae248a9c9c6411e6d4e463369298a4f70bb493d537ba7223edc114823526f54e4617680b324f73b0401e80a70882112c22684471f5a3ebc7d88fab09fe) (ReplayFast.packedGroup 6 0xde416983a7279b4f344b353ff874e0d7284cc79f0c1e42629fec11923d14fee30493f9823648929fbc4650b8e46ac85a93a989e613d49d486daa7eb23548f94f559d4e3bec0b88f5492ef116c08583a70be625da9f9c3c920214fc61e4860f20210e561ca92aaa3d702a407a91eaa7df0e5c1dd53ed848e0b829f5c24312954f8e2d593e2a7d31c5c3445047a08e248a1e5c79f0e3e0f2a9f3c77d0de619ca1e5c60f079519c632893e689a7134c33851cd878647329f3ceed05ba1cd4338812103f244a23b1c765080e44ec3b153e5878640929f1c5d921514f8638f83cb879620028bac4db22e94f7e22893a093eb0e944fa53dd88ca125a9edc64b0e1a116c4a653d981de13c40624127a69604ac093908aa7af1e9c89551cd82324732626c5bd0b6631329eac6d10ebd4f4e3cc877b05ba44ac8b553d18e321a229e7c4d926c54f3635e873f06b94f2e23585a2a793208441f53c781ba081c1a045378a6e25a27d1d3a51f454de62d99378a78b1ddc9b0516b85ba45aa9e1c74b0b494f063cb8688a77f1c544a653bd8db20a1244bc20f112e218a9ddc5f321514ee64f382b713e14ede56c82b715054ed61d591caa74b4e947dd53b383ba0882844c79f21114ec61e883e91ea947ae8f580e2a75f008c0138508a75b1e1439a51bb877e46ea9b1c64b26c54cf6172933ca757235490548bb922a22ea9d4c24f0496007a9d3c4cb12451c8e203876f0c9211542d886e321d623f44a6906f0e4612024bac77b12e9086e1e2821aa74b0f4c7a053a3a56646e2443c503122a221a9d0c64b0e1a25328e9c4ed0ebd46e62d891b8a36746cc22391d2a73f007420a93608ac74b4c1728562a73b1e94346539b8e4211ac36d4763880e1d8a87ec37921f94e0e8d48ee88d771aec4b453638f2625a27b5c7170f3a1a2a1b2c7cf125224bc4b490c30d7a0d92774c5b127053a2e7b58e8b03163ba293ed3630261315638f83c7202119c693e84470ce12b8637186df18a927ce5708a0b074a27ca00dc01b02614e66060813093d3282c1bd89e895c30e9c1d58ae09e9f16c47a753979e863c2c0c08edca34f1bc44a64ee383ea0a22742cee303163a12590cced05762c821c6c38d234d4e5626d85f308b6164a9c9c1791cdd0a661038298a723336434a8ce4a71f1a6c674538b8ea2169a9c3cfb31f460f7c7a04f4f8ede101c7a7938389b611542c8537b910624da7a7d2b70cd13be636186cd09213a867508f4f02e23be2269c1f9003d0eee1dd84d294ef05a47a046638cc629dc565432b870a0caa88dc221223533ae3498cea8cc70afc15b8b1e84371e9433141e3843608140f1537989b616421fec3fd09ed29de15d8a76a6e3022c159536fa6c2111c0fe8670a6c7005c27b536183fa19ca9a7c9470d094d2e17183bd06e9130639084c0a68f02cc079533d849608640f1533988ca168a999d30f25b216842d184f508e2007a988c21d03c54c3e279846f0b3d4c1e23280730dfa126297ec2dd1e0d32963e78ca4a5bb0e1415b823922394b6e90f86cf05c14b5e0f6823b257d4aae12392bca027404c220926aa5530804954516188aa16d48b05191920e22a4384807b23960a743968207232212aa8f0c2d306fe4aaa64cc69b1931037e01580de9287192c4a147358fae478236ac7d70e69017e36a805ea5a308a49a3528f81fe4a3a895c7d7225549361cc924c9f57024c7d5492182fa24820f3c22903cd4a6e081929a8b7f1e0c2df515789b6455a8bac76f22e909a607f8268a58b03ec9a54069813201a2907c223241d4b0607e80cea497024c925528b84524a2a8ffc4f923fd48264049208809b175402651c98bce47221fbc64d07ed20ee327883a83b7193c0ed48398c9e20e2932c6f524c93ede2598fb69d230e7474847638dbe1d8a949c6c526654a0e0d9933ca47f0d4491f49718e1a25c2902c395240947c63d291f0a45f0264917522b814a48aa89bc777226d255607a89548a970fe42a5527b87924b5a8d9c785236549be37c92c480bf030402f813085c30efc95e42df85c20b7a849c463212604741b950fd8ece43f2932c5d125b9497e0848f06a38717cc8e15253873e1f9a926c78503f6252c9688249048a007c17080d50635489623285c70b45477e2e89178a35323541b150578f4a1a3a818c273059d148e05288288a2b1454291875e9f6f06e40474fb583fa477c0ff4fb18452197c0ec81f09f5b12cc472c1b3229d102605581012449001601388e5106a00142044fab88fe492a7cec16b26713e3636186cf05053db602f805d0db50b7e16f801e9e2f1bb422a85b509013bb63eb91a89d831c7c1e587fc9d2317449334e579e0e415c6eac121023a422a491c451090124869b080af24990a6e384829a921b0ef48e648498c961c0c49647b78d4a49aa355c7e50ae71dd43c08b3c8aa71bcc96d44fd8b461694276861a89a70b8c8b1433589da18042cf432b83da3db2189c6090ffd0c461f9849f26dd0c3e07a9264818723d444c82148183030c06041838086060a145c6f52061079e14a85528307024c03340e983b2083a01bc30f1f5e03a41458fab08923ec401b8e5703ce217c46f843d1f5a0fcc22581551f6e3ecc27d818283cf03a41878faf08923ec40598eed03ce3cdc07b80b51e2e05a4053934b0d5500de074830f1f5e11247d8828b1f56)) (q (ReplayFast.packedGroup 6 0x14b283fc70d20fd474e3ea91d2a5971c34211864b107a408c8408903259625c2a7acc030bb22f72a72c47109a51e0634784410d151dee3bd878129ca206440e8c18a9e701ec57a54f1a1923392a6ac64929a953b634d8695181d4c163e79304a9071a544b853bf89ba042c2c953058be6042c22d93bf11a224ac64acc9522c907261d885e70392073ca7751198c921ba4a41911883930ec4085845b29de0724468892b29d932563a085928393072403d871508b60ec411e87cf0c9222a49df8c9523960a7436f8225260953be085845b209a21c4846902d29db164c3a09034992b192464a54eb8922056424a54e98db21242a73c199229d5396407877aa9c7099c04e8264992b1bac64a50ada15a0d228fbc56923ed53860a18490a9bf177490a42578d7e095a8f8c5f1086e46948f880ef08d14f1e9e38548a9bb101c82353bf847a4efa881d1030b6641c2a6dc3650b25535620386e90b6e5352a6bc4d929ad536626d84070b621422a6bc5690a05479e3e5871108a22534468898923ce0d72a6ac4c9208d4bc622a85b109b61ba420387cb0c9253044a09175125624a487588fd129a2444837848909021c2c284822f013e040497853a3880e4e8c8d7534f81ba081c9a7854894af1a4c52b50f38dbe16ac20384551282134487954cf92b22c6a3bdc77b0f02533aa69c6112029533ea67881329a3205c60b54cf983a207c67654cd880e41bc3938f16a99711ac2d34685805e00b434254c98a9e15f2a63c4cd27c644cc8e154c597fe1a6c5fc4c99993632a434a8ca2986b326461a4cdd8d321a4c66e425784ae1222a61c4c908a2463290ac941125623f422a84070dd248548ba52f1a5e21a82a60c941256e46baa5fc71d097552f623586050b3d52ee3cc87c6a973170c9b6900f027a1b1c86854b7898e4672a5ac77f0df249bc2968153093152ce292814b0a554e667b69398a1b3015c0984baf8eea43625becbaf103e2df2a58c611205152be26485df0ad216dc80484492005490608d9240a7370f2493652c384964e6a216c60d010e52bc21692c2a95f10fc22484bca95b13942bb855ea9571e5440054a9808601f2a53c959059952963ba87e0a5a3076496854a3872e4282a50d0390e9644d28bbc7cd129e13748bb549f89ba17ac848549d8802031c29650dfa1be4c92a4dc39d214152660549280a92f11544a65495a1064b4c34554938b9e154a9cfc6f5273d4e6e3ea939aa33b171c8ce51af8ede46ba342c78f0d09049e3698126a0df1dbc8374ae18dc22b82988c2e526214806375920089870d0c26152b98eee4ae28c7c74d231d43ee375920103da43ea80ec5cf073e1bec80e549181fa4a02491c6e91245523e3619094a0231ffc8088745291b1b0c3f153e9900a206440e8c1aa4a71bec92949698f3a4fa235ec929125e25a486186bd06c5522e2769430a313462424454898b722f2aa43c5c50669248e2038922898b021c262504788a2411a491c4c9124552164678362a35308ec8d4548388a2254aa40c7170d164fa41038421053a12ac48488aaa8ff2cec56782b914f5517ea2f8884a2ab02a48aa47a3847a0d722f8c7a30be151f6363901ca8f71724a1154798bb6332aa3bc37905f547ee816908d23f54b563c192d4a64306a49904aa78b5e16ec55354758b864db20fac283050e07d400f846700a216928fdd1fb0b2551ce3668498a8e31f3c11d86e51299309e26684d1184d2d0e2688b42a8df1004296546d8bb6450aa35c39d167550868bc8c068be310dc2b242758e2217c43fa426b84d609d436d48878c92101c4434785a8425012269c78509a551a611e90bea8cf113c41e53ad85ba4eb29c5c60508d64e2ca0650bf86ba42fc3ee50998e961b1c2d2437186e21b3c84c54658d8649c4a31c44309315186325870f20f5394e729897ca69f4d3c48e45239042148a303c11b0c0d42263009088a8bf1f3c11d91a788a2469a8acc76522b1158e3be86730ac64d82832c78107224192a2ec6eb0d81516e1d88956a8b31b7c15c920128af43e488e53d18f4a4f42a2ac2d30601514e0f6920128a324ec180530d85a608ec0f68363261a0c02a27c3b523c1505e1cb9416a4cf0e74933544d8b9245e2a25c7cb0c961c2c95d54498f021f92a23d043126d42f62e48609217951161e4940b8f42502aa21c5c928831e04a1fc39d0fc950f63c0839d0fc550ee1cb92daa77f116c9df54398f4250de3fe87ff286b1c7430a54338d9e0a1aa18c5c7241950be10c833aa85b048c23885a6a85708649b846858e161a1219ac46506694c1e2e393069d4b0ec403d8ea4a8531b7c4a65427a08647e2a12c60118a949461729250a847046c301439b8f021bec1cd87e2a8431b34a0d541f8f3e1d7a303c46b0c0e168a301c60320cd42f608d90bca83b167c0a285a6a82f17243f2874b0e9a505a9dac8a92769506e27686010b4d506619a86cd2809505e09285c906e61b642d253578c0a4d5a79cd04323c13bbe79c8eef02e23a4a34ec2b70d3907161e281c4a82b20ac4a0510b8b8a442a84ec39721394f363e7902d27994ea685a93a90b49504e222855a921b046448641c1a62e0702a08c60927e5503e3cf86010ffd5036302901486271e841e48312a817183c3ff540982321852748c6f91d21501e3c09134a80b180484a540387924df2a00d02d0f9e) (ReplayFast.packedGroup 6 0x197c70e4cf38da21d6432886c50caa1d242218445092e14a420f46a784aa194466d86e705a61dc41a189db13ba195c32a86a7021204f496c8ccd0b5e345c3ee8d551b46026c4bc80fd208620d41b1884304820192353c65119b61b9c3b886d10eb205742d280c7199a16bc3534ced8dce1a443b885a902a205143ee86a712fa22dc9758ce9088a4482674cd991a1e35fc04d80fd21bd338e5b783431836194466d877105a632a487d8acb266e486a66bc811073a0d4a65dc65119b6194c6738cbb19c61ab406f869519ad338e65d8343183632a43288cdb0d961d64369875b0cae19541a88dab16de1dc41698ce3159620bc11d81ed163e36a417d88b5208647841b183a3074e0f5c08482af0562297c6c583290106052490c4ce38ca2336c5b78771183632a436887590da61d6c36286570caa4cdc1428cf102b201cc0a0806d02a61694631801f199a03149ec80eb197e297c2f790ce99af194466d86d10eb21b4c3628cd726022dbc6de81ed15964cdc1428cf102b201cc0a08e430b4a318c2da8ccc99af0d441ce881181be306c4088cf09977306c654865119b6194c6738cbb19930d4406f86950d5a3822654c37b06fa32a265dc65119b61b4c362930116de0a0c1bc90f5159532a6565933719e1320e356874f0e9245ba62fc0bb2669305e8b786ac97631d3c3a487c296d70bcc17a8f7c958f274c54e4a5b8472516248ec91d0c8619047ff49d593aa037c4098cdd19d1275640788192721274e40e8923903e037a48ecf630c7a3d72484cbeb102a32b2456ccad195e1a6c65048ab81fa07523a9c80901bd049e0938752914f229c405881d102e33ca453c8a7183a200c60f48a7900a493a095c25302564d2a443c45508b62eea093d09d024d10b657682b9152d049e9048127025e10b484e8c2090f3207c66d442d824e04bc84e8251903e33c2093c12f102e049a097c3bd2815049e09384ad077a2fac171812f085a0944a7a44ad89ca12b2216c3bd2816205c0789061168221e4171812f1806221c5ee8251885a046412848878eda440c3779025154521e61bb838b25562a8a43bc119269521ce272877f20751d4e1de88ad121a0d4a353ce530fb917c640f8aca8adf25944a289708a9313b490644c58eea4542260c4c1087a1312068c0d1001a07ca128c0f10c1a0ef49a5825104a6446c89485f08a8f4d1c16b45238f4e137e172875e89472dfc2ea90290945133e50e881714b912b63bc903a8947207406f445d8f36256a22cc47d0946492a1b0c809103e307a06fcb1b1992037c5d88c17282e541a06fc0df0ea508362db892284171dbc2db8886832708c486e40dfa99e424452d828d01be44bc641807b06c1037e06f88cf218a234448388a92122296c1d8823d163633244ea89d31976178c3d0940d19061c5403d91cb23920a7462f82070326338c38b868f084212ac2638c17218246745634193844a01ec38a87930846083426f40dfa122296c1d8823d0f9e2c6c66480df19c61e748cf940d0baa320c38a807b0326317c264911929021a9c66b41939636332460b935316d6501ca8340dfa122296c1d8823d051a2c6c66489d30e1e1e84a068c830bce01ec453820b041a0d8465d81930f26108c48e8907095612b4267845d08b2037c439436194b62c6c66487a1281a320c2f38601280a46dc3668c5f09aa506c264915d1d55064e8488a5b163633243d0940d190608f41d888a7041608340c988ab239601ec2f3870f0c961f3c4ea89d319761e4c21184df1206148c1b08c5f08a2408c36e86ed20ea33b2291cca910f241da1b0d09114b60ec411e8b1b1992406c888810919da54041b044df8bce12ac25684cf08ba116406f85490a8e137c2b785228327296c58d8cc90f425034641807b0bce1c3c4e988771212472462f91b719761e4c21184ab095a133c22e845901be064c31f8546a36f2c6c8db8cc8914f296c58d8cc90f425034641807b0e1e0a7445388ab2102242483f91c91976317c8dbd4190b8a5342848cb1b0626332258dcb1b0ea71d4c60b4b1baa12424465494d1236e174462f85ab16362ec41cb904b242a335a8dbd09129a22c6c5d895031952534458d8bb1072e154c66b85ab2a124852848d4d11636528c5d84b1ba9a22c6c80e8ac7182e173ca4d917916d6335ca67882fa6a620bc96e4b1b982e5424654909118be250449790c30b56534490a895919ae2c6c3799353287a2daa848cca909b616aca8494d10ba23a445b58c1729fa46dc8488cbb0afa21e47f6839f2a1654142c6810b14b5542e563823b16d60b4c3d0892f21864d4c8fc8b1b1d82296a848c4db0b56183c3058a5b1906042c1d393ab212146de60b8c5516363fbc1cf91b7158d54262ec85d7190644bc65d5507902e33b2a82c60f0c2232eca4f8c82a9a353446765503a13e317a9dac3a70be653bc22d823d021625dc2c983e3276a24aaa80c37d182d4d669ac8428a9ff139c2e194bca9fb0df41bc8ced1d222daaa7dc2d30eda42fa83fc79320fd4f563ea93d50b4d1aae1bb837f0d5553e63c787f4a9ef1d442cd87faa9cb42d43ea85a10b4a11ac23784710c3649443d0875e89e713cc27a86c729c9466e26d919aa8531924a14448b80de1262241c48b0d66120aa45c6e90ed216d43ee545d8c921f3c11d945c85d31804a45425185d209441ba4417882e)))) (q (q (q (ReplayFast.packedGroup 6 0x88c115827702820b1c6bf828d009205346cc80fd02d620d4426807c8457195c32890e51b6605fc0408dc503ce222c42a86cb0da637cc17b920f04aa08ac0288d7f0156033407a8d65058e0c94159422b8da21b1403a84910286053c6bf8d99015645420bfc1e7111602046e2818d10aa10e46d9817f1b3203f4115804f2116029c1628df3096f0bdc06642c58da21b1413b8159092248e2115c023010237140f3888b031a10e46d98223005a05fc6cc80fd1082343c1158df3096e095467482c50ab337bc28dc1451c3912de6d98223058e0a343d7443983ce21043288657260207fc87282ed04aa343c069932301ea35fc62f8d6482ff079c44580811b8a36cc0bf8d0f041f083c6f9822b84c2483a107cd0f03ce222c0408dc5031a210409b81511afe38746f7938882ff053465d817f1be5063670a86510cae029404c809f014637646988d0f1b3205348728cbb1be636cc0bfc255241d020670a89510102029404c8dd9054e34c2040c0810652359407a8951051a0c8c7059219004620d441b88af10c6490c1078dd88103254414683231c160ca46b286510cae05fc431884f031a37641538d31031252a40408d0f094243947098db3088208bc710418d8ca2194c11582331b6638846d586ac82ff0c8c70583291aca254436586d324864cc46ec82b1031a05fc1198e1f1afe38849418e13089a146c70c41e780461b2c369885f03ce0ca41919243243225446b28e0b1bb24cc415880f5031a05fc70f8d7f1f5a4a0c70a8e13014a146c4188e1904660e321ecc6cb0ff9083e05283d90e5a0b0a0f3cdc50e9e1b2c95583251c16079c88c41ab835645ca0f3c3251c16224c107803d01fa04046cc8e19087e068c9a48e130026079c1c6c44d1c41079e0f386811a624a1410a420f864a382c44980230ca2195c90691691c42486c10781d91b664c040ff830b071a37cc21c8d31012e024c97544398ca6195462f8d7f06ae2df43408e13096e156421c420fa53a084c1078d310d020a340dc808f096e384a8b4c3251c1600b444992ff1b66076494e820f1a620a340dc8089009e343c8b48830a5ff194432b844b1c2a20c404f80a525d7343c8728dd8a41b08a4710844b24194aae6e2802d10be008c3a7875b1aca0d0407a933124963764112816703ae36640508830a49f14e429f8e19087e384a925c167249e34c4155935d1afe05a4925524f82ce05c4925c1d71b31490e191895106520a9c7058d651a620624998521b805a08a44185219805a00ac6e283291ac9483670a844d2419252e1a182070e9e1d6c19d894b067d483631e8e18a3fb05443f15169813e112c70a47af805a36cc98f81d922d10d3e3d7834e8f631d6c3a48271062e4c023d7c7af089a1ec470c51b7833e075a8b7c14d1be532ee36886c5197648e23d7c7af1c41454607e80cca237394c12a8064822f045c84551199c3e2004881c7ef06b543d65fc81ed152d421654c86932109349e04a80a11a4d437e34a869301bd43768b787c2a19f195c32a8057016a007a827c10b0bba16bc82750bf847642fa711d04313092ec66af8d710d02359a331c6631762306a6cdd0cf1c4536366c68d9aa19f38e43408dc89b1b36343408da49b6b06d41594c839c26197c6da4251a3fa094464150c18fc605443f04ce399c636924edccdb13b62dba676c6d30eb633b2128c81704a14246900944723c1395e36287490fc605643f04e538ca2195c0ff4def9a1e11f470a4dcf9b1e09646ca4da782a24bba6c8c27702820e848f482c69af7342c6f9847b1bf533ce67f8d8f04b6362a676cdd506e514ae200852a99d7369c32f8dc4867b1d3c3ad86530cae0cf4152924299c74c2c6c54ce18f2645da66bcceb19c1332617a928e89171b44362848a9953195c32a8ca8982f0b4c1c082fa90231b143a4814d029e1fa21adc35b103e20441ad8651181a305c664836110260d446d58c21168236f499b81ed154533263288c0d0da21d6436286530e921ab43df844b088e4bbca598beb25fe2f3424a8cbb829e1242641c813184120463298651190620441ad4ca9a5b242d260bc6510ca630343498c1497632bdc15c8aa293bb175c601481197620d8234bc74f0eb60aac153833a86c320641b043dd9b9e36546c883dd1b1d09c6328865704e207fa1adc69713ba2dbc1ad8bb50d8a0d448de881093bb0d6c5da86cb0da21d6c36282ed2602395c60d865119b62b2c1c281ed1b5e0e5c90d49db83da2b2a34bc6510e9e194c3a4869686b71944329874f0e920d6c34bcc170d2d252e0d081d68d2f306c3a787490f86274a1adcc1b1952194466d865319ce1a5c1ad8cc916dd0d6e3288cdb183632a41a18cbb056a1a9c565933719e20bb434b929326021d64369875b0cae19544a5806d18c6007c4ee85a9028635ec4ed8155018a0d6c1928dee93b7194466d86e705a61dc460d8ca90eb21d6c4ed82fd018e53ec06283a701d6297a4eece010b6a333408f90b493b7194466d86e70da21d6445a88b7208625f41b187dd291604242d485a519991a5e65d82b50686306c654865119b6335c1a88dab16de1a9c56593370d2d1a9e1698771047607b488e910505f51a5e3288cdb0ca6339c671869716de0b4c66b90510686306c654835513b62774368875919e20e8412a8ced0d4e052409b85a5199a16bc6798d559b72) (ReplayFast.packedGroup 6 0x80c21f8db31c2606641948deb02064a6c11682f1215906666e28681071906366b28199031a35fa0f3c6351c3906660018d4d016a045a0c6c18d00d6000c6a686d10d8a1d2408481990296051c0a481a71c3a12643f48c3101ae449a0cccd9902ce1f6c006c0f7015e000c6a6815702aa37cc687800d264a48a4421418d82ce000c6a6857f023635fc85a80af02ae052c0aa8df31b32343c04d800d248d060e0018d4d02d205c46bf90cf1a6105fe059908a81031b14970406b9c3e01ac70e80031a9a1b143a4817f01021fa20bfc6d10d8a01ac0c184991a1e387c70e817f1afe160c3ac859f000635343288657186203640c682031b66188c6cc81491be609845538ac0831b01ac0018d4d01b238740c18e1f252602060a480808307387c0358e1d000635340a3808082ff000c6a6806b1c3a387c09980818c463662035ce1f000635340a5862f1b31003612a82611ca636ca001c00300d637ac0638231045a37643d88db28007000c70a806b1bd603fc0068d65015205fc6878183019a0204052833d1bb1060e0358deb0ca2195c17682f505e636cc6f9827d040505fe0068d650152000c70a806b1bd603fc04f808102fe0332040c02b00d637ac07f8023106e215a006c0031c2a01ac6f580ff0046020442b818d033234c401488311082222c0f38db305ea09a40668d7f014e00340f792e31a1e060c1308def0a3637ca0f3c0031c2a0634011806b1bd603fc0cc8d31005220c4420808110ae031c3ad86570caa1d2498082ed062e033405380ab003e35fc0288d0f0ab2060a0ccc08110ae01ac6f580ff033236cc62f8d7f0156033417693008333020442b806b1bd609a462f8d7e831b01ac6f580a50132027c0518dd91a62343c6cc894b009e067c6e282a7011102060018e15111a02040528099031a37646988dc501a70a9c4a84081800638540358deb01fe008c3a78749106e00bc01680291c263714698843f0882254470c8e210f8e0a9c3d98dd90e56037a001c06b018e1d6c3a480d306321ec46ec8deb07d6000c6bf80ab00d637ac06982ed01024a3a069c1991b3201ac6f583ed00d6000c6bf80ab1bd603fc06980cd10b2231c040834e8333000c6bf80ab00d637ac07f80d3019a214c43486cb0da2194c32b81991296371419e82210d2e075c6988167034603c49f980490226387c2608c4a83334c046d980031afe02ac0358deb01fe034c0668857108a37640f38d0f04b606620f3cdd9000635fc055806b1bd603fc06980cd10b2231c0358deb01fe05348298df28333011404e806481a701ac0698dea800701ac6f580031b32066417981371be506660018d9900d6031c36887590eb61b1432b86550e920664687822b1b660c640f38df32526098409c92d91c3a14b424c8a8114fe16c453e422b800636640cc806b018e1b4c32886c50cae1ec41158203026e0a1a115c06b0eb6031c3a4831703cf000c3d74199800604d46cc400380d637ac07f80c70006028404d80951bb2343c69887b102823eb462f8d451c3e3594927817522a9000e0358deb07da01ac6f58081000605fe17680d385ea08aa040c235058d000e0358deb01fe008c1a4928f118a000c41b407d81fe08b417a834880d706646ec84391b32028407e808100fa131c0f3884100461b4c32886c507de1f6c2d48143028a0f8c687828702fe2a64035806501a61dc422b86e925691f6e31d8e1c87c7376411980a124321b4c32886c50ca6050c0a28d0f1be60a1c0bf83e3210a2a6a21cc1991bb2020403e81e71082031c36887590d8a1d2409b8135027237cc68784991c3a14b43f4825d013a01940218d311f5a167c61841998102079c42a86510cae0664687805121ca05046d98df305ee04d440841998102079c42087ef033234c4021806504aa394c6d98261087106663ed808103ce215402b81991023366407e80cd014e422a3f7c0810136024c6cc8d31033306640eb47db81020bb49808db305ee10e66f9843901361ebe09b8d98887301f404081e710821d3c365843900ca010c6988fad1c3e1fec1ad87ef1c16083e155935c8103079c4208d7f0102343c3d7820f1bb11ebe04e817f2645083e1078d991afe020468781e710821ebc0498d31059a0a9c99681d68f5f4c8c21cc255059d083e6bf80811a1e079c420932504aa05fc1678dd8810335fc055921900fa079c42a820f1b3203f406682ed260236cc040822f058f112c710420f841e45bc05581e710aa033417682f704574c046d9420f80fa04042248e18810335fc05581e710aa366407e80cd05da4c046d982f71be602046ec8e571b2102066cc80fd1afe008c0508835109a02046988f9d05220a4c6e283231c1502060118d9901fa02846bf807d018e1d643ad86570caa013c00f80c51f52387c0b783ef110101f697c807d1bb2079c44580811b8a063470a8841041e343c408814d029e37cc70e83e50e5a1f6c60c420f80c605fc991806b1afe37bc09c8e1c82ff194432b825504b607fc6d9407d83ce222c0408dc5031a21040bf8d3100fa343c021822b1b32019412a8e53041e36ca115c17f1a6201f4687804303ce222c0408dc5031a00b470a8841004603f488d8db30306088c41a884d058e05dc1158e0a858f132403f422ba4960c946b2407d82fe34c40f3888b010237140c6802d0046194432b90e51b66)) (q (ReplayFast.packedGroup 6 0x194432986571a3e112469c85610a7632d434081cd1a4a28fc1528117037d002621e86c501aa00240a0874902861fa4001840125ca1d6429686d11f5a167c0358109009e422c05380d30896195c32890e5012a00e43a786530aca030c24e80cd01d2038c69f8d571a82350c6a7865f0d0214fc65a40e99ada39040ba81d281c700e400186510a02033c429885711da239c0718c8d193e16d420840e380061004641935f19d503366b88dbd0b0635647048e2b02ea14fc17b91548187013c845811501150026027908b01aa034c22586570ca24394018874f0eb6038c061808b011a0a3415582a301d210f40668fa900124f846dd91031b61033605380030da21d643ad86531ab603146ae8d5f1ace2ec40aa81d907e64a2c5be85a50256224a004c00301d2197c02780c3011a0354045908b01a61d3c3ac875b0ca2194c3a4817f1f5203b49ea93e1087a0d6c0048d571a86070c6a74009809e022c3a7808d27c20d6c3ad87490eb24f54001865f051a059c84580a701a61944329800905ee03347028dc11bee070e638868119810336001865f009e422c05380d30072056413b807508ea033447488d91132216c06785011b96389c0ec928a819b000c208840b0a020fcc7134009807200ec32880cd10a6215c434888d267e07cc6ba8dcd001231c408940e981aa013c061808d0556022c071844b0e9e35c47088fa927c2440c72240c381c6013c84580a701aa112c32b865121ca1d3c365849d096612c407480c31ae20ee440091031c21030e32b80d50ca24394225804f2116029c071849d096612c407481c302de030a0e1c0d300061d3c36586d30eb6194c6ba8d731ab636049af81d907721a0447a880106ea35f45be889906b60ecc94540c38cae035432890e50896013c84580a701c6127425984b101d21d6c3a4874f0eb24f54069803b0006100436581ef077220040e1835b01120a341e78ceb19064d7c34080c2879f19442ed8a46877306dc155808883df000c3ac875b0ca2194c0628d5d1762055432f8c9d1981070e027908b0966071c07581c28257000c01386510ca6076432f8823021e3302074c75b0e921d3c3ac93d501aa034c0188003004e1b4c32886531b9a36ec6c38d6f1c5239140ec80e907e6197c340935f149a330447781b710460dd40878ba881d3059c0b680890556383a071c0e302ce05a40ba92450966361a071c0d5009e422c3ac875b01ba031432b865121ca029c0aa81ef01d2023424e84b30962029c01c80e310c623c409586231c5104ae06e800307e61094224812a855f0fcc21240e98cae035432890e5009e422c3ac875b01ba0314069803b051a0ee443282af113235d40748d728773029c01c80e2855f0354155828d02a6034c32b865121ca00ec43288d711320ee41578db101d2370a1dccdc101d236ba157c3cf06ae0ee20f7c0d501a600e401d8db91b9636140ec816903a60234146889701c5074e06e80390006127425984b103de389c07283f310c623c421240d58142028c3ac875b1a4e12ec6ed804f21161a5c06e80d51bc2050c0aa80c481ab02840518ddb0006035427d84491bbd035625d8d270b52013c845800308021d643a480d501ae14b206ac0a10976349c0518ddb0d2e0abc0e980d4855f059c0ba92450966378a06ac69701ba013c84586cb0eb21b4c3ad8a130c46378c7d681bd096635dc06283751bae023415786d30ca21b140a980d51ba641a41ab8da905062c945cb81ed15111a5e6b08fa90c5e378a2c1cd891a7a3eb47224559813601548d093888917122c19493028a3702ac94044c18ee2514a25dc0a101363412245c02f005a371a1c6c0a31a6d09a636586d1262e02240de84ba8007000c1c6844304d110e66d186331b410f8e39392ec871b000c2228003088e0e343628749087205443f1912103320f8a21cc6c50e921f8489081991c7218dc72143ed833e4d1a1f1ce390c7a38fa1c6c44300050d3e0d487fc822f045408b433d99022abc1c18b8e858f03d4a4c427d91322142134c44525dd08ae32886530d5907be7208e270a7e35b20c6c3b306b504ae973812b0a6a14e46b3412b9c4a14fc6b5406b81764b8a006c84b00c9000e0018d4d00d63864006814b0c823662006c0031a9a0034059806b0eb21d2470e8525195204aa006cd6500d638640068e1d000635340c687490eb214940c1822a83cf2a9c55541838da21b143a481e682571b1484580db0916499c618406b83de1b14095806b0a9e3594006874903061fa40c68e1d0da230c422484908307003470e812b0a62000c6a68149027a054c6cc8d7f1a1e03dc0c1809b015e0114071886110be16b492441ef825601ac2a78d65001a15dc3a4844d1c421b143f081998ca2194c4ea412b83de000c6a6812b268e35940068e1d1c32066485a8133045718d46cc41ef8006353409593471aca003470e8637089238520ccc0031a9a04ac9a38d65001a387436887590d8a1d2429281991b32079e0a3814909321fa461841998006353409593471aca00340f38e18801b000c6a6813f001906360018d4d0cae195465492d9001b052c6bf8d9903060032095c06b0006353436887590da6194436286530cae1d240c680b303464d340dd81b9211636646bf812b1c1634c4030806f02aa054c0368e1d0b4a37cc3f48357079e30c45be80d90a4a) (ReplayFast.packedGroup 6 0x213e0b58e749097201458d484589ca15dc34b48378d861b1c25f48338de6499a318c6311ebd20464a092b720dd203e4a7913312c912e6197875e896b12e425a86da86331dec18c4801900215c42b48a42900328dc2b68a3a8a431dec290906c8fdf4d0c92d47db98aa1e840dc83408f8f1a1c853442585b61e9c8ea407f909e23c403f800b08491eee010809f10651ec601380a3020620c23d7c4e50f3243b2377c4230a851a0e3418945094d1a5e3bc85288d03026c9c4429385260a447cb458d9d2e3a3c1478ea68a8b1b9411c82b904c9001e65081ed0ee21bac4e282d304760dfc003920101d2514c87d8937127e03fc118904311460d8ca71851a800f0dfc65081ed0dd61a440038beb0a8a22e445092d7195915165f582d319421dc487e82fb195e0d0c3ba90f0800f0dfc11d82d3194207b43b886eb138a32c44568545239e1a0460b83010b1a08d407f836311a243ac450902729c6001c13346818dd60dfc11d81ed117222841328729195916363758cb1138a0dfc11d82d303da1dc44e18c17060208d407f80ab019e215c42c88c70b1a234445094e3106d16363d491e10b070f541a6454586fe08ec16981ed0ee21bac4bf897d12f2228445b904304ca538c60b830106c608c407f851a8a171dc41bf823b01d243ec1e89090810b08ec1bd93fe80c3093c04280608a0b142c399850484031bec0efc281050e077c10045398ed616cc83893788a5b470c89993948987009c23d917a89773a6c7de82951f2512de36187fc89671db41c094688963204c40780de882305dc0c48edc879f1e841df90ee87730e8c864438da3c207b47114007800e4a021b6c2d3021613742d681c686b71dc48fa43578b925292193c20d20e64f8a08ac6eb02290b1e22d907b27c50b163ba87e2854b1be45d742a38ede4bc2138c02b058d09a61d491e083e3192486d41ef85a6042c8d490b883b31bb48b041d3830a05f477341819d12060473641cd8e8a1d4429641cb8216071e96f858c83871e5476041b7a3d615120c6c79f246d05fe211907682571bbc85f41178086024c00694a8822b1924496889d223903b63b7913c81d348041bf945681cf1e9c3bd82db23a5038e203902681ab033457b83a715c503361da83af15b503160b480f724ad0256836850f0a3e1d7a035c6e92599004632b865523b10026001809b012a0354004931d19ee112c0698d1b1a0610f468883f30d02004467d806b19fa02bc0b480c50852219c98440c5887a344429d84491a2901ae001843d1a220fcc8678fad19f234640ba853f01ce2552008c09b0012025467b8c5f0012026c06a809519ee034c681931d0896346c21e8d110d021d3c3ac86d30eb6194c67e801100d6342c1b98b7d06ae343415583271f6e030e224855a80d700440bf80090136035404a8cf701a6340c98e844b1a3610f468886810006194432982711a02197c03581b7149a072c602406b99fa1d3c36586d30eb619443298d0d06ea05b45be8a4d0372020c400818d1625004604d800919fa035404a8cf701a6340c98e844b1a3610f4688868100061944329806b04e2340432f80110772422c686816d01d62932008c0090136035404a8cf701a6340c68081d900064c742258d1b0cbe33e4055843d1a221a041f98031004e19443298041018634340b68011104e293447b886d03724d7c21481130bd63462061c0030896346c680865f19f21d6c3288749055606dc7db83251a32341c18c816f05ea27f2035c1c702b5002606a80a300061004369875b0ca2195c3a490e500120e341628db7009e034c6fd8dc900d6197c71c80c3019a360c1b980c502fe0ee418d8d511c1a0bdc1ab816d13ee06e42268e3c819b195c32890e51b6e000c20086d10d8a4b946a8920f04aa538403a40c58146002406a80030cae19448728db700d6197c71c838d009e422c3ac875b018a055422692f28187028c00480030cae035432890e51b6e0e340698dc903b2013c84580a708020b1401c803b1112223442b80c3250e35a2061c0e31bf501ae051865701aa194487280091b6e0e340698dc903b2013c84580a7000610041628dfb00721b4c3ad806b06da030c444888d10ae03346b480e382fe12dc6a840cd807200ec94340c383b200ec3288749267e07c412a838b06fe01d48988bac80d7035405186570ca243940048db7071a034c6e481d9009e422c053803900760aac1dc8a79011209a46b4825502ce06f40f88e37087e2224717885d0a720392004c65701aa1944872809500061d3c32987490896002469e8d230cbe10f469980c3089234e407182a51a5e03a403583291a421f1c69480cd02da1ecc63f8a51084603c465c40e99a5e34e469981c700061d3c3ac86511a3e158429d87bb02e6347451f92e5037d038e04a8009089234e421e8d33000603542258d3d0cae19448728d230cbe1d3c32987491a4a1a0407187c119a5038e22587ad1a79033669c8d3d0e9e194432987490f8e34a43d98cd281871124004865701aa194487280951a4610f4061806b093a34cc001844b1a7a197c369875b0ca6033419490511a4a34b41b9935f0d0223bc5be888b267e0dfc7d840cd812a002469c800301aa112c69e86570ca24394691865f08021d643ad87491a52130c31a8d1d02aa34ea061c0951a66000c06a844b1a7a197c0e3874f0eb2))) (q (q (ReplayFast.packedGroup 6 0xc0c16882f91331228e3ba904b0fc626ac37c88c71341172e4c889b50b9212162428991136912164d784c51342231c24242ff8f32098c01380030b520bfc4da85af0b7616e44d489a1134a13b44ad84650ef215dc9bf85250246104c92842ff8b520bfc242d17913550bfe2d489af0eea008401280270dbe0bfc49e893f11fe228ca5287e50df61be41bb898f1342099c26886bf09090d1e4cb89ab0b960d1c17f89ae868f266c4d085a9004e000c49f88bd098a26d43b485af0b7226a44d2901b09ce4a9408f8123133e200c1a389b713321e548c7895a933716a42d685b71352269427389af0d2615bc4d18809297a26da2e5c9ab0b9626844d788c785fe4acc13445cb8b96264426289b48b97008c2e589b50ed2231c49e891523ee17344d245cb804a009c01185c50b9626a44d285d709ba15a43b785051226243c87589250cd21acc2c54997932226d43798997136e1e54a5285a9135e266c2e889a0933709a447c89251202253c4b289a9281a268a134c021004e09a24cbc809135d264640989ae918f009401386e7146d22ee3ca87c491671b9c51d89e8900f008401385b108aa1b8c8c48a4685ff1b7c17f47338eee1f02332c0b701b5120e49888b2868f0094011838128a90bfe01280270d261992131c263135909a6268848284c70bfc4e38a3f139e172439982632892266a131c26913a21ccc17f89c7147e273ca0b8b7d0b920de413189910df6215c40389cc84d31ccc17f89c7147e273ca0b8b7d0b92231c4cd837911760d1c13489cd13221bec42b48c7947e273c17f89c70b921ccca2448bb947e273c17f89c70b921ccc2a989c9282e2df4012802305a60de417c88b921d62a2436f89ca8e670bfc4e38a3f139e505c5be85c9004a009c0118377073a0e7c4cd899105a6098c4e8826905f222e48759027117509a651f89cf06860d1c4e6879b0eea1f0c4e5917912b21a444e48a5b132d098e1698021004a008c13488d1119e228445b826307d60be217fc2ff0e6616ac4e0473385fe16a451f89cf26b628fc4e78733073a266a399c2ff0b5228fc4e787330ee222ea399c377147e273c01280230e660c04169839716f91cce17f85a9147e273c45c90eb0e6622ee8bc89c88e6728fc4e78027204e0e7c4c842ff947e273c01280270046231c5be8a7913360b4c39989bb117627243b882ff13824074937899106ee199ea28902685ff29e44cd88bb13921dc43248a3f139e1ccc4dd85d10df2231c5be82d30f9a0094013802309b64ebc489890f122e43ac44188bd0cce0c0417f83770f56215c4e648bb947e273c39989bb0ba2231c5be8a7913360b4c01280230aa60ddc53e841d1382136c3b993af11760c0253ec021004e008c73081531d951cce4638b7d14f2266c1698a3f139e0084013845514fa122447d88eb122222dc3998a8913921bcc5578773218e2702557ca3f139e009401193af060227041bb90d09513009401387710cd11cce010802708aa29f424488fb116e23ac4638b7d14f2266c1698a3f139e0094011873309b619a418089c113920ddca494a7d947e273c36e86e90de227244c8877d1bd129e651f89cf073a29e2463ca7d147e273c544901d048e0e5c0108023118e26ec03985d124ca39249a292a8918f28fc4e78a89203a27041cb8021004a231c82589c8951328fc4e783970042009c4c88a7d13362a244e084db0ee64ebc48990eb11fa409c4e4877d226226ec22a86f109112a2651f89cf0042009c2e790d124de154c36e89bb139211542448a81a566409a53eca3f139e0e5c53cca3f139e3a444dd8021004a412ca4d89c9118e2702523c4db275d290e180910504cd28ee8738a3a947f204c4e54a3b804a009c51bc7690cd109763c984230e1a17ac22d84dd201a129a12cc25d04b239524fec75928de000a4f4c76920bd278e3e9941e86e304641e1837084431c7c38b822093ab1f348cd40c5815e0312259c2d3096525561c094fa92a30ec4a7742578d6a095a4a5c5ab29bd25162e894b491e316ac90a44c18dd61302066c3b7019903a611d80e88d4f0dfc35348e78eda305a1f1c4c707c5148e32b852291af1dbca6c48c78dd24e8a391c37f0e4522be3748f4e8fb71c7c3ed406188da0182153c2a705910636300818c915b1dec77648978ef64a9a446c77b25590c563bd831486371dec18d43178ef60c5a3a3c7470e921d2c3a2851f060d158e379856290cb1b34a3248638f1e512a0f1c24b03c5212e16994768fdb1dc487d47238ee24c32336c6e5257d130e3e6872280bf4ec49d2400b8da2017a002c6e3274d000623d80051086019c000800b098514fe3bd866c80ff062c07a80a90a7e01fc98a4389871227a451043898fda0df41c489e28fdb28141c189e489d713ac51185e717b913ae2f485e5142101c620e84eb2136118c03884988fb70b941e4824b04321f6c1594341a6820d023c5c7751c9e0e4416b813f0fc912b63f5878f2056194c171879117e21e2c06f87890e6e1ce442587d70bb61f2c90487ed0eea44ac256845b08aa2f5c5e386f920a912b63ba84ad17ca16ac2c5892b129a1b741cb87e2909721644258b7e90c3409c603484b9096482435b8a9d04724fbc578485984762a7440188591831217e40287e30eea037a42cc6fb100a037c3ba8de890a31dd442848578eea1fa2428c3970fd1) (ReplayFast.packedGroup 6 0x3d043958f689acf4b4c96a90689acb3c9c0ba8ed69a4b0284692451b8a3634926b0ced502de3bd2697c0fd1a5d146e052851a9abf1cac7ed4d5d9d7a14647ae4d5b8cae1d7a6abcb370d262ce21efc3df05e2258c59f4d2d9e7a3c640b48ef094df29bc69685cf0b1e29a2523c62f148d22ee53488bb04a1354602b81b10261353e0b88ef094c3204c5304d4d81fe03f407a8ede9a874c849f04a61903229826a0c7271ded34fe74a87271d3534f672e87271cb134e669c809b0146396269cce4d013e3cf2512c4d1099a289268acfa107a63ee265dc81f1a2926de3cd89b683173b840c58f5e909b32ec4264d3782e205d474c4d339f4e0f4c7de4d319d52188c7554d2f820603dc75a4a6f94de34b6a4d8d298af629a2693cd271f9a18b47e34d278c72188c7e44d25a45e48ac74a4d239e7a1c9c7a24d219d8a1c9c7614a6f94de03643bd92750f82526c5344d1f9d023b740c58f429a3b287c34d8a189a23207c5c14cfb92b20942537c44d19f529a6409881f1a2110b621682bf057629ba451c8a314d20aec5474d1989a2133455243e587ca3d1a68ac8131441344640c8c1c9a1f204c53a451b812e3a0a138c2711dc23b5c07e851a99f70364223852695cf2b9c54784cb15212b9e15c88a309962b9a37fccfb13690d1e37f83469a1b39f4683c1711dad340e8028623200d34060d990d8947f096c51f400d801a4dd267ed3e1011933ee15f82b915dd0946904825099f305e40b88f0899ef1cb47344ceb8e5a3b3a37bc6f719d31ddc81e4cd38d8a1b4424a41d3812a1dec0e9407584e601d2664ccc919a608cc1128f9499a733247c582291f4d3326113823504623e4a65dc235106932e617193d6996b3e947ef872b1fc5328626d88589857037c26884cd185512e600e936083a7153425c41819942074c0c04ca19cf23b4c0c58f12993f30a461b93e3188d32765e384c917ad320e07f928099031b0c8a54c7f8eea1e540eb834f0d86430203fc4a500fd0d3e1a787fa85bf0ffc16f4aaf8b562aba63bc5ad23c531c6a4687fc92e71c344b94c5f8e3e1ff2625c81f18d530ee26e9167293d305e0858925208646d480f4a6b857e29aa5d8c77b0ca61e949314baf8ca21bdc36d484789ce1704a5e407f812601fa158c6d10d9612fa075c01301d6022202ec05700ba0ac2068c0ff05ea03422acc4750ab101a61f984a100d2109c47b88468ce70e9c85c810b2755074e0b581d283c3194433993c50032078491a4ba99cf63c2c0b88ed4934b192416987cf0f264dec4d24b9783da447487c91ae971f192c3c9856909b22e1e2118967123241da06ec0dd1e2205a40b88e7e8a373bc477f8eb7014200bc28d4b6589922ac258dcff31efe197c7f84b138b8241d4363937e95ff3c8c3218f0e95c707b42038f80958b1c644e54aaf8bba042c9fa91f89533153419f4a898baa452a540c76f20823ba21c6c2d306fe0e3253ec20d080e2a0253cc7090e0e1c0c57f4a5b8ede1dcc5b24a478c861904800493b86b624ec813426184c228fe32f89b494771e64a564a37a44628c626884cd170d28be517872d0e523ca2517cf190e4e3c7a4f4c7291f9127465ac8ab7000e2e6a4e7c9cf1fd218bc7a649cf8c56190c7a849cd8dd6457a4e5c7970d4a52524e4c5e70bc631da4e3c5e90bca178451746a38cbe1a8a4e0c9d5125126ee26e93b4936b26d456249b78ef60d443e149b5903e2a624d9c3bf24d926b6084937e93570b4c1bc835c93531d7c29284010005269e3ba913086330b6c1a883188a170b4c28549a58d2648024d1cacb09a22ab24d0c4db08aa101c8d794c1134224f431288ff09012686203913b235d267e3ca90dc843f0b4c0f84087843e021a4cdd1ad0a5126661cb85528b7b16f45f085b5177916f62d985bd1781265e04d80c4932302ac664498fa71a11ec93c48a391460afc15c8ae491472f1c15b8afa90b312142ed9196900712142ed94148e772044908917485670b6c18a424f8a9e086e0d19346810f1c6482b8435010e0f14159824f0496494400f80eb043512b61d990d2890b176c3f5898b0b96201440488032056037c25687f50e26121442c8b1c890b202c402880901be12144698775294a1f9437d8a9d0e764784a35473b872e2dfa256c8051012037c24288d30e76202c45192090eea1f944c784ad16fd228e2ed898b1012172c3f5902b100a037c42cc6a924d5121690484850b9e20244058be48e832c9c545920117550d7e3a0835e8ea720143a944858bb62164401880b1012121440588091831216640588591012228c5bf485990162024469920910b20b4ca35485986ee21641ae498f86ee1e8c57848c7872e174a451c3972411217e4048b7e900f202481545cb8e1653e2242d04b10be1be460388f1178d11b621d8c3b282510de06c884481871754061919f0baa030c3d085d90bba40549cd8a308187176c0618c150186176c40f8ce68187030c2ed85d917ba207c64340c38bb6175c2ea80c306050d1e029807486072fdc17fc81f197d030e84b9203043a030c894846d08964692061c4370f4a030c8f842f98f9a525a134c44b0835098e13189b3068e269c17f89af0b9626a44c889b50eea1f442428347134e228c3ef85d1134209a447d88b705f22694a1e88070ee6266217cc3770f32009c00180250046139488b875f0686)) (q (ReplayFast.packedGroup 6 0x370451741a9837a1f4c1499349017a348c0d48a2e85270a4c6e28cba84e3017c512806902a2135430a85c9037a16542d4837704e207f41a3c959011d09c651284d50fa64d2465a80bd12b20dbc44687771a4628bc57c8a3116862b840b6816b047a255c25988d1162222a415d829a844332d40dec44d07c501a602f81d700d22d74167406980be18540eb90b509aa1e540348775294a45e465a86c30dba1bec81b87fd074610fc0de815d073a0e5c922820504421efc1388d9907de0d1c31d8dba868f27e450c89e5071a2812138cf5d0a3635cc2db82708443348c31d8116837b1354512815d248a28ac06e8639149501a62bd805f0c2a075c85a84d500d21efc3dc8cb502ba491411081bd05260fbc148884e852734b465d4221944a07f63968a2a837b3cf47ae8f4907d60a42034c05f03ae13546918a2f02ba491403481a9811a05f60b58cba811b3a543948eac80d3491430a90b509aa1f4c512816d02d601a43fc817d196a25640468af882fb2ea40be408d8e1242d41bb874b0ef61ddc2d28b4315c20d1c613844f0726192451887cf20f101a63968e9280bf1e5476082cd00d215eca5884d50c121e5476085d500be34c40de81b9011a1ff400a86c3088a08840ae85d3118e0e743ba839f26de07f44cf8343089a348c51781a9052610b47cd86ff16360a3c1eb8ae921e62b92149cd3d1f723bc41ed899683532be45188b43184e2b9c3538d1880bf01a42bd8609079252c426a87951d82159c3fe90c9037e1b0c21f844d088a19bc6918d2500be174c0ac839d22e20e7c6ad8205065206a437f8f9b1aee2c6c14783d715a22ba45728ae314cd06a626a8d2101fa06a47e08f711f1e4b447e541a989762be202ac81f00a9017e0df84d5294a30c408b8af905260ca402f858c80d31e5476082cd0f2a15ec1a786c30cde182463f8c310ba6113421f81a9034e1114a5884d51d82059c0a68069022e2be45738dc98e4e3f3a08bcfc70e524012034c6cf0d86135412a82851afa01a408b4dc792b20b2a6e2ca4b17521cb46864ba982d605a43968e7094971cb46e14a2b975205f60be816b02d239ba513ca4b145616bc513417d9d0205f476e48a3885a16b44514a779de629dc78d49ed903e27b26e1cee11d0605f47864dc182d23c120e5c4dd039535a62688a0e9a9b3b744908f0a909f32ec06ecd6901ba213c78842719d7a35341384d998c763f1a25dc727097516364098b1085270a4c2c68d991f750f8e97683e30e52376a691cf611a4527be26889ee9b7b015c66e8f6c83133b940c48e869b773c940b48f009b6f16e42d58c009b0b139ca5e4d83888a124a67cccf91b0639da0d6c1ad0a5d07e66d8831905b607e46c24db38336075a6d8c31905b6416a542c44509210f7e1d082f187be0bc44098a849b5332a42ce82de9b430494a044d158922055466943e99ea60fa468a46d1a23e169a248c6c50da212426ccc2951f210a46148948917790a462db85bb17d1045e7cc8fc7022e0a4475442df8246166c16f875e80d3309c57c858d052612ec72d8fc31f7e1a4c0344d919b22165c30481d702b536460b281631b0f06740eb4d8598aa435a6c1c1751d6135a606e8ed89a0b35d46828d6080bf017c6b44d7d83ba08826b0cd6102ea05a478e487d8892125213cc27921fd045e73281171d51017e02f887d1fb935a66b48f5c9a6710ec0e64d2f9032287a149c2930b19337621f82b080ff3f247618e951cb23f0403f8ef099ab1b143698288996b1f4c07987a1253132969f980f2989f1b1c8e34bad8d8650ca20bd09b082d1a6634d8699189d03e669780f8974f35f469943e987d20f5c7eb4b698dfa125a5b0c23b19492d265ec84cb1791105e3c18417003d2d163c19288951b258c5a28bad151a0cac5c1446988d212fa5a2c96306f20dfc5504ad789a22d2256ac5ad18012b4e5a485af16891d861df876094cb0afc15d8a6495a32b5c56a8ad104ba2b4a526c6c727791b8637086df1815003e0078fea830b32d474e8fe11e42061452648ab894a3eaa1efc3df1e7921f67d1872b1af90156455887d00a90bc61788d831d920bd47bd4b5d82ba09dc0af4a738dfe0afc15d869b14e50bc66c182f305e23afa58cccdd271e3352588c4d117952c2e5a88b6916c209745ae4b0396062c2c58c825d16212e7e5be8b9f172609745d34d839eee3b1c17b8fd29b0300bc01680291d19356e01180270042391a69cd32f24c2356a681cd391a0535367a4822d1e6103e66a68eb301f23aea6bfcd7f1eb23d5c7ae8e511e923b841f9847f046203e48bd4d7f805e00ac77f4b43899a2d0a6bec3d707d23f626b7cd6f265630221efcfaf1ee20f7c7d04d39814234e2681cd39014a0274728401b802e006a356c6ad149a33ce6798d029aef2be4573c2bb15cd27b64f682b913c935d66ba816902de3c226bacedb02ea3caa682c72b1ac933ce3168639201512f621f84bc94af338c67989b48503000c1408d051ba637941308da894a313342688bba949b295c5288699149927f63a489fc9ae73af47ab8f5d1e1a3d646a693509a634c9c308931694af1a6c52b418b831634c40b881791e05062e0c58e82949716b42dd8a4a9ae31b24a744d6f8d364c4a6b5cc550f4233f493d9326950b2cfc15f8a8499fb013c67e92449acb35940b4816f1e05357e6af8f9e9ad3) (ReplayFast.packedGroup 6 0xb7c164844d07b109fe3ca87fd0d9e1b0c3bd8289061a267a13cc13d146108863af836b273107d61849260837f1f7c778400b8016112402d857d037e40742e78d87059e1bfa0dfca6900171124226800a837b166c93e405f9a46125c512400b80b6002c0a1805e811b030426f9113003d017e02f800b037a01cc16784b280bf016c0058051093606f43ca87d3028206fc0a191231462017c3fc808d0b3a32a408f81f50f7a088416682a104f64162110cd23022e0f9c14841f59952166c555408d801606fc02d8141028628c453b405f8f2a111402d91230dee05040a194370ffa166c2ce811f0d861b3c38f843f059a0ffc7c681f51afa4984866400b893606f43ca805b24ba1f4c13c805f04421fe41f489a702ca165c30a808d00161d243bd87770f7a09fc02b820f0112348c94b82050c860bc2046c9a7220e37548438ae122e6348c2a5808d1976343c6a7454b9a4632ec24bc72d1a7e1c9c0b88ef687d305141b4849709262da454286f90a960e843bd8aaa84f309e46c88279037e0fa43fc849b037a1e5402d87d30c2a05942e987750fc6002c3639107087e45cc25f427987d21fe402d87d306d22a342cd85970b3a2be43a4877b0eea0e8413c83e900b606f40df8a8d0b3618142cb849b229e2be43ba925d022e0a4469186391a4602341f78d4f19752be63ca87d319522aaa546c3e900b60da43ca81bf0ff2126c3e9861500161dd453bd4a71581002e005843f097e083c6a883e301810fa624d81bd0f2a016c3e994370ffa166c2cb859d0d861b2c38f843f294a06fc22282cd07fe348c08b829125b2137c3de83e90e4e2e9a24dca7700b61e5476081bd0936050c03982cb0965126e53b805b036a126a1f3c3e71e8d29de02d8795036a1ff43618ec10c1206fc16683d995820d9e3ba87e3028a1f82110d4370ffa165c93841bf8f2a443a0decd8700b7112402d407797d216bc5f0405f88ca470202dc95900ee29dc0eb857d0f2a017c166805b089a1ef41ec83d7054a32ea02dca77059a01dc0eb857d00be0a9402d8d31037a18548d5874b044106f638e81be80b7017c6c185c700be29dc2be82a5059a06f403b81d70f2a1f4c30a94370e3a06fc044805b002e004c37e86f509ee03cc290815b1b6232ec1d083d706ce1ed2290c57d01b61dec20dc44d0f8506fe230827e80ef29dc2be87951d822be402f82cd163601dc22687bd0836460c22283c91a460a9403987951d821ff436186cd29d60dbc4db82051a1e190c7d78fcb07ce2a346ab407780be29dc2be8af900e61e547608d3116360f242be87951d820b343fe81bf0d861b34226844522e219bc3e18d2329d63be43bd852100ee081432183de963715f43ca8445069e053c77c4af980be29dc1e4857d09371e543fe844509352b9e3a4875b0eb244b2571c3d714c12b8638e9107210e0b2a53bc05f222234a24f7c6fd050d213e36194728a37349428d47b990262e0a02fca7700be15f2138cdc304e205ac68342719cfa05a4738415f8eea468a02fd4a700bd01a63e180b7060d017e53b827100be01a451885c90c2a11343ba87e30f2a468c22481bd03ae1f4c21f883724722b8c0ad4069889209c40eb8069268e11341eb8cba80d3017c53b827100d2181422481d71b2249140af87b9044308844f7415f80be29dc13880690c0a3644922844903ae348c4278cba80d311240eb85d31862057c9a3806884e31e5453b805f0fa652c43048ec109aa0b340de8ae1089a09c42e9877515c726dc3324271946209c2570ca770c1252c426a87951d820b3456a805f02be174c3ba81fd0fc52b5663f8ad1889a2b062e9827095570c743e1480d88f2203440a881b18c920365a4880d179529de2bd805f214229a2034c06919750f861f383e11e69299e55585ad1581292e56a8bca94631dd43f242ab8556023a1ecccb5064a0f621ebcd23145e05a41eb8a2b8e5a35021ebcd231a5a1ca41eb49ef835232ea25dcd6f102a2c6202fd4a700bd12d669e872919ed017e02f8449097611342be851909691f7e3948f048b7b0f2486444bb8b7a017c2be85cf097516f602f857d0fbe16f44cbcb5d1b8d16f62de89218e3e0b323efc05f0fbe15f2427c17d0e5a03e23efc4bb08921dfc3f086c30b7a1bfe22684b28b7b11140e6834f03ad1696690872919d512ee534805f80be055ca538449097516362de8be9179616c460044bb80be113425ac1490967045c31d8d22818b35747e38f011e4a0fbc06242719862045e138811687d71dd41ce866483fb1b0ca0140219a06348c79e8e510f7e00846bf41a9945607f45258ba91a1905f66918a2f02d6023207cca2f02d634fa034ca770e5a36ec7ae405fa94e15ec224805f00d24e2c24e81bd02fa174c0a887750fbe0e7c0ac82211a0606a407c8959068e0f6c6e289ec87b73a547618f191de203f449043479e7a370c4f641a98e3a1f4c4ac805a81f315ec02f8069093a4e2c224817d0ba605443ba82210c8605640fe8d691a06348c3df80f912b227bc15d81a882fb1124034871d02fa31fca52839f02ba1b1c91c827f887e12fa0d4cd4d1d0105f62bd8069271630c422481bd0f2a017ca1b87d303ae05740d4827f1d523d740be8f2484ff1f4c42792a104e31cb46e441a9a4724c9c13f8243096901a6a53805f00d2054430a84d50b9209c41a381a887af))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31615d82bf14d902f61c5837f171502d6233937e801f008c465400b801601540074075940a27944fc90911431017e0f2854480b7258c91e402198b6314a007c021001e15f201bc0b517b5003e007800b006e4e6c9a3403780be003c28c851f0a3a002c8cf8021006e113402d82ab059e4b548d8836a80bf002c01b81d700b749cc1664037804200dc2be4057a4e6070201bc00f00ae4d1c28c80210016467c184844d006e45e49ad813d0892348c1eb86ac806f11240058021001e0c242268057268e2b8c8a783c1197500860058293001e00840aa800f0f2a002c0108057028e33f402d402180ae002c8a586cf0d86003c0108157050e017c26a800f001614640a58157027e4d1c226914b0d860b1436587d30f2a1b3c8a683d713da26dc33280db0e9a00dc1b983888043015c005914d23b601d401081b100b7003c9a3800b07be11341e0402180d2002c8a580210d9a168c36194a5089a09fa010c00b22961b342d180750d8652940078057268e10fc06384f90a3a213c26a8d03017a016c6b28020817b13545138a25018901d600781330016452c36685a30af60b7c0da405f82aa0b7a007c00b001e01563d09014801f2564166805f001e01d402a844d07b60f8c02b81f880ab003c02f807500160154936929f035a256498b83db0fa61e548a586cb017a0bc43ba8057059a32ec6918a2f02fa03e4395816a816b2e4c1bc8b5080ab017c0a7800fa94e1124007800b0f421fec2228ef8801f112405a807500be002c02a816701e649b46b583250666029c21f8d81001e146c2be844d09f216946918cc92921003e03a805502ce1e84005926d136603cc05f87fb0d96223402f8d6b233e1b0c29785a1202a0e8c197832512b202d42b3814d0fce113408b85a5001e163440d8815060e2c840de400f80161fec36586c3202a059c8cf87d309f214348a984bb060e06140078fca80ab02d403a805f001606042be844d09f216946918445039a1ffc80a8cfd035a146c02a418180be002c9cd87a10ff6053436187e714c102d603a800b0fa61e548ed902922964a7c0d686c30d9a1b2ca5285a3017a4a643bc827e80eb0604005836700be01d40c081430612015c00582ab07b6062c22680b48317062c02f807500ae06042be8517059e298413d82770fc501d602f80570016062c03a8347035240521a3c3090316002c8cf8075089a015c0c082ab0afa444489c836a80eb0d1c0c5805f03020c2402b800b06ce002c8cf82ab089215f422680b500a20504891807521422d141b5436788920d9a1a3c0570316017c2be83470282428453043478612265c0c0418b8016453416681818016017c1848181089a35ac1e041818302062c02b857d0b9e29820d4c1a9091a07342be41a987b24d520c5c449068d0606224800b2052017c3ca8cfd06120f840d4814303021cb40c543e18016017c8a586c300ae0f7c0ac82c519750f7e8a586c3294a32ea1edc48f09a90d9e1b3936687b334cc2be408d87ca02321b5c81314c22c641b543c183021ca41b5ccf91d150d9e98d84bc85570aac8a0808e80bf529c224805e80ab015451741f9996a145c2be405f80be15f40fc83478dfe0c2602b81d6860f187c7e84185830a20346af41f98b9e29a402fc05f05ae002c02f879523b6452c365877b05e207e20e3c4db038d0bc63e982f083f3017c1a8879500be0e64005919f03f10bc694c929e836306c48ae41818302347a02fc00b00be452c16fc6cd0d86111443e405f8016017c149d14d059909c622a8538830334dc9c98ef4811b0f847a3405f889a0604005914b0d860d9c138800b030215ec8a586cf0d860a4c0a2828705be002c8a6902922ba452c36187d30f2a476c365844519d206b436684d50ba6081409181250b32017c04687bd07bd0b7e814811b04fd0a4e005857b2052135408b881f052109c600581811b66476a0b5c16f02d63ac20c0c2710016452c36681810e96169c3ba857b0ba6057213fc4d5158109c6005914b0d9a06043a5857b0b4e453416681b4837b163440a8b0316162e7c9a9823d11a222a48e58c7b18da16c461641b588922b520c0c00b229a0b34005902909aa060421f914d23b606f43df8d23064a0f24682808f144a06d20dec795083506d60d48d0302b60a4c1cf834713da3f247e083db094a3a520c0c00b23b60f240eb40b5830209c43938d74811343dc909405b944a1cb46b0939680af4e6c005c05b001604ec02b805b001604fc034c4450892124a02bc0690afa112402d800b016a147c28781b50c22181421f81bd00ae340413f8088837b1814308871d016a1f4c66e8837097e36f436c8131027a25bc3fb81bc84ff04f41e041b58016016c09f81b519521e8402d800b036a143c2ce91130a3e1f4c3af8221824649420dac7a1036906f63e987f9044106d6005851f00d2016c09f8615036a1ff436187e114d101a602d800b0276016c00580b50af601a40d98057037a18146809107011106f686781b3037901a6005805b016a15ec06d877b0f2a1f4c13f871d0c0a112421f844d19ba12fc1fe806884ff002c02d80b50af6036c3bd8795027e1f4c222843f1b52016c13f81b50c2906f63e98795016a14846d081bd060d09fe005805b016a15ec06d813d0f2a1ff421f86c30d9a1b2c38f827f0016016c05a80db0ef61e543e9844509aa) (ReplayFast.packedGroup 6 0x2bf41d28b8c93d327b49dc8a1c93bb274c4e4cd2f143918863108afe938320745d249b3a7861f824d4c0570015267e79f863d1e791f162bc87c48ac3158421d85248abf157c4cf875d0e69267e3a2874b0abd265e15b8abc92f71a94674496f848a44a24a8ca65276d14a62738528924f2d0c8f741df8dfa077a29bcc47099231e2299c5330a6d24760f686eb04cd23ce40e8cce9197207c5b7417f8f2605fa341c75d09ae108c3c990c521021a0a451c8a31846134463948a3899a33ba43ec4d51fd121ee7fe853b1e0121368888bcc906f2704854481589aa12ca406c45b293e30ec495863d25611fe62168bfc8fef137426d8bde8fbf0ae457447bd856e2ae20fcccad18c607e466d47a5961a206c58747a3885a2c3221ac64b0e1e0be210ec7a527a24da421a821c83c31ddc0f0476985722baa3b0c40716f51aa632494dc885f1c6421786a927811cae3c8879318291c9e14a91ec8dff1f3c169877324651b3e21186bc80e31bf403846c791e61a7a35ec793247e4d3c83046a38dea1a8a341d3c720fd164e34185928d5b1db40ec46a3883a1e0c9b0414d8846053234cc2d30ece1a0e3e786bc8c471d3c311434787660d1c4ab45e58b8a4ce2094c7590e9e1d6c09493d48b8317042f243e794d20f9a04bc231012e320a340c5b70b5a2f82338ca51193914ae3a487590a56000a178c0030802334a156c2ad0b720bc231fcd6f180e53b406f46238e921d6c3ac89a8855b0ab465544bf97ea2ddc1c08b328087010c25f837d070e27da19dca25067512e6311863e83c312e40f046218c821882311ca470c4518fe5238f650c563d6a027c04f264e086400f46398f36168a18bc2db062d18c61da83af16e1188e31e86271ebd188631e8f0c8a2f145c5fb85df17b906263218fc4808727e4510838114090036021800c82ef05dc0c48f548403154c93482008c3f2a9c533461d8ea21492301c6fd189e428c24c8249048a42c22f2d47d26fd16ee37c93dc8b4b119423584d484d309a426a449789ce1a5a13fc27f092d168e3bd92628b431dac3b4876d16a516763208e3a8b3728c406f44bb8c921f3c169937b204d12d625a84ba8b3317844ee458d90122fc22b2ca93136a101c547421f8f9e087a2a5c80917f9147e28f8bdf0ae22fca2a3c8091675151659a894f165914862a383eb85b60d444ba879b20b50d861b083ea8a3f15b42b48be6897f282c1bc8a00896712fc48e44ad895a12ca286c779232912ee25d850d0c5218b47ff44bb9ec63d9c3128f5c896b12ec25a44b38966189c3178f628a3708bc35145178bca17845e8450da00618fc80444df8b76288225fc6370c7618cc7ad44bd8ef245b2256c621095912d625a86311ec912ee30e86230c3e3d6a25ac6350c724002259d0090c823d9a13ac45b124e09d2256c6330c763d92252c4a50b7216ec61b44a598c216dc655449b900a2ffa24bcc630992321a247c00308fe11e4689448d891a324c2d68c38891b16ac2db8c488823233c45b88d121d607b41ffd027293a0c021f5d3e901bd0fa652585af0b762f0203bcdb700ed05de0bb817302e23a9a0bbcefb02ee39d21f3c9d3096230621f2cbe5180e101c5e343e18b9232a21efce330c86368a1edc1cf1471087610e801e87b30f1c83043d7a6a623549f143c187520eb44f543aba3c22a5a1c6cc45080e33021c5c3a50f450e2626d908f27c50dae0848b6086cf1a9437b4347a05e12b21a0c6eb07190cee51484c914650c2638886f1047647848f390c30e6e25ea183d0eb204d0bc62d58cca855b16bc64842a1a91e1f8208bca031a9227da02bc057022e0e7c167427f89a2133461741c78762413a0dfc2a1055a1b6a0d4c3f30851015e226805681cb042c0e340578892015c0a880e50a9e06a43178d2281cb03940ac805681cb015c25a814502a2340c072416f903e202451140e59a4614c40b78a2f04fe06fc07b80af01ca217443d881f03a909fe51580f7015e0394268827e838332a4618405780ae075c0e042df89da40e20b7cd23145e0f5c0b7854f0351000604f800085571d741a042938b56328213dc7cd27b509de2f489c883f316c454041bd8be625420d2c7a10ec105761c78670829b1c3434140f98faa4ea206ac7d527ed033636c909280ff3bbc2088e6f02e63a02034c0d5019a0ec41d58b8480af015c2bc8353073a29a202bc57914d201a40a9917900d207e40b381bd0f3e183c939919f29a64fc467e86c3294a1134224814d1a46015c2a88cf31ade0e7c5398d2701f101a6034857714d201fc034851f04f501a6224806903f2180c568815d00fe0e7406d80b920da02043e883eb087e09dc2b2415d8f3e1e641b0407f80fe07e42bc815d034a502c1b0407f80fe045e2bc8a6880ff11240fc8603088a124c0ae8579089a045c21f925306c2183c939940b1146068431b807e84ff4354340427b8fc21b0c2bb827b212a0d8213dc57704ef183c1b041f9837a502c0cd81c188921bfa0dec57906c106b637e8a4d093103e607c8e811d723cd479e8f3b0052008c07f84a1035906d615283a0835b146c7408f45109a48b20d4cfd113d2401a0c5c6170c3611ac9bf41858f064a8a0bec17d200639ac23d8ffa83030eb41d48adc80431a64010417d82fa398c23c8e6682fb11f423f8ff682d74b4c8c9833a81f33c2c78a872b1e19)) (q (ReplayFast.packedGroup 6 0xc4f1409580060252073c00301cd0a1e001845c850b000c43942838006474a140c003273109860018f6c84b3000c94b422f80061452115c0031159014e00180528183000c060420380060c120f3c0030639074600182d88383000c446419980061ed20c1c003207505e6001895a816f000c05b415d80061a1a0acc0030db5054e001875e803b03bc90e400588a2001426588f9120212a200bc017003a11bc3584151876e2bca0a1cc0f15e21edc603413b82763a140bc81751ce504ee7578f64825b3b3427f8ff6818b03143b48a9482571dc425d40938b560e2202bc5ab00ad0036049800c81a713a425e40d18ea20aaa05ec5c50b7502963bd815c810315e495c406d8ee2269202bc76f134100862f58c3a802308b40684009845a2642001c05700120204001400988920082001c057195204ec0088009000610043288657092230c44fe80d90292051c9498ced091e079c1018ad3017a04b2010c06d00421d5402b86230022098409586331c7d01b602b8ca90eaa188c0088009000610040c1402180ae0204008805719521d543118003080230c422584908023015c09d8e4300ae029404081988013015c001840102b2034c0ac844900120044036848f004101b632b865500ae0024008814313fa035c00f80d91952000c362874902a601b43f48ced0c3e18ec6cf8d9508f202f4569414380ae194432981c1028616dc2d681d119520542008c009027618ec6d2400982b21124001805702b200244fe813b1c8613e420086510d8a195c32a87491c66035c06c801f008210fc71383f3131e345c0a9801100da1fa47008ced056234ec10184a11aaa0cf2004c0571b4600240ac80a5000610042be8531089a10fc2248e271c66282ca648d6d01ee08bc248822a845f00bc00180571c86009c264847b055e345c4768829046608bc6f090311b7108ae02b80211c8505466468695191d050e02b80030ca2194c0a185ab03a232a40a841d1814a0f8424641c180ae07020acc0570871008605286530ca2008462890df18b105461c686951885050e05286510ca630ca02bc05703a2056202bc05702ae054202bc6c50e9205648fe81590d8a1d243f181590286029400186510ba2173c1ce857d06a6015c97483e482b302941f341438286054605286c50e921f8c1f34143814a14ac32886530276369c0ac814502a2050c2e884d506c244bc4e9851f0c7e38fa0a1c52b014a000c0cc88a71c7e356468d8d891b4a28bc27f855882770294115412b814a19443298c35025504b617880a50006100432886531af604ec704802118a104ae05286510ca63262094c3830255029609680a502861b1442b8258814b029414181390296053c17880a502861b143a481d70fc615ec14081290ba50a0e0018401050612440a186c510ae1d543118ca9186238ec31e8e3285071d3c3a480a502861b143f1800308021d643ad8139029652cc0a782f10ba64f540eb82818e9e1d54140425984b20292140c1a703462b9a130ca270005050e05286c50286529412cc74f0d960d3c0eb414382a2029209dc0031b5e197c70440d388921242052c0d3014a1b143a487e319f60b32069c13b000610040698491089228aa069ca2b089228ac069874f0e92106a069c0d302760bc451587bf028601cc4b14143814a000c200875b1a2a0c6a069c0a501a60f7409d800308024c0468a86c50e921f8c6a28b3f10262cea069c143260228ac3df83e30ca2034c60341438da61b14052930105061d243f1813b05e21d6c0a1837300b6289209dca2b0892098436986c5014a09643a78749050a1f0c98c82830fc604ec85a83df0c76187c6e78d8a82774c6409d83df0c7627aa130c6d30d8a029412c874f0e920a143e19319050628ac328815513d60a042ce86430892000c3288d1325ea098497b4285889628ac05286c50e921f8c12c87bf25d20a141ef8ca907d10a1600186d30eb6194436286570a3204fc1b98155050e07fc18a805b1b5e374c685825b0ac909665158449014a1b143a487e3050a0f8c12c89fd094a0f7a12cc2850d8a029400184010da61944185828712c6295c14086430b3a096406989b4861728ac2bc874f0e920a143e18dab0616194c515828507c61b1405286d30ca20a0c91c8cdd0b86034c63e8cb719a231444078cc2861728ac142874f0e921f0c0528ced1b560f8c36287490fc61b4c3ad86470ca2194c141831b247233740698c9b18fa32dc6688cd918a22eac5b189b523fe136438687930f920b4ca2f40a59456112405283df0c7618dc6cf40a582ae02943a787490f860a162268a2a814b051405240d38006100467192f50cbe4bda052ca2b089228ac3df830b0ca615e421f8159014a034c4f68a0103a34cdc16740a5891628ac3df86c50f52000c01384010da61944052828507c6295c97a92f70a36197c0e88c0693d73354001865113d50c2e00184010e9e1d643aa86510e920c2c69c459d800619446858daf147e382221cc4390c761672517c74f0eb21d6c3a485d309aa18149ea4a2b825a4bba513c4fb0a02354a4b1c00308021b1432b8fb4814b00246cf80a51b1d016e02d896324762ca2512d1011b29034e3a7875501a60ca4573434f869e0942505ce411c6618b46d14a0184a2002c607881719c927b66cd86431b1927ae6c58d9519fe09846d241818302) (ReplayFast.packedGroup 6 0x2cf45e487730b9216a41cf815f03f2412c5ff84d1181215be4788627052102de05b80c102b515960eb81608ac312742ec887c84bf0ebc12f4541a252126a286c06921d2288a25fc81d1679126e3d3830a8737172430343958936300a100c48f179907e61cf84bf072a07e4a2281f9072a080493d839b17fa13a61e490bc87370e7c1ca815f203a15f427481f927ca13545e3815f01be0e6c63985d7230a412c63e439b8b5615c419385d9099238b41cd904b16c62eac65b82d30f1a20da1f2c39f097d0e561cf815f06c10cde2478c6283f307e41cf92530b9212fc5fe41f9a07e27741cf84e90b5640fc06f85710bba07e419b8395021647cc25f876509b624a44888503203a412c1f243958ae2281c5c485dd22ea412c5d541f983f21adc06f41f983f20a4e084920483f313a41498571203a0e7c886904b072a0efc0fc4293872a0a4c90244e9a03a0e7c5f284bf82be274a100c39f1d2201cc9328201059a090c3ed92a8840301cc2e8839f0401125e5de881f186d0226228807b0e2a08f43e782b70de21a7404488a50e7e408a1decc91103e2f821bec3bd20490d9e0f2866c86b30dfc1a341d188c6074218ec57d09690bc616c861685231ba418e420b88d6167c09c94ca831b3ffc24b850d268e10ec43d413b8f2a475a096cbf10f7a2c22021c4610085036e308902907cd010e37e8158806f1bf40ac824912dd005e3b993ce800b016c1298251006e0014235837d09d215842ce8bcb167e0b4c3e7805b0faa53fc302871d17d244bc00584bf09b215a402180170b4e13d42218ca521962ebc605840704163fe42a08efc80870df42ce84e9000a53fc5f48561225e12fc2b4800b0c0a046c297804303ae04ec62a9172806f0014128912f06fa13a4002825129fe11ac30294bf087616745f4871d0ac215945e5805b0faa002c25f83670ad2178c7fa8043080e046c9208c0b002e13d48658bae800b0df427485610aca167426a8251000a00dc300800b097e0f9c06d8be9052215a47ff40db892e035c3ca8179092e12cc09980b585ca02d201bc00504a20df42ce803717d2451c366914b07cd00de00284d506fa00dc27485610aca16745e585b7295e400c25f85e72846010a002c4d504a20df42748561006e1c1c2b2859d1796016c3ea85a90b862fa42b780430bce0f9c3ca835906ce04b406d8401000a3154a7940db97d22cfc7fb840718161ddc37b82f10f7e036a096d0892002063421d906d02590d9e005917d097d0d661be84e90ac216742b284d504a2170c5f4803707ce16a43838bcb0dc61f3c3008597001612fc2b494c31c5a3c8c605835906ce1004823456f862609421b3c05b04a20df401b859d17961bdc1b38691182615bc3c284be8b3b0df4274881f0ac115d68e483b1120640b481a456596220de456b456196da0de460c44e986fa34445d9437d902e0df21f4c5c307d10df61be838109d22dfa1f4c60907d113a61be83810f71134e2e189ac896f14fc0a9437d967e204c5b6837d1675106e11e841a871f207c5af43378ba2494a18ec4db08aa462a129d19d08864c1a0e9c33703a64d1a05cc631179a0e9c5c640038ef645ac65c92fd071e24343eb831d06a20e3c16b87d7000602e44ba879b0ef60b8c8b593ad0d92094c18284d3067e0fe44bd93b2882b1dfc2e782a085b3173c16c405380a60182197c8d518ed0b663bf84b7065e1f4416c879906c10b6620a82d9222e0d8225bc32f0aee0d82197c77f05561e7c25b8575065e105225bc77f0f3e125625b87e0882b13942b042f38aee002a138c6ed04e10bae3a2861c83a70cbc0e94269a68e02cc83690630a9a0c2a123c8d526a506fe07b9230823b02cc9a3832d06421d1c2a68152803f007c1c993ed203a094206dcecd05e63f7a00fc393003e4a4408c80db00e604740eb8164823b0e4c2e892db04a1036e06680da803f007c066c2eb023a3c1a00fc4e900e60e4c12392a9019a429437e87d702420b3400f8259037e10548b184950e9a09a22acd2d327390da63bd90650e6a0a4e1d1829281bb03741b48ea083b3325c5f58b59070e076229bc6ed0b421f72295c30b05b62a6228dc00b0971146606c857c8a2b1c749c594f729790e2e08585f308b63252155c4e50efe0aaa044c3a501120e2a274c2e31e0d08ae3cc822a897b4ecc18c441b8f26106a25dc23d07624134466913e85071e64141435fa086042c1d3835f182d129682591a3136912464e988191791123e405848d90122f1a245c39720950a4e084829288bb2efc40f8c3e8873163c22689b6885b1e643bc84e502a5109611d82d306fe2aba20dc4230c961f3c26e845b12ce250c95d89030e4e1aba1f9c53709a2133461243e982364db21f1c707125905fe83e817e863b1e6c3bd830507d50086211802086370c7418d430986fe0c221f0c07b1d550df61be8387164d0a6e03d88a9120e470c396829a87bf042c3b582d307021f7429c89790d7e509a1eec7f9085a265c3d143b78fa21bcc0f0438d8dc61bc454e42bb857629aa1c4c95913c10e0ea35904a869f08f48b2873f05f10cf60268a28829b1e4c0a6431d8bf617f45e8431b97ee17e45ee4003800618e218ac00325850c2e00185a2837f000c0df41d38006074a182c00326e50bc6001866485b3000c3f742b180061092157c0030f8d09ae001826a8557))) (q (q (ReplayFast.packedGroup 6 0x1f342bf84dd03f2220c2da828f0a7a16444bf83f7021a043c47e882509021224421809f2645056e42188dd104a0fdc24f867d0855032e329806b00ae003404187710b62056a041c15f05a61dc432487cd187a136c44187892086197c32e81e50cb215fc6348c4d07020f7c3ee8a2d12fa244428180830d7e116c1b18c2f0b0e535c61e8c69189a3104306846d0ba63fea041c2d30f9a136c441857f189a0e043ee897d07be1e244928691204214e42998c41010624b433b80ca8107310408485d50ace28b411e808315f9032e62e92030bb230ba041d33d01e20714041921c80af01ac3488181047a015c0658afc80af076c4928181047e090435f86b50ca60b4c3b8865900ae27144e182150b6a0e04147897f12fa43ac45b866906020bec20180ff052202b405585908523209c99442158afe07e20c0c6530cb215fc0c084db092e08544bc8290842b060426d84970dd211544e189c509c6138432982d300d61dc432c86490f9a15fc821892d03f216d41c089550fba0d8c4be810f116e239c180823501fe033c4298891104220e433d82970429060632982d30ee219243e681db0302220a0edc00d0ca619642bf893712f2076c8d7829183f20a3e2da83810a6d076e61e81db043f057c63441db85a60e0488441818ca60b4c006806b2086076c0af8c69070206041ae41db8f1201ac32c86490f9a15fc22a86e9125a19dc0ed805703f3199465841db8dd21f343248455125a1c04329892505a601ac34887710cb216d41c085370b2222cc4bf897d021a043c87588b7235e19a418082fb138a329c20180ff019e1a2c429820703b620820c0c35503021a44065d26b019331743498c62801b01ac32987710cb219243e6800d13a2136c0fc89bf137a2ab45c686eb03da0b4c1bf823b043e4474a7182670466032414880670196210c1808723112a22e445a810d21d6410c441866923c210144128839051e0dca10fc37f05a607b437584db0d221dc444f88a111d622dc10f897f0cd20c0417d87890a020d0c3d591cf18ce42cc63440c984760dfc16981ed0dd6136c3b888351052210c44882d501920d14133889f113a23ac45b821f20860bec1b187ab021e003c41783730cd220ec202882086e719fc10a43458522019a16ac23b06fe0b4c0f686eb0ee21c8c521810f00cd0a461bf804508be191a0fcc659001a2744329877104e207e2006c00d022109c60f682378dd2015a0fcc5ad156e056e2b7862b11e104465e6881f18c5003632987710cb215fc0068ab707222fac65881ed0b6a473c4bf88a125ba2c1c12691e910ee04240fc81d8801b1ba4329800d0cae2a8a006c6e90ca61a1c088800d00ae16c420386e908aa0bdc46b891311fa268c2404111932a264c2d884070dd211543b886591dd222bc495892903d623f448884890902195404f88311082019402384c313b50036343865300d61ba402b8993132a09c456683970b62101c26d86e908aa1dc432c86490f9a003424488fb11f2244449288d70a06250417785d513aa14cc3c48abb08da3f9472f814f0c523d2a006c109132626541388acd072e16c420386e908aa1dc432c86490f9a018c08882910902159c47d88f91222249446b8941018e0bbc2ea815b13aa14cc3c48abb0abe11b419385dd236e003474f4111808a07ac0f48109080e136c374845506aa1dc432487cd013e0194421883f11ba20d44348345019619544878917124a22f44a082fd05a20b541b98825022208dc1fb85ef0be624b433c842a84e316c420386e908aa1dc41c387dd04e225fc4be90eb11fa24448d784891e2e19540f58045013e4382343c6e90ca6195e0f6805680d701ac3438656830306045e64687903e2f32336c5ef277d01ae32b86530ee2115433685b109a201aa336c6570afe196433288131961195e32b8cac8ccb0eec0af89d08caf318c26d86530ee211542d8881101da1894035465589b616c420388d70202140a329cb590ca62d2c32c8a5b0b6245d431582908ca7189c5ac88f11695194611d82d3080e038c5cb893b126e0f4479c464789b608ec169872306c6234446990eb1056409c28085908c7f1004813463988022182318c2f30275188e1cb90a107770eec727811904550e4611583bb0c464734656422b8776188c1de8be5147218c41c88cad075e1214415822b28da3a4424b422b89ae08ac8e24391872228c48de804d190118c631189d317c90eee311839707762f945ab815f156a0e141cb8b0505960adc84e81d707b63cda311c15f0c3b187440f848b17c5187e1d1885885770aec3ef8a928c3b20241de881f15262fac30e861f11421b7c324910715d21c2411c82b905f2125c37c89a7237a0ddc88e8b308c3b2a4c36f86490f9a1874509861f220e2ba4384823924422f3c266845b12a6470a30ec92b24f62f3c2ec845b0c3a187e40c8be68c3b0f0c3ba8795092a04bc2d487f70b15181e40f8b9c8bfb17f440f92168bfb1ee45bf45c58b9214522ddc81f1731169e88888148b472b7c40f8ada8b43168450f83b5170116861d783a9141114361aa806913ea14322cfc4d90c961e4c5c343c180d20f0428643e5848a3b8a0afc6fb287a057a1cfc819167907e62ee8a3d145a22bc529415fa4a640741cf815f07ca167c5f3881903f1167e0fc88190b3d0f862f383e08b3f17441cf815f07ca) (ReplayFast.packedGroup 6 0x112c3128df8806b09ac23383fc8013002401a8dbf065203d201ac095001300d4327864b001236fc1098891005a00f46c98d47004600cc2248df9014620a201ac64f0c9600246df8213113623dc075864f0c9600246df821311262154016803d1a8e008c32693771af202ac41180451a12053c6ff80fb0a0200d2004c067007a351c19483310666379c18b8ded0116364c07e83d5088a4ddc6bc81030e9600246d681dd089a4cba081c03319ea192c324857d0f5206641a68e070d8e231207ec08b1b2603c40eb408b8652379c1998ded07a600f46a3802301fa040c045802f0301040e0b3816d0a5e35e2045c08b0066220207ec03d1a8e008c019854f0aa2380c6fa817b005e022c44040bb99ea089c11a822d1b7e381c6d68331067212da033c0671b2611243218df880cf13e405d88d900ce00d205dc4f9007a351c42d80fb1af200d405d8197252a37d49bb85310c9a192c9ac806681f700cc92c40f7a4b235e2075c64d0c9614c42a884291be9025611480ea80cf1934324840c807b33d4327864d0c96192407b80671b26052c6ff803d20da02540a384f90a3a36fc6848df1042611fc44988df081d00f607b803d1bce00cc67a864f0c9a192c32482ed01f636fc10988931122237c45f834b0f5203f427c851d020310346f840fd84d203c42be40fb807a0acc07b80671b26093c70180b3029637fc67a81331af20ccc19c81dd1bda0c2c999818701b2051c2a684f71a120fb41fd83f91a5637d44558df081ef00f407acde7046a03ae2268e0680cf33d4327864d0c961924033906d09f214746f880951b7e084c44988df0819025619883390129019e01e8de7006633d4327864b05da019c44882131b7e0ccc6f683d301b20d2413488c302ce21fc0ea808b8146029a033c03d05da379c0198cf5117e0d241e98ded0892074c0dd8df90c5a380a01eccf5023a0c941908329065a03c404a923f0a3100ce67a864f0c9600f40198d9301fa041408180f71a8e37f46f38d6306420ca419680951b7e49543278649011500ce01c803d0c9e192c0198dfd020203ec0838d471ac6379c09983291af236fc10988931082019a045c2ed061a03aa033c14b028e37fc684804500ce4dac23e8df1088637e201ac4451be100ce0458d6301ea351c01a80330c9e19340998147088a11246bc8d091be237e4057804527924e32075c1f31b59022e01c803d0c9e192c0458167032e06840cf8d791bda34ac02480eb1b7e084c13e936481d7022c0cf8d2b0346380c0b383291bce03fc6a3814b028e37fc6848459014f11246fc408b806a00cc01e864f0c9a192c0458d2b01d6029c05d80b31af2351c02480ff1046379c4498329042636fa075c03d19ea193c326864b01e64a5483185310a9a37d4185842911ea226410980ea811700f467a864d0c96022c079929520c614c42a68df5061610a447a889902b603ae6df83290662379c04a80ff1a8d022e01e864f0c9a192c00980eb0166022c1468d47093a03fc6f383291b7e084444d88f7084e060621f8df482b7193c325821282431f848bc86fb1369033663f8a31135212ca065c2dd06d103261da830881070ec422d85f302164c1439e87310e6e1cfca6d406b86c20944152800c80cb1f3416340578df2174442840478f9a116c1f140258cb215fc48481f8801b003401280471736015c1be8a3c80af011c24b80251736194c00682e30ee217742bf83911962497c0ec4047808e0c9c0068057019a057c02385b109b601ac34886530cb20b8c783810902423ba40328c89043a335c6784057801a057c02380251772015c48990eb11fa53345da4057808e194c26d85b1001a057c0128bb900ca250420387710cb21424281808311f623f4475897f00ae46ba041c5b1080e1ba422a86250901019620387710cb224ac494882b21d624444c091af0a12015e17b8536808f0094006806b0ca62e3403280470cb601943b8815f18d2020c415898100ad020e06680650d220b8c1be8f07145a04849dd8c2f043a0322032c5b3043d011e0128b8d09b6003403586530ee2011c4878911124a25f4032815f00ae31a2032c6b30dce16441498c68808f1dc40af8c690dce011c33488eb12fa015e3ee83871799011e0af8c690dce0e4c26d87710a12140c34886490afe0bdc17787dd12fa27543c4805708b630bc631869318ba1c64344843b008d015e0af8c690dce1f744bc892512fa0e4c26d86590c921f342bf858b0baa14cc620846d008f174c7f24025801a01ac32987710afe015c32e808312f2009461e815f18d231341c087dc804b020c4bc890f11f201ac02b865f0ca607ac32e802505a6003412a87710cb2115414782150b6246e446b86550902027c17b80cb106221049918065008e4e0a065c15f13bd020e03580570cbe194c0f4865d004a003412a8659124a020c22a80cb138a056c10a85b507020a3c35690bb12fe043408784e10389056e06589c50ca601ac00680570106410c32f81e90cba009416982550ee2196432487cd0302056c44184e109c616142c0821508aa0b4c1c0828f06c625fc12081c591fa209424084891086027c032415b938a1154492857f0e7207e42da828f0b2225fc086810f11fa1204244809f02b64c8a0c0c0cb138a194c035800d00ae020c22a89250cbe07a432e802505a609543b886590c92)) (q (ReplayFast.packedGroup 6 0x4dfc2d280cd09be0632051c5c3011302bc4ee80bf144602ec37980a3141e057c4f286f1142645e4825943d143a17241cb89a913f2285c50280890ee60b4c3e684db08aa08ec3528a1b0c961c0c95d80650f2602ca05dc0bb015102fe4048a1c817728640af89e50146283c50980bb127a41bc07189f9288250f42e48a1d0d86285c8798a891a3902ee0518a0f142623fc48a820d203202ce508912f142902be5108813143902a60b78a1c814728740518cba814f1c1c03240a38ba213144ee4075874601d2050c4d912ca108c2b4900c813f0b94a17409b82a2307a04cc0690a1a283204bcb6b1ef20bdc7ea401d803a31e42eb8c72803b177c2ec8cb2801b003462b4019981a300c5f591751799004e00980190f4e007204ac95d0e5d022e85c88d523f102263ca873280fb24ac49790c3069d019e3ff8611286d014e1d1834080a311443e7823d23921c544a9404f86f60222024c0c5025901163d3852a80831744248402f80e600ba01fc7eb078100f61308052806f1d5c01b40358bb22032019c7510d0500a60148096805f1734301402d99962ecc0de8c8480571e643e240279dd63e1429d8f8280231bd420e91390b9a112c85740098002004422484431c2e055c0a480088023110c6a540099c3618d46cb4001800237c422180011be200242228dfc801318f46fc40018c9a192400480271bfa013c2058d470056009c6fe86490c9a002420684fb1bfe013c6a380011ac6192c09f8d79015e052c6c98011005e4b14433802c805f10f46fa4027804e029a008c0010022358a013c0271a8e00243268649081a102c280847b1bfe34240a786431b25009e32686490012102c01380a6805737e4013c47b08f234240aa8dfe802305a40b881751af234ac7d68e02801300046b188d9004e00446fe80091b2600ac470885d11da193432584491bf200bc695843f1bea0c442138e03093a23940df8d78805f00446fe88e111da0604326864b0942109a015c0011ac600ac019816902e205cc6bc8d2b1bda083c6e880a1007e08c41128de7064636fa008c0091b26236442d80011ac600446a380a909fe4b02016c53b0351004647080091b2600446bc80091b2604fc31a8dfe802321740008d63006605a4918400991c2009c01680091bfa13fc0088d46801311246fc88e111da009c0008d63087e37d41888e030012075a016c8d910b600046b1802d061e351a016c8e1004e00460008d630056193c3268147026634246bc8045015e2082004c0011ac600ac327864d033a069c6bc8d2b015e01244104001800236fc0088df1001208a403e40098c9e192c0008dbf0426192444d8931002237c40048dfd088e381c3d6869e802300b41928ded000236fc0048dfd0c9e19343258649005e351c0598011044608a46d68e0724fe13e420688e911c222644768217052a34ac2208df5085214d42988e03037203ca017c0091bfa00b41928ded000236fc019864f0c9613fc02788e911b2226442d8217051a0a5469581ab01ed00b60008dbf001237f4327864b1bce089c109889311be00b46a3802f009e37c2017cde7000236fc113864f0c96084c0048dfd113624c4045402d801237f46f3864f0c9600046df82270426226c49880411c0e019c008c64f0c9600046df82131126237c448802d001237f4019864d0c92009c414840d09f637fc0a581551b26026c6844001801237f467a864d0c96192419483310672379c01a84f9002208bc6f8840d11d2238447188ed0082381c000853f02a6139428984411bfe37d421485351c06086c31a8d92800300246fe83291bce00d427c86490c9a0cc419c8cf5002208bc6f8840d11d2238c0208e0711be36b411680011b2611042258df51bf200bc3d840018066051c68480010079004601a83291bce0ce419880091bfa0c5c0288949002237c4045c04100fb111c70340418c9619243d982350d3d0046004832906620ce401a831700a223bc6a3802309f2379c6fe8cf50c9e193432586490802103447488e111b2223c42d80111b5a07748348d670f06054c88a84e7213611040208df5005e10a421388210a6a12740558e031af206bc30a40519a8e13e46f38cf50c9a192442a888b11be00446d681dd20d21e0c0a9909b020213946a38dfd0a2237fc2048d7926ee01440b24035866637b41948de7066200246fe80330c96192401a8e070f6608d434f89491262238c46f88c9069a0d2c1e882ed1ba241b46a382f51b5a41741398d09009e37c421d84431bea37e401787ba809f193432484ff081900f62258df8806b01f407780f1089637e401a855709de37d401e8099013e34ac0278d08806b01f429880350652379c19c833119ea193c326864b0c92126c0a9906d0a7e351c6d682f503e622244768429012901f601a83331bda0ca46f38339066233d432786490116054c185853f20da36b46a382f503e6222c46083d500f9022e3a5808b007a02562208df481170ce467a844b1bf2028c04c8d931a56067c182403d806a0ca46f3803d00cf111c6f8403d801237f401780330c9a192c3248027267600fc46288f711b210a4206856b09fe0d2c6a382ed20d900d61948de706720ccc1988cf5017608b4118874b017e36b46e881dd055200f4220803502d607fc335844b05920a9c14f8469055e05642798472807b00246fe85551c06) (ReplayFast.packedGroup 6 0xdac27e403d83061bcc2e48857030e122c404807500d21edc60a815f15462e1411d837f05a61f3c3e88bf70c3611ac18a8721007a03e4084811f027a0d8c20b88cf002e2faa06ad39f0332186c18a872125b203520ccc28304420b7a0c6c7010e06272c60a418780ea061c0c6804d133106360c3815f05da060c03a8a9d183617543ba8b7f04be513c861898d0b9640ac4e587190c32032489a8bc6830f057c0c18075153a26c460d8009180e06340c38075072e013442886c9257906360af8183153a306c00483a3031a505c02b8bfd178e200c178822a831b26c460d8075030f2dfca27800f83da1bac3b8823b06fe0b4c46888cf114222dc88e94e306b60c04118800e830700240ac41718c961c2c17c415d8bba17a4601410f85762f9204bc80917c9002604b8009103a1ea484e805516fd00263d480550011024e22d883c8013060c40e93e9012e057412a927b06fe0b4c3e782ed0ece2f5c5f889b1135e1e342ef81870c122ff422d84dd0b26043c086818d181e1c5c3ce81990c9a193c4108853001224641dc8170801319246038bd70bbe15b43c690ab0a86108434792d327ce10040498be5061e173c1458009193a2f1c2d68e30833313743c682d30f9e1d9c3a190c3032f0ee48f0418d89ba1e34325891f0ddd061e40e93e9012e057493d8bd703062fc42ef856d06fe0b4c3b3919f181e061c62a8af0830f1c543e7841b0b3e2ff41f48be483074fa4a228096830319c426a8faf13523f120aec81d02be206454e409f8b9e1dfc3e882fb06020d0c06381cd013e057410084630df212620bdc1ed11d622dc1ff417587562de20b9d11122f205420b8c2d32799048e08d8b12815f26a485040978f52015440e809702e24fa43b3815f153a048c5fe87cd02e62fc43c684dd015e2dfc169810b04760dfc1b18699020a233a057c397015e43420b9c173050a2dfa0b9c2ab05a213945fe815f153a1dfc17687d1021608ec1bf836311a2234c875882b18ee2f1c29182e708c61a8c31c89448247025c2e7817127d2505c5bf82d302e6505c5bf82d327d2025c4238bd709ce173c3bf81710fa21e84a72895902a604240918af124a215d42378bc70826251204bc17127d21d9c40e809717ca2ff40af85c9282e15c454e8b7f06fe1e843e782d302e62fc43c685e309b205d457883c726ae2fc45eb859f2026303a0bac3b10dfe1924a104173a90e44bc3009067284a2f1c5eb81090aea2bc204bc81d012e15c45f2409782be20740b893e90f520bb45f28a9d0b5610945bf839706a60f3c0d291bb25a641b4a64804d012e3b420b8c81d00e905b602a8be4825b04b40b589c102d6202c0b5943b11e505ae02a8bfc825b05ac12a812d17f20e544ac816d07ba03a20b6d4c517f904b60b5812d105e05b458789591016333a0b6c16b025a142c348882f10361a543d2926b198d05ae0b5815f157d05ae0af881d152d05a65a38b8918a20d04554415b96ae2ad464d83411731056602a80de82af1c1c023809482ab1dd43cd873a82a301ac60640c980ea2a745bf80c917ad053e3f290990fcd052e1d483af13ed0526383870517b9051e40f8b46825b2074662411d903e330a083c793006a18cc12e41058f1a137435d866c820741248fc405590320152080cb2301062cba07ec239047a2a1a02aca69103e01540af8a9e80ab207c080805514d204145ff845b020e2f2407e8b3d14de0e745f3904b1296302207ec81f14d204040828bff00aa17cc12a810301fa2e02081c81f14d204040828bff00aa116c0838bc90f9a1c1c085823b06fe0b4c0819383181245245f34107a1c6444484f8e91221a1df45f38b81167a0ddc604810b0c8d041640f80550e0e29a4a0b85c9170251048bc87cf04761aac59e8c0905a6040c227845117921be488589b3021205041b1849911a2100418341038c921b9408a883d0e5223ac900410186c229a440f89dd0b7a304408084e917fd0406325881f14d2057c54f86e500aa1c1c3e6845b0bb203f45c0823b00ca4b2c5f38bf301c71dfc2e7860f054101561b08055103e277493d8bd880ab0d8402a8a69103e2f642e28bfe80ab177440f810117b22e04071805506c1038e0858a6902be2a7c37283610c162fcc07185a925f624ac49790c312b22bcc384834f0081038e11d944122f21aac59e8c0905a610948fc8be711a244440718bc8820329a440f815f01fb15fc84f839721422f24825861d21e6302207dc0fb11a224ac1c540fb847a0a6a07bd4e70da103d64ac85a280772544a3f4039807200ec2c140f38a9a126a077c4c91fcd03ae5cc8b57156a28e40f78b9916ae0dfc55a40e3914243ac324823b06fe409c900911d123a1c9423b9470818b192420384550dd208ec26d87cf01c607b4095893729821fc449640bf88aa022a05dd02708ee2472059c4d116c902be36482e0813b027416140a98b322fb42ed8bf680eb2874044807502de0bcc4ee407580ea32ea051c4e5030501d64ee8089222202a450a80a3142e283c22a815f13ca1b9404485cf14de1dfc2d684d1129e24ac47e84811012100451182eb14621e1c24a839722f21a4403a40a98112173c3bf87d109ca1e644048a230c62079c24a40a38112139c05480a3143a02cc4e482f30d2e09e405740b393ba02a450e80a301124db4300800b142a361480d833b141e)))) (q (q (q (ReplayFast.packedGroup 6 0x5245e68e35234d003ea0b8b8505a6057c551823b06fe001c2e48beb006204241b188cf11a222840c187cf1372002400b8c1500be003c6064031a44a419c9e58bcd17ee52bc5ee4023800e008c0188c030b924fe4a3d839b02362f345fb8bdd28ea52bc5f54031800e00c493b80230a9500c6011803128f6152a018c007004600c45f68bdf0b924fe41cd82011146145c26a85b7200500c601180310b92152a018c007004617840c58201006200e41cd854a807319c426a90030b6e2f3a018d4af012d008e01e815f01f200f402b85cf006201a4011902b030626bc2ed81670eea0024a10879b06fe0b4c37581ed00722612011c06900620dfc11d803d0bb6060c02b82d30f9e001c0af82ed0cea01b45f8879109ba0d1c578871b1396301c324877103da008c0f8812b1106227c20088b5123a0f14031809e80db10c43d74069901200f202bc03d012e1dcc01e803105a6060c3ba81871012438c5e380c50286301a01ec15f154600c400381831836015c27c8093181a01a45518c0d03da306c2bf82ed007a2fdc05484dd00da30540438663059608147ba406983da1dc432486e506fe08ec4dc82d30f9e2f740a4806908b622dc08a8b6106b60c0415e82c1021a320a049d14900af306c0c180d505da057c0c181510062028c5ee8ac5182a192c0c68beb09b616ac3b98aa30dca08ec16987cf08aa134417c88492576234447c879323c212045fb83a30802158a018c031213a2e12018c03102f6024a018c0ab0bb600c442f403d81e228ea018c183006207b42bf809d0c4500c62bf815f150e015c3118a8f21e62a72003c007006242745bf8809007902ae42f94170a9502763ba94c11012438c5e34093a13a2dea018c183054a00f40af80f9007a024c018804b9012301a018c37f04760b4c003803d02ce1754004877103da00c433a878f04c60d644048039113a22d41ad830101fe02ea01cc78f06b21c2c0f686eb0ee219241bf823b05a61f2c4c18935208624b444185cb0d0a0d8c1fa80b10b12012c089886b10de230c41288b11072082404e889f116e0d6c18080ff007241aa04ec91d013a4472018c007007a1234011c1ed0ee219241bf823b05a61f2c00480230e0a1c4c05587f3006222e4442835b060202b407f80bb113e23ac90091af046a033c946834c817707b4375911d29c6064a018c1ed0dd643ac4508031240102ae0f686eb06fe08ec84891e111a22284018d11d29c608cc16184830d41008e375864906fe08ec3e5802323c2234487588a101762532011c6eb0c920dfc11d82d30f96059c00483b30332410c496836308ae115422981a10156044c43588c3004603a43f682310061008e169837f0476410c1b181670156044c43588c303da002401186a7046a00c607f834c8047059c055811310d6225443680230466489c0cf88390062209a0d0c1ed0dd61dc41808a43117211dc183419f82ce02ac089886f11622024161419983da1bac3b8889d116a4474a71835b060203fc4048192812700f4049817b8916217a049c2ed02be060c049857f02f6184c562803d100e1634385864b030e08ec3e5818b091e1154378917e83170a940c1414389b608ec32c880908aa200c37883b310c6050a0bdc03d02f6061e0af80f882f7060c3cc8093007a001c3ba817b0af21f04352880682f71bcc863870b0c9608ec30683550de6060c0af82ed058a06d44048bc717ae2f943788064823f1a9434692d3210503e64048a9c812700f4404944d17f900f601e9149007a024c05cc48b1709024e5f58093180600f4003818302be0bb416980a317ba18345fb8ac50ee6060c60a872b0c9645dc06a40a382be2a8c1bf8beb0306116c9f1892b1142017c60a864b0e1a51c460d405f95461a943db8c1b2106017c57b40938ee600f437980070baa060c0af82ed282e51ec1cd8b8517ee2f743e782d30ad2167c60a86a512f610ec2ac9082807b001c0c182ed181a00f45f58151180651ec1cd8bf717ba530c06a403d89f200f4030d4170c4500f60c185cf1836057c5518c0d03da1bac3b8800705da2e14169837f007a024c26b84e517ee184c0368c1500c223ac45b902706021004063857b0a4d01863ae823b113e233c132826706c6198c031810903c6018484d4093800e057c55181830b9e306c5c2803d18060dfc11d82d30f9e07b437587710c921dd40bd889f04ca198c034860d17ee13740368087182901a65ee8149012500f61bf823b05a61f3c2e786eb0ee219240c187750736046c2738149270205eca33400783061dd40af82ed007a01a45518c0d0ee2028c5c282d304760dfc05c86170b92001c0c584e702f60424a4240078172186c0348bf705da060c01e80a3170a30340af8aa3030e001c26c806d085e305205cc15f00d22a8c1768183007a028c5c28c0d00ea02e460185ff17ba0b640038a7d01ab0a945e640b982be2a8c1bf823b05a630343b881830eea0bb40a891f90b9e139420840a3a82e185c60181510eea028a034c809030d00f60c388090de6060c1ab803d02be2a8c2458b8523c2234c41580751806109463b884d17d500f6245818700ea057c4048aa3170a00f4601842505e22faa01ec18705da060c245880900ea01a43db8c150e06192c0af8aa3170a0dfc16986e50de61dd42e480d5017200f414185ff05ce0b945ee846708a2) (ReplayFast.packedGroup 6 0x234446788d320862284488882b11b609944a086270c5e0fc42834053803a003c40f880b19b500e6725800e803b005c152801d004e2eac0138b8901ea08e48bc86f30de21e5412a800f05da431c2e48b9900be2e8c5be80390046128c5c84027903e003a011c6f101ea08e440f8b9917461f3422a9461128100763ca800f072e412c5188195058a0f0c361881f149e01343fd401784aa0bb41aa8017036a269a00bc00f103e008c2d4823b05a6003c1c28255002e009c37880bf0b9e11543e783550f2a003c176801d01d6326c93d81c300be31ac5828ca3274223449a9401d85a61e541768773003a293c02f8a550c9600e4519912f19c2290201cc64b0e1a019200ec00f24f6070c00e8c7d07ae2c5200ec1c324f615fc3ca800f05da017c00e8941125624bc8619353160209ec58b401d81020072013c023002e15fc00785cf186e1094514927b0386327c1238afa802f172462386f104760b4c3e7879504aa003c17685cf0b92330c1de805f198e005c04293531492070c586401791a2233c00b8cb3225e4f7c63c402384761e5463f8775001e45e424a83a31356234446989071056207c628802309aa31f42598579196e253c66184e9149e47241e38b148047003c89785c5196e253c08e400f82be060c3ba800721c6003c2e790a1218e45e41bb83970d86008c4da8bc316f6015c22a85ad05a608ec045940300e9008e0c180070f2a1dd400785cf092a0e8c850839721c6057c01184d5019a2a741a08b7e8047060c0038795001e431c36187fb0baa1dd42e78495074642841cb837721c6057c897927b29fe01d40118a8f152e2a1c1b68a948047060c3ba80070fa21e540af927b225e0c1400794ff218e1b0c3fd85cf092a0e8c1769179040a42841cb90e303da0d045bf8b7116ee2de400580cd0b5a12bc013400f8306001c3ca877502be003c011803900ae018c89785c500ce014c54b40638306001c007803900ae1dd4871815f00c6172454b8bc1077a29f45e940638306001c007803900ae008c3ba90e30f2a057c24a84d5074603341a08a9c80af1dd48718bf90b92171403194208073008c00781830eea001c871815f007226d45f18bc3047616dc21286f100ea49ec0e18bd515de1764854892b125e10d48618197180900e601182d30f9e060c3ba800721c61e540af86490072221c01e823b06fe1bac0f68341130a0e8c964892c807b2a3c5498327152100e62bf802303061dd400390e30f2a057c897902900ce17541d18341151e05545494023801e060c3ba800721c61e540af8039004626d45478a93064e1cec54885d5205100e60c1800700d20bb40af87750f2a003c10290e3206e31fc018803d21ea015c01c40698eea438c2e494170b8a2dfc031c4d50199015e0af8b79220e0f7201ec15f1b8d00e67b78f2d0c763dcc2e48bc1080e0ef2018cbf9282e2dea011c1830eea001c871802328762dc2011c00f000e50ec5bd827116e9003e0c18775000e438c3ca815f05da017c8bc904b0b920e5c0078b7f16f22a1c5b88b7d0dca13444d487cd08aa03d4381878704720ae434888490129003e0c1800720960ddc8bc85c90b520bb40af879500be0b4c0078a9315362a5c011912f205249ec0338a950baa01d41d181ca8047057c0c18a9d0e06192c003904b13521dd48718a8f071a45e42e48a97028a0e5c63f8a9109aa203c032862109722a5407e810b0c1e0e22007c183000e45e42e482ed02be1e543ba90e300be08ec007849717822f1c5e284250dca192c381807500ca49ec5dd400f84760b4c0c1800720960ddc8bc85a905da057c3ca877521c6017c63f8023017e01d493d81c309aa0b2c0078be5021e26a40c08641133d003e0c18775000e438c1bb82d3047602fc03a927b09aa19c40e184550de21dcc0078c0f15e22f5c325870f00c9003e1bb8183000e31fc4d48a7902761e1c1a18691001e36743208e2c80470b4c3e78183000e412c1cb837722f217242d482ed02be1e5402f8bfb077a2ff432587030ee613444d4813b0f0e0d0c348800f08a22f4c897806717da0e8c00b88cf02e9003e378823b05a61f3ca3890230d8222e44af88ff05f61cbc12d8486800f060c3ba80070072003c2e48030801f008c03a800f0bd2060c3ba800700ae00e403485c9261e505c031841f010e01b4100803d0b6e3fbc7fd837f0ec100f601e8be4810f008c03a800f0bd2060c3ba8007007201a42e4941702be4f2c1008809019101b603a85e90b9204dc0a0806d02fa123a036c449095901a62e486f922621794232814128c602f201cc183054a00f45fe806300ae003c0118075000e060c0af82ed0bea301c5e381ed29822f942e7803880c7061c0074057801e057c07c8183054a015c00780630155017e379805e80c7008c03a800f0bd20bb40c1815f06aa0ed4a2790c3131a20242e58bc720562b1406440578de6431c02b405f823e10ec4bd4057804601d4007803d17ca10940bd403d9012003e011807502be0bb4551800f180600f45f58151084a02e201ec5cf22f2060c2e7802300ea003c0ae815f1546001c1768c0d03da00e62bd81d7040a3e1c79986351f11003e00381830eea1724007803189ce52e44cd400f82be2a8ca0b8b8506fe08ec16987cf0b92306c011800717d600c4084836311a2003c5fb90330a922f74275827f09aa)) (q (ReplayFast.packedGroup 6 0x3261ce8a6f0b3503160af8b3d103e27fc93d81c309aa249c01d82cb1f8d02fea4d88ca8177005c0af8007092e0eec4a7892b114202ec5ac8caf17362adc1ce837b047632b41b389748177175c40f80bf0c8a132405d8a38817f207c1ed8b57017b07f4a1e40bba4f631aa05ac9fb24f62d32059c5cf02be0e7406c912481633a4437c90c700d5025e0578093903a006200bc0170126025c40e80af8ae6438a04bc007054a04b2049c9d3002e001c08e80070116024c05783bd012e207c62340af800e526c1c740978a62001c2b484d90b6e03b43488787001626dc5af409385da001c00b812d02be022c10280970f2a1dd4003801d004e024c5d1882f06822c3404ec3a318bd024e0af8007072e246c16583dd0655022e003881f1999005e0af80070cb2207404980171586014c6674017800e022c049865902be274c00b8097903e2af2049c6f3000e50f41c7408b800e207c82583971745012e40580188083057c059401980320104152800f01150106003800f00322cd42eb8093166215a42988b2d0a8a45d44958b3711fa010459e8819007d0106007815f14f62cb43788007166a115459885ab167602742688795090210041db40198126025c748839d0a62510482580190a3e05b40258041178d012e2eb9175181220646034019873a412c04980970f9a3a443bd815f000e00645f283bb15262f8c24b8b75129e115411d892b28521c143848beb15d20f1c0514019873a412c04980970bae3a440038569015e080400c9175009502be1ce904b0126025c2eb8e910a6202c40578c0681631e543bd85310e762f1c057c00b0b1d025e748839d0a62001c1de8bc10ad213643408bfd1012300c005904b17f21d8c076919917fd024e2e7800f0126526c04c8b3b015e003c59d8819167a033422587868127173c3bf943f0125013e0af82ce80871c74021403f801e2cea01cc4332195001e00388090b9200e4003880b1462003ca3540398ea6001e0038123000e172408d94a10b92057c04b804f007202c46378c2f0b6e135413f803f059e3f1a058c00728f6025c02782ff012e013c01c80b1289a09fc05a80b9903e0cda05ac451231a21e2059c79700bd02c6a2185c9282e057c027917913a1025e0278007007202645ee839d0b9251ec08d8e910aa608045fb85c1181a530c5f5404f89d2001a01fcab3057e321a003c03f000e013c04b8bcd18361b8c01c814917ba0264338815f282e17244198a6f15462e146068beb0f9e08ec2db86a8812f510c0038093801e151a027c039000e00fc02785c9010f003ca2084d5019a2cea027c007001e510c045403fa58e001c0078e910115001e00392c7288612fc0038009258e248a003c81f007e510c04b800702be505c2e4803f06c21dd43cd880b22f2024c5da403f93a6021c01c84d50b92505c0af9443007e001c066917918fe1e543ba84d502d2013c4ac85a315160b2c0e782b71e79013ea5286dd0eea013c0908ab10c920144056c95914e1013e0548b4f009e256456c40a98f2a1dd41a0801c810f505c0af9443000e00e44938a37010e02a400482d323c230ac8218775015a1e544e6801c815b00e4405827e815328dc1bd808781662a942668aa8807f510c01f8087258e1e543ba800700721354a0b815f0b9203348bc89e7140e27fc1a08a4e810f060ca2184be807f202c05a4007815a021c0548007007e003c05883a9016b05bc52f40b190162832056c0a9010e001c01f800f074e0ebc055c81f1769021e1d180870eea1e542e48494810f274c043800f00aa51aa054c397010d028e3ca8c70810f510c0434007800e00e4073861a810f021c2e4814e810f001c2cb8087001e28c4045c39f1675021e00385971462274a01fc08b022d001e00383a30072505c043803f0b924ccc3f380150432092c3619370810f001c1d19010800f0e8c003926d072e00fa003c0a318aa0e5c00380a900ea0e7404340a98146001c1ce808b810e022c04c40a3874600e43e8877523b60e5c01f879b0146403c054941d007e0e8c01c84d709da03448098207015602b45ee83a7172902b61d180ad074e2e6c5be8ba108461e4c83f827720fa4112056c31b17ee305404c84230e1a1af2055c3a3075e0ed44e3800f16e62ddc5918b7d0e221b3a054c07510161dd43e883a323b60e5c3cd8039007e028c8078a3d283a28d427680d1202629141038a590bbe15a40bf907e81471b64366847108de50ac928846709ea054a04cc00f168100e62e48515013200e4a20809c813f201459e409d8a8e2d0204cc5c5103e00e4a20809790162dba04ac15f073a148201cc5c9030614543ba941702be0e6c013800f22f200e404a880b14bd02561d3879b1016024e565834119b500fe01f809881170ed459140878296280c1d38b2a800f002400385a114c60ebc1d38bb6810b177c5c7406d9026205c3ec825100da2cec3b682d3070202145fe81c7099e036c1e4939b280651145eb90c90baa1c045f8841b181d021640b881300da2cec169876d0fb20944258879b047a0c4ca06807517ae0ec438a85e700f646fc468890723922f1c042895502521acc54e94b70951021640b8813076246fc468890723922f1c23285e70b7218ec5f284d3097501b621c84b080d3170c14382e70169014e02986f30f3619ba031c4db0ee61bc411d83851356) (ReplayFast.packedGroup 6 0x3600382bf001900860018017000e008440f8bed001b44bc00640218006006400380230042207c5e04023800e1c1c01840218b6e1354003815f00460b2c020881f001e2de459a823b073a00ac010904b00ad01060038031903e2f4a011c959103e0086003800c8033000c00b802100460062015c6f109963774354402382be441c00382cb07ba31fc40f8cb3225e04bc1f984d51492073c79e401982be008488382cb0006001c1ee879506aa005c0078bed17822ff45768b35225e134411c8709003213545e980311bba5352010c003000e0084001880b011500865fe800d9012300a001c4f9000e008401587750f36000c1df80a3118e1252001c0210056008c00685ad00921e6c3ba801702be0e5c84e93ef0596198c00188cb070a3ecc40f8cbf14be073c020400386a20b5c001813f02664e1a024c00f0f162d02015c021072e0d841df81948047008400680231006202c3f584f9213a4fbc04488050135008e010800d0b5a136c00b880b0f361dd4171839700961632010c00d00920084015879b10161ea426d946d12561bc40af800f1646008c11d8b3702e2017c59c402b9016003c04f402180560d840158049001a00840338b6e809300ac027880b00920132027c02b009e217c5c2404f8056003437884db002e08ec0248bf7100651b41d9892b15d605c48098bee809300ac1b0803b82be1f4424d8351287a0e74035402b801a005c027877518fe2564024912f00ce00ec1a8802a80d7258437983ea80cf09c4029403b89aa057c16589270076018e79e86410af20622024c9590b5a057c024806717e22e7458483a500c610e45ad4067804e207c005858f1665013e00684db02b22064027892b22864f8c4e985dd00ea49ec5eb404f801a019c0ac881921d645640274067801a0564061857122ea0154027c00913a60e0c603404d802e0c0a011c4db28da24a4488892b11fa176c2d6876f21e6101c11b93af04ae26741514021903e026200cc6f301490036006811110160804006c5ab0042003400b845d225e00645968b711776221c1ce85d92152412c5e3882b17861c1ca2e40198046008400684db003208ec1bd8c7f002e117489784d5103e2d1c614839d12ee273c3078a2880430084011c05513a62f1a010c4f9002e11743cc800d072e00845968bc727a6032c0848119179a0224897910714a22eec2968ae480430e5c00b845d001a008440f802280971cd436a81090c3d008e3cc8b470196318a010c3970eea28c41b887e30d86452c40f833c801b0084007801708ba274c27c82ed001e0e5c011800c80830e5c0af93ef05c60b2c39a81391e6d0036825800c80470e5c0078385004e28c41b8912f18fe28a426a804d139d008600b845d00460082006c80b0019008e00789d3001e009c4058c63225e0074007882f0dd6109411d82ed103e192427c8a2918522bec1e5806b0e220192010c00f0033207c5c44017804600640258021008221e400c804b00ce00840af80230be2005c3e6894f09ba24ac450804102be0e1496e881f009e4fbc58f40678032012c01180210082002400b806718ce02c466f4067803200843ba90e30171013e5658bb519b60b4c417823b0a1619243b88b1f0d2249ac673879326c6220c44f88cf116a44748f083d106b5010602080090efa013c32c815f21c6014c556404fa1c6319a020c361002e057c37982ed0bae14c400387d1008213e42b4877322ae10043cd81e08083207c37990c71959008601180190096005c0af80210082013c32c86f3003a431c05e404f8032012c00b80230042010403082ed009e019c046894f125624a449790eb114222dc861879502be025434890b30686025c0498a8a812f1dc40f692dd109603d204ac2ed24021d04049d3530159023640f801880cf1dd4871879502be125c2e790a1092a0e5c1d1881f02d101064e980188043274c2eb85690eea438c020804f22ea1e542d582ed02be009c0108c59233e43241d18169072e0f0c19e87e480431e543ba82ed0a62057c0038793004230a438e8067243e0e8c0b4404f82be00744da40418f2a1bcc33740238032012c04b8095009e024c59e80170b5615a427c84dd0bae14c40af80070fa2232c3ca881f168e2a0c4a79175125224bc5b18911218a430c379904b008207841cb8b670802008c3c98505018a06da027c0190126025405a804f103e163c06f404f873a13e4298857d009e31fc1a8808c816b0e7404a8569012e006402580170bae207c8258cdb22ea318a04ac093012e012c00c80950ace02d4a4d85cf167a207c5b78c7f0f0e112c25940b58032012c04b801702be125c4a7892f218602d405d881f018a2ad205dc007077616ea05ac0190096005c0498097092e02d404a85670a6202ec2c78800817b207c55a40bb8032012c00b8097092e02d440f80bd195902d64a7892f218624ac48380070776057c5ac8a7f164a0dec11d90b713f602d41e4896521922d5204ac0170a62057c00380bb02ce032424b83bb129e24bc861809514fe2c94062c37b018902561ce904b012a274a064c0170b9e057c05f8b3d028e28c44a7881f06ee0e5c4978a83164e430c062c23b216d02fe2e780c88177005c05d85a90b5a125c06481468177005c05f894f124a24cc05d40bf892e02fca4d8b4a817f173c06240bb8176173c05f80c5818a))) (q (q (ReplayFast.packedGroup 6 0x1843d0895906de013404d803f047a4d4c03d871511a222a4065829c81870264024877b230d023e04c8049006a00f403fc7a1281900d604c80490082015c26e80b1001e25641b783a30792013401f8061276a013c217805709ba01840208959009a4ed4027823d0f421f4c018864b0f26030c3bc8305019a0204169837900fe023c0108771006903364ac87a105b607042c78351067e143c25e40c38216015c2eb857f0082006405791f3125e430c9a98439010101a603480de817700fc38880570bee1e4402083af0fea261c816908d1312251c45481670fd60a349a9807b0d3a0e2c1e6808112da007401e820723661f54068923f00a62ec406f94830061029693d8060811f1f3c26e810280b3207400780de806b0044029400f8f2a317c076800f10260352007c0030f2a1ff438e8035001e017c40f80ce806b013c40f8062801f432400787930f2a317c07380ed06aa1ff438e870123b6108c02c8637099a18f401a80bb0082182404d80cd018601ec21f808f1d450166864800f084603b43ca8c5f01ce08f41aa87fd0e02476c2ea87d300b2029430480cd076201ec25580e9120a240c4858005210240b4416897112ae472c3948080814b00ec40f803c80b3108c083400f80d6207c0184003801e02d48ed860f0f2a317c052800300b20332001c0a5001e503c3ca87fd0e3a317c06d806d0082073c00140a58f2a317c8ed87fd0e3a183ca0780a501d6204c40f808881db003c05a40eb876203aa073c0e7011103ae40f88130112018c07d803a8107020c044400f8f2a317c00740e98ef61e6c830858f01e60c12054c0a9007d039e40f80da81c7009404681ed012903760248041075a013206dd1e50099035640b806d15e1033e5f8881700ad033605280608197081c3c040c989e2118c01b40c3893a0a340478ea480ff0cbc4b5407992422eb2016c959001f0efc00792db23ba0dbc9be926d028204dc92e871d0966219426a400f877e49b41df82e300f20b2c0618127270a180401692db23ba0dbc1bb8137001e01fc05cc0a50171003e4f4809707ba16bc00740c3877e0dbc9be8119024a50d2016c02d22ba0dd205fc463093102f680b800481772c34036803c80b301b44f8402d849a0162001c003005902e600184ce816b000c2fe400580060012059c0030b3902c600183e6815f000c156405b8006016a03bc00300ed02b600186e08157000c45d40a980063442052c0031975028e00194f0813f000ca3c409b800627ca04cc0032411025e0018a74812b000c60540938006275a046c0031541022e0018bca8113000c57a4087800631d2040c00316d901d60018c1c80d7000c609406780062e0a031c00317b501860018a5c80bf000c5fa4057800632f2029c00319b1013e0018c84809b000c58e404b80063082024c00319e101060018c18807f000c5d9403d8006332a01dc003180100c60018ce48057000c4ec402780060e82012c003167d008e0018c2c8043000c630401d80062b2200cc0031955005e0018be8801f03740bb400d8c6e18f47f64009836636d2003c2510007005c152800d0012005c63f912f09aa000c2e785770965000e0af800f0006001c55e8009001a005c8978ab10bb22aa43ba879f156a1cec04089b4802f057c0078003158d003e013800f0006057c40f8a7a801f0024006912f0ef6000c748839d14de129440f815f000e00f454b400d802e000c0af8a95103e2ae2004c0090006057c07c880b0013000c0af85f11545000e001801d001e0064004949b103e32b2004c017000600740078019000e00341de802516b200240298cae801b008417f83610b9e1dfc1bd87d10aee21142169181018e0b44200881f16de0034029402180c202aa00cc00f0032008400b80030046274c2e78c7f0aee44bc2d3402380c2181a010c019001e005c0108023005600c474881d7016500c640f8030805700841bd927b00560154018c0df00122d6a015c5cf000e3a44537839d08ba13546598c730b5a03ba011c01901c60b6420a80188043173c3d494a5017e1b0c8a5802127e20b62010c77f0f2a12541d1881f01522d6a00cc00f0006005c00c881f19150066001800f225e02ec62589d3000e0ef422d837b0f3e00640108579000e0ef415284970b5a31fc1dd815f09aa12cc25c81450c1e1884075810b004e27ea010c775000e0eec0af80a32096207c1d1815a80330a9424b84c918fe001c1de839d0ac2135440f860f07b63d32007c00f003a000c00b80210f52006401585cf14de2ccc04c8023015e021a015c00f166200ec5ef4021800605b400b80550041008e305841480431f4401f82b117e1007600180170fd62024405836100332f942e7803f086e2fc2006c1ed0ee2199a001c00d054a000a006c003001a3a4459e8923001d0036001800d0ba23a440048805002e20740b99179213e2ccc59b9445225e2564375807502022b3a006c0031d22001c0068b3d23be04b2006ce91103a0062001c00d0006274c003816a8033001c0078b34801b00640018017000e00346598ba3003a44bc35c401d800e311c1f984d5003a057c00386b918fe008416580628043001c4ac86b8803b001c5fe837b0d720fbc63f8f4d073a2d7c328801c801b000c00c8017000e008415f800f17da2f045bc8b350f9e08ec1ce800d00462f4ca6a904b17f1) (ReplayFast.packedGroup 6 0x7404a802f015a29bc01287710ef217348c084010cc224fc45e8845018e019c169800906ee0bf41a180aa801b29bc02a802d000e017c0088009001a00b4002803b14de001c02f8011003202b404a864900ce018c22d85eb005613340a6806b0e2e0054834801f056a055c11e901301110046002803b0022018c2f58028802300b4033808d047629bc02d802505a6015417980070b9a001401d927b002202e404a810b23f21c8c46880c721d618fc293402994de00b402d80270002019c046823b0dca0094002803b000e0154031802b099a116c023814d126e01ac900913701290016016800700aa1e542e383350016001453787790b7e05e480d8529005207d401a825301c5001600b800512b20222002c0550f2a5034031800f074600b400393fb0172171c19a805f0bc6002c03387cf047a163c01280050ee60b4ca2d808511a20104035402f8d221f4c01680432272025434d869300ea01ac3bc8577085a1c5c8e8831f297500ae3488a6f0a620264025802d0016001c2e69139012a1a6c349807500d61de44b48f6b087641a421e8d710a4a4c44249806f2135003600d826f04da007a003c0070152013c02680430056003401780b9001600c437183c7011201fc26a806300f6014469a8e2d012206c402484712701013e026802f0172010c01886e300a60f1c044803b009e019c384807c80a7010c0269438809f017c4a7803a809b0f24015404980be15a400b403d8bae17642ee803d010d010e0219425225e1354021860109da50b400694450172207c048806307c20222021d12f00621b8c40f94450172256401fc06700c6020c01d4031806200bc04540338066003a011c6d7049209142a0400d80460ba4001800d007e1654304800b098e075c259400d8006002c2638023005a46742e391ab008604dc00681c100b5010e01185c70006002c26384b2807f00fca188022807f008c263875108ca48942e38049007e04d402140498006002c2e392250ea21d2c3e08049026a12d2024c4470925010e93887fa8047000c0118605098e010c10580490f3e146a024d40d0045010e01187512819010638b91908047000c26884cd1026008a01fd147063900f693d80b8805f207c001401f8b9a01cc20c81ac802b1e743c04009803201cc0ef80090b9a0bcc06987950fa6007c3bc80730dfa01e400a81630a520a040cd819d2955005603980790032173437e80d70266432c1449069059a350c2b240098b9a0bcc06987950fa6007c3bc801900e61bf40b28161016e00bc8658289255241a4930801502f208bc098884f059a00249f040198b9a01cc37e80190516107406b81f7017d00d609e81331e5e04fc31d8f7c8067001c1e480b88063204c001402b801e0152014c3770b8602f2010c03b00c6531c00b401d8f06456a00dc7d30085000e00380030962003c00d83bf0169006e003800300da256406d4019851607dc03881848007006c015800300421e0c89c844d22b5000e0158029007a00d401f804f00c2042c00183a30062006405791f3125e010486180c5255e207400e808101be0e640fd89748043000c1d1804f00c200a401e8035007e008463b804108aa16b43398081003620ac24280490fa60ac2015c053009e018401a803f005200f400d8093005602640248057009a07240194057878e000a027c0030792001a001c0b10036000c0034031805200f40188061013e1764024927b009d00c6014803d003617cc2fa8033009100a602b8049006200a4030801b0bce00ca02bc031005217a40304031800e006c0188033a25e013a018c01b0c0213b40189431004100c624e8041005201840e7801b0c0213b423a84c909aa3d7c07b8eab00f6451402640298036046c3c28006803700c4014803d0036046c030401b805200f400d803300ae17ec03f80488053006c01980570bda17bc0528048803700d401f803300620424020805700b200f426e809900921f4c3d0927b0e3a01841d3801b01020b4c1bc920b039647ec1af88cf11a621c444e88b510564b3c35f84550042017406f81cf015e16ac0c8818f0ef2038414086fd0dea0074029872306b600a488e405d85a61f3c3b38104803702c404c8049038200d40188059006649ec00d87d30f421dec06084f701b21c7414086dd0262018401e803f00820b5c18c8377073207941af801d113a08ec13282b5012e0f1c02e4059800e01fc0194035805a001a019c0310212010402b804f006600d402487910bee016401e84dd04ea0ebc06e93fd00c101660198125006100d60198041077e0162019c04f006204240208057007e00d4034803d0bd6116c9678929125e20ac861898b011e01243d0803301024d4c760804c80670f2402b81c10066028a047c7910e220ea43fa4069823600c201ac035009a25640034035808200fc03083a7009e015c2fc8031021202ec03d8715047a01243d089bb007a073c826920710ea02cc45480c3053a1c5c0654031813201240208035007a026c01880cd0102023c02780a10032207403440a180ae108c2ef8793008213642b48773014241dc0108919005a4fec01f940100c1033604d8035007a026402487a1281a030e02b81c109ce00642b484d70062013c2ef89730d2226dc058409b816202640248035007a1e84a0680c3009e02040208099009200d401e87172822)) (q (ReplayFast.packedGroup 4 0x222009c001288a002a006c05500660004005800d004a00b4033808d0012001402a8077002e00ec3e9810b0bba03cc8f9906112560d441ec8045074622a414c808880030154000858f0049003e0028055005a001c3ca87d300e61bf41cc924d07ca02b4007871f27d607440648203112d003e01f802300350006016800700aa1e54000800f002a1c743058461003600dc00980390ab500560078001005a019c1698009002e1dcc002803b00c61c1c22d85d927c613344958907094e1084008860f0ab90046002803b00c6176438384cd08b6002400b93e31256241c2538421125e430c49c8077005a001c03984db00ce015405c802102160224121801101ca25ac1b283770d6a27bc15a872f0d2219f44b4806a80231e5404e400f800200b403382d30012005c002803b000e1f4c03b803d001e49ec12c80b90112042c9fa9164801f018c02f802d00ce0b4c00480170ee600143e78055010a003c035919f07921852000c009002e0bb4002803b005a019c046802700b61b9411d8001084a02e493d80a700c50036176802d00b6009c0008067011a08ec3728009002e001401d842501720f2c93d808900c61c240324009805a001c033805514de1734179802505a60034017801d108a02540638009011a016c260400980aa0bcc0168007001a) (q (ReplayFast.packedGroup 1 0x207c40980011012012a000c7d3005a019c00380050076002400b8001001601dc00680130172042c2ee800f23e60094497877305a6430c008916504b2) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29742 : (runProg 6 (evenMask 217) (s29742,get4 s29742 0) p29742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h96 h100 h112 h120
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29742 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,Z7834,(R u1 Z8 1)⟩,⟨(R (R Z914 u66 66) u84 84),Z4950,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1712,(R Z5630 u96 96),Z1712,Z1712⟩,⟨Z2439,Z6554,Z2439,Z2439⟩⟩,⟨⟨Z306,Z3472,Z306,Z306⟩,⟨Z1123,Z5080,Z1123,Z1123⟩,⟨Z1945,Z5741,Z1945,Z1945⟩,⟨Z2623,Z6934,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z561 4),Z3680,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1313,(R Z5264 u120 120),Z1313,Z1313⟩,⟨Z2154,Z5974,Z2154,Z2154⟩,⟨Z2806,Z7279,Z2806,Z2806⟩⟩,⟨⟨Z718,Z3878,Z718,Z718⟩,⟨Z1507,(R Z5518 u96 96),Z1507,Z1507⟩,⟨Z2296,Z6266,Z2296,Z2296⟩,⟨(R u121 Z2979 121),Z7540,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3317,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4989 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1765,(R Z5652 u96 96),Z1765,Z1765⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6622,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u4 Z351 4),Z3531,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1157,(R Z5125 u96 96),Z1157,Z1157⟩,⟨Z1984,Z5778,Z1984,Z1984⟩,⟨(R Z2691 u36 36),Z6997,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u78 Z633 78),Z3725,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1370 91),Z5310,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2181,Z6038,Z2181,Z2181⟩,⟨(R u117 Z2848 117),Z7347,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z737,(R Z4421 u96 96),Z737,Z737⟩,⟨(R Z1548 u96 96),Z5558,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2344,Z6330,Z2344,Z2344⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7637,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z175,Z3373,Z175,Z175⟩,⟨(R u53 Z1043 53),(R Z5025 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z5679,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6690,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u65 Z430 65),Z3582,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,Z5170,Z1198,Z1198⟩,⟨Z2027,Z5823,Z2027,Z2027⟩,⟨(R u53 Z2736 53),Z7108,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3784,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1393 91),(R Z5351 u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2208,Z6114,Z2208,Z2208⟩,⟨(R u57 Z2928 57),Z7430,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z753,Z4569,Z753,Z753⟩,⟨Z1594,(R Z5590 u96 96),Z1594,Z1594⟩,⟨Z2380,Z6410,Z2380,Z2380⟩,⟨(R Z3099 u128 128),Z7667,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z225,Z3425,Z225,Z225⟩,⟨Z1093,Z5054,Z1093,Z1093⟩,⟨(R u117 Z1900 117),(R Z5703 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2581,Z6859,Z2581,Z2581⟩⟩,⟨⟨Z506,Z3632,Z506,Z506⟩,⟨(R u121 Z1271 121),Z5233,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z5862,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2755 53),Z7196,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z702 78),Z3829,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1471,Z5395,Z1471,Z1471⟩,⟨Z2239,Z6186,Z2239,Z2239⟩,⟨Z2946,Z7477,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z845 65),Z4904,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1619 64),(R Z5609 u96 96),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u48 Z2407 48),Z6478,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3205 u128 128),Z7721,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 (R u48 Z3272 48) 64),Z7843,(R u1 Z13 1)⟩,⟨Z921,Z4976,Z921,Z921⟩,⟨(R Z1734 u36 36),(R Z5640 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2443,Z6562,Z2443,Z2443⟩⟩,⟨⟨(R (R Z328 u67 67) u72 72),Z3488,(R (R Z328 u67 67) u72 72),(R (R Z328 u67 67) u72 72)⟩,⟨Z1127,Z5105,Z1127,Z1127⟩,⟨Z1949,Z5752,Z1949,Z1949⟩,⟨Z2660,Z6943,Z2660,Z2660⟩⟩,⟨⟨Z599,Z3686,Z599,Z599⟩,⟨Z1322,(R Z5281 u120 120),Z1322,Z1322⟩,⟨Z2161,Z5989,Z2161,Z2161⟩,⟨(R u53 Z2810 53),Z7290,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z722,Z3884,Z722,Z722⟩,⟨Z1515,(R Z5528 u120 120),Z1515,Z1515⟩,⟨Z2313,Z6286,Z2313,Z2313⟩,⟨Z2999,Z7561,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3327,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R Z4998 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1789 u36 36),(R Z5659 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u48 Z2461 48),Z6642,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u1 Z389 1),Z3540,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1162,(R Z5134 u120 120),Z1162,Z1162⟩,⟨Z2001,(R Z5783 u120 120),Z2001,Z2001⟩,⟨(R u100 Z2700 100),Z7023,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z638,Z3737,Z638,Z638⟩,⟨(R u91 Z1375 91),Z5338,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2185,Z6058,Z2185,Z2185⟩,⟨(R u64 Z2877 64),Z7386,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z741,(R Z4437 u96 96),Z741,Z741⟩,⟨Z1557,Z5572,Z1557,Z1557⟩,⟨Z2348,Z6354,Z2348,Z2348⟩,⟨Z3052,Z7643,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3382,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1059 117),(R Z5032 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z5684,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6744,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z450,Z3587,Z450,Z450⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5188 u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u48 Z2032 48),(R Z5832 u120 120),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2741 117),Z7131,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3794,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1415 u27 27),Z5361,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2215,Z6130,Z2215,Z2215⟩,⟨(R u121 Z2932 121),Z7438,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u48 Z765 48),Z4673,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u91 Z1598 91),(R Z5595 u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u78 Z2384 78),Z6426,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7675,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨Z251,Z3441,Z251,Z251⟩,⟨Z1102,Z5061,Z1102,Z1102⟩,⟨(R u117 Z1909 117),Z5707,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2585,Z6872,Z2585,Z2585⟩⟩,⟨⟨(R Z518 u27 27),Z3639,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 Z1279 121),(R Z5237 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z5866,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2759 53),Z7200,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z706,Z3837,Z706,Z706⟩,⟨Z1476,Z5410,Z1476,Z1476⟩,⟨(R u48 Z2243 48),Z6210,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z2951 57),Z7484,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z873,Z4919,Z873,Z873⟩,⟨Z1623,(R Z5615 u96 96),Z1623,Z1623⟩,⟨(R u48 Z2411 48),Z6494,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3209,Z7756,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3277 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z4980 u96 96),Z940,Z940⟩,⟨(R Z1738 u36 36),(R Z5644 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2447,Z6594,Z2447,Z2447⟩⟩,⟨⟨(R Z333 u67 67),Z3498,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1135,(R Z5116 u96 96),Z1135,Z1135⟩,⟨Z1971,(R Z5764 u120 120),Z1971,Z1971⟩,⟨Z2666,Z6972,Z2666,Z2666⟩⟩,⟨⟨(R Z620 u14 14),Z3710,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1330,Z5290,Z1330,Z1330⟩,⟨Z2167,Z6002,Z2167,Z2167⟩,⟨(R u53 Z2820 53),Z7303,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z729,Z4169,Z729,Z729⟩,⟨Z1533,(R Z5538 u120 120),Z1533,Z1533⟩,⟨Z2320,Z6306,Z2320,Z2320⟩,⟨(R u57 Z3011 57),Z7574,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3351,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),Z5007,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u100 Z1799 100),Z5664,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u48 Z2465 48),Z6657,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u1 Z405 1),Z3550,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1179,(R Z5144 u120 120),Z1179,Z1179⟩,⟨Z2010,Z5788,Z2010,Z2010⟩,⟨(R u53 Z2723 53),Z7034,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z651,Z3756,Z651,Z651⟩,⟨(R u91 Z1381 91),(R Z5342 u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨(R u57 Z2916 57),Z7405,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z745,(R (R Z4455 u96 96) u120 120),Z745,Z745⟩,⟨Z1567,(R Z5581 u120 120),Z1567,Z1567⟩,⟨Z2353,Z6366,Z2353,Z2353⟩,⟨(R u64 Z3071 64),Z7647,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3388,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),Z5044,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),(R Z5694 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6787,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z464,Z3594,Z464,Z464⟩,⟨Z1235,Z5197,Z1235,Z1235⟩,⟨(R u48 Z2044 48),(R Z5853 u120 120),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2747 117),Z7163,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3801,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u91 Z1424 91),Z5371,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2224,Z6146,Z2224,Z2224⟩,⟨(R u121 Z2937 121),Z7450,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u48 Z777 48),Z4705,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1611,(R Z5599 u96 96),Z1611,Z1611⟩,⟨(R u78 Z2394 78),Z6453,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7685,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨Z264,Z3462,Z264,Z264⟩,⟨Z1113,(R Z5069 u120 120),Z1113,Z1113⟩,⟨(R u117 Z1917 117),Z5719,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2608,Z6911,Z2608,Z2608⟩⟩,⟨⟨(R u91 Z538 91),Z3645,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1299,(R (R Z5243 u96 96) u120 120),Z1299,Z1299⟩,⟨(R u121 Z2125 121),(R Z5871 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2763 53),Z7232,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z710,Z3854,Z710,Z710⟩,⟨Z1497,(R Z5509 u96 96),Z1497,Z1497⟩,⟨(R u48 Z2254 48),Z6226,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z2955 57),Z7506,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z887,(R Z4933 u120 120),Z887,Z887⟩,⟨Z1627,(R (R Z5621 u96 96) u120 120),Z1627,Z1627⟩,⟨Z2415,Z6537,Z2415,Z2415⟩,⟨Z3228,Z7770,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 (R u48 Z3281 48) 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R Z4985 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u100 Z1749 100),(R (R Z5648 u96 96) u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2451 u112 112),Z6610,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3505,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1151,(R Z5121 u96 96),Z1151,Z1151⟩,⟨Z1975,Z5774,Z1975,Z1975⟩,⟨Z2671,Z6979,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z628 78),Z3718,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1338,Z5305,Z1338,Z1338⟩,⟨Z2175,Z6018,Z2175,Z2175⟩,⟨(R u117 Z2844 117),Z7337,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z733,(R Z4261 u96 96),Z733,Z733⟩,⟨(R u78 Z1543 78),(R Z5547 u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2328,Z6318,Z2328,Z2328⟩,⟨(R u121 Z3028 121),Z7619,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3357,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R Z5017 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1817 u67 67),Z5669,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u48 Z2469 48),Z6666,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u65 Z422 65),Z3568,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1186,(R Z5161 u120 120),Z1186,Z1186⟩,⟨Z2023,Z5804,Z2023,Z2023⟩,⟨(R u53 Z2729 53),Z7070,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3778,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u91 Z1387 91),(R Z5347 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2196,Z6082,Z2196,Z2196⟩,⟨(R u57 Z2921 57),Z7425,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z749,(R Z4467 u96 96),Z749,Z749⟩,⟨(R Z1574 u27 27),Z5586,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u48 Z2360 48),Z6386,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3092,Z7654,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3418,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1087,Z5050,Z1087,Z1087⟩,⟨(R u53 Z1883 53),(R Z5698 u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2560,Z6823,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z485 78),Z3613,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1254 57),(R Z5204 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),(R Z5858 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2751 117),Z7184,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3808,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1455,Z5381,Z1455,Z1455⟩,⟨Z2233,Z6162,Z2233,Z2233⟩,⟨(R u121 Z2942 121),Z7468,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4715 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1615 64),(R Z5605 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u48 Z2403 48),Z6462,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3158,Z7703,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z295,Z3467,Z295,Z295⟩,⟨Z1117,Z5074,Z1117,Z1117⟩,⟨Z1935,(R Z5728 u120 120),Z1935,Z1935⟩,⟨Z2619,Z6917,Z2619,Z2619⟩⟩,⟨⟨(R u4 Z554 4),Z3671,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1309,Z5247,Z1309,Z1309⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u117 Z2787 117),Z7253,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z714,Z3873,Z714,Z714⟩,⟨Z1501,(R Z5513 u96 96),Z1501,Z1501⟩,⟨(R u100 Z2276 100),Z6253,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z2975 121),Z7518,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z899,(R Z4939 u96 96),Z899,Z899⟩,⟨(R u65 Z1694 65),(R Z5626 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2419,Z6545,Z2419,Z2419⟩,⟨Z3257,Z7809,Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u48 Z3267 48) 64),Z7837,(R u1 Z9 1)⟩,⟨(R Z915 u66 66),Z4951,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1718,(R Z5631 u96 96),Z1718,Z1718⟩,⟨Z2440,Z6557,Z2440,Z2440⟩⟩,⟨⟨Z321,Z3477,Z321,Z321⟩,⟨Z1124,(R Z5084 u120 120),Z1124,Z1124⟩,⟨Z1946,(R Z5747 u120 120),Z1946,Z1946⟩,⟨Z2634,Z6940,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z563 4),Z3682,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1315,Z5266,Z1315,Z1315⟩,⟨Z2157,Z5978,Z2157,Z2157⟩,⟨(R u53 Z2807 53),Z7280,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z719,Z3880,Z719,Z719⟩,⟨Z1509,(R Z5519 u96 96),Z1509,Z1509⟩,⟨Z2299,Z6270,Z2299,Z2299⟩,⟨(R u121 Z2980 121),Z7548,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3319,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z4990 u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z5654,Z1782,Z1782⟩,⟨(R u48 Z2458 48),Z6630,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3534,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1158,(R Z5126 u96 96),Z1158,Z1158⟩,⟨Z1986,(R Z5779 u120 120),Z1986,Z1986⟩,⟨(R Z2692 u36 36),Z7002,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u78 Z634 78),Z3726,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1372 91),(R Z5327 u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2182,Z6046,Z2182,Z2182⟩,⟨Z2865,Z7383,Z2865,Z2865⟩⟩,⟨⟨Z738,(R Z4425 u96 96),Z738,Z738⟩,⟨Z1553,(R Z5562 u120 120),Z1553,Z1553⟩,⟨Z2345,Z6334,Z2345,Z2345⟩,⟨(R u121 Z3039 121),Z7639,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3375,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),Z5026,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z5681,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6694,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u65 Z431 65),Z3583,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1207,Z5171,Z1207,Z1207⟩,⟨Z2028,(R Z5824 u120 120),Z2028,Z2028⟩,⟨(R u117 Z2737 117),Z7112,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3786,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨Z2210,Z6118,Z2210,Z2210⟩,⟨(R u57 Z2929 57),Z7431,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z754,Z4585,Z754,Z754⟩,⟨Z1595,(R Z5592 u96 96),Z1595,Z1595⟩,⟨(R u78 Z2381 78),Z6414,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R Z3100 u128 128),Z7669,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z228,Z3427,Z228,Z228⟩,⟨Z1097,Z5055,Z1097,Z1097⟩,⟨(R u117 Z1903 117),(R Z5704 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2582,Z6860,Z2582,Z2582⟩⟩,⟨⟨(R Z514 u27 27),Z3633,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5234,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2102 57),(R Z5863 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2756 53),Z7197,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z703 78),Z3830,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1472,(R Z5404 u120 120),Z1472,Z1472⟩,⟨Z2240,Z6193,Z2240,Z2240⟩,⟨(R u57 Z2948 57),Z7479,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z859,Z4907,Z859,Z859⟩,⟨Z1620,(R Z5611 u96 96),Z1620,Z1620⟩,⟨(R u48 Z2408 48),Z6482,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3206 u128 128),Z7730,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 (R u48 Z3274 48) 64),Z7849,(R u1 Z14 1)⟩,⟨Z924,Z4977,Z924,Z924⟩,⟨(R Z1735 u36 36),(R Z5641 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2444,Z6570,Z2444,Z2444⟩⟩,⟨⟨(R (R Z329 u67 67) u72 72),Z3489,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨Z1128,(R Z5111 u120 120),Z1128,Z1128⟩,⟨Z1950,(R Z5757 u120 120),Z1950,Z1950⟩,⟨Z2661,Z6944,Z2661,Z2661⟩⟩,⟨⟨Z615,Z3688,Z615,Z615⟩,⟨Z1325,Z5283,Z1325,Z1325⟩,⟨Z2162,Z5990,Z2162,Z2162⟩,⟨(R u53 Z2817 53),Z7295,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z723,Z3885,Z723,Z723⟩,⟨Z1518,Z5530,Z1518,Z1518⟩,⟨Z2316,Z6294,Z2316,Z2316⟩,⟨(R u57 Z3000 57),Z7567,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3337,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),Z5000,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1790 u36 36),Z5660,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6646,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3542,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1163,Z5136,Z1163,Z1163⟩,⟨Z2002,(R Z5784 u120 120),Z2002,Z2002⟩,⟨(R u100 Z2706 100),Z7024,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z639,Z3738,Z639,Z639⟩,⟨(R u91 Z1376 91),Z5339,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2186,Z6061,Z2186,Z2186⟩,⟨Z2878,Z7395,Z2878,Z2878⟩⟩,⟨⟨Z742,(R Z4445 u96 96),Z742,Z742⟩,⟨Z1561,(R Z5573 u120 120),Z1561,Z1561⟩,⟨(R u48 Z2349 48),Z6358,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3061,Z7644,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3384,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1062 117),Z5034,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z5685,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6764,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z456,Z3589,Z456,Z456⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R Z5189 u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨Z2033,(R Z5833 u120 120),Z2033,Z2033⟩,⟨(R u117 Z2742 117),Z7148,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3797,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1418 u27 27),Z5362,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2216,Z6137,Z2216,Z2216⟩,⟨(R u121 Z2933 121),Z7445,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z766,(R Z4693 u120 120),Z766,Z766⟩,⟨Z1599,(R Z5596 u96 96),Z1599,Z1599⟩,⟨Z2391,Z6434,Z2391,Z2391⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7676,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3445,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1103,Z5063,Z1103,Z1103⟩,⟨(R u117 Z1911 117),(R Z5713 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2599,Z6878,Z2599,Z2599⟩⟩,⟨⟨(R u91 Z531 91),Z3641,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1280 121),(R Z5238 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z5868,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2760 53),Z7211,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z707,Z3839,Z707,Z707⟩,⟨Z1485,(R Z5412 u120 120),Z1485,Z1485⟩,⟨Z2245,Z6214,Z2245,Z2245⟩,⟨(R u57 Z2952 57),Z7486,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z879,Z4923,Z879,Z879⟩,⟨(R u64 Z1624 64),(R Z5616 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2412,Z6502,Z2412,Z2412⟩,⟨Z3211,Z7757,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u48 Z3278 48) 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u27 27),(R Z4981 u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1743,(R Z5645 u96 96),Z1743,Z1743⟩,⟨(R Z2448 u112 112),Z6602,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3500,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1137,(R Z5117 u96 96),Z1137,Z1137⟩,⟨Z1972,Z5765,Z1972,Z1972⟩,⟨Z2667,Z6973,Z2667,Z2667⟩⟩,⟨⟨(R Z621 u14 14),Z3712,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1334,Z5298,Z1334,Z1334⟩,⟨Z2169,Z6006,Z2169,Z2169⟩,⟨(R u53 Z2821 53),Z7304,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z730,Z4185,Z730,Z730⟩,⟨(R u78 Z1534 78),Z5540,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2321,Z6309,Z2321,Z2321⟩,⟨(R u57 Z3013 57),Z7576,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3352,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R Z5008 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1802,Z5666,Z1802,Z1802⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6658,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3551,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1181,Z5147,Z1181,Z1181⟩,⟨Z2012,(R Z5792 u120 120),Z2012,Z2012⟩,⟨(R u53 Z2724 53),Z7038,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3758,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1384 91),(R Z5343 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2190,Z6074,Z2190,Z2190⟩,⟨(R u57 Z2917 57),Z7408,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z746,(R Z4457 u96 96),Z746,Z746⟩,⟨Z1568,(R Z5582 u120 120),Z1568,Z1568⟩,⟨Z2354,Z6370,Z2354,Z2354⟩,⟨Z3072,Z7648,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3412,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),Z5046,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1877 53),Z5695,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6788,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z466 u14 14),Z3595,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1242 57),Z5199,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2053 u36 36),Z5854,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2748 117),Z7173,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3803,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5376,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2225,Z6150,Z2225,Z2225⟩,⟨(R u121 Z2938 121),Z7455,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u48 Z778 48),(R Z4709 u120 120),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1612,(R Z5600 u96 96),Z1612,Z1612⟩,⟨(R Z2395 u112 112),Z6454,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7691,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3463,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1114,Z5070,Z1114,Z1114⟩,⟨Z1919,(R Z5721 u120 120),Z1919,Z1919⟩,⟨Z2611,Z6912,Z2611,Z2611⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z3647,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1300,(R Z5244 u96 96),Z1300,Z1300⟩,⟨(R u121 Z2126 121),Z5872,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2784 117),Z7234,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z711,Z3861,Z711,Z711⟩,⟨Z1498,(R Z5510 u96 96),Z1498,Z1498⟩,⟨(R Z2266 u36 36),Z6238,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u57 Z2956 57),Z7508,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z888,Z4935,Z888,Z888⟩,⟨(R u1 Z1663 1),(R Z5622 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2416,Z6538,Z2416,Z2416⟩,⟨Z3229,Z7785,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3282 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,(R Z4986 u96 96),Z956,Z956⟩,⟨(R u100 Z1750 100),(R (R Z5649 u96 96) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2452 u112 112),Z6613,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3506,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1153,(R Z5122 u96 96),Z1153,Z1153⟩,⟨Z1976,(R Z5775 u120 120),Z1976,Z1976⟩,⟨Z2677,Z6980,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z629 78),Z3719,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1339,(R Z5307 u120 120),Z1339,Z1339⟩,⟨Z2176,Z6022,Z2176,Z2176⟩,⟨(R u117 Z2845 117),Z7339,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z734,Z4293,Z734,Z734⟩,⟨Z1544,Z5550,Z1544,Z1544⟩,⟨Z2334,Z6322,Z2334,Z2334⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7621,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3359,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),Z5018,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z5670,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6674,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u65 Z424 65),Z3569,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,Z5164,Z1191,Z1191⟩,⟨Z2024,(R Z5811 u120 120),Z2024,Z2024⟩,⟨(R u53 Z2731 53),Z7071,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3780,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1389 91),(R (R Z5348 u96 96) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2198,Z6086,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z7427,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z750,Z4493,Z750,Z750⟩,⟨(R u91 Z1590 91),(R Z5587 u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u48 Z2362 48),Z6390,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3093,Z7656,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3420,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1088,(R Z5051 u120 120),Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z5699,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2572,Z6825,Z2572,Z2572⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z3614,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5222 u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2089 57),(R Z5859 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2752 117),Z7186,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3823,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1461,(R Z5386 u120 120),Z1461,Z1461⟩,⟨Z2236,Z6170,Z2236,Z2236⟩,⟨(R u121 Z2943 121),Z7474,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z833,(R Z4717 u120 120),Z833,Z833⟩,⟨(R u64 Z1616 64),(R Z5606 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2404 48),Z6470,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u64 Z3174 64),Z7710,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨Z301,Z3469,Z301,Z301⟩,⟨Z1118,(R Z5075 u96 96),Z1118,Z1118⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨Z2620,Z6920,Z2620,Z2620⟩⟩,⟨⟨(R u4 Z555 4),Z3674,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1310,(R Z5254 u120 120),Z1310,Z1310⟩,⟨Z2147,Z5962,Z2147,Z2147⟩,⟨(R u117 Z2788 117),Z7261,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z715,Z3875,Z715,Z715⟩,⟨Z1502,(R Z5515 u96 96),Z1502,Z1502⟩,⟨(R u100 Z2282 100),Z6254,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z2976 121),Z7525,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z908,Z4942,Z908,Z908⟩,⟨(R u65 Z1700 65),(R Z5627 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2420,Z6546,Z2420,Z2420⟩,⟨(R Z3258 u128 128),Z7812,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u64 (R u48 Z3270 48) 64),Z7838,(R u1 Z11 1)⟩,⟨(R (R Z916 u66 66) u84 84),(R Z4966 u96 96),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1720,(R Z5638 u96 96),Z1720,Z1720⟩,⟨Z2441,Z6558,Z2441,Z2441⟩⟩,⟨⟨Z323,Z3481,Z323,Z323⟩,⟨Z1125,Z5086,Z1125,Z1125⟩,⟨Z1947,(R Z5748 u120 120),Z1947,Z1947⟩,⟨Z2639,Z6941,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z564 4),Z3683,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1316,(R Z5273 u120 120),Z1316,Z1316⟩,⟨Z2158,Z5982,Z2158,Z2158⟩,⟨(R u53 Z2808 53),Z7281,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z720,Z3881,Z720,Z720⟩,⟨Z1511,(R Z5520 u96 96),Z1511,Z1511⟩,⟨Z2308,Z6278,Z2308,Z2308⟩,⟨(R u121 Z2981 121),Z7557,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3321,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4991,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1787 u36 36),Z5655,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u48 Z2459 48),Z6634,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3538,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1160,Z5127,Z1160,Z1160⟩,⟨Z1995,Z5780,Z1995,Z1995⟩,⟨Z2694,Z7004,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z635 78),Z3733,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1373 91),Z5330,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2183,Z6050,Z2183,Z2183⟩,⟨Z2866,Z7384,Z2866,Z2866⟩⟩,⟨⟨Z739,(R Z4429 u96 96),Z739,Z739⟩,⟨Z1555,Z5563,Z1555,Z1555⟩,⟨Z2346,Z6342,Z2346,Z2346⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7640,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3376,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),Z5028,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z5682,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u48 Z2476 48),Z6702,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨Z436,Z3585,Z436,Z436⟩,⟨Z1208,(R Z5179 u120 120),Z1208,Z1208⟩,⟨Z2029,Z5825,Z2029,Z2029⟩,⟨(R u117 Z2738 117),Z7116,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3787,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1406,Z5355,Z1406,Z1406⟩,⟨Z2212,Z6126,Z2212,Z2212⟩,⟨(R u121 Z2930 121),Z7432,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z757,Z4587,Z757,Z757⟩,⟨(R u91 Z1596 91),(R Z5593 u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2382,Z6418,Z2382,Z2382⟩,⟨(R Z3101 u128 128),Z7673,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3428,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1098,Z5057,Z1098,Z1098⟩,⟨(R u117 Z1905 117),Z5705,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2583,Z6870,Z2583,Z2583⟩⟩,⟨⟨Z515,Z3635,Z515,Z515⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5235 u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2112 121),(R Z5864 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2757 53),Z7198,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z704 78),Z3833,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1473,Z5407,Z1473,Z1473⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨(R u57 Z2949 57),Z7480,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z864,(R Z4908 u96 96),Z864,Z864⟩,⟨(R u64 Z1621 64),(R (R Z5613 u96 96) u120 120),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2409 48),Z6486,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3207 u128 128),Z7744,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3275 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,Z4978,Z930,Z930⟩,⟨(R Z1736 u36 36),(R Z5642 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2445,Z6578,Z2445,Z2445⟩⟩,⟨⟨(R (R Z330 u67 67) u72 72),Z3493,(R (R Z330 u67 67) u72 72),(R (R Z330 u67 67) u72 72)⟩,⟨Z1129,Z5113,Z1129,Z1129⟩,⟨Z1963,Z5762,Z1963,Z1963⟩,⟨Z2663,Z6964,Z2663,Z2663⟩⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨Z1328,(R Z5288 u120 120),Z1328,Z1328⟩,⟨Z2164,Z5994,Z2164,Z2164⟩,⟨(R u53 Z2818 53),Z7301,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z724,Z3886,Z724,Z724⟩,⟨Z1531,Z5531,Z1531,Z1531⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨(R u57 Z3002 57),Z7568,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3339,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z5001,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u100 Z1796 100),Z5661,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u48 Z2463 48),Z6653,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u1 Z396 1),Z3543,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1164,Z5137,Z1164,Z1164⟩,⟨Z2003,(R Z5785 u120 120),Z2003,Z2003⟩,⟨(R (R Z2714 u84 84) u120 120),Z7025,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z640,Z3739,Z640,Z640⟩,⟨(R u91 Z1377 91),(R Z5340 u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2187,Z6062,Z2187,Z2187⟩,⟨(R u64 Z2879 64),Z7399,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z743,(R Z4449 u96 96),Z743,Z743⟩,⟨Z1562,Z5575,Z1562,Z1562⟩,⟨(R u48 Z2350 48),Z6361,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u64 Z3069 64),Z7645,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨Z199,Z3385,Z199,Z199⟩,⟨(R u117 Z1064 117),Z5042,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z5686,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6781,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z3591,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),Z5192,(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u48 Z2038 48),(R Z5834 u120 120),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2744 117),Z7160,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3799,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1419 u27 27),Z5363,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2219,Z6138,Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z7447,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u48 Z767 48),Z4697,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R Z1603 u96 96),(R Z5597 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u78 Z2392 78),Z6438,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7682,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3446,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1104,Z5064,Z1104,Z1104⟩,⟨(R u117 Z1913 117),Z5715,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2601,Z6902,Z2601,Z2601⟩⟩,⟨⟨Z532,Z3642,Z532,Z532⟩,⟨Z1288,(R Z5239 u96 96),Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R Z5869 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2761 53),Z7228,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z708,Z3840,Z708,Z708⟩,⟨Z1495,(R Z5413 u120 120),Z1495,Z1495⟩,⟨(R u48 Z2248 48),Z6218,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z2953 57),Z7502,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z882,(R Z4924 u96 96),Z882,Z882⟩,⟨(R u64 Z1625 64),(R Z5617 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2413,Z6533,Z2413,Z2413⟩,⟨(R u64 Z3216 64),Z7759,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z3279 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u27 27),(R Z4982 u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1744,(R Z5646 u96 96),Z1744,Z1744⟩,⟨(R Z2449 u112 112),Z6606,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3501,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1146,(R Z5118 u96 96),Z1146,Z1146⟩,⟨Z1973,Z5766,Z1973,Z1973⟩,⟨Z2668,Z6976,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z626 78),Z3713,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1336,(R Z5299 u120 120),Z1336,Z1336⟩,⟨Z2171,Z6010,Z2171,Z2171⟩,⟨(R u53 Z2822 53),Z7305,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z731,Z4187,Z731,Z731⟩,⟨Z1535,Z5541,Z1535,Z1535⟩,⟨Z2322,Z6310,Z2322,Z2322⟩,⟨(R u121 Z3026 121),Z7586,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3353,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z990 4),Z5011,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1803,Z5667,Z1803,Z1803⟩,⟨(R u48 Z2467 48),Z6661,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u65 Z418 65),Z3563,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5153 u120 120),Z1182,Z1182⟩,⟨Z2018,Z5802,Z2018,Z2018⟩,⟨(R u53 Z2725 53),Z7042,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3763,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1385 91),(R Z5344 u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2194,Z6077,Z2194,Z2194⟩,⟨(R u57 Z2918 57),Z7423,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z747,(R Z4461 u96 96),Z747,Z747⟩,⟨Z1569,(R Z5583 u120 120),Z1569,Z1569⟩,⟨Z2356,Z6374,Z2356,Z2356⟩,⟨Z3086,Z7649,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3413,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1076,(R Z5047 u120 120),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z5696,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6800,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z472 78),Z3596,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1245 57),Z5200,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z5855,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨(R u117 Z2749 117),Z7176,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3805,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1447,Z5377,Z1447,Z1447⟩,⟨Z2228,Z6154,Z2228,Z2228⟩,⟨(R u121 Z2939 121),Z7457,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z779 u14 14),(R Z4711 u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1613 64),(R Z5602 u96 96),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2401,Z6456,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7693,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3464,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1115,Z5071,Z1115,Z1115⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨Z2613,Z6913,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z548 4),Z3649,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1302,(R Z5245 u96 96),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z5914,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2785 117),Z7235,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z712,Z3866,Z712,Z712⟩,⟨Z1499,(R Z5511 u96 96),Z1499,Z1499⟩,⟨(R u100 Z2270 100),Z6242,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2973 121),Z7509,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z895,Z4936,Z895,Z895⟩,⟨(R u1 Z1677 1),(R Z5623 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2417,Z6541,Z2417,Z2417⟩,⟨Z3237,Z7803,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 (R u48 Z3283 48) 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z958 91),(R (R Z4987 u96 96) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1755,(R Z5650 u96 96),Z1755,Z1755⟩,⟨(R u48 Z2455 48),Z6614,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3527,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1155,(R (R Z5123 u96 96) u120 120),Z1155,Z1155⟩,⟨Z1977,Z5776,Z1977,Z1977⟩,⟨Z2681,Z6986,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z631 78),Z3721,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1368 91),(R Z5308 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2177,Z6030,Z2177,Z2177⟩,⟨(R u117 Z2846 117),Z7340,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z735,(R Z4299 u120 120),Z735,Z735⟩,⟨(R u78 Z1545 78),(R Z5555 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2336,Z6325,Z2336,Z2336⟩,⟨(R u121 Z3036 121),Z7633,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3366,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z5020,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z5671,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6678,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u65 Z427 65),Z3570,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,(R Z5168 u120 120),Z1195,Z1195⟩,⟨Z2025,(R Z5812 u120 120),Z2025,Z2025⟩,⟨(R u53 Z2732 53),Z7076,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3782,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 Z1390 91),(R Z5349 u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2206,Z6094,Z2206,Z2206⟩,⟨(R u57 Z2926 57),Z7428,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z751,Z4509,Z751,Z751⟩,⟨(R u91 Z1591 91),(R Z5588 u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2365,Z6394,Z2365,Z2365⟩,⟨Z3094,Z7658,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3422,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1090,(R Z5052 u120 120),Z1090,Z1090⟩,⟨(R u53 Z1887 53),Z5701,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2573,Z6827,Z2573,Z2573⟩⟩,⟨⟨Z493,Z3620,Z493,Z493⟩,⟨(R u121 Z1268 121),Z5223,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z5860,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2753,Z7190,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z700 78),Z3826,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1469,Z5388,Z1469,Z1469⟩,⟨Z2237,Z6178,Z2237,Z2237⟩,⟨(R u121 Z2944 121),Z7475,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4719 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1617,(R Z5607 u96 96),Z1617,Z1617⟩,⟨(R u48 Z2405 48),Z6471,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3183,Z7719,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z302,Z3470,Z302,Z302⟩,⟨Z1119,Z5076,Z1119,Z1119⟩,⟨Z1939,(R Z5739 u120 120),Z1939,Z1939⟩,⟨Z2621,Z6926,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z557 4),Z3675,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1311,Z5257,Z1311,Z1311⟩,⟨Z2149,Z5966,Z2149,Z2149⟩,⟨(R u117 Z2789 117),Z7267,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z716,Z3876,Z716,Z716⟩,⟨Z1504,(R Z5516 u96 96),Z1504,Z1504⟩,⟨(R (R Z2291 u76 76) u112 112),Z6258,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u121 Z2977 121),Z7527,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z4946,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u65 Z1703 65),(R (R Z5628 u96 96) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2421,Z6549,Z2421,Z2421⟩,⟨(R Z3259 u128 128),Z7819,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3271 64),Z7840,(R u1 Z12 1)⟩,⟨Z917,(R Z4975 u120 120),Z917,Z917⟩,⟨Z1729,(R (R Z5639 u96 96) u120 120),Z1729,Z1729⟩,⟨Z2442,Z6561,Z2442,Z2442⟩⟩,⟨⟨Z327,Z3483,Z327,Z327⟩,⟨Z1126,(R Z5102 u96 96),Z1126,Z1126⟩,⟨Z1948,(R Z5749 u120 120),Z1948,Z1948⟩,⟨Z2646,Z6942,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z566 4),Z3684,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨Z2159,Z5986,Z2159,Z2159⟩,⟨(R u53 Z2809 53),Z7284,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z721,Z3882,Z721,Z721⟩,⟨Z1513,Z5521,Z1513,Z1513⟩,⟨Z2310,Z6282,Z2310,Z2310⟩,⟨(R u121 Z2982 121),Z7558,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3323,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z4994,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1788 u36 36),Z5657,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6638,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z387,Z3539,Z387,Z387⟩,⟨Z1161,Z5130,Z1161,Z1161⟩,⟨Z1998,Z5782,Z1998,Z1998⟩,⟨(R u100 Z2695 100),Z7005,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z637,Z3735,Z637,Z637⟩,⟨(R u91 Z1374 91),(R Z5336 u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2184,Z6054,Z2184,Z2184⟩,⟨(R u64 Z2876 64),Z7385,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z740,(R Z4433 u96 96),Z740,Z740⟩,⟨Z1556,Z5564,Z1556,Z1556⟩,⟨Z2347,Z6350,Z2347,Z2347⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7641,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3380,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1058 117),Z5030,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z5683 u120 120),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2507,Z6740,Z2507,Z2507⟩⟩,⟨⟨Z440,Z3586,Z440,Z440⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R Z5187 u120 120),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨Z2030,(R Z5828 u120 120),Z2030,Z2030⟩,⟨(R u117 Z2740 117),Z7122,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3789,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1407,(R Z5359 u120 120),Z1407,Z1407⟩,⟨Z2214,Z6129,Z2214,Z2214⟩,⟨(R u121 Z2931 121),Z7434,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z758,Z4629,Z758,Z758⟩,⟨(R u91 Z1597 91),(R (R Z5594 u96 96) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u78 Z2383 78),Z6422,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3102,Z7674,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3430,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1101,(R Z5060 u96 96),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z5706,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2584,Z6871,Z2584,Z2584⟩⟩,⟨⟨(R Z517 u27 27),Z3637,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5236 u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2115 121),(R Z5865 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2758 53),Z7199,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z705,Z3835,Z705,Z705⟩,⟨Z1474,(R Z5408 u120 120),Z1474,Z1474⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨(R u57 Z2950 57),Z7483,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z869,(R Z4917 u120 120),Z869,Z869⟩,⟨(R u64 Z1622 64),(R Z5614 u96 96),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2410 48),Z6493,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R Z3208 u128 128),Z7755,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 (R u48 Z3276 48) 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R Z4979 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1737,(R (R Z5643 u96 96) u120 120),Z1737,Z1737⟩,⟨Z2446,Z6590,Z2446,Z2446⟩⟩,⟨⟨(R (R Z332 u67 67) u72 72),Z3495,(R (R Z332 u67 67) u72 72),(R (R Z332 u67 67) u72 72)⟩,⟨Z1134,(R Z5115 u96 96),Z1134,Z1134⟩,⟨Z1965,Z5763,Z1965,Z1965⟩,⟨Z2665,Z6967,Z2665,Z2665⟩⟩,⟨⟨Z619,Z3707,Z619,Z619⟩,⟨Z1329,Z5289,Z1329,Z1329⟩,⟨Z2166,Z5998,Z2166,Z2166⟩,⟨(R u53 Z2819 53),Z7302,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z728,(R Z4137 u96 96),Z728,Z728⟩,⟨(R u78 Z1532 78),Z5536,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨(R u57 Z3010 57),Z7572,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3341,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z5003,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u100 Z1797 100),Z5662,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6654,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3547,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,Z5142,Z1177,Z1177⟩,⟨Z2008,Z5787,Z2008,Z2008⟩,⟨(R u53 Z2722 53),Z7028,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z641,Z3741,Z641,Z641⟩,⟨(R u91 Z1379 91),(R Z5341 u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2188,Z6066,Z2188,Z2188⟩,⟨Z2882,Z7401,Z2882,Z2882⟩⟩,⟨⟨Z744,(R (R Z4453 u96 96) u120 120),Z744,Z744⟩,⟨Z1563,(R Z5577 u120 120),Z1563,Z1563⟩,⟨(R u48 Z2351 48),Z6362,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u64 Z3070 64),Z7646,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3386,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),(R Z5043 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6782,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),Z3593,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R Z5195 u96 96),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u48 Z2039 48),Z5836,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u117 Z2745 117),Z7161,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3800,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1420,(R Z5369 u120 120),Z1420,Z1420⟩,⟨Z2222,Z6142,Z2222,Z2222⟩,⟨(R u121 Z2936 121),Z7449,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u48 Z768 48),Z4701,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1609,(R Z5598 u96 96),Z1609,Z1609⟩,⟨(R u78 Z2393 78),Z6450,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7683,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3447,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1107,Z5065,Z1107,Z1107⟩,⟨(R u117 Z1914 117),Z5716,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2607,Z6905,Z2607,Z2607⟩⟩,⟨⟨(R u91 Z535 91),Z3644,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1296,(R Z5241 u96 96),Z1296,Z1296⟩,⟨(R u121 Z2123 121),(R Z5870 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2762 53),Z7229,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z709,Z3841,Z709,Z709⟩,⟨Z1496,(R Z5414 u120 120),Z1496,Z1496⟩,⟨(R u48 Z2249 48),Z6222,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z2954 57),Z7504,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z885,Z4925,Z885,Z885⟩,⟨(R u64 Z1626 64),(R Z5620 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2414,Z6534,Z2414,Z2414⟩,⟨(R u64 Z3221 64),Z7763,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u64 (R u48 Z3280 48) 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z943 u27 27),(R Z4983 u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1746,(R (R Z5647 u96 96) u120 120),Z1746,Z1746⟩,⟨(R Z2450 u112 112),Z6609,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3503,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1147,(R Z5119 u96 96),Z1147,Z1147⟩,⟨Z1974,Z5767,Z1974,Z1974⟩,⟨Z2670,Z6978,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z627 78),Z3715,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1337,(R Z5303 u120 120),Z1337,Z1337⟩,⟨Z2174,Z6014,Z2174,Z2174⟩,⟨(R u117 Z2843 117),Z7333,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z732,Z4233,Z732,Z732⟩,⟨(R u78 Z1536 78),Z5545,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2325,Z6317,Z2325,Z2325⟩,⟨(R u121 Z3027 121),Z7601,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3355,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1023,Z5012,Z1023,Z1023⟩,⟨Z1808,(R Z5668 u120 120),Z1808,Z1808⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6662,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3566,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1184,Z5156,Z1184,Z1184⟩,⟨Z2021,(R Z5803 u120 120),Z2021,Z2021⟩,⟨(R u53 Z2728 53),Z7047,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3775,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1386 91),(R Z5346 u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2195,Z6078,Z2195,Z2195⟩,⟨(R u57 Z2920 57),Z7424,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z748,(R Z4465 u96 96),Z748,Z748⟩,⟨Z1573,Z5585,Z1573,Z1573⟩,⟨(R u48 Z2359 48),Z6378,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3088,Z7650,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3417,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1082,Z5048,Z1082,Z1082⟩,⟨(R u53 Z1881 53),Z5697,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6819,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z473 78),Z3611,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1253 57),Z5203,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,(R Z5857 u120 120),Z2083,Z2083⟩,⟨(R u117 Z2750 117),Z7182,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3806,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1450,(R Z5378 u120 120),Z1450,Z1450⟩,⟨Z2230,Z6158,Z2230,Z2230⟩,⟨(R u121 Z2940 121),Z7462,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R Z4713 u120 120),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1614,(R (R Z5604 u96 96) u120 120),Z1614,Z1614⟩,⟨(R u48 Z2402 48),Z6458,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7699,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨Z289,Z3465,Z289,Z289⟩,⟨Z1116,Z5072,Z1116,Z1116⟩,⟨Z1931,Z5724,Z1931,Z1931⟩,⟨Z2618,Z6915,Z2618,Z2618⟩⟩,⟨⟨(R u4 Z551 4),Z3651,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1305,(R Z5246 u96 96),Z1305,Z1305⟩,⟨Z2131,Z5954,Z2131,Z2131⟩,⟨(R u117 Z2786 117),Z7236,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z713,Z3868,Z713,Z713⟩,⟨Z1500,(R Z5512 u96 96),Z1500,Z1500⟩,⟨Z2271,Z6246,Z2271,Z2271⟩,⟨(R u121 Z2974 121),Z7516,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z897,Z4938,Z897,Z897⟩,⟨Z1680,(R Z5624 u96 96),Z1680,Z1680⟩,⟨Z2418,Z6542,Z2418,Z2418⟩,⟨Z3256,Z7805,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u64 (R u48 Z3284 48) 64),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u91 Z961 91),(R Z4988 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1763 u66 66),(R Z5651 u96 96),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2456 48),Z6618,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3530,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1156,(R Z5124 u96 96),Z1156,Z1156⟩,⟨Z1982,Z5777,Z1982,Z1982⟩,⟨(R Z2690 u36 36),Z6993,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u78 Z632 78),Z3722,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1369 91),(R Z5309 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2178,Z6034,Z2178,Z2178⟩,⟨(R u117 Z2847 117),Z7341,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z736,(R Z4369 u96 96),Z736,Z736⟩,⟨(R u78 Z1546 78),Z5557,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2342,Z6326,Z2342,Z2342⟩,⟨(R u121 Z3037 121),Z7635,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3372,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨(R u53 Z1041 53),Z5023,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z5676 u120 120),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u48 Z2472 48),Z6682,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u65 Z428 65),Z3581,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,Z5169,Z1197,Z1197⟩,⟨Z2026,(R Z5813 u120 120),Z2026,Z2026⟩,⟨(R u53 Z2735 53),Z7089,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3783,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u91 Z1391 91),(R Z5350 u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2207,Z6102,Z2207,Z2207⟩,⟨(R u57 Z2927 57),Z7429,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z752,Z4511,Z752,Z752⟩,⟨(R u91 Z1592 91),(R Z5589 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2379,Z6409,Z2379,Z2379⟩,⟨Z3098,Z7663,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3424,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1091,(R Z5053 u120 120),Z1091,Z1091⟩,⟨(R u53 Z1891 53),(R Z5702 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2576,Z6840,Z2576,Z2576⟩⟩,⟨⟨Z500,Z3621,Z500,Z500⟩,⟨(R u121 Z1270 121),(R Z5231 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),Z5861,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2754 53),Z7191,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z701 78),Z3827,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1470,(R Z5393 u120 120),Z1470,Z1470⟩,⟨Z2238,Z6182,Z2238,Z2238⟩,⟨(R u121 Z2945 121),Z7476,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4731,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1618,(R Z5608 u96 96),Z1618,Z1618⟩,⟨(R u48 Z2406 48),Z6474,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3204,Z7720,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z303,Z3471,Z303,Z303⟩,⟨Z1122,Z5078,Z1122,Z1122⟩,⟨Z1942,Z5740,Z1942,Z1942⟩,⟨Z2622,Z6928,Z2622,Z2622⟩⟩,⟨⟨(R u4 Z560 4),Z3677,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1312,Z5263,Z1312,Z1312⟩,⟨Z2151,Z5970,Z2151,Z2151⟩,⟨(R Z2805 u120 120),Z7272,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z717,Z3877,Z717,Z717⟩,⟨Z1505,(R (R Z5517 u96 96) u120 120),Z1505,Z1505⟩,⟨Z2295,Z6262,Z2295,Z2295⟩,⟨(R u121 Z2978 121),Z7533,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z4948 u120 120),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1706,(R Z5629 u96 96),Z1706,Z1706⟩,⟨Z2438,Z6553,Z2438,Z2438⟩,⟨(R Z3260 u128 128),Z7833,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29742 ok29742)
