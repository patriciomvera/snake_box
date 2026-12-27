import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s38504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16040943791) (lf 74770817679368) (lf 57349)) (node (lf 3959676955) (lf 3219847) (lf 855781789896507442) (lf 3959676955)) (node (lf 63225878470707) (lf 6346391613663047041048) (lf 63225878470707) (lf 63225878470707)) (node (lf 8117504253868195217548) (lf 98964368523316) (lf 8117504253868195217548) (lf 8117504253868195217548))) (node (node (lf 40134926082057) (lf 135805928259766) (lf 7010555458514021908492) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 107212987924510) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 135802505322663) (lf 918817894920978456) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726246480931749908) (lf 116556286296128) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 17043571204103) (lf 3178789) (lf 765693304540315668) (lf 17043571204103)) (node (lf 102816082665643) (lf 109964250021960) (lf 102816082665643) (lf 102816082665643)) (node (lf 68723839311917) (lf 918821193724297246) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241820749) (lf 950352989795991572) (lf 6241820749) (lf 6241820749))) (node (node (lf 7674638247921714299016) (lf 3342661) (lf 855775192826708006) (lf 7674638247921714299016)) (node (lf 61026049810471) (lf 6862963493724590800912) (lf 61026049810471) (lf 61026049810471)) (node (lf 8412670170696942895236) (lf 7379508371979579588652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 129756532932668) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 1597575) (lf 15906709713) (lf 8560226073697495678984) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 878285499884830736) (lf 1062957271447273528) (lf 86441664369572064459407374)) (node (lf 8929061901273753084066) (lf 6715389545532692463640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 113813078204559) (lf 7527109351664846848054) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 110511187370117) (lf 138004951548090) (lf 1098955282677432332) (lf 110511187370117)) (node (lf 8486322021408760414342) (lf 900827139535339566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 66524279136281) (lf 756691603112132638) (lf 66524279136281) (lf 66524279136281)) (node (lf 679959) (lf 954875279644983372) (lf 679959) (lf 679959))) (node (node (lf 113810124972175) (lf 3260715) (lf 8560036937906308562980) (lf 113810124972175)) (node (lf 59926672416811) (lf 116559172272212) (lf 59926672416811) (lf 59926672416811)) (node (lf 69823350956063) (lf 7527046293573482151976) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 950357389050527782) (lf 876645) (lf 876645))) (node (node (lf 46732801155093) (lf 3473749) (lf 7674638261661448142890) (lf 46732801155093)) (node (lf 105015240155279) (lf 6862999522521609830416) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135164195684672269221896) (lf 7822320301741961707564) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282128667113555558440) (lf 5239505895649074839560) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 4630814725) (lf 16443662515) (lf 6493920523659648335884) (lf 4630814725)) (node (lf 532497) (lf 878297595049787416) (lf 1098982770468175932) (lf 532497)) (node (lf 64325524332597) (lf 6715425574329711493144) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858317001) (lf 100063880609846) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 9597722763) (lf 3219847) (lf 9002947933666353479692) (lf 9597722763)) (node (lf 31338833158153) (lf 107214598537270) (lf 31338833158153) (lf 31338833158153)) (node (lf 1531963) (lf 7822203200455068467230) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 950356287525617672) (lf 1777753) (lf 1777753))) (node (node (lf 9346855575561) (lf 3309875) (lf 801730897383931940) (lf 9346855575561)) (node (lf 59927477723149) (lf 6862873421732043227152) (lf 59927477723149) (lf 59927477723149)) (node (lf 860289795624386718) (lf 7822239234749645635624) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1990891) (lf 1062965521945559082) (lf 1990891) (lf 1990891))) (node (node (lf 954862087250813060) (lf 3309923) (lf 8560172049193664806954) (lf 954862087250813060)) (node (lf 8781505959783715651726) (lf 7527109330774125920272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262142083443753096) (lf 7822239238048180518958) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 8707529810309797806088) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 2617368583) (lf 112434528969722038816768052) (lf 747674507984289804) (lf 2617368583)) (node (lf 99517413531813) (lf 878294296917508126) (lf 8560226103384309628990) (lf 99517413531813)) (node (lf 1098977826827436180) (lf 7822257240352062128152) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027399313) (lf 102262903865402) (lf 14027399313) (lf 14027399313))) (node (node (lf 95117487743115) (lf 3293455) (lf 1062927584633225230) (lf 95117487743115)) (node (lf 128104447385737) (lf 113260637044800) (lf 128104447385737) (lf 128104447385737)) (node (lf 1126004372998078618) (lf 7822257243650597011486) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 950367282910494732) (lf 1007691) (lf 1007691))) (node (node (lf 3288473609) (lf 3178813) (lf 8707718976887310499876) (lf 3288473609)) (node (lf 1062946280693907596) (lf 7526983229984559317008) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1614019) (lf 900812292907139112) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1062965522482430002) (lf 6778560549) (lf 6778560549))) (node (node (lf 3825410071) (lf 3342703) (lf 1098975073886765104) (lf 3825410071)) (node (lf 11215908654132681342992) (lf 900799098767605776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100344237589254090412032012) (lf 954858786567913518) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726093) (lf 8781397851398063046664) (lf 15906726093) (lf 15906726093))))) (node (node (node (node (lf 90119) (lf 131407143362735) (lf 1062924286098341896) (lf 90119)) (node (lf 12550627475) (lf 3441021) (lf 104457765879864) (lf 12550627475)) (node (lf 92487031319405306755432466) (lf 711652312061558808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8707854109071898083468) (lf 7822338320538517733428) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 79791760605869320014209030) (lf 13872496543863466164280) (lf 8707655913298387664908) (lf 79791760605869320014209030)) (node (lf 100617059377319) (lf 92369916002344) (lf 100617059377319) (lf 100617059377319)) (node (lf 1107986125593821334) (lf 927825094175735832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704470204565) (lf 8456699968) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 43433863667727) (lf 3309861) (lf 801722101559345172) (lf 43433863667727)) (node (lf 129205167038635) (lf 954875284275494988) (lf 129205167038635) (lf 129205167038635)) (node (lf 8389107757) (lf 954849990474891294) (lf 8389107757) (lf 8389107757)) (node (lf 761933) (lf 116008409333780) (lf 761933) (lf 761933))) (node (node (lf 1204243) (lf 3375437) (lf 855775192826740774) (lf 1204243)) (node (lf 34637770711055) (lf 774698308798349328) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893181639) (lf 7379535393577343860780) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 134154579509308) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 1597587) (lf 15906513073) (lf 8707908112678497615880) (lf 1597587)) (node (lf 87421510402190) (lf 878304191582781456) (lf 1071971067906097208) (lf 87421510402190)) (node (lf 1482805) (lf 7527046284777389129752) (lf 1482805) (lf 1482805)) (node (lf 936862535504150670) (lf 918834384642506806) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 110512261177481) (lf 14020088513050675347516) (lf 1044912086343712780) (lf 110512261177481)) (node (lf 31338833174565) (lf 107214061633582) (lf 31338833174565) (lf 31338833174565)) (node (lf 31339638497305) (lf 756691607138664478) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038938879508502) (lf 954876378753957966) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 113811198697611) (lf 3457325) (lf 765702100633337892) (lf 113811198697611)) (node (lf 33538124898317) (lf 116559172321364) (lf 33538124898317) (lf 33538124898317)) (node (lf 34638576082975) (lf 774711503206318120) (lf 34638576082975) (lf 34638576082975)) (node (lf 942187) (lf 950373881725190182) (lf 942187) (lf 942187))) (node (node (lf 99516071190675) (lf 3408215) (lf 8707664936990316838954) (lf 99516071190675)) (node (lf 96218744414351) (lf 7600869285471334072336) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 918828890037256236) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 630578718380752904) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 13221568645) (lf 2007157) (lf 6125057699778824273932) (lf 13221568645)) (node (lf 352291) (lf 107212584779800) (lf 1098986069003108412) (lf 352291)) (node (lf 33538661720085) (lf 810731504132325400) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448521) (lf 927843783054721082) (lf 14027448521) (lf 14027448521))) (node (node (lf 10403045515) (lf 3285391) (lf 8781713105571002810380) (lf 10403045515)) (node (lf 57728186064937) (lf 107214866481210) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638576115755) (lf 810734798640676894) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 950367282642059272) (lf 8120901705) (lf 8120901705))) (node (node (lf 1140973577) (lf 3408183) (lf 855774093315080228) (lf 1140973577)) (node (lf 97318390292621) (lf 7600743184681767469072) (lf 97318390292621) (lf 97318390292621)) (node (lf 105015575691422) (lf 837761897721184296) (lf 105015575691422) (lf 105015575691422)) (node (lf 1990819) (lf 116010288349232) (lf 1990819) (lf 1990819))) (node (node (lf 10268893331) (lf 3228009) (lf 9003074050948594499626) (lf 10268893331)) (node (lf 35737416622125) (lf 837748703984304144) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 837765196658720814) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 738665109437841416) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 11208302727) (lf 134705544077493) (lf 6494019602851450667020) (lf 11208302727)) (node (lf 125906229469349) (lf 878301993499017246) (lf 8707908145663846449220) (lf 125906229469349)) (node (lf 31339772796967) (lf 900803493190172696) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 109959216431168) (lf 696403) (lf 696403))) (node (node (lf 112709673787525) (lf 3375385) (lf 1044913185855340558) (lf 112709673787525)) (node (lf 8560081976655523119240) (lf 116553870237760) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738222026805) (lf 900806791725056030) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810643) (lf 1098994316951322636) (lf 1810643) (lf 1810643))) (node (node (lf 79724190736521) (lf 3162431) (lf 8560226089090658467876) (lf 79724190736521)) (node (lf 26941189349415) (lf 711647914417700880) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734412161093) (lf 927833890268758056) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 14160461880) (lf 15638241445) (lf 15638241445))) (node (node (lf 3825410057) (lf 3228021) (lf 8707718983484380266544) (lf 3825410057)) (node (lf 97318524526737) (lf 918813497142902800) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082829) (lf 7527091336166825705524) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 7231889363602151653384) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1106053) (lf 16040960177) (lf 1062924286098374664) (lf 1106053)) (node (lf 4093861909) (lf 3383707) (lf 129749620326456) (lf 4093861909)) (node (lf 102816485367955) (lf 6641584554839210524696) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929465414) (lf 927840487338524724) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 110510650499207) (lf 13872496542763149099064) (lf 8560090967907697573900) (lf 110510650499207)) (node (lf 127005875314855) (lf 107213658980392) (lf 127005875314855) (lf 127005875314855)) (node (lf 31339772813353) (lf 954846692208443416) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 954873080219074632) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 81605370723245044590043142) (lf 3227943) (lf 1098959680723943444) (lf 81605370723245044590043142)) (node (lf 8633913991695816810658) (lf 112163273277516) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 35738356244527) (lf 86869875294238) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 1098994317488193556) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403094675) (lf 3359055) (lf 1071947978161750054) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 6715398548333900709904) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165191) (lf 900814488306450476) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 1062965523690389572) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1409359877) (lf 1712305) (lf 6493893502061884063756) (lf 1409359877)) (node (lf 855771350710796430) (lf 954852740864573456) (lf 1071986461069115448) (lf 855771350710796430)) (node (lf 64325255864371) (lf 774702707247513624) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 100063880151094) (lf 1712209) (lf 1712209))) (node (node (lf 7379454313395251101828) (lf 14093884496544902529118) (lf 8560145011103226118156) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 98966985769012) (lf 26940786663433) (lf 26940786663433)) (node (lf 66524816023593) (lf 7379472335485979164702) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 116556555026516) (lf 1777815) (lf 1777815))) (node (node (lf 113811198828687) (lf 3244337) (lf 792723698129174564) (lf 113811198828687)) (node (lf 26941055082509) (lf 13087260792) (lf 26941055082509) (lf 26941055082509)) (node (lf 69823216672815) (lf 783718702192640040) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925349) (lf 950356289807319082) (lf 1925349) (lf 1925349))) (node (node (lf 117108257235077) (lf 3391835) (lf 855777391849996330) (lf 117108257235077)) (node (lf 131403384971407) (lf 810727106220032016) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 94566322470956) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 7674476113383164837896) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 11074183301) (lf 68727597867109) (lf 738667308729532428) (lf 11074183301)) (node (lf 1400995) (lf 954852741401444376) (lf 1098992666072973372) (lf 1400995)) (node (lf 93091568025198314593337364) (lf 7527091320773662916632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448465) (lf 102263037624378) (lf 14027448465) (lf 14027448465))) (node (node (lf 13624500363) (lf 3211529) (lf 747675607495917582) (lf 13624500363)) (node (lf 97318121824421) (lf 954870335869190202) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911276699) (lf 810734802801426462) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 950337596096102412) (lf 14564368537) (lf 14564368537))) (node (node (lf 5435957263) (lf 3211577) (lf 1098968476816965668) (lf 5435957263)) (node (lf 130303739125901) (lf 684626316653428752) (lf 130303739125901) (lf 130303739125901)) (node (lf 4362592313) (lf 927833887450071080) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 1062965522348212272) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671546515) (lf 3178861) (lf 1044931877552980016) (lf 10671546515)) (node (lf 35737416622097) (lf 954842291477413904) (lf 35737416622097) (lf 35737416622097)) (node (lf 8634004080183119200394) (lf 954858784151830574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 8707601867903835865096) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 13355835527) (lf 1103514964915290292) (lf 7231889365801174908940) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 927848736225869854) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638307680295) (lf 83570937298968) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 954875276826345536) (lf 1728659) (lf 1728659))) (node (node (lf 918813498284261508) (lf 3391773) (lf 8707908115977032499214) (lf 918813498284261508)) (node (lf 1400875) (lf 10939760704) (lf 1400875) (lf 1400875)) (node (lf 4094124085) (lf 86869472182302) (lf 4094124085) (lf 4094124085)) (node (lf 1728715) (lf 950357387439915022) (lf 1728715) (lf 1728715))) (node (node (lf 114908697059465) (lf 3440961) (lf 8781713118765142343716) (lf 114908697059465)) (node (lf 34637904994343) (lf 756683906530738192) (lf 34637904994343) (lf 34637904994343)) (node (lf 117111747322053) (lf 92367433433128) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 129756532932664) (lf 16443547845) (lf 16443547845))) (node (node (lf 972861642219094152) (lf 3375481) (lf 9002893910262034235440) (lf 972861642219094152)) (node (lf 11879702673) (lf 927820696397660176) (lf 11879702673) (lf 11879702673)) (node (lf 114912724033677) (lf 837768491032854580) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 792708304966385672) (lf 69826438324303) (lf 69826438324303))))) (node (node (node (node (lf 1597573) (lf 1958097) (lf 9002866866674037407752) (lf 1597573)) (node (lf 4093812749) (lf 3506559) (lf 936853181466918968) (lf 4093812749)) (node (lf 133603213631667) (lf 7822176175558769311768) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644899552838074382) (lf 954862085505450036) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 84122371432581) (lf 8523833451) (lf 936825693676175372) (lf 84122371432581)) (node (lf 127005875298439) (lf 94568939749420) (lf 127005875298439) (lf 127005875298439)) (node (lf 35737953558553) (lf 83571340443672) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 7822347340931912024140) (lf 974937) (lf 974937))) (node (node (lf 87420906365063) (lf 3457321) (lf 6494001601647080685604) (lf 87420906365063)) (node (lf 1417261) (lf 113260637388878) (lf 1417261) (lf 1417261)) (node (lf 35738356211743) (lf 6715389554328785485864) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810649) (lf 1062965521542905892) (lf 1810649) (lf 1810649))) (node (node (lf 1220629) (lf 3342673) (lf 792726996664057898) (lf 1220629)) (node (lf 131403519221931) (lf 7822203192758487072784) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120437257) (lf 94566053576748) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 1062977069569114216) (lf 66527500755017) (lf 66527500755017)))) (node (node (node (lf 2483134469) (lf 7986896947) (lf 8559928838321111941132) (lf 2483134469)) (node (lf 2080579601) (lf 89619862355984) (lf 936853181466918972) (lf 2080579601)) (node (lf 29140480991253) (lf 7822203197156533583896) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 7822338321638029361206) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 1138699) (lf 115457101795695841518534718) (lf 8707745985290935238668) (lf 1138699)) (node (lf 57727112241161) (lf 107214464286772) (lf 57727112241161) (lf 57727112241161)) (node (lf 94300641436780481776877608) (lf 774706005782396958) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2023623) (lf 116010288668720) (lf 2023623) (lf 2023623))) (node (node (lf 7600842271574581174410) (lf 3162419) (lf 7674638258362913259556) (lf 7600842271574581174410)) (node (lf 59926672416781) (lf 6198790635077291409424) (lf 59926672416781) (lf 59926672416781)) (node (lf 105015911309487) (lf 810740299956912168) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925351) (lf 950363986388828202) (lf 1925351) (lf 1925351))) (node (node (lf 954846693886673028) (lf 3514795) (lf 1062942977796046890) (lf 954846693886673028)) (node (lf 131404458745999) (lf 819734305072136208) (lf 131404458745999) (lf 131404458745999)) (node (lf 7969930299079227113608) (lf 810743598491795502) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 7674485120582419595272) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1105927) (lf 66528305913909) (lf 8707601870102859120652) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 107212585238552) (lf 1099008059235991612) (lf 88255274414894044227608610)) (node (lf 134702322458773) (lf 819738703521300504) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712333) (lf 918836586887086138) (lf 1712333) (lf 1712333))) (node (node (lf 5167521805) (lf 3195149) (lf 792711603769704462) (lf 5167521805)) (node (lf 128104984289447) (lf 107214866989114) (lf 128104984289447) (lf 128104984289447)) (node (lf 102816351084699) (lf 819742001653530654) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 950356287794053132) (lf 761931) (lf 761931))) (node (node (lf 44531361882121) (lf 3391803) (lf 1044925280483246116) (lf 44531361882121)) (node (lf 130303739076749) (lf 6715326490739862650896) (lf 130303739076749) (lf 130303739076749)) (node (lf 4362575921) (lf 92367432974376) (lf 4362575921) (lf 4362575921)) (node (lf 7315693637) (lf 116010422599730) (lf 7315693637) (lf 7315693637))) (node (node (lf 12282159239) (lf 3309933) (lf 936845484885508144) (lf 12282159239)) (node (lf 35737416572945) (lf 7527172381168909221904) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928820162629) (lf 7600959373956556062766) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 747672308961034248) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 1122313) (lf 8121147447) (lf 8781415867995595816972) (lf 1122313)) (node (lf 8412526040113556504708) (lf 107212987891742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015642841255) (lf 900803496411463704) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 954876376337989696) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 918828891648401540) (lf 3408159) (lf 9002749779680795328532) (lf 918828891648401540)) (node (lf 90068884532267570048622626) (lf 954873085252239432) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8389107771) (lf 900806795214782494) (lf 8389107771) (lf 8389107771)) (node (lf 1663131) (lf 1044951121556996110) (lf 1663131) (lf 1663131))) (node (node (lf 114910844559501) (lf 3178821) (lf 792724797909237798) (lf 114910844559501)) (node (lf 61027123601455) (lf 756683910288834576) (lf 61027123601455) (lf 61027123601455)) (node (lf 125908377247941) (lf 783720897457799212) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 114354779979836) (lf 1892455) (lf 1892455))) (node (node (lf 118757524668552) (lf 3473785) (lf 8707908134668730171440) (lf 118757524668552)) (node (lf 11879653521) (lf 954842294296150032) (lf 11879653521) (lf 11879653521)) (node (lf 121509793800333) (lf 918833285130879028) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 8560081958509419560968) (lf 13503516619794991923246) (lf 13503516619794991923246)))))) (node (node (node (node (node (lf 90117) (lf 16040911055) (lf 855758700152291336) (lf 90117)) (node (lf 10671579283) (lf 3375485) (lf 1062947375842558002) (lf 10671579283)) (node (lf 92484965266054652776169490) (lf 6420178589958019465240) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707800064226900869260) (lf 98964502741044) (lf 8707800064226900869260) (lf 8707800064226900869260))) (node (node (lf 79790579942186610048679940) (lf 66528306077753) (lf 7231916387398939181068) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 89620801896478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 855784546461073558) (lf 918817895189413912) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704738771141) (lf 116556554731584) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 25840603766799) (lf 3195173) (lf 792714902304587796) (lf 25840603766799)) (node (lf 96218878664843) (lf 109964250038344) (lf 96218878664843) (lf 96218878664843)) (node (lf 8389140541) (lf 918821193858514974) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 950356288330924052) (lf 8389369941) (lf 8389369941))) (node (node (lf 936845489248256140) (lf 3375433) (lf 936839987327336486) (lf 936845489248256140)) (node (lf 34637770743823) (lf 774698305040252944) (lf 34637770743823) (lf 34637770743823)) (node (lf 8412670172895966150788) (lf 819749694476828716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 129749620613180) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1204363) (lf 15906709681) (lf 8707800026287440527368) (lf 1204363)) (node (lf 87421577519247) (lf 878297594512916496) (lf 1071964470836232248) (lf 87421577519247)) (node (lf 8929043885775664726162) (lf 6862963498122637312024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405532717199) (lf 837769594571014198) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 110512261111941) (lf 68727732019261) (lf 855760899175579660) (lf 110512261111941)) (node (lf 8486322024707295297670) (lf 918841538044854318) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35737953542185) (lf 7600815249972386922526) (lf 35737953542185) (lf 35737953542185)) (node (lf 974919) (lf 112158508515404) (lf 974919) (lf 974919))) (node (node (lf 113811198713999) (lf 3309867) (lf 8707610890496253411364) (lf 113811198713999)) (node (lf 33538124898341) (lf 116561319755860) (lf 33538124898341) (lf 33538124898341)) (node (lf 34638576148527) (lf 7600833269868454576168) (lf 34638576148527) (lf 34638576148527)) (node (lf 942181) (lf 116009617260582) (lf 942181) (lf 942181))) (node (node (lf 5704425477) (lf 3490133) (lf 8560081977201117233194) (lf 5704425477)) (node (lf 131404458762415) (lf 810727102059282448) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135754527523827993837576) (lf 900814491527741484) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751456828358694338600) (lf 6051162634893771505672) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 9463472261) (lf 16577880243) (lf 666609714691473420) (lf 9463472261)) (node (lf 1297071879068254224) (lf 878301993096364056) (lf 936856480001851452) (lf 1297071879068254224)) (node (lf 31339638464533) (lf 810731500105793560) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448525) (lf 100064014860342) (lf 14027448525) (lf 14027448525))) (node (node (lf 10403029131) (lf 3227907) (lf 8707908114877520871436) (lf 10403029131)) (node (lf 57728185999397) (lf 100066497904694) (lf 57728185999397) (lf 57728185999397)) (node (lf 34638710399027) (lf 783713204634501150) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 950357387037261832) (lf 5973385289) (lf 5973385289))) (node (node (lf 1140973581) (lf 3326259) (lf 801730897652367396) (lf 1140973581)) (node (lf 90673421238057828838834188) (lf 684626312492679184) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 105015844192430) (lf 819747499211669544) (lf 105015844192430) (lf 105015844192430)) (node (lf 1925315) (lf 1071972721200316458) (lf 1925315) (lf 1925315))) (node (node (lf 3691192343) (lf 3342691) (lf 8560226092389193351210) (lf 3691192343)) (node (lf 8781505959783715618958) (lf 7822257235954015617040) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 819750798149206062) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 6125057697579801018376) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 4764852231) (lf 112434676543674628493180980) (lf 7231871351402665394188) (lf 4764852231)) (node (lf 95119098552453) (lf 878297595452440606) (lf 9002947961154144174142) (lf 95119098552453)) (node (lf 134152566636692) (lf 837753101628162072) (lf 134152566636692) (lf 134152566636692)) (node (lf 14027399313) (lf 918844280247222336) (lf 14027399313) (lf 14027399313))) (node (node (lf 112709673787531) (lf 3326223) (lf 855761998687207438) (lf 112709673787531)) (node (lf 128104984289417) (lf 113262784528448) (lf 128104984289417) (lf 128104984289417)) (node (lf 1126004372998013082) (lf 837756400163045406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 950373879980359692) (lf 614427) (lf 614427))) (node (node (lf 5435957257) (lf 3244349) (lf 9002866882067200196644) (lf 5435957257)) (node (lf 1062944631225090188) (lf 7822131135164449013776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1630403) (lf 7822338313941447966760) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1071972721737187378) (lf 15906709733) (lf 15906709733))) (node (node (lf 1677893641) (lf 3482023) (lf 7231979457584931782704) (lf 1677893641)) (node (lf 11215908654132681310224) (lf 7600977371862391160848) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100344827885064449117683724) (lf 954858786836348974) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726061) (lf 6494019600652427411464) (lf 15906726061) (lf 15906726061))))) (node (node (node (node (lf 155655) (lf 1076488969238724782) (lf 882780298319200264) (lf 155655)) (node (lf 12550627467) (lf 3506557) (lf 107756703416376) (lf 12550627467)) (node (lf 102816619602099) (lf 711652312329994264) (lf 102816619602099) (lf 102816619602099)) (node (lf 1695823) (lf 918833288083767348) (lf 1695823) (lf 1695823))) (node (node (lf 79791760605869320014209028) (lf 13872496543863466033208) (lf 8781442889593360089100) (lf 79791760605869320014209028)) (node (lf 96218610196615) (lf 107213658521640) (lf 96218610196615) (lf 96218610196615)) (node (lf 1107989974220062870) (lf 927825094444171288) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834406084) (lf 8456732736) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 81604190059559036492267526) (lf 3326245) (lf 81367887446036) (lf 81604190059559036492267526)) (node (lf 102816082649227) (lf 112161125761100) (lf 102816082649227) (lf 102816082649227)) (node (lf 95509714830349899919687724) (lf 954849990743326750) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1024093) (lf 950367283447365652) (lf 1024093) (lf 1024093))) (node (node (lf 3422724115) (lf 3391821) (lf 936839987327369254) (lf 3422724115)) (node (lf 61027123585063) (lf 774698309066784784) (lf 61027123585063) (lf 61027123585063)) (node (lf 15503794375) (lf 7822257251347178405932) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 1062965523287736382) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 7158066364012550996100) (lf 1908945) (lf 8781695088973470040072) (lf 7158066364012550996100)) (node (lf 104464276209814) (lf 107212047908880) (lf 1098992666072973368) (lf 104464276209814)) (node (lf 33538930286643) (lf 7822194189957278826520) (lf 33538930286643) (lf 33538930286643)) (node (lf 1071971074416656526) (lf 927841584031465526) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 110512261243017) (lf 14020088513050675216444) (lf 1062926485121630220) (lf 110512261243017)) (node (lf 22542605918217) (lf 95668451377198) (lf 22542605918217) (lf 22542605918217)) (node (lf 66524279119913) (lf 756691607272882206) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777875) (lf 954876379022393422) (lf 1777875) (lf 1777875))) (node (node (lf 96217938911367) (lf 3457327) (lf 7674611236765148987428) (lf 96217938911367)) (node (lf 59927477723179) (lf 116561319805012) (lf 59927477723179) (lf 59927477723179)) (node (lf 69823216705583) (lf 774711503340535848) (lf 69823216705583) (lf 69823216705583)) (node (lf 942147) (lf 1044951123167608870) (lf 942147) (lf 942147))) (node (node (lf 117108257235091) (lf 3424599) (lf 93462515351594) (lf 117108257235091)) (node (lf 131403384971431) (lf 7822230214356251344912) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147913) (lf 918828890305691692) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 630578718649188360) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 10000375941) (lf 68727597867123) (lf 6272631652368769122316) (lf 10000375941)) (node (lf 417827) (lf 900827138058944536) (lf 1044949469739221052) (lf 417827)) (node (lf 64325524299813) (lf 6863008534118911098904) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858284177) (lf 954865381221597242) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 11476787339) (lf 3293443) (lf 9003074034455920082956) (lf 11476787339)) (node (lf 57727649128457) (lf 900827140340645946) (lf 57727649128457) (lf 57727649128457)) (node (lf 94905178124558541550665754) (lf 7822230222052832739358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 950373879711924232) (lf 8120901657) (lf 8120901657))) (node (node (lf 26939175854089) (lf 3424567) (lf 1044925280483213348) (lf 26939175854089)) (node (lf 130304007577771) (lf 7822104113566684741648) (lf 130304007577771) (lf 130304007577771)) (node (lf 35738356260921) (lf 837761897989619752) (lf 35738356260921) (lf 35738356260921)) (node (lf 8929278100447367282850) (lf 116010288382000) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671562903) (lf 3260777) (lf 96761050234928) (lf 10671562903)) (node (lf 26941189365777) (lf 900799095143661584) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980235) (lf 900815587818078254) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 738665109706276872) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 13355786375) (lf 134706416615636) (lf 765688906225369100) (lf 13355786375)) (node (lf 99517413499013) (lf 878304192522305566) (lf 8707908152260916215888) (lf 99517413499013)) (node (lf 65424767508531) (lf 918817891968090136) (lf 65424767508531) (lf 65424767508531)) (node (lf 1745107) (lf 109959484866624) (lf 1745107) (lf 1745107))) (node (node (lf 112711552868493) (lf 3408153) (lf 1062927584633257998) (lf 112711552868493)) (node (lf 1044928033423917192) (lf 116561319460928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 35738222026797) (lf 918821190502973470) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 950352989393338382) (lf 1810635) (lf 1810635))) (node (node (lf 97316511015053) (lf 3211583) (lf 8707800041680603316260) (lf 97316511015053)) (node (lf 34637904994347) (lf 6346436645261274316816) (lf 34637904994347) (lf 34637904994347)) (node (lf 97926681079912863791333380) (lf 927833890671411240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 116011630624824) (lf 16443613413) (lf 16443613413))) (node (node (lf 84628054252196339615170568) (lf 3277173) (lf 9002866888664269963312) (lf 84628054252196339615170568)) (node (lf 11879702701) (lf 918813497277120528) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871749) (lf 819754096281436212) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 7674611221371986198536) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1138821) (lf 1958121) (lf 7231979435594699227144) (lf 1138821)) (node (lf 172045) (lf 3408255) (lf 130849266171960) (lf 172045)) (node (lf 133603213615283) (lf 6715371531134182948888) (lf 133603213615283) (lf 133603213615283)) (node (lf 100948774286038799349235726) (lf 927840487606960180) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 92919001325703) (lf 2056315) (lf 76969840934924) (lf 92919001325703)) (node (lf 100617059360903) (lf 94568939257900) (lf 100617059360903) (lf 100617059360903)) (node (lf 31339772813337) (lf 954846692342661144) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 954873080487510088) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 87420906365067) (lf 3260711) (lf 855765297222090772) (lf 87420906365067)) (node (lf 8633859947400709554314) (lf 112161125810252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 35738356244511) (lf 86869875327006) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 950352990869733412) (lf 778319) (lf 778319))) (node (node (lf 12013707411) (lf 3408207) (lf 9002866883166711824422) (lf 12013707411)) (node (lf 97318524510375) (lf 6862972500923845558288) (lf 97318524510375) (lf 97318524510375)) (node (lf 8486430125394151096454) (lf 918828887084367916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 1098994320709419076) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 2483101701) (lf 1071986469257216176) (lf 639588116658765836) (lf 2483101701)) (node (lf 253977) (lf 954870333050617872) (lf 1099008059235991608) (lf 253977)) (node (lf 33538661834789) (lf 6715398552731947221016) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523156041) (lf 100064014368822) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 7379454317793297612932) (lf 14093884496544902398014) (lf 8707718963693170966540) (lf 7379454317793297612932)) (node (lf 57727649128487) (lf 107214463828020) (lf 57727649128487) (lf 57727649128487)) (node (lf 66524816023577) (lf 7822194193255813709854) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 116556689244244) (lf 1728711) (lf 1728711))) (node (node (lf 6420178585566483398790) (lf 3260721) (lf 792723698397610020) (lf 6420178585566483398790)) (node (lf 59926672416805) (lf 10939777148) (lf 59926672416805) (lf 59926672416805)) (node (lf 69823216672799) (lf 810740296198815784) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 950357389318963242) (lf 1990885) (lf 1990885))) (node (node (lf 117110136316053) (lf 3440987) (lf 882798990016872490) (lf 117110136316053)) (node (lf 105015105872015) (lf 819734301314039824) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035209) (lf 94566456721452) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638012073) (lf 8559919828922833928200) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 13221666949) (lf 68727597867093) (lf 7010501415318493364236) (lf 13221666949)) (node (lf 1466531) (lf 954870333587488792) (lf 1062977062656868412) (lf 1466531)) (node (lf 99517816152213) (lf 7822239225953552613400) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 900822188109135930) (lf 14027432137) (lf 14027432137))) (node (node (lf 7453250302387237781643) (lf 3227913) (lf 765690006005432334) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 107214866939962) (lf 92919941079177) (lf 92919941079177)) (node (lf 138001528610995) (lf 6863008537417445982238) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777865) (lf 950340894631034892) (lf 1777865) (lf 1777865))) (node (node (lf 44533509398543) (lf 3277113) (lf 855774093315112996) (lf 44533509398543)) (node (lf 97318390243469) (lf 6346391609265000529936) (lf 97318390243469) (lf 97318390243469)) (node (lf 4362592305) (lf 954855485616947240) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 1071972721602969648) (lf 7047258181) (lf 7047258181))) (node (node (lf 12282159251) (lf 3195245) (lf 1062946276330897456) (lf 12282159251)) (node (lf 35737416605737) (lf 79172890787856) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679437) (lf 95665565204526) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8781388844198808289288) (lf 1941613) (lf 1941613)))) (node (node (node (lf 11208417415) (lf 134705476960436) (lf 7674611223571009454092) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 954852741804097566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 93696104730989123407855654) (lf 83571205734424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 112158239719488) (lf 1744981) (lf 1744981))) (node (node (lf 7527046280383705464964) (lf 3440925) (lf 6567779561946705330196) (lf 7527046280383705464964)) (node (lf 32438747504683) (lf 13087244352) (lf 32438747504683) (lf 32438747504683)) (node (lf 68723570860085) (lf 86869740617758) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056403) (lf 116008006647822) (lf 2056403) (lf 2056403))) (node (node (lf 114910844559503) (lf 3473729) (lf 9003074047650059616292) (lf 114910844559503)) (node (lf 26941189316623) (lf 7527028265980833103888) (lf 26941189316623) (lf 26941189316623)) (node (lf 125907840344261) (lf 6641611587432091074604) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 130856044576824) (lf 16443547813) (lf 16443547813))) (node (node (lf 118757524684948) (lf 3408249) (lf 8560226095687728234544) (lf 118757524684948)) (node (lf 97318390276241) (lf 927820696531877904) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510062301325) (lf 837768495059386420) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438324271) (lf 792708305234821128) (lf 69826438324271) (lf 69826438324271))))) (node (node (node (node (lf 1138823) (lf 1958065) (lf 7674728314962298044424) (lf 1138823)) (node (lf 10478164998019837231116) (lf 3539327) (lf 1062953972912341048) (lf 10478164998019837231116)) (node (lf 133602945163411) (lf 756688308335345688) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858300559) (lf 98964503199796) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 92918464454789) (lf 8523833403) (lf 1044912086343680012) (lf 92918464454789)) (node (lf 6715398561535624495238) (lf 107213927448620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 66524816023607) (lf 6346436652957855711262) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 927853681746493516) (lf 729111) (lf 729111))) (node (node (lf 96216999387271) (lf 3162411) (lf 747687701855387684) (lf 96216999387271)) (node (lf 26941055131685) (lf 113262784872526) (lf 26941055131685) (lf 26941055131685)) (node (lf 69823350956087) (lf 6862963506918730334248) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810641) (lf 950352991003951142) (lf 1810641) (lf 1810641))) (node (node (lf 5704425491) (lf 3375445) (lf 792726996932493354) (lf 5704425491)) (node (lf 105015240155303) (lf 783705508053106704) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259970569) (lf 94566322012204) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 1099005866588143720) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 4630618117) (lf 8255332403) (lf 8707502790911056789516) (lf 4630618117)) (node (lf 4362330129) (lf 107212048400400) (lf 1044939574134423612) (lf 4362330129)) (node (lf 64324987412517) (lf 783709906099617816) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513254010252525640) (lf 918834387863830582) (lf 1513254010252525640) (lf 1513254010252525640))) (node (node (lf 1006739467) (lf 3162371) (lf 8560226075896518934540) (lf 1006739467)) (node (lf 31339370061861) (lf 107214598045750) (lf 31339370061861) (lf 31339370061861)) (node (lf 94300641436780481776877592) (lf 6715398556030482104350) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1630359) (lf 950336496316022792) (lf 1630359) (lf 1630359))) (node (node (lf 7600842271574581174406) (lf 3195187) (lf 8560081973902582349860) (lf 7600842271574581174406)) (node (lf 33538124849165) (lf 6420151563962208682000) (lf 33538124849165) (lf 33538124849165)) (node (lf 105015911309471) (lf 6863008542915004121128) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 950367284923760682) (lf 1990887) (lf 1990887))) (node (node (lf 954862087250813074) (lf 3162467) (lf 1071950177185005610) (lf 954862087250813074)) (node (lf 7010555477762724118670) (lf 819734305340571664) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 810743598760230958) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 6272559592575707807752) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 1006706695) (lf 68727329300565) (lf 8781388846397831544844) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 89620399226904) (lf 7674728344649111994430) (lf 88255274378863047984037892)) (node (lf 99517749035156) (lf 837753097870065688) (lf 99517749035156) (lf 99517749035156)) (node (lf 14027432081) (lf 918836587021303866) (lf 14027432081) (lf 14027432081))) (node (node (lf 42334217707533) (lf 3293453) (lf 7674638246268285353998) (lf 42334217707533)) (node (lf 128104447402121) (lf 109962102112320) (lf 128104447402121) (lf 128104447402121)) (node (lf 138001260109995) (lf 819742001921966110) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 950357387305697292) (lf 1007709) (lf 1007709))) (node (node (lf 3288473613) (lf 3440955) (lf 1062939679261163556) (lf 3288473613)) (node (lf 792728653582860428) (lf 6862900443329807499280) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4362543153) (lf 7600959370658021179432) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 950367285460631602) (lf 7315693605) (lf 7315693605))) (node (node (lf 6715326495144419672198) (lf 3342701) (lf 1044931877553012784) (lf 6715326495144419672198)) (node (lf 91880723694654925561987088) (lf 7822320286348798918672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535388872717) (lf 7600977388355065577518) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590572) (lf 7674593206973476683784) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 22541666230281) (lf 8523800631) (lf 9002776796880513089548) (lf 22541666230281)) (node (lf 1368103) (lf 86869740380190) (lf 1368103) (lf 1368103)) (node (lf 100617327796375) (lf 900803496679899160) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 113257751363648) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 1171471) (lf 3490079) (lf 747678906030800916) (lf 1171471)) (node (lf 90068884478223274941366282) (lf 109962102505544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362575925) (lf 900806795349000222) (lf 4362575925) (lf 4362575925)) (node (lf 2056347) (lf 1062965520066510862) (lf 2056347) (lf 2056347))) (node (node (lf 114910844559497) (lf 3195205) (lf 7674638259462424887334) (lf 114910844559497)) (node (lf 61026184060943) (lf 756683910557270032) (lf 61026184060943) (lf 61026184060943)) (node (lf 8412670172896167502018) (lf 783720901484331052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 116012436029500) (lf 7449944167) (lf 7449944167))) (node (node (lf 253979) (lf 3506553) (lf 9003074054247129382960) (lf 253979)) (node (lf 797232803100295312) (lf 79173159682064) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130305886822541) (lf 927840484519837748) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538449985582) (lf 8707655911099364409352) (lf 13503584176538449985582) (lf 13503584176538449985582)))))) (node (node (node (node (node (lf 155653) (lf 16040911023) (lf 936823494652919816) (lf 155653)) (node (lf 10671579275) (lf 3391869) (lf 1098976173398392882) (lf 10671579275)) (node (lf 92487031319406406334308386) (lf 711652308303462424) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898132620) (lf 900818889574252596) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 79791760605864921497911300) (lf 66527500640313) (lf 7674638245168773726220) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 107212987940894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1107989974220161190) (lf 918817895323631640) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704738771093) (lf 116556688949312) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 43432789811215) (lf 3227941) (lf 8707655917696434176020) (lf 43432789811215)) (node (lf 129204361732267) (lf 927853686511222860) (lf 129204361732267) (lf 129204361732267)) (node (lf 4094074925) (lf 927828392710619166) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 950357387842568212) (lf 761941) (lf 761941))) (node (node (lf 936845489248256136) (lf 3408201) (lf 1044926379994841126) (lf 936845489248256136)) (node (lf 61027123585067) (lf 7527046280379342618640) (lf 61027123585067) (lf 61027123585067)) (node (lf 1630279) (lf 819749698234925100) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 130856044576828) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 1335435) (lf 1941713) (lf 8781587002582412951560) (lf 1335435)) (node (lf 105014032031887) (lf 810727101253836816) (lf 1044949469739221048) (lf 105014032031887)) (node (lf 8929061900174174208146) (lf 774702703086764056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 131405532684431) (lf 837769594705231926) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 92919001391241) (lf 68727329366077) (lf 882782497342455820) (lf 92919001391241)) (node (lf 1384489) (lf 954858789453594670) (lf 1384489) (lf 1384489)) (node (lf 35737953542169) (lf 7822176178857304195102) (lf 35737953542169) (lf 35737953542169)) (node (lf 581655) (lf 112158642733132) (lf 581655) (lf 581655))) (node (node (lf 96217938911371) (lf 3326251) (lf 6494019616045590200356) (lf 96217938911371)) (node (lf 24741897609229) (lf 116559172304980) (lf 24741897609229) (lf 24741897609229)) (node (lf 34638576148511) (lf 7822194198753371848744) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 116009617293350) (lf 876647) (lf 876647))) (node (node (lf 5704687637) (lf 3539285) (lf 8707655929791062081578) (lf 5704687637)) (node (lf 131403519221903) (lf 7379508356586416799760) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135754527527676485877768) (lf 900814491796176940) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757367775272) (lf 6272523563778688778248) (lf 13282196222757367775272) (lf 13282196222757367775272)))) (node (node (node (lf 10000343173) (lf 16846315699) (lf 8559955859918876213260) (lf 10000343173)) (node (lf 303139) (lf 878304192119652376) (lf 1044942872669356092) (lf 303139)) (node (lf 64325255864357) (lf 7822230218754297856024) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448525) (lf 900822184887844922) (lf 14027448525) (lf 14027448525))) (node (node (lf 11476770955) (lf 3252619) (lf 8781695091172493295628) (lf 11476770955)) (node (lf 57727112224777) (lf 107214598553654) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638710399019) (lf 783713204902936606) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 116007603994632) (lf 8120901717) (lf 8120901717))) (node (node (lf 26939175854093) (lf 3424565) (lf 9002812838871671652388) (lf 26939175854093)) (node (lf 90673421238059478307602444) (lf 7379382255796850196496) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 105015844192414) (lf 837761893963087912) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925283) (lf 1098994318964588586) (lf 1925283) (lf 1925283))) (node (node (lf 3691241495) (lf 3178857) (lf 8707800044979138199594) (lf 3691241495)) (node (lf 8781505959233624260750) (lf 837748703581650960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 837765192497971246) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 6272631650169745866760) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 9597689991) (lf 112434676557187076642734132) (lf 8560036924712169029644) (lf 9597689991)) (node (lf 125905692598437) (lf 878300893987373086) (lf 9003083069142965534782) (lf 125905692598437)) (node (lf 1499191) (lf 837753101896597528) (lf 1499191) (lf 1499191)) (node (lf 1712273) (lf 927851479636181056) (lf 1712273) (lf 1712273))) (node (node (lf 112711552835723) (lf 3277077) (lf 882783596854083598) (lf 112711552835723)) (node (lf 792726454291169416) (lf 116553870213155) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1126002723126591642) (lf 837756400431480862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 1044951121422778380) (lf 1007643) (lf 1007643))) (node (node (lf 44533509398537) (lf 3277117) (lf 8560172045895129923620) (lf 44533509398537)) (node (lf 1062946280693858444) (lf 711647914015047696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1663171) (lf 918826691014000680) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1098994319501459506) (lf 16443580645) (lf 16443580645))) (node (node (lf 3825410069) (lf 3178869) (lf 7674701315354766327856) (lf 3825410069)) (node (lf 11215908654132547092496) (lf 7822338300747308433424) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100344827939109294114947084) (lf 95665834098734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 765686707202113544) (lf 130307900154029) (lf 130307900154029))))) (node (node (node (node (lf 155659) (lf 1958125) (lf 936823494652952584) (lf 155659)) (node (lf 221205) (lf 3539325) (lf 114354578489400) (lf 221205)) (node (lf 100617462112403) (lf 711652312464211992) (lf 100617462112403) (lf 100617462112403)) (node (lf 61028331806735) (lf 918833288352202804) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 84122371432583) (lf 113643491687329514818043960) (lf 9002803818478277361676) (lf 84122371432583)) (node (lf 127005338443943) (lf 954855490918711336) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076653868811560468630) (lf 927825094578389016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 918844283200045128) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 81605370723237347941498886) (lf 3162407) (lf 1062930883168108564) (lf 81605370723237347941498886)) (node (lf 129205167055019) (lf 112163273244748) (lf 129205167055019) (lf 129205167055019)) (node (lf 1564735) (lf 954849990877544478) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 1044951121959649300) (lf 1810645) (lf 1810645))) (node (node (lf 3422740499) (lf 3457357) (lf 1044926379994873894) (lf 3422740499)) (node (lf 61026049777679) (lf 774698309201002512) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512007) (lf 837764096744439852) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 950373883738456132) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1089541) (lf 1908913) (lf 9003056017858387312648) (lf 1089541)) (node (lf 104464276209806) (lf 900827137522073616) (lf 1062977062656868408) (lf 104464276209806)) (node (lf 31339638579237) (lf 774702706844860440) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071971074416623758) (lf 954863182198341686) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 6198790635083801870468) (lf 14020088513050138345532) (lf 1071933684510588940) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 107214061666350) (lf 57727112241189) (lf 57727112241189)) (node (lf 66524279119897) (lf 6420241643651337650206) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777863) (lf 113258020143182) (lf 1777863) (lf 1777863))) (node (node (lf 113810124955783) (lf 3178801) (lf 8560054952304818077732) (lf 113810124955783)) (node (lf 59926403964941) (lf 10939760760) (lf 59926403964941) (lf 59926403964941)) (node (lf 69823216705567) (lf 783718698434543656) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 1062965521677123622) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117110136283283) (lf 3490135) (lf 936842186350592042) (lf 117110136283283)) (node (lf 105015105904783) (lf 810727105817378832) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107132035269) (lf 918828890439909420) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 7010393326728413020168) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 11074117765) (lf 66528306159701) (lf 6493992581253686394892) (lf 11074117765)) (node (lf 1351843) (lf 918841536568459288) (lf 1062963868517138492) (lf 1351843)) (node (lf 64325524299797) (lf 819738699360550936) (lf 64325524299797) (lf 64325524299797)) (node (lf 1712335) (lf 102262634971194) (lf 1712335) (lf 1712335))) (node (node (lf 13624270987) (lf 3350935) (lf 738668408241160206) (lf 13624270987)) (node (lf 57728185999369) (lf 918841538850160698) (lf 57728185999369) (lf 57728185999369)) (node (lf 94905178124558541550600218) (lf 810734802398773278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777877) (lf 1062965519663857672) (lf 1777877) (lf 1777877))) (node (node (lf 44531361898505) (lf 3522871) (lf 1062939679261130788) (lf 44531361898505)) (node (lf 95119232770189) (lf 684626316250775568) (lf 95119232770189) (lf 95119232770189)) (node (lf 4362592317) (lf 900812289283194920) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 950367285326413872) (lf 1876069) (lf 1876069))) (node (node (lf 10268893319) (lf 3309929) (lf 855780690384846896) (lf 10268893319)) (node (lf 35737416622121) (lf 918813493921579024) (lf 35737416622121) (lf 35737416622121)) (node (lf 15772278987) (lf 918829986595995694) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 7674584199774221926408) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 10134610055) (lf 134706416615604) (lf 765688906493804556) (lf 10134610055)) (node (lf 125906229502117) (lf 89620801388574) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638441930791) (lf 927825091357048856) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 109959619084352) (lf 1728707) (lf 1728707))) (node (node (lf 112711552835717) (lf 3424537) (lf 1071934784022216718) (lf 112711552835717)) (node (lf 1044931881915957384) (lf 10939727936) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4362575931) (lf 927828389891932190) (lf 4362575931) (lf 4362575931)) (node (lf 2056413) (lf 792711605313208334) (lf 2056413) (lf 2056413))) (node (node (lf 114908697059469) (lf 3350935) (lf 8707908128071660404772) (lf 114908697059469)) (node (lf 26941189349391) (lf 6420223621556246741008) (lf 26941189349391) (lf 26941189349391)) (node (lf 97926681115941660810297348) (lf 954855488033030184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 116012436029496) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122774184073) (lf 3342709) (lf 8560172052492199690288) (lf 84122774184073)) (node (lf 97318524493969) (lf 7822347307946563190800) (lf 97318524493969) (lf 97318524493969)) (node (lf 130305886871693) (lf 819754096549871668) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 8560054936911655288840) (lf 1067481769849749676) (lf 1067481769849749676))))) (node (node (node (node (lf 1204357) (lf 16040927441) (lf 7674701293364533772296) (lf 1204357)) (node (lf 499733) (lf 3441023) (lf 134148203708472) (lf 499733)) (node (lf 133602810945683) (lf 6862945483724127797272) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644900102929465358) (lf 954862085102796852) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 110511187370119) (lf 8523849851) (lf 855760899175546892) (lf 110511187370119)) (node (lf 127005875364007) (lf 107213926957100) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524279136309) (lf 83571206193176) (lf 66524279136309) (lf 66524279136309)) (node (lf 729171) (lf 109959485259848) (lf 729171) (lf 729171))) (node (node (lf 96216999387275) (lf 3309863) (lf 1062930883168141332) (lf 96216999387275)) (node (lf 8633913990596238000266) (lf 112163273293900) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 69823350956091) (lf 6420241649148895789096) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 950356289404665892) (lf 1040479) (lf 1040479))) (node (node (lf 12013723795) (lf 3457359) (lf 8560226090190170095654) (lf 12013723795)) (node (lf 105015240155307) (lf 783705504295010320) (lf 105015240155307) (lf 105015240155307)) (node (lf 1646665) (lf 927836086473326636) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1062965524495695952) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 4630585349) (lf 1990771) (lf 639588116927201292) (lf 4630585349)) (node (lf 253969) (lf 89619862323216) (lf 1099009158747635768) (lf 253969)) (node (lf 33538661834773) (lf 6862972505321892069400) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523155985) (lf 7527172402059630149686) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 7379454317793767399558) (lf 14093884496544365527102) (lf 9002866868873060663308) (lf 7379454317793767399558)) (node (lf 31338833174537) (lf 918841538447507508) (lf 31338833174537) (lf 31338833174537)) (node (lf 66524279021593) (lf 774706005379743774) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 116556689277012) (lf 2023635) (lf 2023635))) (node (node (lf 7600770206283894702214) (lf 3309873) (lf 7010555471708161441828) (lf 7600770206283894702214)) (node (lf 33538393350157) (lf 13087260796) (lf 33538393350157) (lf 33538393350157)) (node (lf 69823216607263) (lf 7379508369780556333096) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876163) (lf 116009885696042) (lf 1876163) (lf 1876163))) (node (node (lf 117110136283269) (lf 3490139) (lf 936842186350624810) (lf 117110136283269)) (node (lf 131404458746023) (lf 7379517363785671557136) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906121) (lf 810743594733699118) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 6493893499862860808200) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 13221798021) (lf 68727597867061) (lf 7674584201973245181964) (lf 13221798021)) (node (lf 1351717) (lf 83570937061400) (lf 1071984262045827132) (lf 1351717)) (node (lf 134702322573477) (lf 819738703118647320) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 900822188377571386) (lf 14027432137) (lf 14027432137))) (node (node (lf 1155085) (lf 3293449) (lf 8560054940210190172174) (lf 1155085)) (node (lf 128104447402149) (lf 107214866972730) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015911211163) (lf 819741997895434270) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777817) (lf 950350790235832332) (lf 1777817) (lf 1777817))) (node (node (lf 1140957193) (lf 3326265) (lf 882795691481989156) (lf 1140957193)) (node (lf 130304007577765) (lf 6420178585559972954128) (lf 130304007577765) (lf 130304007577765)) (node (lf 35738222010417) (lf 92367030321192) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258149) (lf 1098994319367241776) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671546503) (lf 3244397) (lf 855780690384879664) (lf 10671546503)) (node (lf 26941055115281) (lf 79173159223312) (lf 26941055115281) (lf 26941055115281)) (node (lf 59928551710789) (lf 95665833639982) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 6494001586253917896712) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 13356032135) (lf 2023543) (lf 8560054939110678544396) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 954870333990141982) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 93696104730989123407855638) (lf 83571339952152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 112158508154944) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 918828891648401546) (lf 3490077) (lf 738671706507608084) (lf 918828891648401546)) (node (lf 58827831894059) (lf 10939777088) (lf 58827831894059) (lf 58827831894059)) (node (lf 4094124077) (lf 86869874835486) (lf 4094124077) (lf 4094124077)) (node (lf 1728667) (lf 116008006680590) (lf 1728667) (lf 1728667))) (node (node (lf 97316510998665) (lf 3522881) (lf 765703200144965670) (lf 97316510998665)) (node (lf 61026184060967) (lf 7600815242275805528080) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713432342661) (lf 6715398563727063498796) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 134154579509304) (lf 15369543845) (lf 15369543845))) (node (node (lf 972861642219094152) (lf 3424633) (lf 8707800048277673082928) (lf 972861642219094152)) (node (lf 11879686313) (lf 954842293893496848) (lf 11879686313) (lf 11879686313)) (node (lf 130306155323533) (lf 837768495193604148) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 7010555456314998652936) (lf 69826438094895) (lf 69826438094895))))) (node (node (node (node (lf 1204359) (lf 16040730801) (lf 8560172030501967134728) (lf 1204359)) (node (lf 1302559) (lf 684626310546522128) (lf 936856480001851448) (lf 1302559)) (node (lf 133603213598867) (lf 756688308603781144) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405666967695) (lf 98964503232564) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 110510650499205) (lf 16846315707) (lf 1062926485121597452) (lf 110510650499205)) (node (lf 8486322024707362447522) (lf 95668450885678) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 31339772715033) (lf 6420223629252828135454) (lf 31339772715033) (lf 31339772715033)) (node (lf 680007) (lf 954875279242330188) (lf 680007) (lf 680007))) (node (node (lf 113809185431687) (lf 3195179) (lf 747687702123823140) (lf 113809185431687)) (node (lf 33538393350187) (lf 113260637421646) (lf 33538393350187) (lf 33538393350187)) (node (lf 35738356146207) (lf 774711499179786280) (lf 35738356146207) (lf 35738356146207)) (node (lf 14765719760) (lf 792724799452741670) (lf 14765719760) (lf 14765719760))) (node (node (lf 3556974613) (lf 3391829) (lf 7010555475006696325162) (lf 3556974613)) (node (lf 97318524477583) (lf 783705508321542160) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874249) (lf 94566456229932) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 1071986467847127148) (lf 13282196222757368004680) (lf 13282196222757368004680)))) (node (node (node (lf 2483200005) (lf 16577896691) (lf 6051198665889813790732) (lf 2483200005)) (node (lf 204817) (lf 107212048416784) (lf 1062953972912341052) (lf 204817)) (node (lf 33538930286629) (lf 783709906368053272) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396576851988690042896) (lf 918834387998048310) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 2885787659) (lf 3187075) (lf 8707800028486463782924) (lf 2885787659)) (node (lf 26940786647049) (lf 927848737836482614) (lf 26940786647049) (lf 26940786647049)) (node (lf 94300641405253634983526424) (lf 6862972508620426952734) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2023575) (lf 950350789967396872) (lf 2023575) (lf 2023575))) (node (node (lf 7600842271574514024582) (lf 3227955) (lf 8707655926492527198244) (lf 7600842271574514024582)) (node (lf 59927477723173) (lf 6641512492847125954576) (lf 59927477723173) (lf 59927477723173)) (node (lf 105015911243935) (lf 819747495453573160) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892547) (lf 950373881993625642) (lf 1892547) (lf 1892547))) (node (node (lf 7822230218758660702340) (lf 3195235) (lf 1098971775351881770) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 819734305474789392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262138234951729288) (lf 6863008546213539004462) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 666607515668217864) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 2617319431) (lf 68727329169461) (lf 9002749775282748817420) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 107212585271320) (lf 8560172060188781084734) (lf 88255274414891845003001860)) (node (lf 134152566751396) (lf 7379535382582227583000) (lf 134152566751396) (lf 134152566751396)) (node (lf 14027432081) (lf 954865383637680186) (lf 14027432081) (lf 14027432081))) (node (node (lf 5167751181) (lf 3162383) (lf 78069352562702) (lf 5167751181)) (node (lf 97318121808009) (lf 109964249595968) (lf 97318121808009) (lf 97318121808009)) (node (lf 855786745484361882) (lf 819742002056183838) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761883) (lf 116007872430092) (lf 761883) (lf 761883))) (node (node (lf 5435957261) (lf 3506491) (lf 1071946878650122276) (lf 5435957261)) (node (lf 1062946280693907620) (lf 711647910256951312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 11806208975238779568176) (lf 7822320299542938452008) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 950373882530496562) (lf 7852564549) (lf 7852564549))) (node (node (lf 1253401) (lf 3162479) (lf 1062946276330930224) (lf 1253401)) (node (lf 11215908654132681343016) (lf 900799098364952592) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 59928820162573) (lf 7822338317239982850094) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 8560036922513145774088) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 40133852274697) (lf 16577880247) (lf 792710503989641228) (lf 40133852274697)) (node (lf 30239724216359) (lf 89620801880094) (lf 30239724216359) (lf 30239724216359)) (node (lf 135801968418983) (lf 900803496814116888) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 113258019799104) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 17043571204107) (lf 3522847) (lf 7231871355800711905300) (lf 17043571204107)) (node (lf 90068884532266470469812234) (lf 109964249989192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 68723839311925) (lf 7822338308443889827870) (lf 68723839311925) (lf 68723839311925)) (node (lf 1126020867216195738) (lf 1098994317085540366) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 792713258540826760) (lf 3227973) (lf 8560081975002093977638) (lf 792713258540826760)) (node (lf 34637770743847) (lf 756683910691487760) (lf 34637770743847) (lf 34637770743847)) (node (lf 7822338331541218279556) (lf 6715425585324827770924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 127557509644348) (lf 7047274535) (lf 7047274535))) (node (node (lf 221203) (lf 3539321) (lf 97860561862706) (lf 221203)) (node (lf 1466419) (lf 79173293899792) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 954862082686713908) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584176538181550126) (lf 9002803816279254106120) (lf 13503584176538181550126) (lf 13503584176538181550126)))))) (node (node (node (node (node (lf 286725) (lf 16040714415) (lf 1044909887320424456) (lf 286725)) (node (lf 12550660251) (lf 3416479) (lf 8707718984583891894322) (lf 12550660251)) (node (lf 92487031301390908245950482) (lf 7822131139562495524888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 900818889842688052) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 79791760605869319544422404) (lf 13872496543863466164312) (lf 8560081960708442816524) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 774711505823563816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1107989974220161174) (lf 7822347312344609701912) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134705007206549) (lf 8322482240) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 43433863553039) (lf 3260709) (lf 801722101290909716) (lf 43433863553039)) (node (lf 102815948431499) (lf 954875282128011340) (lf 102815948431499) (lf 102815948431499)) (node (lf 8389107765) (lf 927828392979054622) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 116008409301012) (lf 8389369933) (lf 8389369933))) (node (node (lf 936845489248239752) (lf 3457353) (lf 1062940778772758566) (lf 936845489248239752)) (node (lf 61026049810447) (lf 7822194185559232315408) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302198343) (lf 837764092986343468) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 134148203896892) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 1597579) (lf 1941681) (lf 9002947931467330224136) (lf 1597579)) (node (lf 105014031999119) (lf 810727102260609040) (lf 1062963868517138488) (lf 105014031999119)) (node (lf 8929061901273685835922) (lf 7379472332187444281368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416656582) (lf 900819985864589366) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 110511187435657) (lf 14020088513050675347548) (lf 936825693676208140) (lf 110511187435657)) (node (lf 26940786663461) (lf 954870335063883822) (lf 26940786663461) (lf 26940786663461)) (node (lf 66524816023605) (lf 756691606870229022) (lf 66524816023605) (lf 66524816023605)) (node (lf 974871) (lf 112158642765900) (lf 974871) (lf 974871))) (node (node (lf 113810124955787) (lf 3375405) (lf 765702100364902436) (lf 113810124955787)) (node (lf 59926403964965) (lf 116561319788628) (lf 59926403964965) (lf 59926403964965)) (node (lf 69823216705591) (lf 774711502937882664) (lf 69823216705591) (lf 69823216705591)) (node (lf 942183) (lf 950367284655325222) (lf 942183) (lf 942183))) (node (node (lf 83418980840614172431630340) (lf 3359063) (lf 9002803834970951778346) (lf 83418980840614172431630340)) (node (lf 105015105904807) (lf 7527082309176361648144) (lf 105015105904807) (lf 105015105904807)) (node (lf 99135754527527676485861384) (lf 900814491930394668) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757233557544) (lf 6493884492663606050824) (lf 13282196222757233557544) (lf 13282196222757233557544)))) (node (node (node (lf 11074084997) (lf 9224480056519836713138) (lf 8707529812508821061644) (lf 11074084997)) (node (lf 319523) (lf 89620398735384) (lf 1062957271447273532) (lf 319523)) (node (lf 64325255864341) (lf 810731503863889944) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027448521) (lf 918836583665762362) (lf 14027448521) (lf 14027448521))) (node (node (lf 13624254603) (lf 3260675) (lf 9003056020057410568204) (lf 13624254603)) (node (lf 31339370061833) (lf 102265520652346) (lf 31339370061833) (lf 31339370061833)) (node (lf 33539064487979) (lf 783713205037154334) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 116007604027400) (lf 5973385241) (lf 5973385241))) (node (node (lf 44531361898509) (lf 3359031) (lf 90163980468260) (lf 44531361898509)) (node (lf 97318390292645) (lf 7526956208386795044880) (lf 97318390292645) (lf 97318390292645)) (node (lf 105015844126878) (lf 7822257249148155150376) (lf 105015844126878) (lf 105015844126878)) (node (lf 1990851) (lf 950357389721616432) (lf 1990851) (lf 1990851))) (node (node (lf 84022336846697872777953286) (lf 3211625) (lf 8707908131370195288106) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 837748703850086416) (lf 1450033) (lf 1450033)) (node (lf 13893214411) (lf 837765196256067630) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 6493992579054663139336) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 10134560903) (lf 134706483601589) (lf 8707610877302113878028) (lf 10134560903)) (node (lf 99517145063557) (lf 819744752982736926) (lf 9002947964452679057476) (lf 99517145063557)) (node (lf 34638441930803) (lf 837753102030815256) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728595) (lf 954873077803057216) (lf 1728595) (lf 1728595))) (node (node (lf 95117487743109) (lf 3277079) (lf 936826793187835918) (lf 95117487743109)) (node (lf 1044931881915957412) (lf 116559171977280) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 9224227823600260169882) (lf 837756400565698590) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 1062965519932293132) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5436219409) (lf 3326269) (lf 8707745998485074772004) (lf 5436219409)) (node (lf 1433647) (lf 711647914283483152) (lf 1433647) (lf 1433647)) (node (lf 1613893) (lf 918826691416653864) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 5570527288) (lf 15638241477) (lf 15638241477))) (node (node (lf 31337759285257) (lf 3195253) (lf 8560145030894435418160) (lf 31337759285257)) (node (lf 97318524526761) (lf 918813496874467344) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114897932) (lf 819754092523339828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 765686707470549000) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16040960209) (lf 1044909887320457224) (lf 77978150488493595035746308)) (node (lf 1812111373) (lf 3359103) (lf 127550328635448) (lf 1812111373)) (node (lf 133602945179827) (lf 6346436649659320827928) (lf 133602945179827) (lf 133602945179827)) (node (lf 61028197523471) (lf 918833288486420532) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 92918464454791) (lf 13872496543862660726840) (lf 801717703512834060) (lf 92918464454791)) (node (lf 100616656707719) (lf 92369916461096) (lf 100616656707719) (lf 100616656707719)) (node (lf 35737953558581) (lf 954846691940007960) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 918844283602698312) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 81605370723245044590043146) (lf 3211559) (lf 1071938082557067284) (lf 81605370723245044590043146)) (node (lf 6862972516324592599178) (lf 112161125793868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738356244535) (lf 86869741076510) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 1062965520469164052) (lf 1810637) (lf 1810637))) (node (node (lf 10134659219) (lf 3490125) (lf 1062940778772791334) (lf 10134659219)) (node (lf 61027123585039) (lf 6641611572038928285712) (lf 61027123585039) (lf 61027123585039)) (node (lf 15503843527) (lf 837764097012875308) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 1044951125180874820) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 872488965) (lf 15638077617) (lf 6051171644292049518604) (lf 872488965)) (node (lf 104464276177038) (lf 927848735286345744) (lf 1099005860212703288) (lf 104464276177038)) (node (lf 31339638579221) (lf 774702707113295896) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071970524325265550) (lf 100063611715638) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 7379382255801213173892) (lf 14020088509751603462204) (lf 1098955282677465100) (lf 7379382255801213173892)) (node (lf 31339370061863) (lf 107214061682734) (lf 31339370061863) (lf 31339370061863)) (node (lf 35737953443865) (lf 774706001621647390) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 113258154360910) (lf 2023641) (lf 2023641))) (node (node (lf 113811198697607) (lf 3211569) (lf 8707628904894762926116) (lf 113811198697607)) (node (lf 33538393350181) (lf 10939777144) (lf 33538393350181) (lf 33538393350181)) (node (lf 34638307647519) (lf 7600842277067709333544) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892581) (lf 1098994318696153126) (lf 1892581) (lf 1892581))) (node (node (lf 99516071190661) (lf 3359067) (lf 1062942977796014122) (lf 99516071190661)) (node (lf 131404458746027) (lf 810727106085814288) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912455598217) (lf 927836089560449068) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 7231754255613330292744) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 13221601413) (lf 68727329415253) (lf 738667308461096972) (lf 13221601413)) (node (lf 1368227) (lf 927848735823216664) (lf 1071971067906097212) (lf 1368227)) (node (lf 64324987297813) (lf 7379517368183718068248) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 102262903406650) (lf 14027448465) (lf 14027448465))) (node (node (lf 11476885643) (lf 3178761) (lf 8707601871202370748430) (lf 11476885643)) (node (lf 89464347826477860678565896) (lf 927848738104918074) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 105015911276715) (lf 810734802667208734) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 1098994316682887176) (lf 14564368585) (lf 14564368585))) (node (node (lf 3288473615) (lf 3178809) (lf 1071946878650089508) (lf 3288473615)) (node (lf 130303739125925) (lf 684626316519211024) (lf 130303739125925) (lf 130303739125925)) (node (lf 35738356228145) (lf 918826688061112360) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 950373882396278832) (lf 7315726437) (lf 7315726437))) (node (node (lf 12282175639) (lf 3342697) (lf 936845484885475376) (lf 12282175639)) (node (lf 26941189333009) (lf 927820693310537744) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893197963) (lf 927837185984954414) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 8560027915313891016712) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 11208351879) (lf 134706416484532) (lf 7010528436916257636364) (lf 11208351879)) (node (lf 125906229436549) (lf 107212987432990) (lf 125906229436549) (lf 125906229436549)) (node (lf 31339772698647) (lf 954846689523925016) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990867) (lf 927853678659469376) (lf 1990867) (lf 1990867))) (node (node (lf 774698310208405636) (lf 3375389) (lf 7674701296663068655630) (lf 774698310208405636)) (node (lf 1044931881915941000) (lf 13087211584) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 68723839311931) (lf 954849988058808350) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 950356287928270862) (lf 1810587) (lf 1810587))) (node (node (lf 97316511015049) (lf 3375425) (lf 8781695104366632828964) (lf 97316511015049)) (node (lf 61026184060971) (lf 6641584550441164013584) (lf 61026184060971) (lf 61026184060971)) (node (lf 97926681115943859833552900) (lf 92367299215400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 127557509644344) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122707067016) (lf 3252619) (lf 8707746005082144538672) (lf 84122707067016)) (node (lf 11879702697) (lf 927820696129224720) (lf 11879702697) (lf 11879702697)) (node (lf 130306155323589) (lf 819754096684089396) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 8707628889501600137224) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1335429) (lf 16040927409) (lf 8560145008904202862600) (lf 1335429)) (node (lf 499725) (lf 3473791) (lf 882809985133166648) (lf 499725)) (node (lf 102816619585683) (lf 756688304577249304) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 954862085371232308) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 110512261111943) (lf 8389615675) (lf 882782497342423052) (lf 110512261111943)) (node (lf 127005338427527) (lf 918828892922937388) (lf 127005338427527) (lf 127005338427527)) (node (lf 35737953558569) (lf 83571340410904) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 109959619477576) (lf 729159) (lf 729159))) (node (node (lf 113809185431691) (lf 3326247) (lf 1098959680723976212) (lf 113809185431691)) (node (lf 8633913991695749628042) (lf 954876383787122766) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 35738356211759) (lf 6641602578033813061672) (lf 35738356211759) (lf 35738356211759)) (node (lf 778271) (lf 116009483075620) (lf 778271) (lf 778271))) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 8781695105466144456742) (lf 7748434236364146507923)) (node (lf 97318524510351) (lf 7600842263873569800208) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874309) (lf 954857684640202796) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1098994321514725456) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1409392645) (lf 7852679219) (lf 7674485122781442850828) (lf 1409392645)) (node (lf 532511) (lf 107212048367632) (lf 882809985133166652) (lf 532511)) (node (lf 64325524299827) (lf 783709902341521432) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523123217) (lf 900819989354315830) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 7379454317793767399556) (lf 14093884494345342271550) (lf 8560172032700990390284) (lf 7379454317793767399556)) (node (lf 57728185999399) (lf 98966986227764) (lf 57728185999399) (lf 57728185999399)) (node (lf 94298575369917379513745432) (lf 774706005648179230) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728663) (lf 8456732792) (lf 1728663) (lf 1728663))) (node (node (lf 7600842263877932630150) (lf 3326257) (lf 7231916400593078714404) (lf 7600842263877932630150)) (node (lf 59927477755949) (lf 5829855753602429288464) (lf 59927477755949) (lf 59927477755949)) (node (lf 96111964126363120197550110) (lf 7822230227550390878248) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876131) (lf 116009885728810) (lf 1876131) (lf 1876131))) (node (node (lf 810731505810817156) (lf 3318163) (lf 1044928579018129450) (lf 810731505810817156)) (node (lf 131403384938639) (lf 7822239221555506102288) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769540) (lf 7822230230848925761582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 639585917903945736) (lf 1925227) (lf 1925227)))) (node (node (node (lf 7231862348606289805445) (lf 66528306045013) (lf 8560027917512914272268) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 83570937323544) (lf 1071986461069115452) (lf 88253503491431971867082756)) (node (lf 134702322573461) (lf 819738703387082776) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 7822338323837052616762) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 3020038157) (lf 3326217) (lf 792711603501269006) (lf 3020038157)) (node (lf 97318121824393) (lf 102265521160250) (lf 97318121824393) (lf 97318121824393)) (node (lf 138001528610987) (lf 7822239229252087496734) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 950352989259120652) (lf 14564270233) (lf 14564270233))) (node (node (lf 26939175837705) (lf 3359035) (lf 936838887815741476) (lf 26939175837705)) (node (lf 130304007577741) (lf 6641539514444890226704) (lf 130304007577741) (lf 130304007577741)) (node (lf 4362575929) (lf 92367298756648) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 116010422566962) (lf 7852630117) (lf 7852630117))) (node (node (lf 12282224791) (lf 3260781) (lf 882802288551755824) (lf 12282224791)) (node (lf 35737416605713) (lf 79173293441040) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 95665967857710) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 747672308692598792) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 7305658333200028598407) (lf 8523817079) (lf 8707628891700623392780) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 89620801847326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 93696104730989123407757334) (lf 7822320290746845429784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 112158642372672) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 918828891447050372) (lf 3522845) (lf 738671706776043540) (lf 918828891447050372)) (node (lf 90067113590792198824411146) (lf 13087260736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 68723570860077) (lf 7822320294045380313118) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056395) (lf 950367283044712462) (lf 2056395) (lf 2056395))) (node (node (lf 114908697043081) (lf 3547567) (lf 792724797640802342) (lf 114908697043081)) (node (lf 34637904994319) (lf 7822176171160722800656) (lf 34637904994319) (lf 34637904994319)) (node (lf 117111478853765) (lf 6862972516317008347180) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 116011630624828) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118757524684936) (lf 3449251) (lf 9002947953457562779696) (lf 118757524684936)) (node (lf 11879686289) (lf 954842294161932304) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629957) (lf 900818886352961588) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584176538450182190) (lf 7674638242969750470664) (lf 13503584176538450182190) (lf 13503584176538450182190))))) (node (node (node (node (lf 1335431) (lf 1941737) (lf 8707745983091911983112) (lf 1335431)) (node (lf 4228112399) (lf 684626312694005776) (lf 1044942872669356088) (lf 4228112399)) (node (lf 6863008549520194945170) (lf 756688308737998872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532717255) (lf 837769590544482358) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 92919001325701) (lf 16846250171) (lf 1071933684510556172) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 107214061174830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 66524279136297) (lf 6715371534432717832222) (lf 66524279136297) (lf 66524279136297)) (node (lf 974931) (lf 954875279510765644) (lf 974931) (lf 974931))) (node (node (lf 96217938927759) (lf 3244331) (lf 7674593222366639472676) (lf 96217938927759)) (node (lf 26941055131661) (lf 113262784921678) (lf 26941055131661) (lf 26941055131661)) (node (lf 69823350956079) (lf 7379472340983537303592) (lf 69823350956079) (lf 69823350956079)) (node (lf 843877) (lf 950356289538883622) (lf 843877) (lf 843877))) (node (node (lf 5704458261) (lf 3424597) (lf 7231916403891613597738) (lf 5704458261)) (node (lf 131403519221927) (lf 6715425569931664982032) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485877828) (lf 7527172396562072010796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757368004648) (lf 1099008065611399276) (lf 13282196222757368004648) (lf 13282196222757368004648)))) (node (node (node (lf 4630683653) (lf 16846332147) (lf 6124985642184786214924) (lf 4630683653)) (node (lf 532505) (lf 878288798956634136) (lf 1071961172301299772) (lf 532505)) (node (lf 33538930286613) (lf 783709906502271000) (lf 33538930286613) (lf 33538930286613)) (node (lf 1513254010252492816) (lf 954863184614424630) (lf 1513254010252492816) (lf 1513254010252492816))) (node (node (lf 2885804043) (lf 3195139) (lf 8781587004781436207116) (lf 2885804043)) (node (lf 57727649128485) (lf 954870335600754742) (lf 57727649128485) (lf 57727649128485)) (node (lf 94300641436780481642561560) (lf 783713200876404766) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1108004269683425430) (lf 950352988990685192) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 1187857) (lf 3277107) (lf 9002803831672416895012) (lf 1187857)) (node (lf 59926403915789) (lf 6715299469142098378768) (lf 59926403915789) (lf 59926403915789)) (node (lf 105015642808479) (lf 7600878305864728363048) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892515) (lf 1044951123436044330) (lf 1892515) (lf 1892515))) (node (node (lf 954862087049461892) (lf 3260771) (lf 8707718980185845383210) (lf 954862087049461892)) (node (lf 8781442908838841073806) (lf 837748699823554576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443769480) (lf 819750793988456494) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 7674512142180183867400) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1543626759) (lf 112434676557187077582389300) (lf 747674507715854348) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 107212585287704) (lf 9002893917958615629886) (lf 88255274414894044026257412)) (node (lf 134152566751380) (lf 7527109335172172431384) (lf 134152566751380) (lf 134152566751380)) (node (lf 1712329) (lf 954865383906115642) (lf 1712329) (lf 1712329))) (node (node (lf 81000834017446539126980612) (lf 3244303) (lf 936826793187803150) (lf 81000834017446539126980612)) (node (lf 128104984289445) (lf 112163272884288) (lf 128104984289445) (lf 128104984289445)) (node (lf 1126004372998078634) (lf 837756396404949022) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 680011) (lf 116007872462860) (lf 680011) (lf 680011))) (node (node (lf 44533509398541) (lf 3522875) (lf 1098968476816998436) (lf 44533509398541)) (node (lf 8707655931444491223180) (lf 7379409277394614468624) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 565315) (lf 900812292504485928) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1044951123972915250) (lf 7852564517) (lf 7852564517))) (node (node (lf 31337759301653) (lf 3285391) (lf 1071953475719888944) (lf 31337759301653)) (node (lf 11215841098488869093392) (lf 900799098633388048) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 59928551661581) (lf 918829989951537198) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 8707610875103090622472) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 40134926016521) (lf 16577781943) (lf 792710504258076684) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 86869740642334) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015642742935) (lf 7822338305145354944536) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 113258154016832) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 25839664226315) (lf 3277089) (lf 765693304271880212) (lf 25839664226315)) (node (lf 90068884532267569981440010) (lf 109962102538312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4362575917) (lf 918821193455861790) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 950350790772703252) (lf 1810525) (lf 1810525))) (node (node (lf 936828446616682632) (lf 3293509) (lf 91263492096038) (lf 936828446616682632)) (node (lf 25841409253391) (lf 6641602564839673528336) (lf 25841409253391) (lf 25841409253391)) (node (lf 8412634141899923931268) (lf 810742495222071340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 129749620514876) (lf 7449927719) (lf 7449927719))) (node (node (lf 483355) (lf 3187075) (lf 1098976173398360114) (lf 483355)) (node (lf 32439284441139) (lf 79173293932560) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898132676) (lf 98964100087860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943823) (lf 7674647250169005228040) (lf 16040943823) (lf 16040943823)))))))
set_option maxRecDepth 524288 in
private def p38504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409c413900d204600dc7f5832b0f761dcc7ed824711be3efc9679005049a09e422a8fff031611a42638403127a231448f92ef05f900de3ec9027104e40343b98fdb048e237c7df92cf200a09341ca92e504ea09e415282df08aa40847ff818b08d24c5c05c80cb018a3ee47d88061006e170448788c1117e24ec007872b080d4c5e7df8fff03161df41238ecb06260c3c3a187cf0f96130426a9025080624ec460890f050217041c680591f7200ac0cb86bb044e189c09e52e5a046013402a8fb12036180c2ef834125c91f667ed88df259e093480687d920420b7c3b4827524eb013498647d9a01a1f644529274a62b155c61247d9a00a220c3a882b70efa1f643cf53138ac201543ba857ea62319cc33c901b261f158402a87750b011f6680288830ea2237c7df89c71182274c4f3886510be19cc33c87292036158402a87750b06174c41387d920454bd697a8274a61b4bfc7d8530993fe246a96bc82d2041237e46f9275904e408a6d4c90f1a43280449d48df80a24b3c802824d1a423ec446f842908a611648068fff204e229412588370eae49d413a872f0e621da4810888310be279445e890d127236a47ed92d7080a13042638feb018a0c5296bc46508ce0a741cd90149b53092c15b84691b5149d641b824b2612401246fcd211f6201449679005049a09e413887330e9a1da43ba877305a240848138fdb24ea3fac46f84311ffe064c93881bf036e073c36881f691bf1df48138883054a4b5c98682a501de04fc0b58fb9017e0dfc030813b1b6a244411b88c511be042a986c77d01823ee4985c13b25e7243445e89c50f3d4b5e3e983ed01de03e401180c7037e1c442ff5275a59e0934028927504e234847d880c507de0c4a690c7d300a24b3c12680d51a4209e496b87690eea1dcc80d86030bbe409c80290211106382a690d2f31fd6014496790050852114c22c900d1ffe409c1a088a5049620dc3ab8d2125e24c2615282d105be3f6c81084691106217c4f288bd121a24e46d4c5c10016101a690d02701aa1f4c9679005049a406c30185df1a4209d416f9021110636a2690d2cf200a093439787310ed209a48108d21056e3f6c1c99303853e006c18952f3817a0cb4979930320194bce06a87d300a24b3c802824d04f21da43ba87732042406c81385df1106180c6d446098d62122a301c6090dd6180a967c24d06320d541a98347204640347d88feb0f7602f498092cf20361dd49848277054a0b4416f8fdb200a40843be92f31f7e4c2c0df874f0ac219cc3449027114a1104441886513ce27a446088c5138e27543d187df0b2a174c2bf530b849206240c98fff098e11a417e891f13de10ac49e8402a6130d54811900d06a63ec41a38feb017a0c6498192fe91b726dc46d53078e1a1a3a981c4290f7609242298459200a3ffc81384c70eae229441b82fd1236247c45e88c512c2279449e850b10be126c20252cf86a63ec41a38feb017a0d5481187bb0492403418c87590bbe4b3c9818fff098e0bf448d88bd13a21f7c10c88a51f7e1164813530388a64bfa4bec9ef12f94b3e1a98fb100760d5481185df0eb2157c80683471fd64c0405e87bb04920c64126930304ee1ccc3b99027114a1f7c4e889d5117a231448d897d05fa15bc26084c70cf23ffc9678fbea6070d4c7d883552046177c3ac83471fd61eec18c824d05a20b7c7ed90210efa4c0c45e930593a21f72981d0231f621d642af80bd0f760924806891b13760bf439684c1098e20d47ff842503264bfa980c05125ff08647df52fd9082109297dc395061d4be602892f79f7e4bd602692f39f62086480652f1849a01543ba8274a5df02fc7dc80bd1f6205ac05c92ed86a64bae02680eea5d32754973c9ef12094b9680690050aae364a971c75b007a097a96bd2d725c33efc96fd00525bb10fc80652db8ee64b664208425002a09e296bc05125ab09e43b992d3a00a4b46813844120194b3e0c98424952f032c1e38797152e09e4398876f06260ec441952cd86e60dd4965cfb9204a032c964c7cb06254b1e3ee92c5923627fc4e852c38ef61e7a960cfb1078e3ee40c0814517094afe38686cd0e3904ee124806106fe0a0a09cc139003604ea609c4b1093612cc60952bd893e12d462652bb975a2fd442e8bfaa57301743be8282a56f21043b2886aa56b032c3e28316a56727d44fb8970930f278c4c352b19fb63fdc1b48feaa55f1b4c330871ca55b19ac36686bea557190c2e38628a55303141a480eea54f1f3418952a589ca4a8e44f889d0e954a869408231253f0814015529d8b16163415145c18efa0a122ddc5c10d5a16ea94dc5610d121dc42c152998f921f1c37e52978dae07d294ac6d703ed1e9e503899c8f4b1e9c38f87a4a527081406948f3933e27dc47952918b8a1782947c647251b1624316528b8b12191c31452898b8e17fa943cfd51fe20adc7fc49978f960c5a37dc8fb137228620fcc1ff09e2132a0f7c1f90d6207ba26fc97b1402265a26ec4df0df61372942c7bb0fb54a0e3bd87bd0ff14a060e88203046149fe1db82a2a4fb081c115527b8d9612844454deba4f637ac71784931bfd49ee6388c55091e311a6f5c4a5093237aa93ccfbf03ca401293bc0c3018e1bf293ac7450e62014413c527384920e1426282f8a4e3064c211526f848a096a936c04b01e1) (ReplayFast.packedGroup 6 0x1bf42fe87eca6730d9c123846d050209fc3bf8061204a0ec47dc5335849620dc99a8404800f00dc7fb8555018a1f14126804d06260d9c93a82a5125a03bc09f83e2800b49d41528299000a001c01f8fbf08b2114c8138fff200a1d7441b8409127222f44e292c3901a207c812902111064b0a99bc04d0bf603da99ac46708d240541d38fdaa6671f3437e5331a6320f8a96ec5610b0717ec2c145f78abe1d7433c856e8bd717dc2f586fca4eb00dc7fb824d24ea0c649988275009a4b747d85331a4ea00dc7fb93278ede4c9c811532f93fe24e293ad27520094ca62b08582a62301d435f52df842e3ec293ad2751f62085c8065275806e3fdc806855524ea409c14c824d009a4c441a683591fd64b7c8118249114a4ca413b932f1f7e114c7ff84c711be22fc285532f842a40324e9c7db07ba4bd44e95329853200dc7fb876904da40841648d32a62300dc7fb900d0aaa093413a876920420b2468e52c78f76092405e85df258d49d693a900ca5ef01bc14f48d991b24bd6500892ea5c340947dc80cb132d49d69709275069a3ec43b9824d25ee4bd413b53018f12408297bd3011f6149d63b9824d04e609d422c9274a5c31dcc12692e104e609d422c92f6a5c34b7c7f582490ee60a6401b8ff7049a4b8481187bb201a0d84988804d11be09dc48d891f08b2115445e88c51f7e40147ff892d13a224f40c5855507c21f6420483dd027e1194234872305923f6c3ee90210ba61e24078801b05414b1e96382faa6233fac3b98037049a131c1b08fff009a115413b52e186b23ec480692e125eb116497f52df9fd600dc7fb92b106da4b7c0378fb8a5c30d647d8900d0ee609349808276a5bf3fac01b8ff7049a0d9c958836f053e1e3c81252db849a4b6a96ac9e51fd54b4699488728533403414c932c93b723344ed42998532064c970429985324b542608429049a4c42960c9ff12190a66214824d0492092c7f58fff258240149688265201a10fc2208fbf204e064c97e8841060e0c2426784db09b20a62968d0050852093496f8fbf00a209e43b992d0a5c34bd47df52d5a5aa4b02969c24d00aa1dd413b52c1a5a610a4126877304ee01449704911918a244254bc24d04f21dd480d876f204600dc7fb8fb10c06177c54b92c093871cb446689c2a5ab4b54996cfff26574cac80248ff93be23fa995c42b20194ca634286890d7e16ec312c56300e218943c68592a64f0cdc80653178f760be296ad2df1f7e09342148051262e4b5297cd2f920194c5e80292df1f7e10a4126931724e221049685325923622f449683dca6474c7c80653218f821f0c37e5317a62e3fac01b931d11be246c45e892d201a0c6415280371fee4c7e2aa83dc91bf0c6401b88df1fed4c767f58ff725620dac23c9014a62f4b7c7df819308520934806931726234bf49885317a01a099426784db09b20c1c184931710824c4298dc3dd263324344ff892ca62f403421482992623409c97cc44120090a6612692710326014476582990aca1bf434381be85331d2c01582990e9600ac43f81d909154bd621f9004a5bb0cd480652cf849a1dcc4208279002a108a46fc8df05f23ec43dd83592045279e420886c91bf02f418f82f69177153c1ee4037a00a237c7df92dd006d218648788119402247201bd2cf049a00dc16893031fd6204480a839b10c209d4008829b08f23ffc45d89e5898e403245dd2cf006e4c0c7f582d1102240541cd824d10c209d4008829f0f1e40943de829b08f23ffc0268fb1017a11944f388df1f7e1f6449e900d118a0ca448f82fc902300dc4f392f91021218646f8fbf0ee6409c967803705a24bc43b485bb2622401481088830e9a1cbc9818feb13ce406c01f855f049a0a7414f805900de3ee405f92f525ca405423c8fff031620dc007886113ca22ea97ac46511be3efc3b99027259e00dc16892f10ed216ec98890052042220c3a689e71022405423c92f4a6070b441268393261a09d439787312605279e16889e7259e0934124824b1fd63ffc1c9930d04ea1cbc398829d08164b62986c01100260a7c39c8312a5f30b44967824d09824b947f5839325b20c3c398801304e94b96262900ca5b30e4c18849e7a59e093497c82709023237c967803705a24bc480d8811204e401412692d9009a09d43b4876f2042408c44192e513ce403297acfff106e1f64430893913cb27fc4f249e79f7e19e43ae90050a96229443289e71182254493c84baa5cb1dbc811872f1022409c01b82d1200a093423282a1053a01bc1b383931f723fac80680bf0656152c45292e50a154b6646f930d201936a64119020902300dc16888df1f7e4b3c126877325e900de01b900c8fb3062c20145c18f7a1eec812881120450e261be83891fd500de01b90150fb2409c3b992cf049a170426084c31ffe115496c45c19b523fac46f8fbf262e1702965c8c9127d0e261b3838b07124b2a98bcfdb259e401401b901508da1f648138773048e237c7df824d009a031413a8279054a0b7c22a90211ffe1df40c5840312762304487828106ce0e2c977c3130f9640926d4d2cf200a00dc80a8fdb08da1f648138773048e237c7df824d06fa131410c8fb1009a09d413c82a505be11548108fff0efa062c1408da908054b9617b88bfa612258201bc8df1f7e403401b804d0b8308647d840378fb2)) (q (ReplayFast.packedGroup 6 0x1601b8ff724ea0a9400281011fd609248028269051e40342aa8299202a131499288de853300dc7fb927525de40148068555051e09a413082d5204204047f58249000a0a9412682991f620d6481187bb0e9e274c1ee88a5125a409c45e891b156a237c7ff84c108f221042104299806e3fdc93a9005201a155414781011fd6001415280bd264a0a3c93a826904c24bbc0808feb049200141268ab511be0bec7ff84c10f7a11e420f8421204a007439d83b505450a3e0808feb006e4cf498e8fff13ca27b401b8101267a4c747ff92ef1fd63fdc1b59015090211fc232836d1f720dbc812927504d2098413282d52042401412482a505323b2c14787290f761014811893906b222f48068fb1129e12e44418219204e4b447df428f93da00dc080933d263a3ffc232927504d2098413292ef05aa40848028feb049200141528299051e0d647d880bd05fa246c48f88bd118a253c49e84b9080a220c41a886d204d0a3e4f6927504d2098414c8df113da49d4977933d051e0a4401b8101263a3fac7fb836d1f7209a4130826304ca0a641268ab3268e03049a192a4a68f04047f580371fee49d497782d52042408c3a789ed049200141528fb1017a0bf448d88bd125a27441f280d90fb927b601b8ff70ab64012466c8cd13d909a60808feb04d21ef49a0d025267f1eec406902284d349d497782d52042401401b8ff726821dec812900d0aaa09a499f934720294d06806927525de0b548109005000a0a9401b8ff70aaa4d041348455204e1d44441933f202a11e499e83dd0f3e24c44e4c9ef13914d1e9778479267a00141da8d78a67b4bbc0808feb006e3fdc126933ca67f04047f580371fee0dac972933e84d34d0401b8ff7200a15540808feb1ffe131c134933fa4ea00dc7fb90050aaa04047f58249000a0a9499f4269a4ea09a413392ef02023fac00280371fee09341b7836d204a3ee43c7806f1b0e2a54952934584164d0e104802aa68300dc7fb90050aaa001414c8d7ea67f4c9417c533d86de0db48128fb90f1e01bc93f53358492243448d82832647002417d52efa5de4014080803725623f6c7f58249000a49d41528ff7267a40943de93230506002417d891b117a24b42ad9334a647001493a82a5006e3fdc48688bd125a4c8a99ed275006e204c176533b8ab60f7299ad275020200dc9588005054a0f747fb4239847212da977c03724ea0bb47ed877f10264092961d02507723ee26b9ca1113e12ad60808feb0492279446f493f923e244409d48c7a4f212da080c0371fee401408085552019040649f8005006e3fdc4638101202a35cc7ed83a724ea0b5449f8037049a2ad26b9c93f000a00dc7fb88c7048e040480a9005000a49d415280371fee35cc1b383ad1f724c6c49d4d73927e001401b8ff7049a0c4c3e5902506ea35e254bc3a900de0c4c39c82a2820324fc00280371fee0404463c0c501963ec40c08fb9028a2e0a080c8c7117a243454b9275020224fc8028005054a00dc7fb824d06260d9c99c83dd1fb624c416a82890756231481088331392360c2338fff08aa409c3a892c2952f401493a82a5006e3fdc3e287cb204a20cc1bc82d51fb6091c236877f0501231e49f800524ea0a9401b8ff7049a24b446383dd06ce0de497748c7800a49d415280371fee03140658fb11f720ddc0a283da820324fc1268101118e1da413c804d1ae60eb454b90149ae73ec40028299006e3fdc7dc8181028a2dfa54bd275118e0b547ed810106ce401400282a5006e3fdc2a78a96918f040449f9005000a49d414c80371fee0bb41d390150a9e35fa080c93f24ea00dc12681011fb60b5481088c7156b0c4c3e287cb1065231e49f8005118d24fe8029275053200dc7fb834d04c240347d88555127e032c55a493f806e3fdc802900d0aaa0d347d8927504c20a6449f8ab59f7206040a28ba2927f00dc1a792751ae63f6c16a8299069a098455a893f04c60994126883300de1e3c3e5899724fe4cd43a5841926752ad67d890230ac2406c30185df15694cee3a3889d00564cde10484e0a66b01bc3c7927f132e14ec0c381329ae724fc01b9005201a49d4130827b05da204c6b953278e521f6a966c24708d210126b9c0371fee155414c902506ea36d249fc0371fee40148068555000a49d41528367127e0ea41d68fdb202a2a5e1ee9319267124fe1b380371fee40148068555069a3ec493a8261069e001415282991f7206040a28a2507b624b445e890d12763f6c16a83ab106524ee1b3933900c2405499a8282919324344ff892d07b5231e00980c5152d11c642090268203001414c80371fee09349668d7281fb089c0994007848e0d9c140828308e2018480a83ad1f71001601b8ff7264e0c6493a82a5053200dc7fb824d201a0cd418e83371f623fac811804d018a1f1413c8315062613041b39337203600142af8007204e116422a8fbf200a3ffc2aa824b03164cec7ed83a7075240547dc8467080624e449d893f117a2304464892d12d6231c1f1853701fa0404007533b84960d9c93a82a5053211a4201893b1182243c99c8281202a4cd63bf83af2049001e18c900d006e3fdc19b9023063a3fac19a8fb1200a3b2c06287c5049a0c542608313009a09e493a82a50532001c45e890d12724cd47ff84db09b21044267901526723f6c145802b0aca) (q (ReplayFast.packedGroup 6 0x247c48d89ef13fe24144b0828f11be142c7d88041007a0d5c80d8fbf20461d9c45290271082115c436434ba00a00147e6843d0696077418c85831202240c4ff8a01123625442388ab307360e7c9684ab384a600147e6824515660a7400e806f0e761e3c2138fb9204a130405f87bd070e0bfa9acd0251f72258e3de8387017e0bea238d005000a3f3421e846508f212dc2a590148697258c7ed847100de0e741a58feb063240341fa8ab2a657012c9af4ab3956640140028fcd087a160c48089ff1236094c14f829b0f1e11e49685301873a1e2416c92f69567401412980051f9a0a941619301053d25fe23c854288e3258c7ed834b1fd63ee42388383070e4054812878f07ea49ca238c34b1fd602fc18c9005000a3f34122900d087a11c42c1890113fe246c2e082fa8b0700147e682450b0511c680280051f9a403421e89631fb625fc1a58feb0632094c12282a5058640843c49273202a152c26282f7123e246c4f789ff120a258414788df0a163ec402083572036408c2b08767114a11c43a5496386963fac18c9005000a3f341548ab312c63ee49a692fd80c20dfc12292fd05061c7c392825926aa4d9297ec245121a243c4ff8a011202247412c872126c92ace0028fcd05520c64122901508da403421e932b13fe24042c1c2591566095c3ad90270b06408a4b1c34b1fd64bf49ac8962a6c7205c8105359a00a00147e682a9063209143de83810efe4d8414089ff121e2404500891d05f6000c46f934d887a403297ec3a112c640140028fcd05520d2c7f583190f7a0e049b089ff12024bf461b855720194bf680280051f9a0914249849924f209646da8457269925964ef896493d7064c22b92fc92ff0c6480280051f9a25fc7d88357204640344f58fdb05524d642329362a6cb02fc1bf82faa6c700147e682450eb6401421e8259120628044a88557096e49e40c9804b257e06e29acc31906963fac4f58fdb12fe3ec41ab935920454d861c09360a6b340343db874104a64d64260842703264d7a9b0c77f26694d7e10a8fbea6b300147e68245200a40343ad843d0552096448089ff12360be4993c38112c527ae80280051f9a25fc7d8900d087a0d5c811875b0f6e1ce41a58feb063209144f5825f25c6096401680031f7e0a940c99273202a152c26282fd123627fc4b0850b114a409c22b81b6a4e7094c1cd8479053927ae80687b7063200147e68245120227fc48d927305fa13044f552738e72094c05f8fb900de0e741fa829e93d71edc0028fcd048a0bf417d84c506ce27ac80a497f8f6e0d2c7f58319200a00147e68245007202f44bf90230f7e4034812843d11be24044ff891b05fa0bec93984c106ce0e0480a8fdb13d711e497248df863240140028fcd048a097c12b87550552408446f8fda92ff0d2c00280d50fa60d8a4b1c81b20490d2e1a4900d1f620d2c97f486385864b5a1a5d005000a3f3412283190696408c3ad83491f6200e4806843d04be258c48289ef13aa094c4bf8457204e22949ac88a5032600147e682450eb600e4802843d04be241c4ef89eb120a27bc4ea81b90ce64c9c431535d848a0aa41c58280a6b700147e68393072a3f6c80a82a926714d660028fcd0eb6004c029901b0bbe1f7c3db87b9062e0e64812497f83260c64806834b20460d247d88963000a3f34122875b0072401421e825f120a27bc4ea825325fa27948134963800a3f34122875b0072401421e825f121226dc4bf890513de258c26084cf202a152c28588a50432409c7df8457032606dc0dd805326b14d3e065934ea657243448d932aa6b3406c339855f0bbe15ba9abc21f0a6d4d569848900a6a726dc4bf5351800a3f3419d900ca69f0e5c189534d8ebe409a2fed2c1120117b62f685fd0df94d2e2c585bea6930ab47ed5347842a085c7df8fb10326012c0db533d800a3f3419d833d267a3ec29a1c33b06460cf47d88feb267b408c06287c526494cae1be84c505f20bdc3928009050d4c961a4831493cb00147e6875f1036209c4f252f98b1a00aa4f2d025204622944f252ef8abe19e42b652e584a61ce43a082a3003a109a968d025202a49ce3de9272a537240c97a83dc9183094c1b388c124eb006c01182a30e76109a460c36704a649d4151801d00de109c7dc874106da230293ac3670e721e3c18b902506de3faa55ac0051f9a00b4020803d20363efc3448193037d160e3b580051f9a00b4020803d0072406c7df8fb10ac21a242c14ab3848a1d7c225825893cb1ee43ed48c59236243417c82f70e4a002414148c1862e3faa147c0bd000a3f3480a8245051e4b9417b428f923e231449e828f1fb62474460890f120200147e68039202a00147e6824513ca49bc38f828108da40124f2c0051f9a24e6154900489731b3c35f428f920200147e68039202a0a3c81084b91ffe237c49c926f13ca406c9639023000a3f3441189ed9fee0aec80249e5885200147e692f9204e40142218fbf13a7064c0298689037d24e621480051f9a1d343af8761204e406c42088710d1240142218fbe91bf1e2412780051f9a091412f874d0eb61d7c3b09023204e406c4208561117b1f8c3a544b9920200147e68039048a1324995825f0e4610142339004853310b4802428f920200147e680390eaa49bc161900484d301d4150410180a64a6a01bc84124e1) (ReplayFast.packedGroup 6 0x1364177829a89a700dc7fb80051f9a11c6197900c86d7401401b8ff70a9e03e455980051f9a0aec129824506d60d9c2388feb07523ee42c18fb109a6408c3ad833307ba0ddc12c4583a00a00147e680371fee0aec2e044d38f8a03141a8831488e30dac1b39005006e3fdc2a780051f9a0aec18d84d286d7401401b8ff70a9e00147e682bb05d60dac7f542eba00a00dc7fb854f000a3f3415d82eb0b063ee423880c51f621706198814509a20ddc1ed447181f240140028fcd006e3fdc15d825308e1160e07c9005000a3f3401b8ff70576094c0658471861e0c642694377a5ea240a175c0f9006e3fdc129837906ee4b8207cd005000a3f3401b8ff70576094c07c9015201a0cbc1758903140225442c1837106f20ddc7ed90251f721e3c037927f081611c40ee93468b0700147e680371fee403419782eb12062804497900501f240542a782bb07b9136e236877f26b913663c492de86d70c6c1b584d3a01a4a6c17544d1a01a0bae80280051f9a00dc7fb82bb087a160a07cc4c1200a00147e680371fee0aec12284cf1fd6403418d843d0b0624044ff891b01f240941b787bd05f103e680280051f9a00dc7fb82bb201a10f47f5831b0b0624044ff824501f20d9c1da88c51fb503e680280051f9a403421e80371fee3fac18d82bb0b0624044ff891b267e00dc7fb80051f9a3fac18d8253048a0bf417c80bf25624c749934037a00a00147e6934d000a3f3407c8fb10072136401b824505d6130426793511fd6095c05e890113fe246c2e082fc85d71364129900d25fe160c48289ef13aa03e47d889e511be409a147c0cf0df903e612980f9051e4bfc806428f84a60a3c01b80f909a23fac55984d9000a3f34175839b07423f6c97e8fb885d70bac269902485d700dc129828f01f213447f58ab309b200147e684db1fb64bf47dc816b07f6205c17544db806e03e44bf44d3806e094c14780f909a23fac3de8ab309b200147e68245104e408c3ad8259120227fc9b0897f1fb5134606292fa88f7094c93a40f989b200dc1479005000a3f3412284c1099e3fac806843d0646160c480890513fe27bc48d89d501f2408c3ad87bb05fa02e405f8fb908f6174c3ee40f9806e133c7f580051f9a403419184c1200a10f426c8583120227fc48d84d109a60a3c1228ecb0bda03e417b80b9017e11ec7dc44d9806e40140028fcd05520b0c7ed89eb204103e6765803709a613442f684cf1fd60a3c129836701f2006c0608fb9070e0dfc8128fdb0f1e11e415140f981f2403223dd00502d603cc025927903de4c5207cd32b01ed00de1478253000a3f3401b93511f6203e41b3900d067a0c8c8118feb0f8a031418940f9a01a11ec01b93511f624054147900504a600147e68ecb087a152c19e832320463fac3e284d909b6031418985ed072603dc7ed804b055211b496888c681eb03d400980f8897f01bc03a8628871306e40ee84be806f0a3c80a803707124014806854b1b06347424f8d98871300dc23d828f200a00147e6840b0712218c68b4389806e405414790050aa234742558d98806f11ec2609015051e401412980051f9a0914152896b1fd600dc7ed846d071223144ff8901195a102c9a680051f9a091412c82570ebe2ad48134cada00a15446c14037854a25ac7f5847b0982401412980051f9a091416c90210eaa32b41b38289073e40943de82f9123e27bc48282590852110c2228fbf006e409a656c0051f9a40843aa896b1fd611ec80a828f200a32b42058551269a35fa656c4c1202a401412980051f9a091465682a30f1e40943de838505f235e46ba891f091e27bc4828258995b4054802806f1f720e0c6bc854b201925ae23d9015051e40140028fcd201a10f42a585831afe240420589ff1b0624349ad8d790a62367223dd015051e40141298005156625ac152882d05d640342a592ff0b0624044ff890d1b0e2a542628feb26b64b641878d7925ca006c00980cb0a5211ec9508cae92d732b480a828f200a094c0028fcd048a4cd415482c31aee3f6c8108feb26023ee41c180bf201a152c97f84c518460bdc24e891d140225ac9ab5335a02a0a3c12993351fd6403497f84c51a354cd61299015266a4cf4806533595660a3c8028253266a4d6c48689ff12024d0e2c1900ca66b345418783110712006c39c829f1fb535de147900504a600147e682a905863f6c81087891aed4c9e3c78fb925bf01bc1514cad84a6403497f9005202a152c559828f1b0e13147f592df054a160c480890313fe2804486895119594b7e802854b051e094c97f8d87098a3fac0028fcd1a3a4b7c15483111fb61ce46bb52ff800a4d0c7e652df8a9600147e68d1d1b0e0aa42628fdb07263faa968c245129e254c4ff89df121a241c140827f0e3e000412e4d7787260c3c00d829e995b07745599015051e4014129935b061e0c4400d80130046009c06587410f96109c7dc902508ca073c1c784b7254235dc2898cac956740140028fcd088611147df8357204d27ae12984790f120b641cd829c91bf4bfc1abc25313d50a3e1478feb201a0d2496f434b8f7a4d82147c28f1fb64c9c18c900d200a00147e6843d0552160c48089ff0b824d8499a90250efa4d8a147d005000a3f34806843d0632094c12283f506960b0c8108789260249cc7dc9015017e0e0c2a584c505ee)))) (q (q (ReplayFast.packedGroup 6 0x29c0f84a0f911e27c45088715141e22ca49ec9ef1279256644d87150a4e21ec4594905920a25620fcc89b0a4e07e29afc1cb07e2047c9aec1850452023404c8203253d4d6e11e8b82a6b3127c9abc879111d4d5699d8982a6a303a4015467d8cd219f22d2c5870b494d3611a8b82a68f093422e534188ba4d0422f48cb801e26dc4655343814e198c0c2534180a209d299fc6d7014e061c0c280c101ee013c02585b9267b1aec0f84fe19372268a7e9d02b1fa60ab47f0533b9422264299cc04301dd2ad61288ab4a66b14c4993532d8cd21b140d288590e0a19fa2c1c66b0b054cae0e5822903ee07cc089932aa50f45f41669286a65706a4559532784fa11da991ca171257278c495468f8cd61a3a98ec88b090b121450253158d961c2c334819f10a619fc983cc0f11153496334819f1a494bfe0da81ad00554bee0eb92f5840e08c2970c6bb0d72121a96fc5c70df94b660e78483090e1abc559829303ea06bc0154485940e27ca241c4830d7a121296bc89710aa13ce27988aaa5a3073c695c6d103e534a637686ef09c1349e3348d2590a619fa68ec6ef1aed326e0539294981f1e9c4f94ab38132023401540b7993602dc607823f1a3902de36a8d1d016e1c741208ab2816f02dc0eb8d270dde1bfc386822b1a4a34a468e850d0a06214c69592c990ee246a4a4c47509962524691ca0712b1347e33485690cf5275644a89d49a37010c07949479422251a68cc9ed13e1269e50889a70d5125d64bb89749a2b285c4cac9e3132902de05b8c9b9a2a326a68bc8551115345611b8d1c96d71b14239c70b0cd2214c45582150cfd02de05b8d1d047e1b54607418d88e611dc0c68408950f199495f41f987fe07e205bcd271a3221e45438d1d0936090411f8b6b181e072c695851b1a2a02dc68b8d1b09f60ffc0f98fb923f934560e58d2710f2146c05b8d1b113627945078a11140634a438589eb1092214c692866b0e1a1a3e0d9868e816f349c38a820724fa08a429e80fb0242345469187f5116e283c50b8a1113c6280c4ca80b70dfe1c346928d2910a627aa05bc71d255e18c405b8d1ea5634a8c95852c38cde1bf2958c53909c2138c20c899ea537194431652798ed209ca93ac66b260d477e102822891fb25dc47e50258e1e196c38e494b93ee252a476c9f711d923164628a0e93d327bc4f45023804603da7f5c38723bd3f6e335868e8d1719ac3454fb98326107a05bc5870c2d02d605a8011016d3b2e20584dc9b53225c27788aa9aef075c1154d75840a044c114494d92ee2532656c90513392ad63e28312956719945b549ed9422283a4f5c5031181279638a887b0a3622ca4eac71510f614cc459499f861a1d2a4c2c87b0a36246a4bfca07140925ae50489390cfd25a64cf88ab13ee28222d3c5a712a3267449dca07130924e64fb899e923b14ec0eb927c92371c5444a88c1116624365028905940e284a47dc1cb03e523c60e781f291bf26e447d48c7940e23c2462ca1112dd230644a88aa90c7072c93e45c1840a08aa12dc04104b5160e38885710d1914de2e7928a89a703141d592c888e302141b5c90d13fe233a14cc7930f221afa134c24f0f2609a2003c0051f9a0a647fb8471000d0bae02580f684730c143a5400789a60dac17582991fee001c80a8367006e3ffc0028fcd200a119c15d854f2686240448189ff140225a44a882390a6d134e01b932c89a30314077436b85323fdc00390150aa6401414c8ff706ce00dc7ff80051f9a10b415d83db06ee4d0a1a5c903140224bc1ef42eb800e405401b836b1ffd0a660028fcd05321d6c3aa8da920450a664139023000e40541b380371ffe00147e682991402240c48e82eb06963faa1b5c4c320190d2e0028fcd06960cf4806434b87263f6c80280371ffe00147e6842d05524d0a175c24509920c9c98b4299a5ae243c4139023200a001c80a8367006e3ffc0028fcd048a10b49ad82c31fd61324193931726aa096207cc16b01dd001e00380051f9a27b400380051f9a0e6c49c8fda800f00dc7ff80051f9a09140038fdb07360e9c1da83b31fee3fac8128fb90636258c48f89ef120a03e2003d00d000e3fac01b8fff000a3f342198323000e3fac0028fcd26864bf44808fb913fe0ee41a59024800f00dc7ff80051f9a0e541d78ff7204a1dfc003890d13fe240423880371ffe00147e680f985324d0a01bc0051f9a091480280371fee0aec26984d1120227fc486836b1fb60bac2c1901501f23fac1d6893b1f7103e62c1901505d60dac7ed80f91566134c268890113fe40140028fcd006e3fdc15d834b25fa4b0a2c1c2eb06ce0dac7ed84d309a224044ff891b121a40140028fcd006e3fdc15d824508da4ce4140827f1fd61c9499142eb86d6134c2689005000a3f3401b8ff705760bac9588903140224bc99d42eb8b063ee41b58fdb01f2134c268890113fe243480280051f9a00dc7fb82bb04a6091417580cb202a265c81283750efe0a0423285428b070dac7ed84d309a224044ff890d200a00147e680371fee0aec122837300c20a0c3bf877d204a204c810436b81f2134c268890113fe246c01b8ff704a600147e6824506d6405423c88c10b824b9423d8583062e3ee47f580bf12c64d0417d45c186d6405426984d1120227fc48d80051f9a09141d383b507664d647f5458380de) (ReplayFast.packedGroup 6 0x36641fc8d9b1b3a1c0c4298d2510ee22544cd87a7127227b44f98a091162221c45387ef0f2e1f4c41953b3912a229a01bc665006d4ec668a8610931b26344d053ab83c6402296ac6171a2a22d27dfc9ad1431361e0e8802a9af321dc439c8951165078611482070a8500de2398c2515262a5443992bf1b2e19a436393ab03d207846cc84a1095a360c6bf8233195e075c48e8d751b0e3efc01b808f013602a40158d91032208a41158121023e14346ca8d791b3a1c4c2c387f510ee226c3548a15117100de48e8d8703ae35d401b8007061e4b527dfc1d71f7e023c04d802b04064ebe2068196a75b1dc42bf4873984a366443993ab984a4afc0cf8d96a753303c33d487390e6366a9d3c5c70c4d21ce95f8d970d8e214c381867f0f4e27cc44588771b3921be439873310dd0dde937837707c94e262e28612a70b1d54937536583a2065a99ac89b11654ae6286852d0a6a4ae46c353258ece15fa98bc70b112e13e445552b9a57235e2986c28909154b8e02a877504f14b1e2e28610a57b114c16a8488a5730a2493fc40b09052a5e029857e94230a242414a07808a01243464a0580d61afa500c1d3005527fe368938493ef1b5c50249f590f64cd24f7c32d258d27ae226938884b71d8412d49e38e1627aa4f0c251152d277e128932493bb091c9b249cf89624af23ecc24b0fb1270615c92b8937f092498b49bd84a24c324dcc24525c509fe123827e92ef093c93f44078496101a202c24b0809102612584088807092c2014283848e0a0a143c247050d0a06123828085f7092417d42f784920bda17ec24905f90be612482f885ff092417f456b8abe15aa2b6c55f0ad915be2af856e84b3091412c425f848a097a309c7130c2519fe334867e8cf719a433d46818cd21a02459c7151165088638b8220916b1c5445a48b18e2a22c245cc7151171186638986188c2f1c4c30b46118e26184230ac7130c290976122825c84af091412b495f92ee257a4d6c9b91359239e4dc88e691eb26e447a400f93de003a469c9ef11a526be50089ae92f728044bd49039402240a4c6c9e3131924a64f189289233278c48c46a993ee1aa24ddc9f713e925164fb89449353281c4d4498b940e262a4d5ca111355255e508895692db25b44f049b792da273a4ccc96d133126064b6898091c326dc47048d5936e23520e3c9df038d254e4ef895291cb277c47249b393fe26ca4dac9ff13b923764ff88dc8e5b26fc39649b393761cb24d8c9c10e5926be4de872c8dcf26cc37349ad936a1b9a4d5c9af0dcd26a64d886e68d5326ac35448e7935a1aa2461c9a90d51071e47381c6801f230c00753a58efa0a161238284a747133c1888741061e008c2125361839608aa45bc715116d49ee43c927aa69f1b5c9b04fb984a63ee22fbc03f0bed136612784d892c709244b152f784a24d3a96dc24f25ed134e12884d2a56b094495a52cf88aa4b6a953c455259d4a76127929c9fff0944953499784a2265a13cc24d04f109de12682768af715842bd45818ac21602423c66f108d065e338819684e709341394275849a09d2138c24d04e10a8612782a08547093c151430f84a20c3a14fc24f053d0a76127829c8537093c14d46938cd61a4a346c66b0d191a4633586908ba315942e8457d8ac215f22bfc5610afd164e2b18592862f094418b431184a20c4218ac25106290c4e12883129f9b00147e64037806e3ffa212c2530849109e12984268847094c211441f84a6107a210c253084149c61299270a6db1b4c9b652fb8a764bea980c24f26014c0e1a39302a74307240f8539f8b161afa9cec5890c9616fa9cdc5c70c094e666ba802aa72f047c9cac2070a7a08b29c9cd1911154e4602180aca71f195c2dc538d8f0a1ed29c5c6bd03e54e26223844f228d4e1e44a8d9ca70b07cc0fb81ab15654e0e29d81d7090d4e0633c8f5491d72174475537f8c4e4df6375871ca6f7029c0e59294933b282c4c7c9b9131d23ae334870b0a0e23aa4b5cfe1141524ee2c392910b4224ec4c548eb915606944b5488d81021e6c365819f1a4a22344ce86a7140e23ac0f5488d8d96214c6928c0f11194dc6089811900553496365870b1a494db638786530e39281633180a703e21aec2df49a3893e21e444544739b32367443b8d9b08e6309405b84b5262a365c11e92bf0cca2e0a239cd991b3a21dc6cd8895016e268c36086d10dae365c6c888530f3611cc44349a39b3636646ce80b726e2361c4d18d9726da12ac24f8d7f25a2360a4d1c4f9112a1c2c33486c510a62814455849f1416360c4dc81cf13464da433f53798b8e4dde38786430bfd4dc66cd8d9926e202da9bac77110d54dce43b88950e16141c42a931d1155281643b88950e2a1c2c33486c510a6222c4f889f31422281c4d7899d140a19fc33d88ab114e08442b387d30dce170c2ea8d930e1e19642ff537190ee1c2c9b684ab093e35fc6c181cf123a07cc0fb8caf033206cc11a8d97170619a436288530cfe029c4ce8d91140e1e6c9b7c9f3110d4db69b58d97257e199432c865f10562e0c6c980f51b2203643cd909aa6d721dc44a86c510a6222c239c9f3140e26745028472a5a306cc96852b3a566157293cc24d24f14da60cc81f29ae725d42ae48c5918a15724c8cd7313214d9e1e6827d22ed23de4bb88f6a6c708fc61653618396)) (q (ReplayFast.packedGroup 6 0x532691e91b1065a428aa63c76f04e9531619f9128a9870e643e58310a9830ae488c54bf85ba09c2a5ec023037d52ee3b78272a973012c0df54b78e12037410d49778f1e25daa2dd44b28b54cd643b9334a96b04b4093802aa967013ca58c0c101e152be06280f0a95b093c12682e8a957014434954a980a2015434654a78d163f6c02981b6a94b1bb437784e2a9470c041ae54a18cc61ecc2df549f851a1e5268cc89511163464458549d802203c2a4dc299054552662e7802aa92f18b431586bb0df208c22c1c6cf0b055256025804f0d194ec63fa85870b8a4ec445c5371a90a4dc494fd485045e08b40ea929ea927045408d802a8137026c047802aa8af0134a2b5491912e22aaa47c0c1026d52360548184a9171e844db890aa9131bdc2ff5487840e08b208ec591023a18a2a34c0a928d1521610181d104552e0e5c1856aa907198c0c3536584064d92a40c88b090a22baa3fc7a1010a51f646a89cca76f198c9db41f983f224144ac547b84061bf2a3cc04301e118562e28614a8ef069488b547586021372a06c6d32819361e0ea8d8693f727ec447547386ca4ad41ad54718da619842df546f8e2a1c4c5f9546d8b0e239aa35c7d7115951a63d986630b75390e43c88771c8550de42a943683b7076ca35946923360cec834546b86360cc4197906ca8d30c8c192907e83b7076c899904d065244920edc1db20960cd4894546786360ccc19791b8a8cb0c8c19391dc83b70c7c18e9050831f063c0ed5463a3c2423419491a6a8c30144a2fc77304f151760918184a8b721ec62a5459916e346444747858f0e1e1435f54578ede0d6413c545590ee21e45de54538ad219f2a28c96b1181513e42c8baea89b21549c9c895272622caa25c87710f23162a24c0130625511e2b4898ca88b02fc1b682f6a8870d4455a54418602138aa1fc3090e9525364a68a1aa87b1b14429870327c550ee93d94399a322562a1bd31d25ad50d6408892ea69b162432485be921b4d342db41c1912a14b498b890d116506ee0e08015037550ce2eb867ca863214c445542f8f120a8aa16c0cb0055278606589e0a85704c43175429912a23aaa13c7cb07560c4aa12c7ef0c9a189aa11c89b0a5622caa0ec9bb24f5505e0628312a70f01a49c8534d80924ca26cec5650df9366e2b386009b331ab431344f390ba13ca6cbc56924853656149802a9b27013413c4d9185120b9a145c28b05c9360e3df874a89e7225c2794d7f861a138a657c97d0ad52e0e4c0890a8f631db42bf4473840a049c1144037806e11cc3d8941d1b261c240d98d7f257e18c46cd85070cbe193441886651b3236446ca8d9d170603d442a85c50b0e225406c88ab20fe280c0a7933b0c252a4e32c92be8f6300dc36a84730e1a1a347ed8771282e1ec401b86d508e61c3434692bf0b5e07ba3d8c57f140e07ba370c5930d7d11cea0e8d931b2e00dc36a8d9b0dc232bc0e584731b062a4c6bf87b10d86364405581f6952711cc01b81cb1b2e1c0436a8a9303ee35d4102807901562e0c1148d9101b218e409386c30ad224ec6ca4d83806e1b540f946e19b36365c3708d7f284a1ec69c388ea8dc3365ca0e8d9b269a11cc0cc8037035e509c6ca87b11b221b0c6c987010ad219f44cd89ed03f6366ca1186e11b32367443b89d51b0622ca3d8c6d50c8e02ac2c485b90f6216faa13c1fb1b261714a1194258d8a3662a11c7170e0219a4a118d910ad219f44cd93871355508e01b86d501564a5435d940c931b1c04948898d0cf5508633d941f981e221a9a6c03708e607bc052934ca83b00dca0dc6d5152b1c3c32c871c952700dc36a8a93152a06a40d7802b08e6024c0fb5417806e1b54a0b88fb195d506642e81a50a0e445aa0bc0370daa40949a649fb91ce27eaa0ac1c513aa504e43d94118d522852a07c73b10d950363d992b98cbe16fa4afc95f1419360e95c8d82a81703040775409892a222aa03c6b90b7d50162c48626a807073c0fb54019aea27fa9ffc5c513554ff6027857ca7f71be430253f98ee21602963c587258d4fde08e802aa7eb16043b68604a6b30494095802a92ef01bc4bb53058f364d62944c645251126ce4d99304a7e702940f753f1814a07da9f7c419108d4cf6356933ca7db21ec43953eb8f66198c1fc85bb05de014c9f4c77526514f9e22d92b708c54f9635e81f6a6b7072c0fb4c2580d20b9a01bcc25006e4d6a2d3c5690e02169c33e53e3a60e19fa9f0c04f0afd4f7e4b588a6a7bb1c540e1887b11ce286445846118c22345445853db940e0bba9ecc5930f2612229ebc0c101e54f56148887f0f294f4e02480aea7a3019405753cf912a22c2353c6a711154f362ff804f0b011ec63d89328a797012c077530d8a7e4c329e4c87d081e211a9e3c74b278b17343ff8626a787284c4bf9316a7831b2c2569372a77f225443b88b0918719a42df85bb0b0a159c46187a70cf54ef602280aea75f1cec435495192a219ea94cc1d3275d188e94c86230ba14d5e2509356a777162431445cb8b9618029dcc5870c2526be3cf89af138d4ed6024857c818f172437e4037a76a364c01b863108e630941fc93b71b2218cc6ca8233195e04840c28183013603dc6ba80c70d7618a29dbc3f901521ecc0c381850b76013c500c0c101ed07660ec8a00a76b00dc3188473184a4afc8128d970d82) (q (ReplayFast.packedGroup 6 0x19bc2128488a3c7475c8f08679220515368f185530a9a475c8ec85d923b9478eafe855923ca47a42ec91e2abfb48f491b85d924715726ae485570aa2156c8ea55c9ab9247342ac9208ab93154c2a691caab7f029cae495beabaf144caeb55fb8b7e16e4afcc767265157de03280430161254677986be89d3575444d84e907fe284c69184ca9123197c38e472d8cd21c044d4459f92a2167a045d2cb0e5902260448001011522264448699112157d643b870710aa13f448d55f3916e57c668a8614a7534ea444855ef839e4fc28cbc6c5232d29a6231845b1082109a533ca6714d200aaaf6c1cd012a07c2af4c51509de57a2af5c53d24f94eee32593baabd321dc38088531235579e36986470e3957963838569260d578e117822d0d625786377871cabbf075c29f822eabbb25ac33d55db8d5a1c72a46c66329195766327871d0d5a1ac431486f90451514e3809452abaf143c28a8cdcaa730afca9c54fd856653f268cc8771a31188e37586228b4f1b0c2d355478a36551aab0c5352ac107b616181eca59b10c4966550f83a208a2a68c75529a1111e223950ea8cb0c6ca3246898ee21a22a72c89513c94e1e16b9386831f019c0c754e18f965382949c5cf252552fe06294e484b7011ca5f4245848a096a457c6cd115d518622c9460abab226c28a95d390ee22caa4cc62d0c561644a4c44b98cd612e2983c853260e19ea311c0cd0c455746231845b108221aaae7c207045157360e581f71aea2acaae5d2112126177c9055173a2e6572c220844b2299572e9089259088a456a8b9d23322e610f492c55c98e7a1cd4ae087b492d321744b4867eab8f284c4bf88a6a6ef284c4bf88c0a29f15842b29376a0571b34386868a9fa73f4c81582cd058a453aae2c5610e8e1cd4368868d0d1606cc43655c392d61b6a8cbc85327bd45be16e8274a05740ac8cb82ab22dd570633195b8ab7f15842b186d70b7956f612a94c5067a534a26ac4d50df956ee0d09110ab7315842b180a70dae16e2adbc6331b2d56d616f9340ab670b7caca55b195be15a457549df818a277aa7fc26108b9530608b85cf0c514f7e38193df0cfd3f567ea94c129fe452c1638fcea9ff530489d48af8e1a1a32454c2890a72122a344c6890b011b6e45486db115d50e606587cb29fd4d5e365943926ad56be2c085fea5bb006c0774805809e1db496e4801900a20043a555ad8c1a38aaad5cd551aa6214c6ab55a99d121fd473d55a79b661fd46d75443818a510aad2c25304a21392ad1c7d10e9553ee03094fa9383091c4e055a1881615229c3c175270d567e03480acab3b1ce4189559b802e03daa63c04d298d56663988274ab2f031418755958ed2564e0268274ab231e2414e558f91a6247aac6c7ef1065562e3b482e12b13011c13a557385b655caac3c90911aa020aaa5c08511aa2422a84c31f2a110c0e3068bce852f0c1418182972a960a82ac2c78f0541560e2d980b0852f1cf414b802aab031e24150557f80d201941df4d9586063652abeccef0ad233a2abdcb690a262f22abcc23517ad550eaa18cf4aaef14b470f55758e46101a4f7c75913dd55ce3c4957180d20a82ab7c7bb05f555b66ea8e8b0fea39f2962d285258a258aab5c78f053955a60d49298aacf01bc14d5565a65216daab1c5351ca104166e781051729558629085331b7d557e3069282aabb0114058555b80d20a7aaacc069053550d6a1a83e0aaaf116494c555580d2554e3c4829eaaa3016c042554f8bfa54caaa6c5210a361454669554b80421d2aaa4c52d1ab1551e299852719bd551602e952caa87149472855418f1e0a7aa9fc46d05010e0e1c180bf05f554f602e8284aa771ef417d55398eaa1deca458258aa6f1dec3d05535827e03c2a99c061071a54b2a98c069005554be0f48082aa5b1dfc141552b817e540aa94c23519e9549e11a8b78aa4b030409a5523968608cc5ae55218196265aa8fcd5709f235120cdc19b001d54764698930aa371e84a8cc9b7122d545e0328134aa0302fc1b6950107b554563c792daaa2700e412b551180de04f2a87c43f0886457a0f6c2bf058a3fc20c7c1ed031d543606583a90625542e019926eaa1302f4a815507a62615fc02482eeaa0b16bc98955038f7a0dbc1ef9501a86a0beaa7ec06129f953fe1d8831291b30f7c46c80dea9fb1df4a7dc37307be4c641415107a9f6441c2249140a9f710d421990f4a9f31b5481254f78fea22d2a7acb09160e00aaa79c04302d252c2a78c8030b1e189a2bcc7110b8e19143f385790bfd4a4e0939292a9df16c43b380490b0153b60c880c9005553ae32883f7106553a683f9133067e4772966c8372599539e02487670b6215faa72c34d009a03daa71c27d0a624602a70c3990625537ea60914b22420ad47e754c1a9820aa41608fdca983401c15591849fab3f5415f82b305963f0a7ead4c1058a0ab47ea54c1a9823f1aa6ed13f06764232a6dc01501e15366a6c91b722b20c6c8ed54d9a9b20c74197912ca9b344ec19191a2a9af1f2ca0b54d588c6064c21354c5a9aa5314836832720a1531619694c4a9ab42ac8ad83252371534ea698329067644baa69d07706464162a68c2ad04b10df61be82f8a99f0cb492654cd8026008c0dc54cb802200740dc54c9855a0acc899506fa99241bc8df8329216541be195834120dd) (ReplayFast.packedGroup 6 0x5a9c73c85c50b0e18cc2d28983267627b4309821f1af15a9ea6081172d4e53c435c829f0912122c2058546ad0b2a1c119823718de08dc11981fb2d0a313463a96458e2e2254b2256858cca1b144298237046607ec38b9685265a5aec62185670ad231a43698c75112a21dc0e0962318b627cc509840b110e35e43cb850d25c216dab42c6c510a61c1c4cd893913da282498b8c5b18ea22546bc8535276623ac2868c37006e5a146215729839e326ab93d42113e25c962b389a70b0a16e2b91c0d504355c8603782a0ad934e8401543c586160f12993c1c50a5e4c9a4fbc663014e27dcaf6882d2d924cfab8fd60d2d655c763b6876b0d155c6e6ac93731a655c6673693731bed5c5e02581b8ac33225443b9618ae2b09841f98364ae271b2c250887913f522a635886af090e102c6da88a91a655c4673c83f102123742b87c26129455c3613080f6ae1714a46eb5709838a0882b83ca151376221ab81c0a52e055b5e25596d6ae0b35e46569654ae070fe40c341a18e060682b80c6570ae21802b7fc86727915bf62e18604adf7303c44756f980ca00aaa18c6c528615bdeafd86bb1935579636495e4a60b1b2498256f58cba061ab4bc30106b54aae1c382fe9cb316449554e559caa5a5c72c560b97ee2f7c2b48be884130824b0553f5a7ea1802a17c0a507e607dc17782e5039a50bab79c09f035e07bab78c5f127f95bbe32d92beab330134062834d2b320c4ab76c08d2c1a060ab75c8531b515ba632e8602adcf14746de56e582365832b71c65d03055b8635d81f6adbf14e4a3a56dd8152061ab6dc06f026515dea4a80f080af15dc50394952952015a963c633258d5b66332871cacab1c0cb2a56d78f362222b6ac5710d9e4be404885b8ada71c0c6d456d18e1e190caed93a6ad9f198495f56cd8daa1c72353c0c1030d139e18584e68d371a6c35355dd8d365772b65c0a707d25b26b068186ad8f126c25384b318815b1624d84b318ad5b0e4d585c51cc955de2999576ad83380c2558d58ad7f37dc2558d4cad7b15a4b5d49738b8a25cab5dc6c50e0219ea779cf6d1e92054c779539f90fe4e7ab5cc34d2c815ade23b888905661572b5ac76d0af5520643c9480ad670fdca41533da67a189a325c5890c9657eab58c0ab252d5abe383850128d55ab63cd9420ad57201c326862aa8431b14a1056a99faa02dab53c8070c555a7e989969f0afd5a963e785d0a52318d494856a3a5461bf2a7fc40b29fd57764dd86a68db7577436d49738c6a184a494c92912e549d636692748c8f1b4c2c486470b715a86136835ca5f3158c97c569f8eda0d72b4ec4ad0942379ab4dd5fb009e16e2b4cc2892c35243632385890da624349a656978ad2397ab4ac807106558b61f3962cad27193c08e5691909240aab47c3eb0cbe1ecc41949698c9e4afa0d0c1a112d15a3644a88971ca15a2e43c849b11155a262e2872cac5f1c1cb175687938201742385685881651d2ad0c4630ed65742a07c8531155257e27295a109c5232e44b870712bd21b646589148e931cdc3a4886ca20f1cbca074449a42a11248a84439a20e451c8fe843922155a0e39a874710d95a063c782ecacff0a64150567d8e7a1d1c440960ea7c71b149f1567b818259d2b3cc6d7016159de16e964caceb019409956738916120c43e8424a907029ca41501d80fe40729f4c05527d159c62b48c608dcf1aa4373566f80a209daa6ad4d508b959b60608132acd71cc439988a0acd3064c2125667a62640aab32c83d10da598e3978880acc3210c440565f85360a740398298acbb1b3493a93ad115d596e2d78a070afd443606883168db31f1418a428b811e0a2a2f3c24d04a20d6a2f1c5e30db2179a7e0cfc122195966130835aacaf1abc3588488a64b16b499256558d8a349ab29c76f04ed163641f88a0812f163404b85bcaca301940565647912a591a63ecc930ad231f2b27c7310e8221aab26c77306a6564a7e0c1e503d23f02b25c1e522295926241848b03a61092b23d5c71af14eae4209624a21b4eac8865645ac7a27529f5c0a927d5590e3b78278ac83031407953f7822e4fdab1fc77304ed58f6b118a12a89b21dca26541da83a28223c0c76b10d5022e23a847708121e04045563b900e58e6091862aac6f0c041de53a98f361c042b493a8ac6b032c1e15633825e00aa612cc2505dd257eb1784f705e6257ab17c8972c5d18263578608984b30940575631ac22471a4afc95f099936561e18d95078158be27b946aac5b09846c853b390a61f5c9d9562b8fae036c2f2540990f25022b14c2d72c4f01a4058562392fe1e9c38386c510a619ecb11872cac4b1dcc43656238baa229ab10c24d08b5587e17984cc91531abc35888a8ac3b281c0f855d78a32144c712554daa9a575c673534d8da64d32b0dc53924fd58664439617890a229ab0ad13d28ca4692b09c87910ee38ca903d20710aa214c6fe52079c02216474151a9a35246fc90384c7247946a6b0991b9098646a2b09c4c9098a480ab08d1af11064722b07c5630cda1afab06c0e101ce00aa9d0c6d103564e829d4c6c52751582e2089602ac131aac35b81f0ac0f423433c9040ac0b1cc439c87b4ac0707240cb5137a3ae44dc19e91eeac031aac35b81f2a7171abc9c555ff903e515c177545d87e21944a2e55fd84a6093c24451e58d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x5d963b48276ae6f032c187561d8ce219ac0df538ba716121a0d8c6d1036258729aec1cb26b959be22c966eac6b016c0178141010954fe3a989c10ad625ec48754e9802604da902d4e92e6d47fe03f863900094546188963506291a3e368868ea28b0abca9f47cd8f9a0c52219c433228a481421e91fe886710cc8af842d242910ce215843322a15d8e908846924055d8613e8390aebf189c315859102655d7600d829eaeb702ec06f575980c20dcc141575780d20b4c0595755a262452c159911aa9d35d54a74832f066242aaa74d75521120ceca745755867a0cfc199907eae6f5d54b9b904d068253a2b9bc3372e6d5d5689e9059066a456a370c2990dc15d4eb638deaaea321ec23b574f8f9a0c4263ecc7d19095d360c881b690e319ac3378870ae97072c0f09744abb30484aec86eb0dde18a4ba4c6bb04515d1e45b8d150c315d160e5822e870b1ef41c282f8ae87005400884230e760a82ba0c02f0e9e177cb9fc59b0ad50bde05f82f6a2230cac4df50f5a216444422590f4a6574cac10195ccabef1a6448d47cf8f9e0c4aaa6c1b324e927de4fb954c8c471be431153ef90fa4fbaa29c6c328a557b60b495f6aa1f1b5caf652e58406543a886c7cf221911ee23c83a7099e11ec9728316852f093c14b53b18c664ec2a0ac715282924ee319893aae7b17243e8573b88aa210443857399056207c301573786724142b9ac05104f15cce18083e906c1436e44a88aca06f40dc0ab90daae6319c43378422ae5f225445a572d893a27d2145c3ed05155a76b4e8c43092a3132b94c7ad2e515ae602696b88a5314a470f572b8a6a35e2b94c7a90e9536763368d9cae4f49648de832123c158861299620a813171c315527ba4f650246214c4b8966312a68bc4a71a2d19163d985b68af319ac2e3864529e215e2944c5c70c8a53c494487e70fc24b0ab19c28d05cd04a60949632ae4b0a541e1571b8f4215acb8cc97b138d19062e3864128095a8ea7892c28af315e4b5145738c8a171ca788589278a4b0c3f3857325114b0e3a592a325855c462c7929aae1b16244754c0f90b24cb46078888a2d340848b482ab23295bde1f6949302f95a16b428a12a83f507c33f54a387d2528ab73c505296d1bee3cd84ab111d088637d8220adbf57ec02985b8ad8337ec2788e48ad7f07240d481f0ad77067c33f56a7a4ee03dab4bcfdb0d261b3c98956859a461332b38c76d26515916b228c170956310ab22c4ad096a34caaffc6d52bdd1a2602986888a331464b7353e58d5e4f924ebc96513ad09fe1ef931904fd575e4b68916a75b1a349d68fda941f21dc507548d80a209c262fd67118bd4c9e25384b109663042104c1a90411015e36b81b100ad27ee1f4969693ef1484aeb49f188165b7a4d1c2b12a89230e07d83f9291922a6129825109b9168e11b85a3115238c40e28a871d061b14334823318e653e43328e751d161c0429981fb118639ac4d185691aae02941fc818501f6088447c87a711be19f2461c2370b4622a4718823318e61b543328a871d0653e473a870115e22bcc05388c3240e27c40d796f693e3029c0f881c913ed268e43c81c50e2e4c1424f879b13e227ec4a385850b0e4c9c73e8dd511d7048c403929a9153168c11b8a87046631cc10e86d52bde355c74194f91cea1c040e78af115e6199438e8e8b0dd621dcb948e6b0ad21e6ca109207280623c403c8099011a06640d4802b0b4e5a9c3198e7c8b47168ca7c88a891bf06649f948a991be1b1442985a3046608dc812936d18d231d444a8877038223ac62d89a313e6284c44389d51af21e6c626850d0a6a22a246fc5a329f2237a693c7eb13070fdc1b248df8b4608cc11b96ef18dd168e1198237150e168c6358e7111be398c36a8e77112a21dc4c18e2913aa284c4d1c7a712fe2daa4c1c6c510a61c0caf788f11a9e06643cd941f1a4d237e429870311865ca471448c3814e198436286690daa1c5c0e288791186268c3cb97268b4b0984a1745a3ad0a1b543838a87046e199438e86eb0b46584c2d288531306237c2b494210f2e1e6c0fd9645014a0fe41768185030e0bbc06089772d7657fc41956bbade65c32b22cd592c8a34f24c1c6c510a6584c36a87070e2e029c0fd89a313e61e9cb118d27112a06649f989829347029c44387971343326c35d947093071b1442986692c261c5c6ac8e331346127c0e289f12e4a4c1a46fce6d1c4e07ecb2245a59d0a38b40fd89d50a66071450a8a191376237c11080fb0b4a399c9828d53014a0fe40c245a581f64d0c9dd97108b475a1436a86650e3a1bac3838a87046e073caf789830b46326c2d286c9134215a4b5d96c1112a21dc47594210f3634cab5dc6c927525c6a4d0ce851aa637f44c3c4ab26e51696b5f8e670d8a5c622d1d5ef039e1c1c10e940311e201e404c808d014e06640d496bb0d92169469385691342261c2d0972b2d4e168c3cd8a8b151200aa2d1c6c928421a8c2d145a18b0e18cc2d0572b9cfe5cac6a845a58d922bac5738e851aa600ac43b879b2d4e221c73c89f90c66261c2d2572b8f365b0e43b9420ad771c1c38b821d1cce2b7456d8e6d03f619a43628d27005622544cd96a72d85260eb4286d52bde073c332871d0dd62a1c11b821d10a6481c5758ae71d0a354ca0188f100f2026404680a70352399c01586c90f36) (ReplayFast.packedGroup 6 0x2c4c12095d917d516967538855094e169411b8e3d123a340a2d2c4650d3616946b3469b846e340c281869b1116396a34dc8790a064c5c2878a03141228344a389bb12ea1a6cb5b488b90f2072c43195eb0a1a377c1e6827d0aba25bc4b8894713761a6c23b45a58daa38f443c82371a06072c281888b1cb6218caf5850d1bbe5e9c74786c92d1627cc4fe87a712ea157412083c917d636b433285a5257e383c9968ea0af4f1b5411b8d0303961c2c05581f103324f8cbd2d7a51d41222e43c82371a06072c98b8a091376222c94a86c91d1d5e9695f866504822faabd1c39d2db55e46bc89452a9570154a5557a1823e577abcfcd870d7d185e2c386370c2d4b563fa92d4ac571714b15579d8fea161c2e29746af371b149c9c85310ee4e4abcccf491e8e11a478f57979e9622947aa48fb8daa23eabcac53d10c551ae385850928d55e4e0cf867c96c714ac5b1579193364cec963499d933a22b2b5dc7052d755d3602180af2e03006c07845e3914a178ab6ac7f51171511e38480d9252147363648853288d160e04f81f48aeb225c3348853135a282cb6940578aea1be437786570b065c0402b81912e9a038cb6a92fe8aeb1be437786570aea03a43005181a292460415391cc93cf1dcc26e845513cd5da60e59768acdf1dccb37578f84a6093c241573f8ea65cfa393c72705095e360aa952e9ad31dfc3de83811ad15e2e960930902761c944ee511faf16447c15c9168af1709541629168a5e74bcc141578990ee22daa2cc51f0fea21dca2c578790b24f8abb0c70310a64b2294ac0ab2529587e1e797608187030c078401f803e009409b55ddaf06587a5acc1cb0451256e11b8b58929321e426589492bba256abc2d7831999587eb0f8cceaf075e0c687885d1a115e0e42a88591a15334e3a084268a27144cbc18cd30a2232eabc1c50f0a2e32f2b8cc14902863e9ab0fc853199514660e68a048a27144c28c52bb865a4492894d2bb225213baa32d2071d0e3a0442e8dfea89f16a40358592a3fb093c12883bea2833ed40aa90308a4b371465f85251b7d15060e781cb0a8144a6429944ea1eb090401b4bf982d608a25fbcbf728ce51948cd4bf7a266456c190912892d7214c98b896b2ca92fd600a842693d70b0415a911c889343d44f584488897112c8a04be5886e10ca21dc43b086211148a1443ba28e10ec8fe4bd18ffe50125e1c0310ea2166c33c856d2e321e8a5dbc1cb2b9d13be2778bd097570b64aa94b998a121f5c8554b878a1a574a5bbc52b16962414a114b6383fe13d4b0f4b4b912e13dcb0f4a33912e13e40ff84ca946326a44ca869d0c3113be277823716c513be5fb8bf514622edc24d870b0a0608fc5a586d503962a545f28bf909de146ca728895178657d45098a1b2bd6573c5d5897f12ea2e64b5788ad0aba2e1c3e983c7079a2ddc13081f729e60d92063c0c70e9528c65fb978303ae28cc5189785173214fcbb457858e162fd4bc1891d1786225c0ff84ed0daa14445fc95d51426286c4638d2312fe25d426690db11e20bc417987d303322e1c10d80d506c20f1c2ae84b107ea2ddabb4c6d517db5da4ba24bdb80ea0a7a277cbb717ea126c28784ef112e13045fc93ed1426285450b8a19143608dc691897f137626544ba8b630aba08fc5a586d5039607fc38584cd21b61f4c19083c717f21c545db8a9517ca2f6c38e86ef045608a42a183b9026220cc5f687970b8a283c34a89ac97b718c4326865f17da2f6c2c385c5260a4b1ca958612af0708fc5a540ed8fce1d2a072c0e501da00aa49fc93f13b95e061d4878925b5568e336866f0de21bccad1577d8ece16021c1c7bb07055de62ec85990ad55c7e98489beadb3073c36b939eaa9f1eec17e52e98f1209a287dc7eb0c0509a613482a100e61afa12fd2e904bd4106aa7825c972f054c3068b9683c307842a449b9864e26e281fc01b002602c281ed03d2db2084c10a9061054e41fa81ed03f207a085c87b503fa07e085c88182a721f540fe82082a7207d5b66109821520a12f8e3068be2a9a7006c00980aca98b5314a6983410656412a227c75f089e00f412e55cd817e258c08688e1124554f63aa825caa4f11a4a9e4d71855209726b7c917124a35a6141800905f5329ea5994f30b712a4636b92f9005602542dc4a8f951e306c11f8d54951f2a3cae68ca72a4e2a3c36a96d8951f35bc37786ff0e1e1c346b28d6d0cd25de46b88a8f0e2a22546a181cf1aaa08dc65382290b96047c48e8d1d1ad234c46a4850d0b8a07fc7df94f6951f11946b797790e1a35b43878d650dfe1bbc5488a8f1ae2225443d8d550a0608dc4c289e50a36329c42e8a13039608a42e58571023e34e44bf822b1ad234c4b578543276202dc104971f1abd5736ae6977caeff0194a47577d839608a436a871d15222a3c0fb81f32ef6019432f955cab9b1b545488a8f04065734bbcd77916f15dee0e581f72b9a05c41018228aef309046aa55d98daa4caa2e5c64f2bb115c60e681190451015e05386d70e2215c42c1865700ae16e40d592f901c6172ab2dc1ef2cb64afabbbc77127c15dd600e8023026d51de42e9476aee7093412782e4aee34b4c13b87690b795dbe0658316aedb0bbc1738069054554f6960932f2a7a1c9c203576baca60d841385769845653b60fb81f300ca0114a765767808e)) (q (ReplayFast.packedGroup 6 0x29d451e8a85090b214c43b848513c5083e963899313161c242e287130ad25e44396820f0bc12c0e281898495a703645664aa3814e4a5a550c2c905863f1a526caa30ad22a8251eca3d0aea2b4c36a8a4d14f2072c571c91d2cf9293611b8aee947b28f45774a4b8ac229345258a5d14a618cc429856924cd03ce00c80270e6a03cc13a81db2d512a2e4298b0094b346d48d0832f2255288624296ea8aeb29642ba8a211515293e4298b049443288452746458ac200642b180210da6191432f8ae2949f08fc5274a21ab82288257ec26105d11216242943094bf09042774a59951615d452f8a592b822bf252fc23f151528ee0e19712945b08fc52f4575951613f451680190052009c01084ed147615d411f8a4f29f24d045888b15161a53d428a9760949f296452e870b160515d651d823f0cca13b42b0857514b24d04adb8b228aeb1c242e28a4f03fe1c4c58186d50b464d0438e86ef27862cac2ba8b34a787171438985152baa21dc50993b10e5a2a9c53a90fb823e2d62581c4ed0ac2297c52e851510ee368448d969114a528f611f8a5894772bf4510c241047e28849a08a3d147613bc28a8da095fb090451b4a2d95162bf4581824114592c0e58185150cca4afc5808da115f12c7e32e80eb21f52c5e28a8a0e95c702b42dc4acf962e28aa545ca8b14562c5c5458a2b15de13f400c8747004e1cd436a8a9515be03c457993410c6a036427c8aeb10d62b8c429865f21812a2e27e8aef15ee2c7c43b889b159e2a2cadf81cb29f21b5456e8adf2cfa161c31985c52f4218443fa8a9e95172bbc5678a8b149212d457b887726c7199495f8af3262a2baa58fc5a314dd2b3e5678a2b163e292457786d52bfe168c53781cb2cf92c7e5678a2b15de13f42b0946915ba2c7c56f8af32dde2bac9aac19f12d52c7e3328aef0ac21d1c39a85d30c662bcc95f8aeb2b6221ac4299266963722bca30902a962f08f45244b05915625fc9b74acf89fa04fc2b080190aca009c3228af309f22b8c38786590bfe2b3c30046458ac2158c369865f0c892b8e56f80d90c6a04fc00c802701e22bcc577802115ba47345759341149202bc03e8faa959f1fac0774abdab7a5312538d0e124621834913444b886629c4225843a94e310cc220843a949f226c44b8b34945f070ca09895889fb2b8c517823f149d068636384fd034128be53886d5160a2af458d9341162e1b143348b1f15c6247456795d514261e9c463889b0e2a1c1427681ff135223c40cc867d043609042eb8a2e960b1b540e584652cf928be5179025160929c6571823714e11b46368868c9b3b081c6ce53418e1a57123fec2e12ecd1fee04e81868e4b1fec39287fc917b1fa445e510b873a4b6a87ac96d1249238e3dc88e2a047058c2ce80889f7b1dccb9d4db3868e2c4a6d8c5f101e12e0638985c513562e026d7cff31b57053c7db4da781825274a474da5907a598c4354613837e0044a7445a18b0e15a42e285a126aa184a6d1c4a1272536866bc8853278534ae0d98d2a9b3f4d1c9a04d8f83ca5c126c4c6c926e5091e123877f138536067e582b1223935ee6bd910b03d23ef26bdc1e503c6400265bc047016532c636a81f6984f1d044054c01942e26549634b8b855247425c4c53f2ed12d4e37c85fe95374fa41744a99806e549c54c90f517152a6601b8a9b153208dc65b94f91342172c6d88dab1b5e2d4c6c78db30a2a226c43b93b11af62e16332935e96a736cc6d8887729f226842d18dab196e172c5db8863272e36bc07d850d1af6161c2e295a72e8d13a628d84e89343309c60089a1006e090401b823716a6218c286803726f62e2c5c6865f0a062e2495f976109dd2d4e01b936d16a65b3c6598cb7276e32d405b8cb909624daa5c0c9890bc926866008c27134200dc9b68241170a2e0432f8b8917164afc5c695e909dd30be32f92be934319849b6933f014e20b44d04c29839608ac114811f0a85309e6d380371b46300436a8da5046e32c42818a951b3e309c286851510c63622613c8770e0e57d4bb0891b1b023684424954c98033004613823f006d308e3628853290130860259023037130069b1936d0da600dc32f92bf0e3a1bfc610823f046e3002610c23f185e30a46188c2b0a0657a44298985184624746105363a6c600dabdcc8952f6f21ec29893b0af6b52a4a2f5311846e32d2370d3110dc1167e36185690c66161c2cf57b3872e5cdaa3dc67128f55ec60e681f6ae5b070cb96499f933e0f02adad5b508b95ebe060926cae7f00d4b9f57ada30a0afc8bb57ab93d63f62bd4d17921b20dfc8cd493b8ad224eabd3c0530af915e63888578a80b1924a0257a5847a13bab5bc76510d6576639d87b49f633ec44108fb2aa4f08fc617551b8fea5e42064c22501925466baf8138a64b17c4992530b8c52202a977c1790be203d28b7c76727c13a9e3be82b726153a3e1cf954082771df43d095190275238e3bf860d021a1fe44b688e29cb70ae43be859b0eb2546c4e04e3d807e4bba707c18b2a4d377e02e877d05720a126d6c4670fb103e606080f89acf260446b80869a07235c4db87a0990b1df49794b13808e45ba506c5db02b22f624f9c0d701ba2d1a445c7a328fa021a34dc7410fd9169675385a5047e32122d2c70b0d36383c2d28e5b25ae282c7f0932d2f491a6e11b8d03162a) (q (ReplayFast.packedGroup 6 0x2354154866b009e1c9c79f94ef2efa3afc2ca803300ba07a404347278cd6013c3be87a10f3e165444193f91e8900b6154866b0dd21aac0168d7104b2010401c83191e763b5c4028f4106663cc4977871c805b0aa4335912080170aa413d866b0d6a1adc24587270016243c481802d22431d843ad87551e763d0479f88051dae544c19888231e6100b6005891312a6243c48186b50d6e09ec24587271e7211b4154866b0ce235c4016803d1e02154425b81dd0371002e35a86b704f6122c3938f3908da0aa4335800b265e240489093a5050a3cfc38f8d71008200cc79d94ef1d7d4486154866b000201746b8953d1d7e1d8479f94ef1e751c9e214842d2e623cca005cf371e7211b435a86b704f6122c15486f50de619bc338843d09c6109c79984c3080610140058726a237010c336867101825be288cc33d06463d02887cf0903ce3b1a87ccf0303ce3b02825c2ab0066110c0f395871ae118f62b584df0c79238e0a388e2a0371dfca998fddabae1fe2707ce0f119d3e363068ea5aa662454470810c96e716642ed8b730f662f62747c31d215538f671e8e8f20d20cac83f4e8f86820cb48cd4e3da112469419491dc9b47368c1988339063e44ba6d1cda320b20c6c83b4da386420ccc825468ba62659bc3454d9d8ef600cc162859d291649ba6cac503123521864308e769a4f177c7c64c9f8962126c64f4d1f895e34e25f2c5dd1f212abe3618d1e955b1bac3134a0d8b322832430c5a51d4904ce0658132889718e480d4449a1322ab484e44478892218422390f7088a445a21dce6b0ad23a0a219c44b087610ca556c5d9212d112e5f2844a90c31124223843d088243e226bc7bd0702551443082fa89ab135c26a4aa982b20212471c06111c5292e16b8a4a91c70e3405d88e2954f064c0dc4a4dac0e420a453c8532d79221e00c85630aca193431387ef155e1cd495f8aa9155a2a9c43b8895277e1b144298703142628543d3897f137619ec45388870fa61e5c56a890d149934661c395cc8a4b144c2924b9786f62e5a68ac0352a7d2b063818ac094bb010452e474382c61d0a511c7071445167e380859e97a31b1cbc94b8b8eb25de255fc671157d15be3b0856e94870c845214b8382d259ea593c6c72d752c562e68bd096231d7471e4b01808e5d5a311c6f10c452be61a995b295c70d64a6340d181a25a923e7c0d10f9d2b568a7801895a70ea496d87392a19022e352808a95a356e4b654acfa3fa3652566d68b24f52b2eaf7942e95931b14a0f4ac58e0e4eca560c6c5260d1bee36486fa957f1adc8f24abb81d6349a279c70309e52a7e05494a095174c9cb224a858a4255da2b7c0410add29c64588d150c2d29be021940a94cf22749f74a6583ce021a4ecc7bb017a25e49a9930913b20bf427c87de94bb1d845c18244949701a47474a458c721f721dbc3b72a29290e1b680bf2add29068a582b9223528fe08f9736947b28f451f928705920b1c7ee4a3f947a3f5c8bb82cb230928f651e8a3f05620acc8034a3f947a3fc415c91d0947b0abc15b82b51ff128b651e8a2d2eaa0abc15b913a947b28f4bd682bb058645f251ed11b22320b248904a2d854e0ab45c54a2b8dfa1adc115402784a2004c01380cb253d28a613982710e62004c18a422dae6e0c3c102822c944718d4b1549ff8dae02840f8474382c20554842473d854e053c1ed893125ce2444937871f2eb119161d895208bc3079425b457587ba4c64140456199e633bc4298cf089fb5bbc387936d2b5d089e1f3970e836f06fc01581cd13fd006651e8019046e08d42d18a2a803300642ba8a29148a08fc56440198bc2247400c40f389424daa010c8531a31006600c8a3d145200845248abb2c2612849b1402194522b3c00cca3d1452290c2f084fd14ca1ac45118227003220c438e92bf0c89006654a8a230ac20064013873d00421d0c38692bf036e1a346ce86650cbe20ac61295c9015e03c415084d706ca03ca3a1ca43145a299c11f936b14b919163a3873510d62a545218561003200a42b1871b037228b43a186450b6e4e5c4098a41246a443c91192290cf2176458447438e8e1cd43a14a238ac21d1c2b18735152a209440f92bf0b6e1d0e435823f1495089e51e86b10ac21d1c2b187352442089c418882d257e489c2db922d10d6165c51f9232844f13f43a1873d14d614f4113880b23a643845389231029e0dec3328a2294d729ac2a8855b23d129ae8e985532435290e259849b148529962f08a29147a59f436086cd14ca49f45248af315762bac57b850d1b45299651e85e12cfa1b3436986c1145213f4af5927d0a1a29945358abf14862b14259939294d71434516849b2726299e11f8a5294cb1c4c52e8b2715822ab47218b01166a19a40e187f50b0e1aa450a9788945317840e58a290daa2b8a514c5e10aea28f456481cb0daa583c27e87470e7a2b644408a9515aa4d045668ad114ca1c7431886650cbe28a45658ad32399299668e850d0a065d82348c8790386269a346c68b08b21a320dbc561003200a40db96830d21298e3fa851f116d28b65168af694831fd454f823f148128fe5458af88bc32a0453785e1268208fc51f4a6190ee4c744f145e1947a29bc2ba8a6b003200a4013802114ea140c2f0849b0962129c5338a6114ca5a645428a63161b147cbb045e194de) (ReplayFast.packedGroup 6 0x7dc0de44eb9e7e01e40058f130d661aac9698f3b0b7a166c69a43f388563cd21edc00b1e2619ac33886b70d5610ac6be8b9f04c64fc40de8c4103ce3c020fac00b1e2619bc33883db1d7e07d41a98ed71e6e13ac16883f304c23c6c79a8727084a2afc799842b08d205545cf472787b63afc0058f1309d60b4478d805d05be3cfc0fa8261054a0d4c76b802f06aa3d0437a86f30cde19ac33884e502aa108c23293a5121e24544bd88d52e82021479d8595261d13ae0058f1303ea0d547a08f371e6a1c9c7a288a509d6155c6ab44eb80163c4c79a83db1d7e0934275472780163c4c0fa83531dae3cdcb3785ef84323c020fac00b1e2607d4a308f010bde593468a45ef87b63afc0058f1303ea51847808031054a0b4416f8f1b1e6a3cfc02e877d0bde3cec2cd8a65119e4b04142846508d24a9c79945ef80ba002c78994611e0200c4335930f25c61654214845514ca383c79941f587b6002c789866b0d661aac7a281f50c0a0a9416882df1e363cd479f875111061c9c9f4930f0b7e17bc2f88f371e823b5c1a08aa88e4f3cfc3be8ebf00ba002c78986b30d563cec2de80350b361e8c4e289cd258223541428087092611a470284531e6518160058f1300a23d1475f86b30d564bc413a8f3b1e6a1da479f85bd11060b3439341f59e6a0f6c75f8f010062002c789866b0d6e1aac0f381f50c0a0a9416882df1e363cfc02e877d0ea2220c5e18f3b261e1654445460587b63afc0f3800b1e26093433592f11e7619e460c84eb856a0b3478d8f3f0ed21e243b143db80163c4c1ed824d1a710f6e79a800b1e260b7437a86f307b659bc7a286051626096cac5876f08a63cfc79b8f4109ca220c4528e61153213ac743460580163c4c16e83db2cde3d1479a8047049a1bd4378866d0cd619c4374835306aa034c79b8f410056110445280690c0a3c6c7a08ed71e6a002c78986f10d6a1adc3748f3b0c0e177c706845309123ccc2348e3a87b7002c7898f0107b60d4c68aced704323cda1edcf011e6a002c789804705ba19ac589958b25e21dcc79f8f3b1e8a19e44418d6d056e3c6cb0083da8c0b4fa498785af0c0929163be97589347085479b4823809259c23f9c755055a1df43d047639046205cad144d986ea268a25bc78309b1002e0058f3488cf19ac82543db8cda19c4127806900561bd43789387015a05bc069402d8b363452005c25500163c6c127802d1e6e119c7988555065e0aec3f98789148a241c4818953125e3cf41ed8367096e3bac1bd8f4309b20d7401b44d98cde19b43b18d82896f1e2479b8f310aaa136496d846505b612dc0f48ebe9e7b3cc41278f391dd605840ad8ebf22363b5a79cc13f028a052c0a98ed71d7e3cf4021806905b6560a522c4671e620aec79b832f005a095c12c8a450eb63d023f9c4671e620aec79b832f0aaa00b40058f1b049e095479f875504b2240c49787f306ba02dc1f282ef029e3bac69cd11b1a591fce2338f31057600b479b832f1e7e1d5412c8903125e15540058f1b049e1fcc75f8d2d22363bac0a783e49a5b3cdc10b8ed6948b19ac02080391e76201476b47f39e7e119c79882bb1e6e0cbc12a866b00f20bbc05b8d3906b6166c4028f3a88cf119c40d8f4288cf1acc37887ef1e7245f42338ebf05822912233c7f31a5a119c0058f1b00d2556c3c48f3f05863cdc12a8d6b1062209c79e91190c1a02dc77583f7291e0d8a696c00b1e360b6479f82a505ae29163bd8a448fe71fbc37886b31e72119c79b800b1e3620b479f82c30ef61fcc8bb82d70aae34b28bbc2c3148b1d5401691768fe720b479f877b05861d54016800b1e361fd43f98a4505ae45de75f80332a7a242c4db87a10b3a45da522c2c30eaa3cdc0168831104e3cf488c8f41016e09641fb890b16ea276c4db8a450f413ce6418862688cf3cdc0058f1b07363ce42a586f50de6138c35b839d04623bac337867108ce109c144821f19420b0c8bec82d1e7d119e79c854b0d6a1adc79984870986119c70f517790623cf28a7c883151d412e2ca859b0b3a3cecb788f3c9a7300cc01682bb04ae242446a800b1e3654e439e8f43076e3baa39ec05b02960212393c59b1abd178679f8f45110634e20f0c04b2c39002e005802d887a3cda005c2a90cd600b448488d500161d843ad875f0eaa3cec7a08f451e7e2014a778ed71d7e00e402e8155010a020c2ca81e70d123c02005c02d1212235415487271e7601048258ed70bc211a479982530016446c75f805d229e07840f48163010e3cf42cd882f1e7d0786016890911aa1c9c79d804120963b5c2f084691e66094c005911b1d7e01748a781611e61002e154802d0e4e3cec0208eeb20823d0c00585e108ca3cdc2ab81e11e620cbc1b9873c83c31adc1d181e0a29f0aa4a9745e19e6e412c76b802d120e254c154866b0ce2155c2f084b71e020774b8b504b842e3cda2f0c5570bc135c6022961c9553229454c4727921223543938ed71ae2242c4db82a90cd62aa48258ebf29de16bc79f93f90efa3d14890c8830f3d412e01c82a900ba5e326b8c04900a63afc780805d02aa412a554c7271dae00e41548f3d155201240298ebf1e0201740ac904a95533cf476b890b136e242446a86f10cd61ba45548f3f0efa1e842ca93f50af92aa633594ef2efa3afc2ca805d15511c9e48589b71212)))) (q (q (ReplayFast.packedGroup 6 0x1c7c39087f8a27b296418e9138a25f46d418d91d8a24b158c2b2862700312fde5fb92bd224a0c7419b912ea24b44f41959124a57b2fdca33833d2c294aee95d92bd20fa0cdc84e52bd86820cd48e952bba396424c19c9210a54f104499b5231818a48c2943c0c5062949ee3139277a872201c3e78628955f1c045574c5f98be3172920c76120813eee2b18fbb003120064038019100148d6012959aa0ef1c4cb444e8fa8c63a3c857831f23793a3e19a831d20f538f671e923520ee0c7c7475077a46a46e419a9076a46b0cdc19c832120d948ce011801501ed48c602180f6a1ff0dcc8ba4fe5883612327ddc6510c51368e331933e91e7069499688f32dcd07969ac929e83c7368c0f181e51fc9368e7dd81e921fd0c966d18324819f0c3cb9b80cf045141a644d82f30a565a14a11504d808e0b4c1384325864a413419f92baa09b41341939068a4531e143da5223804600540775209802652f2900c7731b2547f60238270a3cb0f1c0b2814b206d474639793aea34b1c3cb6651a18532556a8c2c52b1b41444e01194da888b0144b34873304ed0d5e9049153230a1114221924106ae444a8c2d20922a610b4900514ba2960b04163913aa297474415e914aa2fb041c96a49b38eae26ca8a2c49526e5007e00f94eca1131b5c9ce42218c4e18a43f780fb044222e2309d7750c252a9e36a935a8a5320c41b24525839607c2192cda3227a469419290888a4706ec553845c84170c4c3e7831104161bf2289c5130a4a14a4291852f19bd14a62948cd4982712646099144a2ef49dc1755145895e125c62a5121894644661e6855c952f40ac54b927487630ec4032861d02e23e52825c4552c7d3f6e3ac803b0ad53e5606581368933126460b8c131835126624c8d3d0942355224cc4991826350a7a2c817103a16fa1b5c08306d655127a1c429037d3d063aa82c524dd0bee3de838105f53cfe15c83811e753cf635f86e902e61c7279dc02f2d0d17e62fc94b29e731054423499d8e224e6a07ec06d01f91b8e37186e5133a179279bc6f70dda36666cc871c9e6b21a47ed4f338c9e58e2798c6cd294d3c6e127825107793c4ea058011291d25564aa8fd8833b06940ce8c6e9e03548c11e8eeb846a301276bd6252ccd3afe0e585712731388e00e801503e659e40f74e0f846a2f526c6c23319e5362e00a80b09b0b01843be837325e525564aa918c9b072acc0f84d7d8e960a54b24478d8f1a164a693c23f18152556162911c8fbb190c2e393cd27351d6e4aa8d271f29097e3ad825f0fb935c61d697369adb0ea4b9b4d6b8d6a1adc2434d3f9f020864787428186ea0a0269cc1451a6b0dec1ef4ca39a7e35ac2998ca290db01844364d2d828a53ea68ac3391f012f965f28f9898833c3c7cf86791f212f967cf88831ee118161ba8604978722947cd466d84a219bc33687c50ede1d2a55fd60116012aa61598a449283236c4a04a65855e0b24795437186e245124d1c14529f925562ed8be4919b086478348c98ef61d4416491208bc3085c2f0476385a6556a302c2af08d20a063bf82808bdf0abc23482808bc3084c784457585920f72275c2191e050e264528ec683eb0dbca9d41bd876a121a005cd2d0712002c78981bd0bde3cd41308f3703ea3cc42aa845906b23d147a088a50bc10e262ba83891e6e13d40058f130bde34b4026866b0ce21adc35584eb03ee06e2275c57500163c4c0de85ef2b160b4c275457580163c4c0de85ef1e6a11646968f3703ea3cc457186051e820cdc2ba43898ec6002c78981bd0bde114c7998f350de61bd427286b50d6e0e2416a92bd1e36222e2348e2287130a9479b81f51e62002c78981bd0bde3cd42aa84591e8a114c79988371a5a0134214866b0ce23cfc3a8888310be23344aa83888ec73cdc284800b1e2606f42f784591e8a1bcc37a845309ca19ac6c588531b1917be4d18f008bc307d4798800b1e26093433686711aae0b2415782c71e7e3c6c75f8069223658347758f3917a915d60fa8f3100163c4cac580b705923cfa275cf3f1e363cd40058f130d6a1adc22c84531e8a3ccc244888308d23612233d2c109b1109626c8375056223221edc2af08d234f20dec00b1e2619ac33886b70d5606f43b1866b0ce2011c0df41bd9e6e19c433786f30dea0f6c272842308ca138c23c8f1b037a17bc76b41bd83ea3cc479a8555055e002c789824d28ae3d0419b81bd0ffa446c79f8eeb0efa0dcc2ba41bd80163c4c02681f51e623cd42aa866b0ce23afc1f981bd1e02079c21f8c4287e71adc35581f687b719bc338842507b60fcc76b81f500163c4c35a86b70912222c75f804705a65daa1f9cf331e6e002c78986b50d6e01342f08f35091210ac1f982d52ec90fce0fa8f310aaa119a1edc66f0ce210947998f3707e619bc33884251e66299476b8f350bc23afc0058f13009a07d479882c707b65d9427543db9e6e07d479885550bc23afc0058f1328ae3d0419b846705aa3c6c234816107b5119e75f800b1e263cfc2338df70cd61acc35585bd0b7e17c49f445e183ea3cc479b800b1e26515c7a08337009a09343fe911b1e7e3bac1f98f350aaa0b242f082d31e361df41b984690ae917860fa8f311e7e0b240058f132c7e1782532c88b1d7e3cdc6b885ee911701e479b800b1e2617bc33586710d6e1aac3b1c0510e4f) (q (ReplayFast.packedGroup 6 0x30ce28f851b186519fea28867e987321244c24c2b8b0e18cc99d93889833090460c425f8082097a276c4ed0a06398260cc23716c913fe27f850315312de65dc849716f1301e39787af2ed92dde5bb83d107b234c25bbcb9b079a2de22c1c1af0b052c265e2851117352c1e1208b4c95fb1c3c574c64327352b96189801304e92a6e86c8feb2335294e021903f01e12946083961e8bd317a42f986fc93730d749d7836093674a7454d49b1847e10024d0c4fb2739246e377822891db05ec30148ad847e09045a7447f89da140c5e3440189da140c632437f88e604b401542f586fe0bd423f8c0686ff0bd4647837f05ea100423f8c93192222b448e8c52915b21dc281870b1872147c48d8855188a21cc50d8975112a119424d855d04820f1c63f83cd079213bc45a8c191856172c1308c87276231dc3d986df8152503494e82e886ff0bd464782f508020dfa23fc23f05e90dfe11f8c91047e31842768c93113607fc61c851f2baa284c69184cd12fe286443b870b21b61f4c1788c6109da30e464981ff20d230ac44d851f0e2a090427786650b960fdc64385f7116a28c42e293b101f60db41bf89ad18ee578c78e847508fe150a2fbc3f701d62c7c9b692d885eb31bc58484011d0231bc17a85f72f491a563fa863508ed17de7428e811d064f046fe8895040e21dc3658dd10b96247473c8e391c5a1fd45098a150a62070c250897f129627d450797511aa61e5c13d83f90bee22d4bdb946b1cce26840548afc8bef4db454a8e670d62161c11493dd01f61b7a17acc6f1d0a392c44d8dd1211207fc43b8e8322be1c2c5bb93c11af200dc5098a151a4625fc4a584cd292222b4178884b10a21f4c17a81d72f4a172c1fb8e7908ea399c9d888b5163e03ac96c4475a55e4db437788b5045203ec51842f59ba2392c17a8dfd006e42247428ae915ca150c71681c309425cb49ab97511aa61df41b483f504c2270c89a890b04b1100623a8401180e08fc20044758802323c20094bd08e911deaf893be88eb100423a97a114bd11d672f823f14a2294c6498c9118c2314c38a851b0e162254a7281ff0936284c50a8a1914360904691897f129625d427784cd21b6157433285cb023e0fc41908c87030a4e640c18c2b01d6038445a8d870b8a08a44d682030d421a5404d9751141e0acc60c44019d0231bca59935d1c5a2c1c25081c31d0a21dc38a8e4b12b24d440fc943b11364d5c5098a1511da252c23a847708021df44bf8d230ea2392c0ff84a103861b2c5748ae506ce3a0c8af870b115a13343dd89c31362242c48b8937124a4d4c4e081eb047a26e427785cb023e0fc473c85f7136627741f085c51dda26a22fbc70b115a51ac19088b50bee44cc9b6930f23ad4d769ae8c6e8c2f041c30b428b84c24fcc052828b2de606a4a6254c789de5e846844e5f89da397aa62d60d2ded397e2818e5ea97b4e5c52f54b3a95e33ba603c237180d323e11f8c8ea95f08cc63745cd8b9a1f42a53c87d090d192e36b80a70c955286a57835ca93b127c50746a78d4e0612a45c6512c752b2e1308acaa1df18d4877548180225c02003c639000d28c638a85c50fea53dc5098a31142d51fe28490aaa8cf0d2407a54638dee1be4270542fa4220ccc8a3541f88be0d840cc9722a8271fbc9df535daf425e92117d48526b208ba9a8c5270a1e3a1296cd30f06bd457e27c84ed1d054226288852b1d093a8632e935e9d3f14e4104840b25b13a661338e7081db1f840764e71813e0b926e0c51b0a3e3702317c62f0031395e9878aba9c733a0c7408dd11cf23a14704c7f5277d3776071935099fb04c400c4c7f87920f341e88c2b183213bc1308aba961308cc6774b07a72e5e9245ace711d3e3a847048cfd16122c1c11f8c7f048222d42778b851bb91b7e36f97469c1308dc7384da9814e42226b1c5a309dd22d645a823719f922d645a8a5e94e31fd453848b5916a1fbc3fa915f1d3122d65848b07047e31fc36a88b5078e358c6ee811f2ef64d726b1c6d5079a358c6b9c0a526b522d6281823f18fe2254a0988b5143635cc44a9413116a284c4bf8d230daa2c24583941f1b52395c120891d09de38e4995848f1c1136a636a8b09160e1c7437f8da9048228cc277843126563822a0fc6d516122c1cbbd8a5ea827143428a88631cad4fe61d992daa79b1a349e65057a7f2504c8ac834120ad504e19e833f21514fe6861916d0676494a7ebc2ad1fad4fc606884d4a7df11fc24086e08d1b4c4c34653dba9524f6a9e6d4a90d1658fcb4b53a58e6e1d2454b45258daa149296fc70f25bd4e769d2939c816f076c1ad80b6a787200cb8853b3945a28f40239652a75f0134bb253a58a0613b46f9539d9be213e47005101a086445419691009837306c68f5399830a010c0c153939f760fe404d8184a70f17742244c1b951612942518c1aa2bf0484328862b25361be4ba4513f951637aa68fca8b188e347c6ff513da46652e2897c6ef09c90cc6897913d065e0cc4857513da9ba4782897d15f227e0cd482e4a5994b244f4191912ea27b44f48ab53638e665762522c2b306e64cc452253378022006c07b532780ba1df4a3f531d9fe60c8c7f153198d5a1abc3ca5307a3760dec8694fbb8aca3eea8cfd1d721060ca48cf52f385aa1e24b9052d590020ef2963d78b12594af647089348e3f) (ReplayFast.packedGroup 6 0x8ba48dca871831230e07d87d488eb022c46182f50daa11d454a8e9c88eb022c4618eb10e160bd40e78de1046e342448e8e5d03fe144444b824109de172c7548eb308ea0eec74848c3952609044618a871735230e38686cd0e3a08dc120891b123a2a1c32f864d17ce2f145848bfd17ba230c5f7491b8cca2d92465c8950775185e0e7853f045d17363fa861686131ffc18485cc8fab17143ea48b3839635d46c147478e6a1d1c78e462f839650022b2c5630aca18ba34fc69f1165230e44d83ba90e70f34652485b97b64d1496f484f9002267a3eac633277111460cc84508d2f0eac40546158b264ab22fbc70b160513b63fa8a50818f4a8c06343bb8fea3004a7b420d849e09441dd41fd9bea4c5c70e41a1847e2c1a045ca9f048208dc0458429034207f436a820d1b8e311454a8eaf1bca39847518bfb0b9607fc44d8c771d5908360fe81a10116090454f820d08c22fec72f8bc4841b06840458237153e42248af41fd8342022c11f8a9f18c614546228c948343022c1208a9f034208340fe8c4517f6022c54f81a1041a07f462281a5085208dc75794f90b963a8c6f28ead0fea5e449bd8e94841b068404584fb085208dc1208a9f0ce65e545b283f110de5e0c6878c450aa647820d0c08b046e090411f926703423252045c237048208fc54f808b175a2ae455b8ccd188e53e45c285cb0daa083470844cb83fe226c63b420d9b721fd470581cb03e60664bc8937b1c09022e045823704822a7c276820d0daa132c6e385f716ca3fac6878cc319c6151ca7c866519fe2b2c4658a8f196a0f341fb91d48bef2a7c2658dc7041a1b54120870503962a542fb8a35146e2fec5cd8bc517ce22540ff861511e206bc0d48c7717de19341bf867d92361c7230ac6d5152a2f9c5cd85432e964d8407d86ef14621c743268bee8bef1b5454a81cb0b96199400c871d0dde4d84114854301f6500c9bd932b00f22bec5858b190b431b0c31985a08997083436a84ed046e090454f87150e0a19a42fb8b6521123fac6878ce329f2199444a8cff0e3a1ba4375948b1a0a171483b89ad142625744ac88730996336443a83fd039e500c35f851919364f622fbc20d0daa090454f87150e0a19a454a8461146a28dc5fd8bc517ce2e2444a81ff1772539450989a920ee170c5f781312d55118636a90fb0cca5782106c4ed046e090411f8a9f0e0a19cc5a68c0918c632542e581ff11361454644820d187653dc5098d2312fe41dc5a584cd21b6320461682f10fa617da106c241047e2d343828a9f09da08dc60485cb191219946318515113607fc64a87150cd2047cbd083f103064e6462a80d5160653944248a13118e348c4bf89a920ee086c26590db0b8632040cc83fd0fa61c3c27e85ff0eea1182045c2370482022c1068b2d17f5083654f929d03fa082436a82370482140c44a820d14f229dc5b28cc329f2199467f8acb0e3a2a3c37486ed0dde0f3430a96af196a0fdc4af8e9f23a9185644a8a0313da27944398cd910ea102c0e78d30841b2a7c44a850303fa082436a82410e0a24745db81cb2cfa03ec54a8391146a2e6c5f38bb910f653945098a1714361e9c4bf899512ea436c1068bef06fe5bcc5bb8b790ab9083638287f50b8a28c430a9747041a176434b867c87231b543328e970dda1c720fec50d10c644d2045d29d098208dc120823f153e1c5438286730cd22d346048c3b14aa295c64a85cb123a081c28f8503112a322462a945b0fea53dc5818a13142a285c50d885b109e25fc4a58995125625d486d8391185a0fdc3548c812762171483b87d518f208340fe808b0aba440c9f58c128117156c1e6808b151e230c30c46a9963e4db472b43918b9632241e496af0aba3204812936d0d621b0463c82290b0e03ec1c886a8a53b08dc120823f153e1c1493386d504125e5453c8a7716ca343c8128503112a33fc33283f10e3a1bb437784e719b25394509897f2d5e436c98887d32e6627ec0708ab30309499e5a693971811457e6228d0e83432a7c44a81a1188a147c61d4eb793da21ca6e3c51f0a2a371a757cccd1a1e44d46224e9f860e152455994029d2f08245db8207023256945974b2d8412343c5968bb71c3704645974d11a7e606a41f880a52de65dcca2e8185192f0064a494acb959602941fc96f32e0628040c24b2f839635d42e5801922bd2a7e11f8241046e325c5fe8d11165e172c75794f90daa19cc70d86651d6e21bc42e8a9e9663466c5014a9f90c2072c0f9937b166126ce05283f9153e51a43d989b2966319cc74b97a70ad218cc9334b2f8daa2cbc598932a89cf102c29c84e71d3d466e38993fea2bf2acc01581af0a4944d628f85211985422628a852119c53fae0fd81ff19c538961208b6693f7046ca49960d04d627ea65dc51f1975370e7f58e250a22370a7f5c5170a1e372278ec8010aca50ac00c4b918a3e146c5c8446f973a2eec5f8887b14c50e4623783909ddb1e94a3e80889cbf14546224e59983a0f4c54c4e3982422eda65dc51b2ac232ea6bbd65f29c534c614c848899332e7c4ac8bb0992706644784c91847e32625a0c23f16811f7638787dc991f08dc5b346438c864e9a643c3e72cb12f6e0978e5885331afc14c8bda969f08fc5a74c7f840e14f4a204c77a9ee318683b8a1298a714fc6bb4c458a061c1442e95f72851))) (q (ReplayFast.packedGroup 6 0x230e43c88c2928b022c11f944b18b2319c461c49b1441216611f8c0c8d1f114405b808b05ea1b5412084ef0b462ca45958d0d26563862345c209165d114611b84510d1513ee65595ef19b91146120808b094e13ec21480b710ee12cc27782f529f2199436a88b50e3a1c2437686ef0d1e5774685898526e657d44f18cd70d92143428a8a09039e33dc6708945014e13840f883fd08a11a3e36a871d0dde53e445a88770396172c87d93610452143407d95f51d56378c2e287f514625d1c7498585269e029cb6f468b811602dc345842910de022c27d84a724291a2e42c88551d6912ce38281a52f0d0e4633587390e8a1d0444086bf00e2513cb6441b7a87e138a05bc391036e230c96889a1016e4afc12086cd0116199454a864d178e2ebc5f48bf128de2ffc0ff84a70e12171444d95d514263d9c4d44391932202de0db88c30482022c11b80b7094e0e4496892bf0d9a199454a865f0c9a2d5c5d08ba5133e2e9c2a88ba91762225c1dd8b8e8723022c05b84b30962129c12092bf0d9a1c343328a95105620c432f8b3d16724f6c3468c24816f02dc1c8808b046e4afc120870d0cca1a3a05bc1b707224b4495f88c304821b340458665152a197c4cf8a6f016e1b245d28bd917c21454afa40b787221c3495f865f036e073c0d886cd152a4eb40d592d1274a267c32688311056209433288c32682140c38582410cd6022c50e80b703ee572404993ef00560b9c102931304520304ae540b78d9a1c343458a55019e03d419280b716fe261c5c64a1d97d621dc50e4a6f97422f245c98bc10a3e57d21c8ca87257e06dc46182410d9a1c340458a95105620c432f864d1682225c1c8868d047e2d445a48b47168a145436483bb141e2cec3cd8d911671295e0278db094431c0c5104a27abba5e12512d1252931287e2b1935e890b121404547478e065baa2b1c5630e8d1116229844492b700cc7a048cb8bbe3f6a428c16914dd212e22a93aa8fe31c145e84799806a2e2a350c04f264919263248b1489fb196c27e46918e06308a2fbc6cb0d21083e319820e8a1f0e1caaf40c98df20322274c079223d11d631991cc836f4afc33281b7048208dc5b3823f12b62a4a0dbc70d0d9a232c9a081cb036211d4b7796cf1aea4eb40d981ab274a06da23ac8cb0396090404584e91a5611d2274c8c3048211fc38688cb039606c495f86310d9a022c54a865f0c9a4eb40cc81b30a1e2eec5e38bff175e07fc274450f8116143c5da8bbd1b122e7a287c08b0a1e2f845d28a1f17b1143e385808b28aa51bc3648a1d14ae07fc44b850f286e28945138ba9176232642c385c50bee4ec45078a13142a184442588510f361e644638d231352252c3f889c3296e1a842664a5797922e8450fc51b2be928765e09437174d232e12092bf0116232c24d84b3151d232e95f866504822d3c38588c3048211fc95f86310d9a022c54a865f0c9a51bc5a0945503fe225c11f8b3f143e28745a38b4516922d4428789e50b8a5edc36485870bee283c5098a150c22212c428879b0f32348c4bf89a912961fc44e184cd2c5e1a863508d6f2ea10e4611f83909187090404588c3123a232c9688a8714ae129c11b8b5694af230c48e8241191e230c465891d04824afc386808b046e1a3e347808b0cbe2d7c52b8b68952708dc59b48cb950e230c48e8241046e232a547c665167d230e4618a8f150e09046474a8f84824afc366808b1322218cbca8bb71c86143407d8a950cca197c3268be917fe2e745ef979d17e1264612092bf0cca2d3a461c8c31322256e045823704824afc386866516d2256c2fb868f909221543478b569323230c11b8241257e1994465c23f166d230e12092bf0e1a1b3404588c30396218cbca8bb70362143407d8a950cca197c32693ad28aa06cc4c88bb1174a2e9c5d488cb171d2646385808b10aa36542d28be117e61b243ea89911a2d230e12092bf1526199432f864d047e2d445a28b49167e2d1c44a94e52f6e285c59d899511864e5252ac70d0d9a0d941ae8577818a15da149c1cf05120a4c37080b127c921fe43f8a5494f34be42df43d197920f446e4484f90025c944274a77913a5bfa530c51f0a2a30d252bc6c914c1295635c887d278d185688396650c2929463068a35871a406a23ac49b094e2e7a1c8c08b167a2d445a284a71b1106869718b1a8117022c0d08eb10342022c52f83910116068417a86d508ea2c8459186650e3a1bbc11b8d09170a150c9b043918342022c52f81a1011628d470a82f5046e0e446844a358342022c23a8e3f146a397428783ff1466348c50994e51d6528d60d0808b14be022c23a81a11c7e140c51a88b505ea1b543328eb30e3a08dc28d94e5112a1bbc6848a1b21f638e44ba8de11d5244841dd8a8f13663a4251ad41b05e9068623a86cd0e1a090495f8a350cca2a540d08bb917ce2fec5fe868f0e12140c61c4a35a57e08dc12086cd08ea199454a865f0c9a06845dc8b65175a2f9c5fd8bef17fa2f740fc851b112a2f141dd8a34946f0c0464385fb044d28d6bca8b9a94631fd46008a62923710449b24475811611d448d8241046e531a48dc70d08ea246c0eb853f2f4209040d095df290a06c451a8a3726b1267e29f899f0032075c3869745257e521496881b10cbe4e949ac469f8d3e466a4cfc131100e1934a4b492b8362) (q (ReplayFast.packedGroup 6 0x6121e4c37f1c4a0906120808b016e07f41bf827d047e5e542308a5f2836072c36a8bc717d207fc44d95d5142641dc5f8813104521bbc326871c847f0dfc693837f04fa022c1e497a1272e047cb6289b1047e172c05b82f5011607f452d8c571916319428d81ff113657545098a1b20ee25d4641855d0cb640941e381830d6203ac07182291cb2080c9c943d1851a4b521e4c8ad06ff09f404581fd016e1c2c281837f0daa0f2423083d1039e57fc23f84b103e632940cc840088ff0f44aff81cf0daa22540458451016e12145398a7519963294332871d19361bb43778cf709ce1b243cd8b1719c10f46281870b01160f44242840111be327a1e8d4f90daa22540458451016e335c5398a75199622d433283f129ca34445098a15194a25fc4dd96af260a32cc67b80a72d664d0cb5f96e4879307f4281808b07920f4405b8a5e879302dc1e444018d8a214c33f43c9890a297a1bfc08b03fa02dc17a850309f509f6228851107921b5413e837f198a2aac6dd888726550dfe1e4827d29f21b54288808b03fa21dc22880b70cca1c741bf8d0b199e34043628acb195212c420081cf11e2326c0cc8cf908df1e6cb7d9452880314441e4827d0daa199438e837f29f211446678acb1952022c25886e903fa15246bb8cda86ff1bbc37681fd0a3e53e436a8451016e072c2e593610452006407d837f123a1004a01937b265601e457f8b0f163a168459244019c2e37cc70984cb1c190dfe07d85cb03fa114405b808b0a863a5c28f94f910ee37b470b8e131c1a126c36287f528b2171451887972e8e381c2c280a728e109f628885a50792144413e8e250daa07f438a80b70116247454a824109de2fa423f8bc70d8a1c1447881ff113657540cc8a13118e1e9c3969433043509f61e485111c4a1b5404581fd10ee114405b81cb2e9659f454a80fb04822ebc51c8bbb17d2126c200864d0e3a09f4377837f26c208242a1427d9776072c0d796f30a4a27fcab38b7b29e64ed4b05827d20c6084c87e44019776147c5f8846f0fea17145188a152e8e2f7c4a586a5252a27d45bd43c98a220f2411f8c3c8793145c28883c90c4a08fc200891d181518960fe851f0cca02dc17a87050cd2022c43b8715047e302c48e85cb18ca322c0ff889b2baa41a463b8a131532320c4d4870f0fd603acb7e43c98a2e022c05b82f50d8a14440fe8451079213fc11f83f710ee31246058c570b96126c64586a928b2320c3cb8a3118f61b4c95786e90c4a3074b2f93668c4b0fdc13086de879307f428f8517011602dc17a86c50a2221dc228823f1892302c62b85cb0936322ca2c8a630f2e286c4ba867b0aba30741e383c91532098436f8c7b14622aec64145a584822e7228bc8ad0a2307f428885170daa140c385808b08a202dc332871d0dde1694aff86250b964d8400c850d2ec235e450d89750d1619ec552932b1b6d1a2e2b895ff1a6e2a34ab48b2e8cf712c488c46258a06022c31284852ec212c428f8c9c8c4b3304652851f09620f344628d788b4b199436a871d0dde53e42d2854326c227dcbb08d791982335c6658a1b09362b2c4ba86248b4b1694bb0850d10c632ea2d2c66529f21b5444a8dc11af2284c50d897f12ea436c3e985a51982335c665849b15961896439855c8b4b199436a871d0dde1ba4a7c85cb176e15c42d28aa50d1636da2d2cdc10cf615741e381cb2cfa0f342d289b31b46520c5468d37041258322d2c67b039637042d286248cf712c424d8d731a8118962ae83c7079a20cc3cb8a0f0d9235cc6ae45a58c4a1afc3c58c271101145e28180b701160bd411f97610a3e2984619891d180514460fe8503016e022c288824109de5d8428f8515172514462888503016e022c48e824109de2c345aa45118a0602dc045824109de2e44bb044fb890a0f462a8976083fb08dc1e881fd0482114436a8bff1a262ccc59a932b1c390f4664881fd846e0f44281808b0d1e214c120870508a2144428b84fb039e1d1ca7c95ff03fa16944cf8caa8a2f145c33d846119ba230c673467b8a2e53e42d28853272e26446688a8310f2126c348820915824f8c3eb8569033232e467d86652a1e2b4228bcb69177a5154bca849b14422f22288c3d10d1e08fc1208b5110b24e5cbd0894487a3022c120868f0a2e0f4428886d50e8e07f433d8ce683fb022c36a868f08a2172c00c81fd14163f84649965483fb022c42996d303fa2b5c99547478daa2f2433dcc9312d5144628b868f047e022c42982410e0a1b143348b5110b230fc63385cb03fe225c3a38511191a280c505871312ae466c4d58fe1169616942e1867b18621c3c32d80eb1b350f46281808b10a61c143628451128a370c2a186d5130e21e424d898527c628841e8819919ce2b5c56c94851165261e5de8cdd1bde2b0cba594851c35261624d89848a2f1a3c12084fb011611443628853047e140c28b83c70e0a02dc4c386d5132221e424d869115824f8c3e9856703322a542d288fb16d21524332854c930f2d4461f8c5928960f241e6849b158230c460f856728d22c7c63e44fb8d1e022c429824108ca261c36a891d039e2da4a7c84fb0b4a267e25893a9193633ea4c3c91d10b1145e4c3899109365a2c4fe89750aba143428b8863198d26465de8cdd1bde2b0c5db82091c35261e61f8c590936145c4c2d2b32d15) (ReplayFast.packedGroup 6 0x3a2401b8e5103fe2bdc57a941b0c4a39dc6eb88f307fe06ac7424037976e24740e5831901163a242818e8b28361c340d892bf1cee280406e87d7104a42aa00fc01f046600da149c3f701d65b8a0e0cdff0b462e8a09bc08b18e2168c11a8b42806f007c01b808b1bfe168c11a8ba2806f022c01b8293010204dc0e08e8707db168c70741c18daa07ec38b808b0e1622540e084b128ca21bc2798f871406282c4d588f51fc208d454a8289034a4cb41f686808963022c543823517a62efc296851a83832254385808b006e07ec38b8235038251942798a03141623d47f0941b051219a40d2932d0d0226ac1f6c21b0bae39ca144cd631d0107060458a8717a621dc28d88550a1a14d42798b95140628241f589ed13764efc3f7963705122dc437d8c2f179504de0458c7318e21c2c44a88770a36215445581c10a1a14d45018a0b1412316c61b89ed1fc226ec1f593bf265a1fbc63796370512305cb6b81368527022c04082931c5e31c4299823509622f4a149c08b0b460a4c28d8533077708d45d942938116383a040c08b1d12168cabc407b80f62dc40408bca80f701f403d8d4c836f4a8c0db401f803e09f604581dd04fa0bd40dd946510de067c88b427d84fa022c1dd427d84fa022c54383ec84fb09f49e0808b150e0a4a259c87d08324e0a1ddca8707750fb611e8bd2877708f45d14293847a2f5213ec08b047a4afc3328bd6845f1fd431a81072be5007e00f818d811600da00fc18d003d06ae29f81cb1a3a06c430b418d831a0eec045822f180a337c6648cf319ea33c436a81cf07da146c505850d1fc24cb4677866b0e1a1c740d8865f150e2a54326965d052606acb39422f811608bc5798af1171231ca117c53f04fa14fc0eb808b18b629246218a4718e20fb45058fe1265a31bc38686cd045e4afca4a94a9104a14a21ddc18d0a72022c48e8cc919e633d4678889510ee21542798a03141628244f68fe1137622c499687ef19de0facb1b828919421bec6178ce883f331844ac418d877613ec259808b07fe13fc0c6850d0a2e37fc72681f91c5d06361f586d526c21bbc38e88191e36063227fc6d50396506c230866b0e1a4afc418864d104a197c52a93cd04ca2a5cb3286150a324d6a279c70b11810ffe36a81cb2cfa022c7018e8b15ea38cc7288e892d1a07fc1ff8503092a21544a4870d0a1a24aa259c08b09fd0eee1dd97950116332466a808b2f2a33cc67a887b0daa33c48a284b30d9233bc674870d11210eee0458c7318ea313443d8c4318e2451425986c918de04de6178c68803f007c2d285c3026e022c6f88e011c0636d40ff852b0e16506c6ff8df90a2235e44249465142649d4463819904362a1c06c8ba2826f022c09b8cdf197e33cc67a852b0a3633c209bc08b0cf6506c09b8e4f1d0e375473a889b0a56574c50987a7265a3a0c95f865f0c9a39ac1dd8e7c826f19ec09b88950116506c6e98e4d1ce614ac2798e810b824afa279d42909e61a6475b8a028b83197c3268e69077639ea09bc1cf0daa146ca0d850d2e8a4d8468e85c10dea1c7432f88310cca19344128137002201c403280c30d7e14941b2887d1dae184a33dc08b1bae3944744862581163a2c1f6941b1406282c73b933b1fc24cb474292bf0cbe2a1c3268e6d17ae39fc2e8c1070fa9170e0458c430b4a022c62d8c73186e31d4295851b18e11696045891d199224740458cbf19ea33c4045891d19e61c2c42a88c11406282c4f68fe11c124cb46768cef0723193495f401f8722007a28dc8550a21007e04584fb003e13fe66a8cdf19ea07e4664401f8a865d149b086d50dde1c740e5967d0cca193400f44fb8116316c6218c4d03f231d21c8c08b072213ec678439189fe146c431850d072212c6a7c808b150e12c21c8c8630a1a072c5db86d5040e022c54a839109633a247178e8706fe5194258451b89fe022c63844ff840e13fca0d8863176e072c2868517150e0e4228bc08b2c26481c28185111d0638042598e308a231c2c96445038116584c7018e331d0a12ce24a84b2872319ac95f83910cbe20c4412889d1dae295227dc08b19aa32fc6798cf509f633221c8c6d52cfa1c3495f81b10dfa193406683910ba113fe0458c73188630dc6268c7509f71c2c42a853109634ddc9f6449b84ca301a242c01902423eea237c88323b511463d8836487db1c2c96b43d387ee03acb7a43c9989e15a4628437f8e0a1c2445a428b8a7e09f6bc7818c848303ecba3423fa76a5e9c29241fd8936312a0c6d74519fa5da2045c237011502de12389168117022c0fe8877016e0dfc11f86d50482342c362818d19b6073c1e494f92bfe34044788c9b1952066467c84b108dd06361bf8241016e342c11f827d03fa1c5404583c929f234040c68ce503fe226caea8a130e5a41dc2e1948b1a0d063611f83c906fe09045408a7d08a2333c05b8d0b04fa022c0fe8209031a13fc4fd83e90cca11fa0c6cccf04122a0453e818d078e0a2c65480a52de6524c332818485170f1c1048a8114fa0f4c54c866513f611fa0c6cccf04121304a7c851b09361b145408a7d14fe29ec1b38877130a1574426885712de25c44a389ed13762794bc4888f11321dec4e18917128606344e08485195254cc14580a507da5bcc86b8a012ded121624d855d12e226ec9828cf907e2029c7f9447fadda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10346984b578e0e22d25aac6c510a619fe381867e96a7054c0af8fa096a305648184b4f939e12625a6cb3b17a92d2e6c68c7296931c7435d8aac968f1ac438e4b45846a33c25a0c23519dd2cfe11a8cf2967b08f463a4b3b847a31ca59cc703281d2cbe597862c966f08d46504b3597a639a431c8e72966708f46384b2f8c561ab49be4b2dab52374a595cced19ea1fd465f4327a4d2459419391c096531c0c28bc6c50a2d2c962ce954b12b51ec646a87b0819b0e7409c97a3019a189a58aca4916292c8e3b783590fd92b963e2834f0ede2b9258cc08b16e129ee58c815d14f52c860b4977e963b011c0c34b19a14e05548064b15a49640342cd9242961f41848548fab005a4292586cb0f161a2c5258bc06b0b6d2c3e5879034962b43640a391d8961f41fc0a990a6961b057c0a290e69617031468d44938926020a4d9d043214a19e4857492f925e3fcc83f815923b122b64d988ad22f12c2687a87f8907b20f4b124a9b869a565a461c8c31535237e46f91db23960b347f948b1916244cc7f982c523b52c1e16a85b3008e589a439c91d10e52c0e3c7975d284d2b2e565921095ff011c03489752db202c257dc2cd24212bc6161921095b343d42874ad780224b72568c37526621362565c1e722292b0e062834d25d523166d788c502924362560d1b5299e429a55cc16324992ade0458b94955705e41d2861d1e252a960a59500953f02cc502c0671409267e4cf97a89533011cb1f4a9385660abc9074a8f91c64372077c31901dd2a365ea807f1cd52a0e3778b52936722b44d99132929301744a44a81856a484253fd06121260ad47d54a7d84e609c4398944894f7058c7d54a75833a310a539c6ef27f50a263eb828894df3c947b484691eb1298e8878f6894c305d4021962694bf0aa49084a5d96de01f46084a5ba3564844193914693d727acbd5917e93d7296c15589eb228d296e7e582a92001293e0378f9494932924922859d201529262cb8599201d283e507925294733f2c80883271fcd10be2169143085e43da216c42d088644224fac9f5249927f64fe91591f960b348a349fd93fa0b04161900e89532a2c60d84a918e127f690782c5200125564fe8954946343ac81a833f2199288619f90a2943b0a6c14e801b2b39283e8ac8327236d27f64fe82ad05723f2a4fed159201e0aac8c649fba49a455c19f90a693eb46d4193915693cb1b349e649e38b12329a4e0c77d0f3d26ce1558ff2933b006c00980b293234c4c4ce930e925f2644497484580860b9237dc24d0df51636450858d2cd6211422f8d92936326ac0c1431186320c424d5c34d29ad08c66c38230934b1e2c405499f933e434c1b490d0933f0db487f499182ca055c85349878f061da43da49858c8a1f2c886930a8d2f1f2c3c7869692eb011cacf497183b212224b7c5df18d52526017808490e7032c43949478bc23b7a4a2c0cb075a03f2497cfab02be0012495c7b914a104d6488889880db01b409a48f79f123ddc33c8f0891eb4c246b448f389b20dd498d48df91be403c163920e91bf0b2c1649000918b05846d548c3a60e0dbc1b690ec91670ccc92948b191623f2c165915891630afc15e900e915b360415e82a71fb122ae0b3924c91330dd4a964891920624bc0a783de911f1dec3bf918c910f16542bf46a58b361a92439c3a92db521663bf8fdd2a891f3612892a30f99215e0a583de90ab0914923484d8066542c48488d500ba1ec60b1952e8e8f0e643e5872c821b016c0a6810c8e5b0d24a0b471785c61e241c9955a850727144e392c112f60a0c000856a85b70b6cbc046fb8ee6200230ac0650c291b9603482db0d311b7e1ac817701e916b62d693128d4b00d43a9873d0d3751f4a9b4699808605dcac146918bb22972347c3690efa1e844db8d6e8d17052c69a46819a0658d233dc76f06aa2c4a312c2ad0c2f5e2c48082448c2b05c405846138eda4f822ebc7532a6d170e0219650820b2d0c634807f182d040e2e18105020604245e745c396ba33b40838cbe8b831f14886828f062d169628a8b5a8a5314b42908e4e8a37443499945198e9e321228bc877112a293a281ce4d0b46337a27fc08b0e121c2c73a44fb9d0e168c67944f38b463012258d57d19d51216650849f19a9086e3829655134a24e447b8a0904361b94a0743bb81160eec66a44019c9639344298e4e87ff22bc366870d2cb509f68499147067e484200fc27d003d0a2606e90aa838308cc67841b1a3fa09c40d5c05103dd0206399869a806f14c49f6401f803e020401b41a5a2b610b49014137832652e2040c319011604dc0d2813f0b4653e40e08e871ce6020406e946510de0a24857913d28ed069604581a50356519443781b08357020409b41a5a83604da01bc037003e06940d541a1811606820d2c0810daa022ca32886f152a0dfc0d886650e3a1bbc1ff8cc919e233cc67781a508010ffe18c808b28ca21bc0d886d5090a4d8428683ff215e48d4919913d11650ffe04580dd042639d445a97051ce506c618c808b01ea42bc0d0c0d701ba2f32040c31903424afc36a8a87152a209441880808357022c602808b188631c418c8c730e16225428d8855115614345058fe1265a31bc38686cd290a4afc79888310cb22094bda8a87010303d490240378102022c701801f011631d40458cf50116) (ReplayFast.packedGroup 6 0x4bfa652c0192561327e00c92a2993b00649504c9980324a923a5c0190e9500ae00c802a992f07a49084879833e21e2619c7031865325643b8848992714242884c91863a58c2645d1f91916474a558cab122da0c8c8e34ab1867a0cac89649fb956227ea647d24b068242ea558cab1067a0d0482a41f7839207da476c17511d922ce64791591166476a647cc8f065e0cf48fc4c8fa2da0cdc89d4c3d863a3f125cfc019173d306e1d3829e97ef142400f4b638d761ac49c74491892212ac717498386c6260c0c68b6306252fd619e8341209d2e0654287d715ef022c67545158a2a5c2c67a4a8b9516306c6aa4a2b9e9a4e047814223a90e28ac111927c95e70d4c9784aef86a60b44ac94ab1a2d60cec85e4749a34641d419a91b68dbb1b745c0442f9562094c1268749086510b6216842e8bcf094412685e703b606321aec35d17ee0632575c87b18792b7e376948895bb0064128942c95ab022c6da4735a9aa367c5fa827480331cd41c880188e6b022c579873515aa2b7a39ac0190c9a44943f7873515de2bac57b8add191b4efc65688a68e6b006432691250ba61cd4409890c9917220c8fd4c89991215642ad9210991347742ab91d2990f165c80b4abd9c7a0d861b0818c86af10b41ab45c99c9639142b48e4686c70d8c55e818c8a3f172499085fe8a3b147465e8dc90a42371228ec51f0a3a558a28fcce70a3e337a600c53318012dfe2968b7f2669320e765840b0756120a640cebf044a4dc263ec337064246dc8de88832355270615b89c098f7022c7264ab181162ac2544c08b151131e60458ca089e3022c00f8d3309e23512633cc67028a054c84c4c67a1be057c81944e989d245a49a48fcc98cb0ae48244c618f363eca62ccc59205e0d048674c59867a0cec81d41e383c63f041958d7a98af032c3e78fff0df93156a1791ca89a348142688bf692e31aec2db4029802a00a40c989709897048c64b4c4983f65c225adc67103a62d6a216c439085a10fc21590f2988f52a4a4a8364988b5e3c6be4c3f895648ba61ec531045d30ee6c7979a9873460c91282b92009146e28d8316986b10cc7dc84469867214cb2341b7a5464d1401584e1083a06da049c0932f6130c6231819308b92d7e3858b5e8a6f14dca3c4c2f8d5a5b82616c87710a65c1c6bc4c2b804a005c12682510bce03c43f5835c80431b140104c2790ee50f2612c6d32bf5308e43b9314853b0a7414d873b003a108a60fc877112a214cb0b9430929b5cb4298894d27d91a5e283801e88ef1fd423b44bf90321a5c25f9540983b17fca21860092835d6c4a0840698330ce48ec423986ca0d841368238982300746c54c0d84222ce2600c8531801302e0d781ef1813011c022846298035c1410a8510861322f41848c0081eb0c6407a44ed89da4c8c5fe4c0784a64d1a601d4a106c93006132874a97ff13c47274bfd90f614c4b6a4bfb8116316c27c8c7297e7022c72684f917752fc60458e8309f2392a5f7c08b1c8a13e47354bed811639d427c8e4697d7022c70f84f91c612e7610a970488a34c4c2284b73809a2fda5b1c3f1240913d6045850909ea393a207c40f294d200640696a110012d7e44b95d31426231c691897f099916962d28b5e890b327c2424ae98e1e2ba2479c2b111e512a615284a89607226c5b144af83ae4c3224ec4af09392796b63969c913f5d4c5ce443d8e1a2792216c43d08591a9616586a48dbf17d436f4309913e0c22530c3ab1605293e16b8a6092eb0ea4527484f85a625d22e1c1690b85184e2fd8612841b08344274acf82b22dca2b2c565159d1b8e15c93268dbb1b7437149d9865a2762276c53109d91aa6b7786a88d2b041c34a4be9854a4eca2b1c5631d412f9e15c8f3a97c30acc6c24a33826200649ac48c1913e35fa424c1ff09ea41a2266c89503fe13e451988c121b613341fe88490fa60bc4a0f4bdf83962fb25eec08b19e92f6e40088328ff70fdc07387fa971f073c0d4840d2715145628a8b8e8ff7198c3fd4bd981163a2a5e8d0771d012f2688291ef0cf247ea5e3c251285a4a824c4d41d262d21e643c84a128791c0611a8bca829315a436180d90e02511c0a48c2b13112f160458f00977b1b0c3804a758ce6022c0cf8a7493ab284c4ea4bbb81163a1a5dcc08b1cf92a160458cf293ef27dc5424bb5847a2f2a5abc70316ad289eafe953112e108ee894823b144d2ba6574880d0c852026404949e87db0fb47434bb18d7649f2110c58504412dde4298b7692d72e844b5447f87d2524c23f4baf811633ba5d6c08b177d2ea60458b5c974f022c6744ba581162f2a5d0c19911f50ffe36a870d03663cd41ff4a2f8e2a28ba5cfcddd0c052e76b4e8dea893b07744e7849d1c5d2e6e6aa85a319412e4e62d8959189913ce2798c7097232e44b8c9140972305840a7815b1f412e3e296852b197d2e3606583a92a212e165c2815b02c23eb25c5cca12a9235125c2d08102aa3fd25bccb7902b605847d44b7f91365a12542ca852a8638ca294c5291d152da65eb8b5f96be2d72294c52919e52a165428b6896f7316c2968c0496f33fc40aa907c96ef570c69241e5a90a07925b7c23318e52da6aa38cd48b4b14842d243ed87da33ca56ac65915aa20348924b65a57e0bd249dc19f16a91c06380893a96bf14b45df47438e863fdc0ae8fa696b7)) (q (ReplayFast.packedGroup 6 0x202c41944158ede09d43f543d38226046432e824d0056333402a8603104e19741268119199a044c58e802a835b044c08c865d049a06b41e9802b00aa2e7a1e9c1ad07f2197420a88330ed213f4170801504f20f4a27ec11902260fe40d684150cba20cc3b487ab04c2099c126802b0406047c3388c470bd613f42c686af152913f613386f709f91636b9e8f390e9510560d683f90242047c32e84150b1a09846848abd10a2202c3d596808b1b197420a81ad0d52048408f865d1af2180c6b9872f1015105608981190f921f1c6ee41ad8fd60fe432e81ad28ae2c7469541ad903e044c08c824d04ce00ac1018a950d561f843f584150bf621442f6946911261a4c0d6891b0b1906b6358820304561434360811f02261fac55a87d3024219740cc81ad101a228448e808b05ea19a464a93df0a12214c7348b2d1492493a64ace8b17722eec6398e310e2a21dcae981c3143251b473548a189ea022c17a88a11d162eec6ea8c951c9d22869ef885308022cb46e982f323751a4e0d493f2882b0fe432e96dd152a0934089811904ce00ac2f583f90cba105416981868bd711644259364882b044c08c802b04061aac3f08de119524d9448d8693082a22842f54de18d5e1ab432e93f50dee20343ca8f3901d93776a3d824d0056333402a86009b931d4c2cb877b2e35371e3a9859b0dc5370e15a91788d4714fc0f2431986321a8a670c31919c1336618c8cd898af0c64943473586321cd2040c3190101311e18c8c56831b311c0c644d1863213420dbc1b70319126e24d818c9b8351d40c64c2b985606326ddd47303190c26184818c81cb03940c64c03980606320d8c31903611146228818c8ff71fec0c64db986324f5a6dbd71503191336266818c96bf2d7c0c648019002063223fc47f0319298618c8a6094fb0c6453e4db5863248c256bc31915ad2c2e18c8b0a9b630c64ac44daf8632564a555c3191555287618c8a1c9b570c64a464da386325cd26cfc3192795163618c858c8f9b0c643e64c2186323082149c29303190f4e1e9818c94ab29540c64a37946e06326cdd4ff031931fe63f818c8d531aa40c64ab586322ad24dcc9b90319365618c96a694030c645004d93863247f26c8c3192465363e18c92349b1b0c6499b4d8b863249da6c4c31924f5361e18c917696370c6458d4d8586324802105c3190415033e18c80ce9b070c648264851863221426c0c319244508b618c822c9aff0c64bd94d71863235c26b6c3191ad92b4e18c8ad2947f0c6451f46d986321b62514c319145122f645e818c9afb0c6493c4b1f963e063207cc31901f12c4e18c8b129af70c649774d7986324b8a6bbc3192b6935ce18c8d929adf0c64ba74d6386325cda3e7c3190f9d2aee55d818c9abb0c64a2f4d41a9460632113c227031927c64f8818c9a6f5a3c0c64d35ad3e0632698d62d031934ae18c96429a4f0c64b2045658aca063265cccb90319346e18c958a9a2f0c64aca4297852e0632689c31929ad343e18c94c29a1b0c64a864d0b86325382684c3192871341ea75818c9a0b0c64a05425b8632096a681c3192975340618c946099ff0c649db4cfd86324cfa67dc3192745278618c89e099f30c6497b42eb86320baa269c31909a533de18c92f0937b0c644de4ce786324b3a672c3191ffd1f963f2818c86b30d640c6435586aa0632131c263031909ae135818c84f30c6413c434d869a06321a9c35303190d461a8818c869f0d3c0c64347868e06321a4c34903190c16182818c84c309840c64273863209ca13ac31904e909c618c827087f70c641fd430f86320c3a3f1c7e303190fde1fb818c87eb0fd40c643eb87d606323f5c7eb03190fa61f4818c8fdb0c643f640f7863203da18ac31906290c4e18c831286cb0d940c6435f86be0632132c26503191fa63f4818c84db09b40c6435b86b606321f3c3e703190c06180818c81c303840c640e781ce0632183c30703191a7e4f6869e81d703ac0c6423984720632565c04300962b2c80846a3a2a20ef22c1c635045e1a8c8be40938396160c0f98093035228cc671d1df00550c6e0058ce3063a0c6c78b4ce39e960c8c78a4ce182ea4ce266ec40b08b9336e66d8335063a3e9266dcfa706523f8a645d2111106494a526c32b23390ce619c8a4d066a0cdc85c90cb0cf2411a526cbc906822932237cc8b19b60cacb93846f2395336e8d391991106468a61ccc39056a0b348ca4cd9a8c21dccac481ee99af120c304845311e126ce35686bb0d7234c2074c0e9196523d696088f48673478c4d98339222a491c33c925896ff49348ab833323b108061008b7e99031f2c3a5401980323202622c019188906de00c81b68473006411c4129803204a2184c0190611039600c80e499a30064a5a4bc780322f1a5efc01917bd289e00c8a2683cb00640f2447f803211fa3e6c0190f99333e00c979e8463006411840c78032031a43fc01910fd083600c820c8c5f0064317485b8032216a273c01909cd2e2600c8b88999b00646ee40ed803203b245ec0191179026e00c809a999700649fb4cc780325da202bc01900ad331600c8d86952300645484cc380325ca2660c019251115ce00c8572997b00649614cbb80325a8a2bcc0190af132e600c960c83b300640ec4cb580324d12659c01926e132ae00c929e956700645594ca98032) (q (ReplayFast.packedGroup 6 0x4afc38e86eb039a0eec5ca8bd717aa2d742778bd30a6a0c621ddc64d002a2f1436a871d0dd6073437786ed257e022c5a09529167e2d1436283190a1a145428e84e1285208d46648cbf081614c41dd41cd8d760734099862889533a2c74294191c05112e7358e7508762f546ab8a8d089512366788baf181e3322210d28d1822289220dc42117450b9e173841a88431a5c5ea441b800a2d4c20d41f7979247c47fe81f723ed107e54a86d51789097e3dc85d904bd106e58e8fb4880b08240154357903618aa19cc81b0c9a2cba198c26306c90c669b49704800f01fc00340158c9a201c00a8b2e825f04bc8fa42e78d26293211dc4a91a3d036e11d82e701b63f1a173c333066e3f2a11dcffb1fa20cbc80841f7880a137c3cc412f867a44e206dc33d1fe5005640396d103ee0054091839701b604c41d4812f178a03d406582e70db21f14326820915ba3a640d792bf0fda1dac198808b207a56aa0fbc123072e036c00a82e70f8a201c09881f70fce1dac3b680f5066240ac11d42e7a40a134407a804f26f107deb6880f50fda481200ac305072e0ea4403864d04a207dc00a83190b1e1eaca7887950dd615ca00ac30102620ce40fb80db072e0ea41d68123100e0054b688bc51d320b9c40f8c0282bf219caa6401586ae5b4439989f7054a032c3268f37257e21bc423841f002a03c4994815f047708eca3243578c9a1abc35c937e867307dc1828397100e19341288339063221f41ab415fa16a47ac8b1925f02be498a1abc12f075a0ea4128864d100e0e5c18281f706720c6421080db06ae211420d44218196094456e81d91fc9106e40f836486af07dc1cb80db07520b9a19cc58f06190c6645e874b0f5e20ca186c7ab27a907de06d839702620ea41d68123100e09440fb830d0c9a1fa443f86091692122a186c0cb06ca0c645e241f781b60e5c09188070c9a07dc186883306ca4afcb6897af27cd0c6632686d5152a1c74a79926d0dd64cf2186c1f70602036c1cb81310752207c4fb8a2d0116355c6ac8d4516be35520fbc301026227dc06d839707520eb4091812f100e19340fb883317d213c20fbc0cb0c9a207c1b281f7061a1b4c32089e2861b0d949b187b50842163c186864301e107de40f83650c9a1ccc3d687650ece1084af68c35061a2b7418c86d503ed0c6689f91492302400c90d9219242e2974348430d86ca012c1ab8279a73a007a06dc39702620ea41d68123025e032c403864d0a3e036c13c8833061a0d3457e83390c4e1bac378841b091a27dc18c976525a61ff402888af10de022ca3290192326499447991ea86330d341358b47063215ce357871c86331afc95686d30daa4fa40598319170a572424c849d1685123620d830d060a19341cb88070196036c13c88330a3e0ea41d6812f04a221fc2b9826b15ba0764206848c8ae74b4c3fe864726c6311220dc8070c9a04bc09183ad075204c41cb851f01b6032c13c8833061a0ce431386eb069a2bf418282511a6e098413187ab05c2264456e874b0ae6106c241457393ee0c64b66889e86334254801831924310ce61a686ad0d761ae4359858924520b8424589f72b9230bc5c295228633283490b430d8c9a0e5c40380cb01b609e4419813107520eb409183191a3619249e286bb0d72122c4fb830d2da25ae2186c0cb04f22bf44c88b1b2b922e1427a8bf9246d09e636c834e81b7193440383970a3e048c09780cb06020c342b985790fda04bc0918573061a0c043268807072e147c1d682511066346c06d86eb0dde34a4a7886270e96329420992bb185e227a06dc301100e0e5c32688331a36032c09781230ae615e41d685c70dee518c42580db15ba4a9c13c40db80a20154a5583390c8e13bc45a892f01b618ec31c8e930a02399a31dd0bd066e42122e3c8070c9a366228fc76f0a3d09e613c8d2b0a3d15e612893a70e1e2bf42e386b30b1e1dbc30087cd00aa216a2b9c251009a5ae465a870f0af215cc9878cc0880b17642cc863a801b4c249978403080a003439482fc9af31ef405f92aa9ae70304037802a999b017423884d8995332d42724b5396a6479400246fd9d761bf2640cf990df92d4e8f28b528f071e0c6404a8b9a12060a254c42909522a2a06fc15d01bd0a7623c829c992b1654059463d8b2e00ec3a985db0c792fe62778bcb0ad22f325cfc2bb1ff12dce2dd91f3210e47b45068ff882bf057c01c876101160dda5a8ca2d2cbe075c14c4b1d82a6051c7d34693829a1a4a526d03702ca2d4248dc5150a392286037949a9017452c40582c52261224e0ad9508877b1e0c3c483bc90170b2c8a547c98cc65b723e3c08b1be1142e045850a8d27479481b81412109150e40d880d16e62af2149c2930a8647a418e91be8a870cdc5264293a47a46c419091d483ab0c54103823083a303ac6db41ad92364a642a140e3835a0a4c32e80e307f233dc0e881d517f22b8c54141d581c606b41fc8cf70cba13f4b7441d181c60fe467b81ad0cba09340ea81d1173e333427ec67b02fd038e32e81ad09fa038c0c144fd8cba09340d6858d198a060c27e822915c633dc54144fd8cba060c07184fc8b1b013402381808a3f1da441944fda5ca4e4a20ac2e1030906b638781ac87a71f2c40541ad8d5206b41e98015082a080c3388121023e197467b82750c06147c397876902d6) (ReplayFast.packedGroup 6 0x14413a430f861e41d41a091c6861f0cac19490c284fb0c3c13e4841a0b20aa483347eba192495c19d9170851f1f3c26a828e8fbb2ac450747c981021e023dcd0ad20b60cbc84547998f8a1dbc3f64783863a421a39fc0f51dbe298c4f946918d220412187cbf5213a0cec8a6428f8f9e35bc147830e8db3546432681388beb316451842798bea03d2082c08b020a1e0c56a82791bf6038c6fc8dff1c021a5470142798116380c326878315aa1cfc13c87990db2379a3ccce01006e28544dd92bf1bfe38046fe94650d8a070c56646d98116041436c891d04f11e0e082808b0e7e08f4621979504f11cfe082808b0db308d466441058116380c13c86d915aa04140458e010e7e332454385cb123a37f46fd8dff0fea070c4f280208e7f041404585a31bfd1b66082808b0cca4afc7008dff28ca168c66497a1272e11846f387c71312310a365c0cb15690f461e88c9e8d8304fc07a46a981c603d2349d3650055105e0eb853b25f6138c2708065082e2f1a05bc0b7050d1a3e03c8c388053008c01443d18e7e0f42346c0351b8d19fe1fc87c88a7314e464146598e06307a1afc24f1ae50d6e1288782864b0c941af41db83b60d6a2fbcc07085d15eeb10842e8aef14e44548c9f09c2230420c874a8ae7094c420874a8a871c345d744f785661a3a148c29115fd083629c820c8967301c6bb44afad6a4fa49fe836489375ad49f493fd0af61cc44c14365a40a0d9220fc06f030907ae3c2934a83a31bb489741c38daa072c431850d063103a695f80e58d9a1c340718665104a197c418868d06ba29542bb920481c7022c07281c317a6038c0e881c3011603a40ee80e50e1e196420f87b92782225436581dd0ce6214c611893b033e4d549ef84b509421424b8287d30a1a15cc5b88bb3175a2ea42058ecb2d32366c259946326ea30720e8c1c3011603945ea41c38386168c24d41c381d2077432c8b6501c6126c43b80e90d961c3c38a808b0cd219cc0e88cf3033e4abc2e586d90f562ee42c384af1c6212840e185f7147623a44cd81eb0b361fc2257d7a1123a37544248e4e83a3126c071808b01d212bc0e88a950d6249f42868c3a83a31454611893b096a142465087eb03a112be071849b0e1e03a495786730db213d449d449b8e1e038c04580e903ba2eec44a86a90a12107c67892af2dde172c3f382f51cf61b0c2c38669033e19fc24d8401145e38bcbd08dd3160614ac48294f68937172c9cb891d165a4f74717441f846603a2071c08b17b23a2404580e501c61aa45eb40e3811603a40ee870f01c6107c6ac84b5255e5bbc736888d05e9107e04580e517ad038e04580e501c62f5a093c5a317b9038e1fc80e901c603be1198bdc81c7142407481dd2dde038c17a819f16ee086c3e980d5240903a604580e50cb203bc093941b168631d46398c71148e5bbc0718a9518de14245fb86b110a62d5428881990a1a568411580e914e5049e072841f180a2d0c2d18c7081df03bc093841fa9f2107a093c0e50d522d0a077c0e528361a4c5a140e58cb21e64a0d92bf152a4db4358808b047a31d46388c7318de03bc3f580e518b6573c93e853b2bd603ec28687672f365b443ee84991036126a072ca47257e31bc6d0850d0a5608acaf19485186e29cc09580e481df196495f87992836022c11e8c6f18e61c0c638885318ea21dc44a936d18d22a5436086af01de316c27b8b39160a280c3cd895713da305c5818b93095e30da077c7992836022c11e8c7318e24db454a86b10d5a1aac09f870f040e573caf580fb188e1d9c09396d115d2150c07749e39cda39ac73497051ccd1f363e68bd893234c747e3492f8016227e44f831d06563d4244fcf4b06423e0243fc87d17f612d45f9487d8aaa547a42dc13f011601ea1e8c73b0e5e0fbc1e8484b83b6211641383628a2b022c28a47e7811639a234bc4290d2d1f3604586971c051ee632c8b648f57022c7354799827e107a3b3cc75186e31b4634889510ee29c2382c07700551b6658f930f15751a4e0718aba8d23111c457886e820b022c20d407b80f60412321ca5b0c86449c19e91ae8c870c8c195914c8c8314e4765449d893a3c5478c83371e2d127624e832f067a3d4224ecf8106663d2a24cc49918262d3c24e46099e5a3cbc4528f248bc71bcc3788c8117863df22bcce770c7239b2254c8b50c72399a239ce750c7239aa0fbc39110de073404580150c9a519420d81f70d5a1ac436a93c508e60bd40dd8313062e12a448e857928862b0c22385739bfe21dc2b941f78116106c1c8946510de073400a864d0c162a5438e86eb0dde07dc413881b165e189c06586bb0456519c2f180cf062614ec398857903e6368c4fd815d219642bc19e905c8bc72a54305864d002a022c0e6839110de519420d81f70e3a1bbc375881b0c4e1aec1158b2f025a50141a383f50bc606ecaae935a8bc7143443784a9088e38046fe8dff173a007a0fbc5c7018a510ca3c80f124da013c29282f503ee059c0b090268b8f171c84681672181171e0ae815b23ed15e644f922b02ba42822b9ce011bfe310c53a8705287a2b246928d1f0f2e266c1fa89ed282620ca24ec49d18e11476633907d21ae051c8e745158d2e3322278c6390ad2178c55744df981a59521ddc8950e2a2e545e68b5d2e5607ecb1e41cd978a1b5404580150c9a)))) (q (q (ReplayFast.packedGroup 6 0x2c1a38b1d09d500fe2ca81e107aa1784130867908aa10a4126866704920854b26911b1e923c0c75c8f4d1e8e3d44777818b007e157c2638759017e553c48f893d12fa003c3ec84090ada15ac031805f08d620ec33b86750baa084437342158b2a08543e8882184323c2a3e8cae90df71d642ef89d9119519e67848f4b06a6084c76f45e183c20f5422a84290b2a093437a86f30ce20f1c33c8821001613942f0911b10da227c1308a5d128e16cc37d8f091eee3bd47c08f7b007e1d6452185d9195e247a37dc1e1001611542ff86fb098e3d6c7b08ef11eba3d5c2ec81530aaa2f3237dc1e100160f1c44f82610de61bd422a84e50bfe1bec2aa8f6b1eda3bcc7b885d917811bee12686f30de219bc6a28bbf079e371466186fb0fa1251e1e3886d113e093488d894712a23c347838f05098e26024a8c24d22362c144a88f5b1ebe3d8479087530f7613da4a8c6b30d6a1adc35584c714563be44c089509457131ca22891f127a24443ec8a2b13022aa47914a2b9ede11a479549818aaa0b246a24947878e227c7be8f691dea3e04164836d14864c24496808b07b921b6126911b04920d64571831d1a360b4c7848f771efa3d6477a8f25007e157c0c580bf10da2aa22f0c6f30dea07841ea8455104213940058679008e17841e386f10cd619c435a86b71db63b744a38ed3063e131c2aa82611c9635140cf8aff0592316c5138d6b09123b9404a80d30766554a410c5e1163a251c10ac2151da51ea640787948cf307842f086f50de61bc435986b70dd21aac2de85b9252e19e458e8edd128e3b4c37e82c70aaa079c4108ee7066e098460b467987aa1aac35985b90b7a0f1c3d48679104224ba33cc5e10cf23b7a3d4c6f30dea07841ea845509ca002c35b92970bc21bc4374831d04c21ea476d8edd1da61bf426382c703ce30523d4c00b063a0f5435586b30b7216f433cc773049a0d643d443d593020f5433c8b1d00163d540f08f89063a098478886b714563b3c94b8f75058e079c2aa8c16945726041ea8f930cf22c740058f551f120c741ac8f9f0eb23c4401f8595049a446c77e836d1486247c984897d125a15ac2ec8f970b663e6c7ba82c9263d260633c85ff0d661aac57c83530b7a05d407a43d58cf22c742ff859507aa28ac7818f4d162200fc4c088d7151a24bc07a8ae3027e0f5c15280a902da3b04aa88eee951b3d2c33583591ea2229457e43d58cf22c7400581e1049a1acc35583d51eee0c741ac826d1f221d5c452928513a24c245218ef7223616e435986ab22361ea42de43d58cf2165437a86b716063c2447b8b11007e25e44c0930911ae0f541eb817702da582454643d7849a19c435986ab0b7216dc68d8a5c87ab093433586b30d5613bc1ea85b91ef6446c0a98ef487ab19ac2778b1d009a17fc2ca86b7163e24bc6dc83d707960f54571880f1dea374439e96b1077e213c7634b1f8016078412686b30d560d641368f8114861ea477a911b0b792c0e33c8b1d00160c745814b1d8bfe52fa581c679049a0d641a6865f16052c16b00884e96071bcc378866f0d661aac2db8cc310261f4252ec091197119e62ff86b30d5629742de85b90cf22ac42f088210cd63b9c57d8afd81163a0a33cc679156129760f08afd0cf6251c2ff86f50de619ac0458ab10cf222d452e8261069e354c5f884e508162bfc275c4eb1db12bfe2f08edd05920abc77295731da92bf62ff866b01162ac45748afb1d0619e62f0867895f719ac56a88a511ee22d2574cd3f1dcd2b5655d85df159b3e4c4528f7695773b7c4528ee8956b19ac5588ab514ba22d255ac8f718820d0433cced30cf23b8252ec66b0116037474185091dbd07860f0877310e107860f08a5d0cd6022ca328ab19e223ba410c8f88951b08a4546444d889a3c4421f8f74889b11042268f06902b086476c47a9902a1ea4ad14a958d561acc2dc882f0b792a363308bc494eb08a45e241e18d661aac0f08a7515f20d4c12d85bc94eb013435986ab14ea16f43d9977094eb515c2ff8595049a1acc35587fd223616dc0bb96b9001603d454a826505a621c43358a8d14ea2a86045946494eb3e4c7cf875914e92a5635986ab0ffa16dc0bb85ff009a03c4b0094d2951b19ac7818f4b1ea25e5c5158a8c94eb3e7c53a8efc951b3d542268e1694eb1eec37a86e9148624944ed87db0c12178c159813a8bff194c2ff46019dd23b8476e8ed91daa3b94768875d11062f8218fc31f1dbe0c7476c431f86520c7c7a545ff8de21acc37486ab0bfe18042dc85b71a360d62539c08b18dd29c60458c4294bb0144b0e47498e920ca418f91da94b7467c18f8335236529568cf831d20e1293652690788f0741d43c190a8949b422c18e90ac948f111c6188193086604124c8c991065e30f47e346d183661b4251dc2cd1541111e231844702090cee82d833d215908b68b090b3067648f2111c7cf045a009c6728222946316742cc90b6945f48441969092941f166cb9f80351acd2836814900f06563fb24fad0c31106432a4f9cf69229e3e224ddd0c3213a0adc83349899ee20adc7964983a4220adc8c74735862a1cc43a087348e0b1adc35986710e09255e4fa895706560cf48954957a38a0c8c8b5493b8a122d9a482cfc506563f42474d25315f64042454d0bd06524712446ca4f2c4e011c1b148498ede) (q (ReplayFast.packedGroup 6 0x13942638e4f1a96142c24b800d12c1091e2ff81e1085200fc22c845300be09841cf815706c21f4c136824d0dea19bc3748247079a0b2416382af0bc618243c4874b07121d8c1eb83052b450e261c48ece87af1e24ab98763076a35aa1e6c24702ae078402f8261007e114c22c85ff0dea1bcc33583cd1a9e2b541a6800b09ca56ac6a28f89098e3d921e6c5ff03c210a401f845908a6017c130839f02ae156c1b042478bfe0784214803f08b2114c02f8261073e055c1b083cd069a002c123855b1aad091e16482c70ab639d41eb82471eb63d7c76185d90b663d721ebcf7707ae3b1c2ec85b31ef50f3604587d31cea355c16482c7079a3b847c78ec90b661d6a1e6c5d90bbe3b8c77285b31d750d867b48f491ed63dd47ab88a5048e002c1a68edd0bbe0a5e0458e74848f1bd437982f1098e13947278d4b0a160f34b8f896082af0e7c0f0805f04c200fc22984590cd61ad435b81571ad61224123800b069e0e9c7c08f9f1ea23dc42aa95ab05920b1c7cc95551d99091e0f0803f08a6055c232839f00be116421485950dea1bcc17884e5052e091c7b48f57098e0d8214bcf551e9a3d2c7a38f510eba131c1ac800d1db225e401d856b0bb620947a742478de61bd40f0803f08a60bc4272815700be098422c8051085217fc2ca824d052e3e041ac82471efa0b244f9424785e21ad435b84891ad61bd43788671096e1e249fc80d3144e091a1ebcf890cd60f6c7be42979ad614342328051049a19ac2aa82971eca3d841ac83d71ebe0f6e16495aa87af0bc435a86b7091235ac37a86f10ce212dc3c48f6327f21ef40698a2708d50a5e2aa866b0ce2131c7278e4b001a2d5c4a781b903ba12ec42996471ca1055e1cf81e100be00fc22984590dea1bcc3358297001613940ab83591f023e7c7a88f711ec215542638400852f0e7c0f0805f04da098401f845300a20d3c7c08f511ee23d842aa829707b63cb214bc66f0ce21acc35582972b2255642de43619eea19ac2ac840082af09342ff81e1007e1164229805f04c20e7c0ab82f106c21acc35583d7049a19bc3c488bc88d73b0c77882c71549091e7bb8edf1d8e3e1477a803b017a0b1c0fa958f0e79055e37986f505e213940ab8247011611ac3308f4a88d72994335887d2b563e22123c6f30dea0bc4272866b1ed23d247ba8f6f1eae3c8c26382b31a8e352c4298d4882af0bc41b084b702ae16cc2358edd1e923dac7ba8f571e463dcc05e855f0eba20dc3de8247124a07d2235c46b0de61bd417884e50cc217543008ed48cc31bcc37a82f109ca5e645f546018de61bd417884e50aaa17547908f271e52131c2ed8e468bab0abc43e446b9e963da476f8f251f0a0abc44941578baa055c7a58edf1e4a3b1c2358f848bab3b747a48f231d8a3dcc235c0bd0562135a0abc46b02ae3b6a235c6f30dea0bc427284c70116351470f979908d20b1c75e41579e8e3b0c7908f6302ae1554212439f83c2017c1368261007e114c22c80510bfe165412686f50de61ad435b8353068e0d5400584e508d60e7c24484b31f023dc47b08ee71e5a131c2348e211a761d6c15a85b31d990e7e33586710d561e24ad1839f14965644a0181b889671ad435b848909663ddc7b48f591dbe3c942ef856d88d2022c71444b38d6a1adc24484b30ada22942f086fb1db6175476a45e19eb63c9c2eac4c7111515b67c986fb1dd112ce76e86fb1ed511ae35986ab07af197c2db431f8d6a1adc2448f931ed63d6c7938f8f114a085623488831c81025e7bb8f891ed23df476f8f250bbe220c15b8d6480bf078401f845308b21acc355809707aa16f433d80970d561acc0f0803f08b2114c1ea85bd05ba17fc10a805f06820cb47bb8f891ed23df400585df11064c0c6b282b71e49017e0f0803f08b2114c04b83d500be3e0418f84eb2606002a1eac76909650c7e0f0803f1ee2114c7b08f2d08d21ad435b848908b21acc35585bd17ca3e6416e89891a8508560f0803f08b2025c02f84530bfe1ad435b8ee91dbe3b6c76e8ee11dce13ac452800b2606122476a84691c7617647208ee3110620bc772409780be00fc04b884903fb085476f8ee7066e3b6204bc6b50d56078401f845903fa1acc2db85bd00be0c7c00580510ce2025c1698add0c0208543d4866c842b085468a8f4a842b0cd41a08f5083fb00fc028866b0ce21adc3b48275252a06e202fc03f00a217fc12686b30d56017c0fe892f2d7203141eb816d02ee1c142de82d51a2d07f62ff86b30d562be42de85b702ee03d202fc6b30d56017c2de86df0b6d017e01f87b3109100fe0f086f50de61acc35a86b70d560f543b984550bc200fc2de9297042a11ac02f8b1d15f236bc00584e51e923d1c16a90f9098e122463181fd18b5017e02f846a89d70cac1948ee688d7085435b803f252e1aac35985b90bfe198439f4215807e178410a8a951e9508560f0826107aa1adc01f92970bc2115437a86f300be2c74b26800b09ca3d247a390f9098e018e0458c5a80bf00fc2f08a9509d500fe2f0803f0cf63c0c7a5805f06b2205202fc1e107aa11542f0803f0cf63d1c7a58773049a1bd435986b50d6e1aac6d88d1b05a616dc78f84892f32203c7a987950cda3264005831f098e0e0488d83bf1b7900fe2f083d50ee600fc5898f4b1ea224bc1a08b1d1db100fe2f08679007e) (ReplayFast.packedGroup 6 0x33dc852872f008e292c88590ad206a1dec0f189c50f3a16542cb962702f6429a0f1c9b50a1e20c485341e183c2078c19683412355078e835832b145d07868d7909d065248420dfc0c501ed055e87890e906564352069c42d087101de0458076816f3fcc6e191ca812f1f2c3df835c80ef2eb427c8bd480bf022c5a1403f80ca00aa006c0f512762d9c1448b608017003401f800b05ba05d481f92ec80171ba4355871d07e600fc335867102f25c5c01f8353009a209c00583f30cd629cc95481e2807f209c005866b001a4c3c33586f10dd2181c45a88310eb63b8477385d91dc5002e413866b0ce200fc02f8077007e19ac006930f0de21ba404b845511ee02dc3038ab5068e002c0698ab1114a055c4108ee082af1eac2b48bec81a719ac006930f08aa23dc21484c115621eec335800d261e22943ab850b0f5625844b3930913b6553c3ef80bd0ad23b8205bc66b001a4c3c01f809708aa23dc03b824d009a0d4c195800b2606031405b8b130e0a05ac56140b7818a4c0c1a9804d049a1cc467c8ce10e09025e335800d261e025c7de803e812f23dc226810480ef00fc335800d261e01dc7de8c4080ef19ac338805f80a2114c0df403f807e3d8403b8f81012e002c57493031e5a055c7b88469068e092c335800d261e3e442af8d0100be1d7441b80b709824b344a192cb1226270c06987b719f23bea0abc66f0efe1df47ce8f990ed20d6a069cf2d00c200341438285071a0a944c48f9d130e3e6205bc83708d2343c6bf8f9d1df61dfc1c68061050e02dc48787b71a420c44966839509863e2a04bcf811ec23dc4335800d261e3e4437886e90c0e1bd437982f1098e13942ab85c8807f1bc4374866b001a4c3c03b8607049a1bd437986710d661ad435b86ab007e0b44981800b09ca055c04b966f03c202f412381e7111a2c0479e80d31565091e3dd8f771eb63dac56684c708560bf445f850a83cf0b44b3786f30dea4c0c27285df17da3b1c14b8f89001a214c4168f7d0b363a320f0c66b001a4c3c1794097a606002c37986f509ca1bc4374866b001a4c3c30381e1012e0e7c77041e1801a2afa04bc66b001a4c3c045809704323c2c78284c70b91025eb048f7714c625ba01fc03f03c21bc4374866b001a4c3c03b86070dea1bcc04b83470016139412381e705e73b8476f8edb1576131c72a424780a219ac33886b70d56116439341e78de61bd41a384e500161ad435b84890de21ba4335800d261e181c0f382471eee17847b542478d6a1adc24485df17da29bc71d41e78de61bd41a384e50cd60034987800b0de21ba430384b315aa0e2456686f30dd21bd41a384e50b3616645f685e3105e3dea04bc03f03c21ad435b84890de21ba4335800d261e01dc30386f5048e0bcc1b08d0108d2025c1a08f771f123b1c2ef84311c6a38ec6f4859b07aa178a04bc66b001a4c3c7708abb1c7615a471b403f83c21ad435b84890de21ba4335800d261e01dc30382dd2cde079c68d8361012e017c1a088a5007d079e16e81e72cde19ac006930f0dea1bcc1a3800b09ca12cc2b48bed0d6a1adc24483cc83cf59bc03c81990d6a1adc244866b001a4c3c7708f771eb63e4c7938f6b063e22942348797052e38dc2ee85a683c31bc4374866b001a4c3c03b86070dea1bcc0f381e10ee636cc00584e507923b844108f7687931ad435b8489073e177c1e483cd9ed23d642b68f2487931ad435b8489119a022c10c8e291dfe11a4782439f8cd63b7c76d84c7011617220f3c6f10dd219ac006930f00ee181c37a86f32c120e7c1a3800b09ca0f247708edd1dbe3b4c76d86fd098e079c62f43c980ee1bc4374866b001a4c3c303839f03c21bd4379834709ca002c1e4821714c50f2637496090de219ac006930f0c0e0f245388261079a177c1ebc08b18d50f367bb8f5b1d923c9c7b584c7056a30521e4c773085221c21cfd6090d6a1adc24486f50de61bc4374824705e60d84234839f14c60d0476981e70df90e7e335800d261e31441e480dd1dc10d8676e83411ed10bce7ac83411db5091e79283411da901de1798353009a093437a86f30ce21acc35b84e5048e4c0c062873100562c4c07c807685e70d4c57c866b001a4c3c1cf800b06c234041e6832b1ed23ddc7be8f8911060f5c17983db08763b1c2cd8e5b1abe0b44792443b801a3da457c8f7d07b60d4c68082dd13e50f6e16682b71d8e293c79243d786a60e7c005832b1ed22be47be88830cd600349878f771ca6165c4188f7a879b2be41cf800b06a619ac7b08be51f023e7c2638e610a0210021b0c39f00162be4335800d261e0f34b0483d71f223dc47878f611f323b342cd81e706c2131c62e43d786a60cac1b043cd86a659dc22f825a873f0d4c026824d260603144ef8d7f0e622c4c382436195f219ac006930f0d6a1adc7b488f71eee3d647be87732cee2bbcb048ec714c61224792859b08d2313a123c6f50de6139427083950e590856681835483c31ba437a866b001a4c3c37986f10c0e2ad41a3800b09ca07845748afb15610786335800d261e022c73a8e831c9e10ec47b84c71eb5055e2758f81065a3b7a02fcee906823e7a006c00d0cd64db49f4403f9dd23b6c77282151da9003637a86f30bfe0784214803f08b2114c02f8261073e055c1b082471e9a3d2c7a39797052e177c76c834d0016))) (q (ReplayFast.packedGroup 6 0xcee1a289290ab90cc60aa815d1f990ca602e84711bbd0c960b387428647022c740431581ce0cc2185c64510e625da181d6cd09e62f1217fc63501c639d2179c3af1a250ae66e98e4d0a563a22139c0cb01820c92118cd85157908b600083fa841b18341c68dda83630934128835c82af0b4cab8412f96fe04bc19b832f22d503ce03b820d178901de03b80f302ae2f4a03bc0f3177e01dc02f40f397ae06c42778bd50d2e2e8c5e981c300be067c69280f32e0a266c5d9850d13da4bec2058ecb24fe4b849df9463284a25d2106cbd50d2e2e8c5eb8bd302ae038c1068bb3045a03a4277422d838630045ae420d979a055c36a8bd50d2e2e8c5eb8895039e4b4448e88f1081613bc0cc83190776465c28687d71b8101de10684ef098201dc074801e841b2f549aa8bd283ab0004106415782ae06c6074841a82af01dc5ea8bbf09de2f5c6d08b5517421692006ca5b14a9000641381b102ae0e4c1ca83ef07d600340ea8a2919ae00020eac00102ae0e4cb0d83eb020a141400f41b180020fc40ab83972bbe2f120abc81b07d608c40ab83f107d646ec92b832d0d5242b20abc27302ae0004320801e82af0fc41f586a904e620b441883ef07d6003467b83f11582055c0ea85bb14f629245d2415787d620c41398001001a0fbc67b8b1b0c0609341f8836719b25b340ab86ef036255a46298c0b025208b404582350ac108b6116906f0742022c0d0802d206a1834853427387d608c613983eb04620002094c129144909f60268db884e7141408242318c8213d2116c5a52af62da2069c0d308b60412006c2b90019078e51c8905067a0c8c7f741ab9062209c4fd407b9cc618d4732400d87d6209c42583970bea20c44fd881b07e2038c00a808b034200b4306800c805b39bc5cc8e7c804f39fc5eb86351ced003619d87ea8003000400681ab0dde009a006c3ef07e201ec1f58cf7001a1da40ea8b1b0ee61dbc00580e301ea1ccc3978367045a2204016839303c500b624c802c845b0fbc1f5807b19ee2c6c00687690ee61dbc00580e307e203d4399872f06ce0e5c44081e2840b201c098862c83ab011c05a80ad0cbe1b4c58b407b904e20b407183eb07e2000407a8363072e0e5400687370e620fbc03d80b529a6197c369831503aa4bd4024897080f7038c1f583f1000203d41b18397001a1cc403d8013272a0c5203dc001072a0e5c94083930732038c1f583f101ea003439b873107de0754102801b09ea2f1c03d86b10d764ae2102c2070a7a28cc1e282308357072c11483a126c104961028125045100061f883eb01c603d40d58845035620c4071800107e20fac1f78399072e0e4c00a8827045909be07186350497022c739422d84fa27ec11685f5049609bc139906120a20aa41794273828e0cfc2ee8be322b909be3f5918f22b618341548ca28497152c1258341028e0c0c3f5424b8a96092c19e87eb10821834651424ba092416c23695ac835720c4071800d0e661cbc1f883eb07de0d9c67b800b0ede1dcc3b48b1b1036220415c81e3072e0e4c00a81ab049606848508449213240cc84e909f114a183474d424ba41a424c9099211151e45fa0d5c36707de0fac1f8800d0e5e038c4188cf700161dbc3b9876916361ccc440800110360ae40f18393072e1cdc1258499020a1b54137808b04e60c2c1048a910056281422581a10a1206aa0f1c1e109321b540458269036a055cad581a1137641b485481e314fd055e92c9249215e27bc8de4001872a0e6c1d083a30a8a209c418800d07e20fac17f80010ee6055a17fc76902af1aa41b1400181c61304006874d07e20fac1f7836702ae1aa400081b5861e0bfc0da835b06820ca4b08435b93ea0cac83d42ff910606d2000c36319ee00040d090af110642a20abc3f107d61aa40f04001863e00048ba91b721a6018415b851880030c7c3dd80012496055c92a888f1af2183458440018f760bfc86890e721da439415b85d9190a00046e442ff9d4e02fc8c5919115b20bfa18fd18f237243ac7539252835742ac3eb8b0e804f20c4b66400d9062009c1cb83950572209c1ad83f107d60fbc0068db1035609d2006c0e32e8a27ec11685f502a2087c006427393ee13d48c490e3247a48fc85188e32471009e15c882707d60fbc1b18273004e0c7a1c4c6af0d7216e49c6435b87de1264413835a86c31f14144435b905a0fac1f78367063e0e5c1c982b904fa33dc6d8802d86c20d6c8bf920f2b964004016920a86c342748c390e1245a402491081410d190d6e1a08fa920be426c72d9096863f190c6d781e085fb0b141568fde85e74184856892b215506d62848bba80f7022c0d0807b1f55009e1f583ef004e36c413a805103de1262013c0e3104e0fc41f583ef05720d8c1288395072e0e4c2fa822d043e1544179939503ca009ca428a690e6a0c540da964e85e72d7463c8b8102862102116c22d05e60d0419e905285e728848a942b987d60fc4354428981c61fb2142c53d2949096e22e81048497092c25184a7091e350a125c4911aaa125469e4247856e0b347e141e7a24645b415c8fd083c70d8c02387bb065609243a781e1157a096c16e8b1319ee1dcc85290af0abe220c0f19061056e1df44e08ea7135e271c81a883712f605bc032908f0162114c2ca8b112201078e0f08abd16261dcc857888305ba) (q (ReplayFast.packedGroup 6 0x49342ed808b1306353a0b8d25304fe404404480e323ba0acc1a590eb02d205c4855924d0bb6022c6a7434b85661d4c3be8aa9122e26dc3d0859706d108368c7827f2022038c09f837722b608348ee835d06ca0a9c0b490eb1b6a0dcc1a58244841b1994926827f2022038c000817502de205c85590eb24ae176c597820c86ef19948c7827f202204fc68d83f723ba0ddc8558169069a43ac4cf91b92422322415792c707b90dde68d924d0bb600ec4099257026a0db61579210826b0dd446c83df001204d4498427f95020224071813f04fe0db42ca83cd248e0ddc929859d06d10dde071931322de20b41b243698cca493213fc05d006a00cc018802f248e456c88a90ab25a633dc22994bf15e6484490191b923ba11a41b4827e86db0174044813f010a235c4db836d24a61a343f986e30652491c8ad875100aa4964825976286db04fc409882d24ae33348ee408987f202246448376862b36d41ae416d8aa648f2044c08906da494a044c315202202241fc816d157a42ac8ee82a501c604fc3d982d52626463c9238665249a06042cc8d091292495c23388ce86db0c5404483f902da2af43cb82ed06da19940c0436d87f234244f08d6d106624743288b8c862b02241fc816d157a477409f82d305c2463c9298c89148a43ac6848171106502261fc816d21564774044901105a60b848c79253134643ac644845081130984082826507f20c540b690ab23ba0a94071813f06da0f9449889c911a6484404492530f660b54989918f248e25241e6c6650b324932044c54b011212b43d2436d87f20c548ee80e3027e4844130810504ca0a9425284a7084a494c2a58eec82db0fe40b68c8907b505b61fc91dd027e11c4929816d202205a416990eb231e3224522416d88e2494c09f816d248e1a342aa918e82db124c23883f901c604fc98985950cc620cc0b6925323ba0a94522918f09a646e4282836d00620f8c88a89311a0227241e687a48aab199401a847124a6166c24983f923ba0a9409f883309a646e4282816d82da43aa282c36d0a09124e1fc8c8888e30fe48ee82a501c604fc3d98d1b05aa45bc808918f248e017401a88131056495c92684d90b3211c21edc0e306ee52fc8dc83f923ba0a9409f83e504c224c408288d307b61ecc17082d522de40448c79211248e0da402e8035092609fa1edc3f923ba04fc15283e51262234c4e4837704c20414132804d01c6494c1ed90110a961e940448551895a48422a5c5950b3615fc92343db82ee05a416983da86ef0fe48ee82a501c604fc8ad83650a96494c3aa855106ee0104019803d248e404488a817701524afcbd345518a96494c1fc835d06ca03148ee80e31b6a03dc0b6901105d2013c87584d3248e1a9492b454b87f20d741b2915b23ba0a94071813f0f5e1ecc9f092470ec201041bb8db5202205b487588131056495c926837b0b3214161f1951d0e7905b61fc91dd054a038c09f850507ca24c4973816d22b60d9412294f3248e40444ad92530f6645ba0b6c50507f2477409f82a507ca24c4469816d01c652fc228c3f923ba04fc15283e51262272418a80e30cfe1144923854b105620640b8925324ae40442cd85d68a9742ac92681870bb60b84731859724a505b61fc91dd054a038c09f8abd06ba53cc0b6826120224934082842524a6146664b90228a0b0fe40718505157a0d740268a008a0b0fe48ee82a501c604fc68492570a0a463c56890111b6a05c41b282e1075d141668483f913c235b46868665257e593c419925905aa3374a3245018066493492988330b3a1d5437184d3231d123e15882cb231e5e049294425854a204c16a92572422463c212837500ba123c13f4157808e055c169872f04e913ce071879886c33404144836103b50c6e337831b04a21f143a5428986c2340418d876b05121dac3a087c10fc2361c343886a89df34240c2446fa73a268423744eb80f20a9411688de87b70f6c92642838efa0a0c3d044c387f205d457c8cf70b7512ee04596c083571aa41b183650002206c41881ab096f038c3e7802d0722022ca02862b01e611cc59a85790952214c6498d630a1a0bfa016c0e3011600b217fc7cf039a2ec46c4402d81e60684013802d05fe18d42848dcd0fea42b2259c7cf0196342436c4433899e334c188425b8866096a123c247096507b640581ec8967537c2598fd71f9112ce1628a4089473314ae744978f16598201fc043018200fa24ac0c329e62d62248c175045912260348baa88df141c5ff446d80662c92235c6af280d11762f8804f1a4d1136542808b16dd112e062843b81c603da1b0c76b06c110e6533874a8863035ca3f431da41a473c18e91ac885b2b044548341065641ca1fdd0070b32487a002c68f00090fce1f983fb2029106e1f9800507f7496c2cd926087e70fcc809859d24b90fce2cc8c8682231044015410f821e002408843f1961a056c0b3833721790fbe3988dae87d70d7455e8daf1a2e1dcc1e643dba3ba494c875918f02ce29121e6c46f079a31f46488c8a879b5c9c19b831d23910f263a48782878b01bcb3643bba7d24db498743af951620ca1adcb7906b50e7e0f4805e873311242ed938724410e567f4832d1f5d0e4eb46889b1c9d091ea6f82c3048d0d6e437805f225256ec27743458b2232d219fc8071a0d07b680381ed1f91) (ReplayFast.packedGroup 6 0x1834087868b126224b497389b50e3e542a087d1dd21d6031464b924d0c1a052c02d837b0fde00d40808083231e233c46a88dd136a24d4087872507c60874290923d074e2e5c3e7975e85af43ac09b91dd029a40440a5915b057a00cc02d82b106ba031401a82d703ba020c46889030582117492392110ec209742218d9f22290b5e875813723ba0534808814b006a325c02f42c192b6091492986a1248d05368ad813723ba0b04034918f054e016444c890f12060b5c158804306ba031401a814c85830b5c1588043026e0d7406290eb23ba0dec0d8915b006a00ac4159253057e295c9238d8105810b5e158813706ba477487587ef006a49340a9860d05ae502419d42d7818a00d4a3c42c1912209120a6c4d1006a091452b9246826f0ac4875915b006a05348088043026e0d248dc8963123e4b9c48882d7249a0b048c786e52c52494c2d792110eaa491c161804124dd0b5e09b90eb05620d248dc8963124a25b41c387bd029a4044306850f24a600043fc84890efe463a160ca5f2a6504de0a690110562010c8758035092204dc15282d7249a463c52887bd255246e209bc14d20220ac4875915b006a03d46bd84910ba6491c15282d7242201043b0918f2a6641044878429088606944bd9115026e19cc2b7414d856243ac8ad803500b600cc160822d1b0203d415285d3029a0b646bd9253248e1d543bd859b141e5cfc9a98909139a54f42a887a285b30a9416c918f2a66243c481897b0d420c5492391150ec215bc025825d0ce63d0a0a6d0eb0fde00d49269409029a183419dc08b179d0b061a491b9017e0e1c4b1891f12464b9c470895b24a60b0412292470d424934306810c862b0a9416c86a12422463c923844324810ac68ad836506c60ac4418836485971a2488a42b184a243ac85580bb0fde00d492681470c1a0b2c80882b124a618f4923804924220b0c106918f05ae0bde2108b7485630b2c80890eb215649340a380bb0e2e0ac48c742cba1d6493485582cb105a494a165c7550ef60b142ce868085830b0490842b194be083210fc061071a3a92106c061071a3e320dec1bd248d06064c1925282e32a048c7410b9a2e0d32080c2b100ba0dd41b5408990a61c0c36d4075899e480a01ac0e302e208348088101248e01d4332924d0b3200d48ee8001175616ec044816b2156176c0458e62811305c40448075006a4774000954124ae0a7c39c8101041a19945d585bb24a64044923924d0b3204fc87593c30c1a18f46ec90ab070e1cb48dc4035841a404408092470cca49342cc8075006a05c4044813f030243ac10f901100b60f1c923924d0b3200d492985bb10660b2caa0873d06ce0ed41d588cf247a46e46b088dd017e1414290810a843f204c92b860d05e61cf446b89990c7d06061e3866500ea08340b8824f01120edc41987890302554cac0978127f2030408f835d247a1da468b93af009a154c65c81b7081a46a428140758cca05c4037820d030a08348088101248e49342cc817100de43ac03a8089027e0f1c00083f7105a206c92985bb24ae4a6c306863d1ab6376473282c5059a0e3c19d4101841a40440b8808901c604fc10f82f724a6040400083f715e605ac0bc915b21d6493401982c50eaa016c2ce808511ae26dc3d087791b1a0a7a080c20d20220bdc92991dd0596087c0b8808901c604fc908810100b201d40398665249a06f48ad835d0a0211b20ded31327d211ac25c4101809e0404ac282a110661cbc331857e8203013c12781bd06ba031401581d9148e0404bbb80d31546103411d41bd809e093c67b931325a64fa40708cb90cc611ac20686cf03b220cc0de8b5a85ef0834808817101121e2441691dd05ee554c90882c7062a4fe408f8a6b17350c561068665105a061217bc665105a083420f817085e70b1c908421f841a05c40448665043e494c4168181957a5e040c0421f8f2e05c4044821f21d60edc41983f719ee2b4c1b1421f841a4044926859d215600bc0b88089027e03ec02d818107ee33dc8ad8363058a1d5453080850d36495a106c1710112038c09f8069041a00040ba83f702de292c5d5817b053e42ac875925724a64934397860d16260d8c4de863d248e4afc994420d8cca08340b88069049e0224071813f249a20cc3c494e72aa655cc9238465043e42ac1b28abd0bb600ec023851f1a361ff460d9781060a1d2c2b28429081a43ac41a81891282480a10fc17100d2022410688332aa60d9c3c4924d24ae4774071813f02d243ac30682b305e6306c91e8553043e0f8495e810e85e743ac1b3925723ba46e44b18c8928690ace68d8314841b47740b88069049e022407183b72a8256148758367076a0eac403923d23722af41ae804d02ee1a8c9268553041a346c13892530c822e2c13fc2c92421083610f8553027e0f846768ceb19ea24b44998633261223fc1218ba705ee4abc2a1819f098214a45aa8cf082e30224071813f231e09fc8088171248e539c929820d23ba0acc419834b02d243aca7e8a4519ee154c1ae82f324790d2e071918f04fe40440b89247041a0acc1b292bf27d10ace0bb950506c90836071918f04fe40440b8924729ce494c044800102ea0fdc0b7817b19ee43ac926915b06c60ab43e7881b24ae18ac306838d1a5d05c68c7827f20220224071820d24a605c40ba817b2156))))) (q (q (q (ReplayFast.packedGroup 6 0x463c05e90eb0196019456e83750ef600d46808d5d222a10a422a920326ca17bc23481332a2e243c48b83ad0c1634844b6923d14221c943ec854f0a5a335205ec3750ef600e401982551efe3e0c5548061121e244c48b92c11a4226dc4b6892d119249646808d5d222a10a422a920308d2062c3ec84070e461ca441c8be12a6e28d43fb88850b0e080404189a711ce249c50c83432baa05141f1408383be071a02fc83123ba017c0ad814f21562144875405f807200d458c405d85ba08b201dc03900660d4c26b80bd215500e6152805d00be00d401c90eb006600ec8558143045a0d1c06f91b880bf0174019808300be0d1c8dc405f80660174152803921d6017c80890ab028200d406fc38700022ada041c2a5006a08b202fc035045a0d4a02ed2110066017402691dd00720a943f780351f020b2416382af24a640448c7810b109e55cc3c496272ab60f0436b81cf0b56120435f405da3ba0a94019824d006a2af402e901124220b241579253231e1ff468d8069109e55cc3c48c1b2ab6073c207823880bb0bcc8ee4039854a00cc01c901100ba017c8ee848f1579017e01c901100be4c040b8405f807223a202ec03505e6477457c84eb06a500e61528033006a019402380b1007200ec8ee827f24a616cc01982a5007200ec8ee827f24a6042c01ec033006a011cb28824d007e072403280b10dae1fbc7c08769275e16ac2d8878503521afc6538a8315be580cb9e88430e9500ee248835280730a9401980351f02017401e90ab006600e402e82a5006a08b41a391b9017a493402380650162463c17d892311b6260c92985b1248e00ec2ed80de80bb00d415280472ca2019405886d71f02477455e8add039201041b6918e80830ea48d04039806a0a94019804700ca02c42d99253007209fc8ee4039854a00cc01a8f81007200f61ce910b0522559a01cc033054a00d40328047016216cc0c04033806a456c09b8033008200e4808806500ba0d9401e836280bb0a9434c8af124a500e616282bd055600e2020c08306ca0d748ee81b1006604dc01a8f8100ba01048c783c5020200fc1af901100962b2c0b0852500bd04064ba861b078a521423d808726ca17ccbd7404180ba01040418365026e0624808810117050626041836523ba00cc8ad84d90bfa0b02080c0830082017409b81b123ba0d94080923d04e60d7401980351f022c8430d80870be651e2080c50d0aa623cc808803f290a2e0a02ec04101060d748ee813706ce0ea41d6918f247a154c98d91dd0efe0dc49084041826e020c1b2835d23ba01041d483ad231e48f42a98851202205845684041a2b600d409b803306ca0174923804104e60d748ee8f811ac6339456b966d040e24742f489e11b722c2c8c78acb2022058408040878196089426a851a810720c4019405d8be2013c6dc403d872e19347ca4033826e456c908803305760b0c1548039a3ba494c980918e806704dc019901124220564032915b006a00e488a857b007a01740418087089e097492c8761248e16c4a77804927a61a0c56e80c9839207ca043c033202204dc16d918f0196456c88a924d0fde00d44808907258223fc26d923d075a0324b259675010e00fc10990aa810f087401a8945222a065c267808b042635c412190ab02ce0d248ee408380ba456c01c9115007a04dc019901124220564032924d006a494c3aa877b2a7a0414483890b08c623944db87a10b2a165c92380490ee216049e98add0ce607740c481a680bb456c01c9115007a15ec09b8033202248440ac924d006a0d8c021803f0312017492987550ef654f408289071216118c47289b70f4216542cb93d1248e07743b885810ce6069a02ec35d006a06941718901045a017201cd211026e00cc808806522b600d4022808324a6021c480803906ba0b8c058822d0b62215201cc0332022011409b815900ca0b6c56e918f0312064c901846903d24774140890f00723484aba41e980ca011456e803505c602b40d48104810f020c92980332022011409b921102b2019496081a505b62b748c78105008a484409b8035010e115c90181a90c0a594417191dc834b4c249608137006a46e41ae930105c6463c1168d68810f01942fb8c31010d020e09b8033202248440ac924d22b61e5c3aa877b0072242c4db879f0f42322c04192588073456c12c825d00722144855415980ca456c21481a5088610bc88a80450326021e56e803f06c5020e2ca85970d12491a02ed21122b609149c28257248e494c8b984430b620b2a019d24d026e456c03c803305ae477404180872602463c90889eb109a1d843af924724b2017412b8429034a110c4e9911480bb01748ad80330f622422043d24d24a61d546ce408385ae477492681370fde00d416c808301960e5c3e79519010e42ac0ac921100f200d4553839e810f493416b91dd05b2020c09b83971f0235fc3f7803501961f3ca8c8207188e4c048c7805d22b60aac01985f9248e1d842cc921103d2021c46788d12582240c26d825d247a10a467d81a48107456c09b9301231e0aac01991b9192e0e04aa2891511aa1ef402e8087010618dc42c42d9a2b6493492987550ef60b142ce87a1139a235428c42d7a49a0594158c3c7029b00d464480f2829700d455b4137a2b643ac158813723ba0d741bd814d202200cc15e82d7249a) (ReplayFast.packedGroup 6 0x4d349898b1b011606842398579166a03340858c930202189c2868fbd10de173c241803904ce17ac015812d0c59042e2c886b90d7609340d084730af22cd40668c930a1a122c0808fbd10de00e413392930bd600aa080c1e1036a42ba07cc6310f9e12dc365862a81bf18c400480e3157a212c28f87ed0c924c4c58d964f1d1e022c066c473166a214c25440278012203441387d301c6022c01381a109fe03343cc8a4d2ada142486d907f14160f2c4c78dcd1446373a066c80d104e209442587b90d962c3405ec5092ad902ee90e92270bbe1122042c2eb08b5020e1b0825a80eb40c481d83372069017e02f8c19214d017e1a0863a80bb47d419a90bc80b70fbc62b4055a6321c72020c58f101100fe045891a807b11e4069403b93ae142a01cc50d09ba144a01ac08b15d900ce1048ab2805f53248ed82a722b1000e00180350013022c07940038012477401c803300124774001925700761874017403b8076010c01980090362000c92b8035007a43ac032803f29e62c84a9282030ca60ee49b093d0807b00240a791dc807700cc00491dd0006495c8558abd028a0ec4875403982c24042019c00911564772017c14f21d500260019257103a0024855815d249900260019257001243ac0a8802e801300240019257155649340b1885120210026004918f0006495c0199011007249340a890eb102e494c3be835322b60e9401d803500ca523c908815929a2242c4db803d248e49340a890eb008600d42fc95e72d9a4f4201ec7550b2e1e8201dc00324ae0ab440b925280730d4c8ad800324ae1d1c8dc8035007243ac01d803d207e295c9238a5f0c2d00f62d985af24a61894923403ba2b60a94bc592fd242224048b98443048a445492385af0d1100e603283a50c3a523a019c00324ae058c017c81d249900260019257103a000c92b8a4b15724042001c003001200cc01a802f05a208b2017c00300120104926803900661fbc01a88331a360b5468b901119ee42acb9c8acf248d000e01c918f005e477401d803d20222b440b68003231e00bc8ee803b06ea0024019803500aa2af40268d0480ab0eb455b4003807a40448c7802f007601049268009007243ac528820d0f7a000c05d91b9021e42aa01ed18f005e010400480330fde346c419403ba3ba0104455402f801200d4116803d00764044020924d007200cc16f92530b3a00bc8758a51041a1c8400186e2805f0104926803b202200cc16f92530b3a484401e800900720154855802f17ce3cfc1948367071646e42348d6300ea48f202ac009006600f401d901105be494c346924700aa03e201ec03b2022010455c403b801200cc01a805c8013010492680092156057401e8033006a3e0401d9011008e016c8c782b105a6213cb1391dd22161b5c1ce82912cbd016e019803b202200e401a805b05ba2c6202dc009215600e48ee8abd06ea0f7c498891101bd00ee00490ab0082493401c803300f200bc02d918f0076477466681350b2a16642e99313248d00ee0198347007646e202dc03d001242ac020803900661fbc01a82b123ba0b44980839d22162db4ab38793019a075c02d87f516f9016e020924d24a600e401987ef006a2dd431e93a7037900f600490ab0082493401c80330fde00d487580bb0c1a051c10f918f007a404402d8d1923720d1c8ee837b10ae4af4086403d849a011c16982f680130104926803900660d4c1a691dd2372002487581532a5500260198353069a01043f78009202220cc019804105c200f2004c03306a647741a691b906de1ef4020924d009a00e40b2814b2a060f7c0018009126224b4469930911ea021417c918f0b3a0ecc1af925323520b549d7840d25e501060209011106247740b0814c808300cc41891dd007200d402091b9157a0dbc02f80c10106463c3bf80bd05c2494c9088a57248e1d4c08088f504c224b44e281050aea129c3cf4101806620c40208abd00be00d40238d04817b020c8c7805f00ca20c48ee804123720dbc3de8abd0066011c01c80350c2a1a642ca85af24a6491c3a9828309ee174c13e4083806609344188041157a017c01f8065008e477401c80351f020b4c42796270dae07242d492112cfe468435f83b308fa48f426e91a90a9e351202fc831008246e4019804723ba00e401a90eb017e017c8c782d3109e589c58381dd0b2a16bc9299211248e1d4ca9b89c513964c244a981f502ae360c1f58465085212f202fd0eb23ba46e41b787bd007200cc3f78f7f1f0609ec3bf975900c20efc49f890f1226245c68d8d21102226dc4b692531af24a0c90887f70982183c46492591a0208c467391150852480c8d48469031613242a38407043a1c8c41c808302760c7c36494112669010602f8041017a463a020c033069a42ac023883123ba00e401a8f8105a601a44279627160e1b5c2ca85af24a6491c3a99537136e24dc69c90eb15ba072402040bd8066017c1a690ab1062477401c877f017a34b487540bd906200cc02f834d2156037c960892d23ba0dd49088039017a22ec91e40bda3ba00d405e40dfa3ba0dd43bf9211007200d41b89533247a43ac05ec3ad1912056c5ca405f85e200cc023883123ba346c929877b00be0b4c908918f017a43ac06f92591192271496083710c0a48f490184cf1ae1037e019804705e2346c929921105a6)) (q (ReplayFast.packedGroup 6 0x2ebc25885612d5a01ea044c8270bce20342e587d30c9a038c0ed808b002a06243f48035257e168c27d8823121a2f745d784b1197e15840c08c33112a01ec361808906f24f7c10c908283131f1418986cb0026008c512418190ee214c38188952b8e4f3a0b8d05712aa05c419e82fc82e3255482b81e7068231947d1416d849e597c0ec829882cb078c4ab859d0fb905762a3803f0525056e053807a82b308b41a34157856a0b1c8bd4083810616ec03d40e581163922055c0ab00f501de1308134806b022c01a4037a6da01ea01ac03501e619945e94035806e055c0e78bbb006a03940798bd300ee3a24596889529f2092c95f83231936083c03d4157806e31c45dd803501ca03cc5e980771ba63a2444a80e30466092c678891d150e31ec15c832302a707fc63b403781c600dc0a98156806f03cc5e98bbb1c5e054c95f8323049600dc63886c70cd200d403b80a91d122cb444a940d0b0a4f720abcbbb1c5e31c403b8dd3026a253474441539c5e2eec0798bd3257e53e4191824b006e029c0a98aa719e1054e01a80e500ee374c0fd81090a5e312447c9077112a3a2201bc03501ca01dc6e9807b2f723a2201ac0f317a601dc6e9803502b233c40a981570c9e056c63894f904962eec0b2815d1c5e14bc0b680fb189223f450d80371d1105b632796cd0dd619a49dd862900f6161436194151d11057632796cd0dd253e436a86732bfe073c0ae940319362fcc9da8d9700f5059633984290a0e2174437925082bb37fc2058209280626cca608ab282af0c8c079896917a5054e0ac815302ae092a0a9c15919e201dc6e98e890a6a054c03d863103f603cc5e9803517761a5c6ff815b18e21b544b4871d06461bac37786690d860574717940311e255a404c819919962894a2987ef133627b4b97415d912a0714a0a887b0441056e0ac81c082a718c40ac815319e1056607985cb17a5054e0a980e301e62f4c1198c711b52192c3fd882d19f9054e10e870d02a504c6103853b08161382079c23519e208f463881cb00ee374c01a80f3042e3a24071824b17762fcc34b891d2b9e37fc717810f04122bac01b832301ca284c668898b0f4e06bc27889ff00f503ce743823519e208f463881cb0daa04fc03b8dd32836092c06c8e89003e225408780f30cbe4a5433e96cd026a1bac37783cf26c214342c180e5280a162440d8ca720fd03ce191824b047a31c411a8cf1027e01ec59a823f029215a4072864d248503960458e7a80ef01dc63d8bbb112e022c74481ff01e6038c12580e517a6172cbd08a871cf638bc0fc832281cb03cc04580e51cf6201c3268131165d0396071824b00ee022c5f9801f01e63a2438a8bbb0e1631ec0ff8897006a171413780e5135a286411e895918e22e2471740e58cd23de4072832281e701dc63d808b1d1233c42968bf31776007c1198c7102b208d4079415981c6092c00087150e1601dc63d81ff112e199454383232d9a19a4375948b1cf61a7c2e288ef140626b4b17895d0999055e387815399e208cc11a83030c9e2f4a03bc08b01c639cc0ab88071cf620645dd80770d2e37fc74488950fde054c29c8e2e82af022c01a8bbb00ee1a5c6ff8e89112a038c73981fb046608d463880f30daa2a1c332871d1d021bac37686ef1e66139c73d8e2f20ee275203bccf1011614f4431939700ed054e0fd808b10f614cc45c8a13257e2f4203bcb3300ed052e13082ee828f58149b187890ed21d2a0a2c0ed01e9050e80b900f098a3fb20a0c07f026901ee0458e691cd639b40a1807b028a31a40e58141174a1b5456d83190c5e399a0a1c143174d05160a08ba5028e08cc6748673033e39b44f1807b80f614ac2988144828305047338e6d0e2a08d4674807b01c6398c73587e7112a21dc0a58e27029a284ca11891d1c8905363d3897f09be588a0a5c1411cce1f9c73588531cda225438a807b0a6200dc4f1851114260844b1141459c8a247471341419cd61a5c0748df680f7372c0a18ce902825e545f78e45000201ec735870b15b639b400f8b891c4e149c4ac8a13118e348c4bf84cc80f7050c674807b08c2050203dce6b0a12050c6748bcb01ae038c0008e6301ea1f5c2188825161a429c098807a828739a42d18700823b047465a4141828233a43f38c6902864e5c7228145028f2a1c7334145a6aa39aa0a1cbb518d105061198c68826f0fe409ac08b026e2dc411e808b1aae022c09b8b71166e022c60b813515121a5c699810f1aa6355409dc1cb0daa0c642868cc6826f038c04581351a9e2a1c0458d531aae22546aa95ab1736172c6a8813703fe35140e1891d182e126461141378cd21c2c045919b13362abc5938d4d26f6305a09ac08b1ab1043e38680e52d9904368ec8ff30b32475a085c043008e0d92080c02f22f20afc88e408394b253642ce8991162902060408d9103b50206040842701060204213825a81070d84069403d807a11e404140f986ca315c1ae40bd8a7a0c041e88c7e80eb19bc39d82691fa9017ea7385ad030d01761b28abd030e346c1d7403980be0174001402d805a002403a80391036342402f83f123e901d607188310e3607f414782230966022c0d0810300e900e6071808b0342429c05e90be805b10b44188abc804f00e4013802c807318c400480e301f2212c06f824d104e20b411682dd05a2) (q (ReplayFast.packedGroup 6 0x1d2c53b84130a92518a03ac023000e19340448833007e051cb6688070116057440187ff049a193403a8cb704da5a4c64f874b0df226c4006415d8c9a06120a3c07b0112008c32680e30012051c0ae81350f3647fc125415d801201ec003864d1066201c071811d0269051e00380e3008e40fc07881cd1579047603f8ff923fe0f3c1ec8dcc811300fc011864d04aa038c1e38001011201ec0a3811d07ee0d1c1fa8009087a00d409a879b00fe05740c0895f0df20d5a0c0cbb725f602d424c900682bb01ec004813500fe00d43cd810509560b3c48c89f9006a2a84444411d8c9a0474003800102ba206c31580270f9e10b208ec15d0c9a00fc000814701c60224989807b0016008c00385cb07f204740098047162a00d409a879b061e342c3e7862a823b093413a82710e62082c4af86f90239057632681470016038c0268d9506a5051e37b8356807f0ce401f408990364a3a01fc0230c9a001c4198807100600fc55e95db130900fe01180070c9a20cc40380e3153600fc07a85cb02b900fe01180070c9a20cc40380e30112579c03d9313087a00d409a879b028e294c2e58547007e168c91d925d23ce15642584147800e19344198807162a051c2e58547034d051e09a80e3001247fc5f6408984c211bc00f40238c9a038caf380230112173c0a3800903020b8416f82e7009a03c20c0c7690f6a261c3c3862c828f008caf387690c9a4f0c3da83f90829022632688130c55008e40995e7004619340448009028e060404580cb257e1c74b66882d0d5a4f14189976f039a07dc01a891d04c2064c24c8b788303051c003882d1579051e04480e302530134a584089abce1e5c32680e30b964afc01a85a315ee2f740458561175e12c438496c28107013407b4075806a1f3443b810501c610f411d844d05ea0674a1e4023800e19340718001100e005455e8023251e1624369970d194d008e00a8807000209340118055877e0b540a3402381c6001c0008015157a201c326824d009a04a4011812301e1001e40f800680830bbcaa0400d89ca138c20c8548800f038c3268089269a209c003800d101a01ec01a80830dd61bdc37c85cf00ea1dbc98987ed162a0d3c0de873b0b1e01543c8818104c20c34020810508de3b5c27284e324e215242e58aa713ca0d6a0c0c7910c9a163c316934d00f6038c9898b1503820a540c0846f09ca11e427141818c9a4d3403d80e3262618b40e08035026a1e6c0378b150bce09ac0c081d32ad210342438ca90a8e172c0048b7310fe2de20e0d5670766081427189f7083501563268054837b01d4071864d01124d344138007001a1dbc3f6834f00f64c4c58a80830b9e1be437b85e7101a22f40de82ed147a04d20dec1bd04c209ac0c0801d0542555c9e441bd88de326420c841d0302098cba14181805601bc51240758c9a0224413800703b601d40c381f680eb0224413814301061bac378800703b6005437b85c10c9a203403a858f0c5a060417795668303193437b8131030e07320a1cfd505d204d203ac0830dd6209c32680890df2203438e864d0d5a1ac436a80750c59020e41380070bce2034044934d00f6193407194f10c4e18ac35686bb0d721acc04187e9117a050c41f8c9f152e5ad458a846f0302076c00a8dba830309840e0813482871934a788827000e179c406862b010622f431385910d661ae435d86ad006a02249a6807b01c6050c1a79313162a022c0c0843d026a1e6c0de81c1947a0a64b9083b3081d06f609a8035020a21bc9038c3e83030984131846f030232d420c841d09c604a46688548834b1e6c80e4181908e32a40e894a910dd050e406864d0c5653c441380070112076c00a814305de04d20a1c2a525b63f52041c0e30c9a02249a68827000e00343f6876f0eda0604041400d80f61f143f181db07924c4c58a8cdb0b360032003c80d104e02249a6864d01c6184c00381430106013459187c3140218aa0a1c0152885001e406864d000e189c375871d01120d640d2934d0c261b3436a8781028606ee0258522834f00fc1f941438d9a1b542318142834b203432680070c4e1be43758089104e0d640d2873b0e3a1ac436a807585de01d20a1c1bb0d2101d609a8fd527f24b6c11588eb1789001e044882706b2069c0d283510fd21934356858f117a5784310858f0d661ae435d86ad05de00d49a6807b0c9a038c09a80751faa1e6c9fc8299291615dc004807f000e050c0dac08b1c8d069e12794ad1faa04d20d2c64d101a2cba044c64d01c602240218827101a04cc0d294f3222630ac51241a58c9a1aa4099c169165d037e07b86ad2981022632692bf0266209c40680df0fd20224071890d0116193401a81930011065e05880650841064e0238b2f00ca02c4130920710de171a099c8270bce203406f87e90112193407181db002a4afc597890d00ca4ad4099891d03ee064c36a81cb2d9a08243748cd11142011404f903d0269064e9de95a0831339dc32c8e7481bf1934413880d165e037c3b781db0303005436540df8c9a2034044800901c64afc3e488270b8e1fb43e283c9006a037c441831c8113038c2e5882701121dbc0c087ed1b6213cc324950716361f2401a8e8f0b46022c2b0418181121dbc04580350b4600d42e5864d01c62f7454288770a2a098409a92bf150a33ac3838035121a) (ReplayFast.packedGroup 6 0x1c32686a913f60d94000881b004d01062ca813f2e9a02d463583650c7201f2006c0af00f60e4404580e300821b5401a82f5001a1e5c01f80090b9600e403b8b4a807f0bd401a8b3d00ee2cea006c03f0c9a003402086ad002a200c4c2803501e61ac43f7800b01c6050c38c8089039a0c2cae7407796ae214c43b8076808300fc40d804080e700d4364879b185a0bd2020c03f00821acc35c86bb001a0054005881302860bbc14c4041800e002c0798365007e19340068d8b0082039c2e580ef002a200c4c283070ffe0e441288813028601cc08b886f0eee10e208bc81305de102c25f86f128c612040b640738a9225dc151862900e61bc4a3184970d7d0106003800b01e60d9401f800d002a038ca4088130082050a079c81b007d03be01f80af0722038c40d84ae815f00fc1c8800b000e193407185890da6191cafd8f45009e0d9201fc0ef007e579c03d403f801a03bc1c8864d011600fc0e696cd05ea00d40048015000e038c59e887716762d5c05788530a1a01dca4b87970f3620cc09a83f505fe358a077c00d007e07340fb80090722022c12880070c9a1bac37786270c56501435686bb0b22032c03d80f30456143406680af1675033629296bf035e00aa057c6c905ea214c59e8c2d19261e5c3cd883307ea04d203ec9fb07e901dea108ac90ad2067c635403f807e1baca02807b0dfe172c1c8808b000e038c01a85a309f62bdc5ee8543096215844538877127250845048797158a341a01fc0070c9a003400a8d990f9e341c3cb80350b960e4404580e32bce5b342d184fb05ea2f74258856116ae5b0a01cc0ef18e9003632692bf0016001c1b1864d01c600349fe804f0b123092006c00b000e0d74326864700f620b440d800d10de47440b284290c8e01ec005800706ba00041b1864d01c60fdc1fa8009004600d4a408135053e1e6c0d284e91fa63f3c12f9028801b002c003835d105a191c03d864d01c600341fb83f50012008c01a813501161e6c81680cd2041008e004814100f50036323807b0016001c0f1800b000e0d8c1ae864d0356255c0b5859d0b322cbc40b83268017008c03b807b001a002c37f864d01c600d436480390b96061c2d183f907ee2f745428543026a2e04429879b2c3100e60058035004601dc03d800d0c9a1baca78800701c6002401f8abd002a07dc01c826104da04d43da879b023900e61928038807f0024005802300ee01ec00680e30dde1bac12a80070c9a000440d86270d7600fc115850d015e04d41fa8cb1004e022c7e681a100fa42f463980df8fae31aa057c07700f6002c01a86c900461c3432680e323fe1e6c0458861116a30b473a403f905a0004004807700f6002c01a86c900460034071870d27d2001c32681cd00ea0fd409a91ff0f36022c43088b51b9a39d457b85351859008e006800b0dde1bac003864d004618ac31486bb103608a455e81830399008e023800d0c9a002c37594f10e1a09340038065015e0b8416e8023106600fc55e87ff04ca098406586450e9607dc43781b70b96299c2a440af801600d4023807700f61c3437f80e3026a02c43cd808b0b46172c2b084b117ba5b0c2a1407781c6002c38693e90dd619342c486d3280a204c2db400d81c6002c38693e90dd6003494594f30c8d0036071864d00161bac03d800d29e618ac3f780770b9600d42d18af717ba2a14646854280ef193400586eb01c6013400694f30c52164435d86ad0e1a03d40788a53015e098490481f2801b01ec00580e3009a1bfc00685cb01be280401a85a315ee2f7454285430ad221dc42994210a2a1e6c03b40df801a002c375864d0c56206c0ae400d8016038c02686eb0c9a03c406086290d7632c4326800b0dd618a435d86ef14e9002e071800d022e04a4005402380025a52005c00b0046001c32680df10660fd408b800904aa5b3409a80352bce01ec42d80b50662318206fc117001a001c0c0812d028e038c006862310061ffc08b800b0c8a037c0fb4181800e07340a3c81b1579045e00580230c9a001c0718d070fde022401a40df849a09b41358cb5197902262e592bf2bce168c03d8af717ba2a146468bae810732b49df400b801a038c00581170106002c0068023000e193401f83f902de33dc9a6871d00f61ab403a93c519f1002e0068023000e1934071827d007e08b416e934d0c9a001c011800d01c609f401f822d05ba002c000807b262601d46b187cf09aa0bfa03acb15085a0c3c2cb859d072a407a01fc8331a122af2006c00d00ea1aa403a8009001a008c003864d011220cc403803f049a2af417381fd1b161f3c26a80470d76164464e81cc80eb0034326808901c6060c2c680df0e39003601180070c9a02244198807007e038c00685cb176e4bec0048075026a1264ab5851d147a579c5294075807e003410385cb0046001c32680891066200c3ff824d01c609941308263197a07dc2e780f11579003601180070c9a022441987ff007e093403a826504c60034314834519750036af3803f0046001c32680891066200c12680750612099464f826304c21ffc40380e30df2173c30f800d011626ac0a3886f28ca299c2a484e1083a4e4c2e38008828f093454b883d0ae64ab4a3181d90a9101d601180070c9a022441988030ffe201c01f824d01c601d42c486d3251616dc9f4877525a6)))) (q (q (ReplayFast.packedGroup 6 0x165c8eb40478b762c5403d403ba5ca338a018d2bf0775003e007822d19ee00c40bc817515c616ec03d8b15008e01642cc9269065600ec8e04059801e33dc116803102ea05e42dd807b162a2b8c935832b0076470a023c00f045a00c40ba8ae3141a00ee00095988063003c67b822d215242dc018907500763ecc6d9867b11da05ec3b990c3191e431c2ec88a5052d00ee01890752606032c8324031a152003c67b82f1061e19ec7d9803b217616ec018403b801e42a41788829061d003e1a9800f2152011c01d963f00dd011e007810480770144822803b215100c6518807a801f0d4c018906507ee003a018c26b068e0d4c83a835521861eec8548031098e424482590c7114a1d5c023903913ba0474492404786a610a4023816f01de3eca018c429008e0d1c1a9907506aa430c3dd809f13ba40e40b78030808f0414135834706a641d41aa90c30f7609340798fb3008e016404f89dd06fa553c81c90b101720194b2880fd005606a4711405986a603cc7d9834720ea0d5486187bb2152131c848904b218e22943ab928513a24c244ee903900ca594405886d7015d011e1a9810504d603cc7d9834720ea09241aa90c321520d9c051891f013e011c48889e90982131426390392162424405f80610746111482590c5208a431c84d877f2a6622943ab8287093e217c432872b0346066a018c0cb1f65003e11683532152056483a83552186003c85884c5025224844b280312122016408b850b04d622943e389e7218d0166854805900df02ec8634059a15259bc822803b887e426a018d0c320ea42a485884c507fa04b426e87c70856426a007c22d06a6056483a835521861eec854824d00120e6c0189091098e00ec00790c7123e59bc888954f208a02e407f84352072041403797a304d61a4a018c39b045a0a74214826b022d003e49e82490f7642a401d90c72cde411421a818b0fb21024232872b2ab2559c14d8fb32072016401880bf001d04b685484c7085204a448f8921127a259428588a5218e116484d8dad208904a61c28383218a0edc81c4117845a0d4c854815920ea0d54861904b218e22943ab8117216213142858967023b276c9424117845a0e6c93984790f1e559c86292c5207103ce11680ef86a6032e84d82b5026902ee220909a808f24944ed822d06a6056483a83552186011c032965101621b5c05780bb013f24844b2891f127a42a4214850b114a431c22a84592122426c822818b013d02ee02390a9153209dc863874d114a4a12057d0a90982131426390b121220e842a0844503e5028e3dd90a906ce26fc4ee84c520720e84858409f88d2100a04dd29500f50226369807a807710dc3ab88a500761f6a03ec08b19d901ae8d991b50b32165c7f391b71a36207c022405d9b1e179a00ac035002a01ac332800700ba029c052807b0b261e3409a872f0f0e1e6c03e883302ea0fdc589905680fb0054035800700ba029c2c98787014a04d435d86ad0d661ae4370882715ca28b202ec665002a1ab495f806b0d7601e400380831aea19f407d816f00ba01ec2c9878d0e721e1c41983170fa6247403e405d82de1acc35c86ad0b5602a42c5813507a620cc5728b50802b0944071805d1b6a05a400a809119724b9404140158cca017400a944302ea20cc0b48043018a094404184a325ca0c5c04d9604810700d42d180070105021e01a85a3000e2acc972808280bf2cac006405d8cca01e4128800701c64afc02e87d3104e207c411818301f6019406592b5027a247402f807b00fa029401981352ace2fa203ec2f5006a001c071807d011621dc04385a118d638a42508188810f39bc5dc8c6d1c561284af2407d90c2168403bc08b1cfd017e36985b680bb005433292bf000e038c068825100ba0fdc0c18365021620cc03280cb00be0b843fe8add0f2e04f43388203290a06b42868087033206a437686ff0e32333c43a8077082e022c01a82f51592214c2008bb917b239d42658dd480ef00d433280e30932022c02082f5287a39d202ec665006a168c95f800701c601740b783f9105a04d403e8731062201dc5db8083801a022c595407d9626415c3cd807b0da60274ab24077a57e038c1898013299a267436985b707764ca43b8844680830e6405d4015802a1f2c3f7866504a2001c071880d1036003408589a50306046456e8cb30196191433893f10e32333a00ac7ef04a203140218169132e128c006c665006a4afc07185a315ee2f745d78a850e2a22549df800b829a284a003c0e30c9a001c005800d00820024045801507ee0d940b481330fde00d403b86290dd6022203bc035257e172c2c4807b09f6168c57b8bdd175e15840418aae802b19340208009000e002c0068045002a038c6da87cf06ca05bc1ab404586ba05d41b14041808201ec2c4813f001a002c003864d01c601dc1b28363008a5b3440d8aac80ef1b4c2c48ca70a6d011609f800d0016001c071804529a651e41b2882d000e002c071813f001a0114a69947906ca0944020807b0da6162432685b70092594440d8420808b010403d813f001a002c00380e3014606ac03e40418116165409f804103ba003405a800b000e038c03b974d07ea0d92020c595027e003400580070c9a038c0208077013e294c1b2836304a2073440d8197008a23ea04fc09f00fb0fd460140778016) (q (ReplayFast.packedGroup 6 0xd2002c3f707f233dc0008005042a364c53e8d7d1062011a002c82d003605bc01381ef104e04640b983f707f233dc09a8001009a16ec39c807b053e01d40028a3f123a00d424c879b07f5006e00d882909f9006e1fc83f700361cc4014401b87ee0fe400d8773005336c4028401b804e093400083f707f2117c02a82750ed2006c014405598120146332817e80534b94659803b005e075c219849903c1006e1fb83f919ee093400080110035009e1fb83f919ee09340008dab1092114c0288d0104ea0f54398804d00aa006e00d8313094613d401180030cca02440138029085a165c03d4055a5ca014467b824d005e2c6c0dc404d82e605bc67c80478b7601d403d40318116373a016c65f00f500a6852832d2365009e8db832d2151008e0118027005220c40234029905a009a011c027005208b415280228053009c014802d07f233dc1b1866502fe2b4c09a882d02e100b61fc80128053209c013c027005200b402785fb01ea03dc3538027005200b432f8612805b00b43328029103e011a016c009006200a413c80268053009c35480e30cca009c014802d10661ecc009402d805a0d7433284ee805b00a43328027005a33fc67b402d808e51a468b40298cca000c013807b00520134989810d0642112c0168fe6805301ec01380db025e00a42ce916f116500a606d800300520432016d1b30b3246d2013c02d0cca009a016c187004f00240168161004e0022016c0d71f55009e0aa907e804704dc00380e30002206c413813507ea03d4013802c803b05f45c880088033022c6e64013802602ec009801d00de06c409a80fd004600640b4808d005e05dc0b481b1001a1fbc41980e3010e0acc070402f839600ea00cc13511be008c0378013026a00bcacc80fd036200744158d1713721a9c0c280eb00aa00640158ccb06be01c401a85a300fa016436b95fb0366543a02ccaf704aa01ec31980b880ab06a40f7402f80aa0d72011c135002601bc017835d00460156458882b01fd008e011801300de00bc6a080e101d604d40d8801d02d205dc0538a1f00f600d42d1879b00aa2bdc925833f0c6601f202ad4e710261e5c0d88a1f15660d7409a85a315ee015408284ab00b20e9c2a68a870919016609a81050956168c053807b0d920f0c2868bdd289a2a1202ac81300aa0f0c2a281a911e21034b2b4055aae60e9c5c7402f8026008c07080eb026a03f403781b1003a0d34017882b102626e450f847f006a168c02c8169014e015202ccaf728ba5afc9d0807d0da6126c5d795b700f500be09a88df002601bc0d8801d02ee287c41987ef0019008e009813501fa01bc0d8801d0006008c68b827119ee00bc0bb80a700f60164190806b018a00cc02d402f826a008c68b88de8047004c09a80fd00de0d7406280f70cba008c07f806f026a004c07e835d018a03dc32e8023003a06c42b181691566029c62a8a470eca00d4b0293630b4612140ea80f880470d740178a611065004e00e80130086008c07184948047004c00480e329e6294c32f802300c2027c8ec406182ce054486c40238116001c00480011036040c87682351655004e09a8009003a0184009804f009601a40e5800700ce00d4036807b00461e6c462882d201d01a64ff807b00fe00d43cd900f105a20ac0574061826a007400480e3000e03d406180f1018223145ac8831000220b41a9808b00c2040c7db401d81c600740048135178a02d407a948100d2004c01280c1118a00ec000882d06a6075c14d895480d300d400480f124da013c457806700f6022c3cd803e80cf197c2dd80a3105a02c2030c16322ae0b149254031814602c2014c12f066616648aa401d826a02ec00e81771056237a00ec0e3003a52fc09a80bb01fa03bc03781b1005203cc46f80e1198a170c01d809100d201ec69a805915260184065918c8053038c00e8135017603f4077806f03621e5c9d78067030a01cc659811f02320894aa98cb9016e1da44098031035a0e240148499200245fc04588f3242501ce95f80350b462ebc57b8bdd150a1c1c28b4067803a204c07194bf026a02ec07e80ef01c201bc0d885c300ce1ac435b86bd03b2331497483bf0105019e071801d297e02ec40985c3118604d407e806f03620404059957f010601ec2e1813519561434543808b1baa01cc6eb401d80ce20ac00e4067826a02ec07e80ef01c201bc0d888b1005e03cc2e18069198a00ea00ec0bb00de0d7409a80fd01de03840d880ff003a019c0ec8cc5031e32e40ca80d2803b04d405d806f036203f41ae80ff0b860404059801d257e5c5cb5b844682031e5c04885b5007600d42d192bf0e3a2ebc5428bdd0dfe145a07fc8ad2f02061207ec06f0216013445888ad06ba20acbc0939881df01bc07180bb01de36340d880f7140203141ae892f1a2e03cc01d86b10d761af433286a70b6e2a7a079c00d0cca5632077ccf7009e06fc1ae40bb826a05d4418882d0175032e16482b722f102fe9b692bf2d3502de05b8af913d502d69c880b526da520205dc04715e627f205cd20d02ae3f32017c02f02024632058d1d902c63fca057c10d0147059c0b0900c813f053c873406f903e209c04f806f0269027e571913323b604d416191ca80df207c037881f15c64564164914680df04d415d82bf241d0186905920d0b2e483a02cd1d923b6) (ReplayFast.packedGroup 6 0x1dc968850d1cf2007e36a80350632012a008c04d18d9003e006800b123a001c25d801e801b003c02580350c16002c1b3808b0d2e0414006807b0022002408380d9047a1a5423a876725a23a12008c00f001a01ec3198587009600d42e2800b06ce1994002801101f604240288a8700b6060c36a80d508ea0bd2028c60b01162f74595802110ee1842008c00f0c66012c01a808b0faa11dc4c987a7114e2a1c742400d80961a5c0828035002200340288126801b003c0258697020a004401a85c50e121c4c005808b0fea00847048a13142e05344ca805f0c321a744d481ff001a24745438e4a80bf012c3fa8697020a004432f86d3001603ec006805b83ae19f2028c08b001624745438e511d0a4dec9aa8c748023003c32f86d3009600d42e9860b0016022c004810701b218d434a801121ce13e472892fb2a5100460458af500160d9c09c97751b4e075c8538ee3273e13e42848e510a7604c47658c9f1f2a0c1c3d6801100ca29e2019c08b0071009e11983d6801f022c071800f001219940258e77006a382450987a712fe009c95f88b4804f022c0718e77004200d45b5804a801f012c04580e31cee003c03d85cd132a285c7048034801f003c04580e31cee002c32f891d257e391c01a91851169003e071805680170d9c005805b0c1600cc00480e30116012c0078e291c661a5401a400f86ce002c00781cb00b6182c019800901c6022c0138e7700422ff42768a17026a26542e6809a804f038c00586d5001e13fc025836700b6182c019974b1b4e072c004808b0b8a036431a8aeb004e3a1402f89931316014494885e50ad2228c03d865f214d017e31a804b020e17444b9807b0b0a197c77180350d7e214c6d290c080a31e9c4bf8b6b0069009e08787cc801f0d9c005805b0c1600cc00480e30272003c0138bdd15ee0144010865f2f6e01ea028c3670a92041c0138af700a243ba019c6d50116199401a871d0b46012c37686ef0d2e041402f86d5039615c46148d752b4a00cc066400f846a003c004405b80b6001c03b4061814a002202dc00b0116001c570805b00122a1c01a8e790b46012c09d807c80b7022c0038e2b0a62002c11a807d0096016c08786970209016e0e586d50096022c0038e79063200d2010c8950095002e00580210012022c59e4021811638cc63a80210095002e025808b0016001c7158c6d009a0086543803510f20bd2005c71501161fd40058c4d10f614c407188b707ae284c5758009150e012c01a82f5112a0532005c715011600840718e290096225411e8009150e00d417a800b1c1100860258021150e0132010c7f5006a0bd4250802080b3532cae84057846a2bda02ac23500f90146298852f17b9013e2848022809b08f4004404b809a022c0718e75000e2ee42e284ff17b21c54025804f150e4e5cbd08e831c9e0e4c718866900a9013e04583ec8097022c5ec803510ee001c5dc804d009e31cc025808b1baa2f6401a8877000e2ee4026804f18e6038c73a8a871d06067ca8d807b255e014428685311a3a38c2028cbd90116038c73a804d150e3a0c0038bb91baa00d443b804f18e6067ca8d807b2ada22dc5098a150f4e252c3f8856728d204d4b968e31123a393c1c98152809f001433280e31cea171400386d52d9a13ec377846126c22d64ab6850d01f65d1c2c2858700f6029c05f9482809b022c0718e75000e2ee42e28bd9006a21dc004804d00a21c3402796cd021e197c00f846f00f65e544318bb70b0e55b4286824080a30024026808b01c639d40038bb909fe2f6401a88771d0619a4028807b0cbe2cec2e2871501165b3437793610a1a08bc6ea8c532f2a38c4727839300ab25640ff8fbe80a3022c0718e75000e05245dc404f81162d32026c08b167d012e1198a8480530c14014404787ce0b941d4881f06b9011636b807a807b09b43f4835c80530d743f187310e720c6c3a2874101da00a43e081db007a22bc4358446807b2014027870d1b2900a63a2802903b60d743e081910ce21d0439c85ed1b2222f2014c03d008a1d141ae87410e7222f404b81db00961d1401e8c4b077e00a41ae87c10e821ce4398831b1b1a361c04082a11952199438684231a223082022c1db00960d7407585fb051240aca7c81b8807b0d740ed87410e8a1ce40a287e28053025c0ed835d005201141df83c106ba00f43f14045a9e621443f2402986ba207c177813503da28ec8a58b9f1f9d009e0458cd4802b0d741b2801501b6038c6da401586ba0d940628015009e10ea00ac01506ca40ac01480270376118a014c01506ba0d940628d9f08c5009e03c835d06ca0314a7c82eb03dd00561ae8365018a009c00a82eb115d0056013802910ce21a403c8023002a13d424e81b10e2222bc342804500f6015c5b1865703d6031a022c5990cb604ba014c35d06ca03146cf88ae804f01e40118015004e0d9401485bb0cc6195407a402986ba0d9406292b701c60212013c0e306ca03d403d85990cca04ba00ad137066e44dc1979166800b00140008082801f168c01a4005904e00141fc813500020fdc007882d004e00541fc83f70002003c013882d000a04d42488246804f2b4c50e92fb03ae033a00ac01502e1003e00283f7008a078c1fc8135105a1f741668642800b0fe409a83f7000a03540bc8af90986003c03d801b8f36))) (q (ReplayFast.packedGroup 6 0x5a007c00d0086012cb668061011a1bb4377801300ea13e405080112b4a1012006c04b01c64afc00a800d00ea008c002805d017e029c04e8021006a01d400782f501ba1f5c42980030f9242ba006c04b257e02dc004800d0172020c09a8017802a022c01a82f510a600cc9b589cf096a007c4f88b7b0a21003605b800900f202fc04e80a701f6179c03580e3257e005400b800d0032008636a809900d1006695f808b003252bc2a1401981160064119801d811631ac062806e803333b42d08cea801b4afc00a808b2d9a0bd400685a1004e33aa00bc049012e027c004400d801a00560718017003a00bc00a803f0032027c01e8021000a06c401a804b198a00940589395007602ec008808f09f2004a012c00b011636fc0128879186d00fe00b802f257e007400c80150016022c01f8dbf1b9a00141b2803504c24fa409a849f008100fe05b80b1017d00f600c80a30142001405f402f802e02d200ec017016a005c010801d0095008695f80190016022c6e88ae7016e02c405d80c305e9007601a801701c60064005808b003a5214af180fb0162029405480a300ca3734018802b013e001400480790b42021a00ec017000a1f4c2868c33002e002c045801d004202ea00ec7d30a1a30cc00b800b0116007405f80218162375a00ed2bf002e02bc972801906b2027c05087e9003a019c015401d811a016200cc0750046012c07180b5000a4afc02e803500321f4c00e80bf2bc63634021850d005e0bd46198b7700d9007607180b5257e001401a80190f92012c03a80230016022c05880af0d9637444298e8e8033017402580750046000c08587d7003222d40f288530a1a14444304017802a022c07180210daa043c025803d2f2a00040088017112e024c00e8135006a1b243cd896b1d0a38b4293949c807b0084087800b0116374401a80258116002c025896b1bae070c008402181d2002c04580450002038c1bf82f5006a012c03e8011004a0084180803c8043012c33480e3000e022c03a80d7047a01b4635806f004218d43eb86dc804b00d417a804b00fa0044103853d118200940718001002e022c01f823d0d821fb406f8430807f000463f8301017a227402f957f10d63024056402581c6000400b82f5006a001c025804f00fa0044103853d0602015414288c1007a32f40128077077a0224016807a804b012c0718001002e0bd401a808b007e1e6c09a807d017a004200bc025002e54d42f3401f80ea13e404a40158096026c000853f00c600d400f81d700a606c4040801100fa0bd4366870d002a06343514015800206c4071804f002a2c6c3ba95051a36103c5ed408180c6007c97d89f12d3204ac027810b0159014e04d8063006a007c059805305ea020403ec8530cd21c2c0718007011607fc11e8897262e01bc5988c6a80a7038c366870d2e3a49d48158053110e01f2059c1d7013614fc0598825257d02ce20787808137012c01a801f0116002c61b80e91ba24d54040c91d002101f638686cd005a1c72022c23d186d007e0eb800b01161b54968828b1ba201946eb8bdf0a1a007a00ec1cb024a011403e96bf03e206bca9a8a33003901f60e58125008a01f4040806980d200aa04ac9f1002101d6284804a8063002c01840738d621aec04a401980160062035c0b7016602fa034c1a901910126024809680c702c4aef401180c6022c03480110182067c005809b01c606d40358021006a012c063919710f2309c5aa87970fae01d425a846f1a6204d2034c0b5257d018e11e801180d6018c02580110182043c34b87c68023018c025803501c606d444a871500d2004411a814d00e6284c5c38cc6818f030436288770e2a012c200814d26dd03060458e4a802302d4008409b81163712008c04b0daa026c0348005001202ec060808b00161a5c0278dc50f8e027c0538010813702d48d2809b0f8e02e404c81b5257e025c025846f0116392c42e856910de492204dc09b0172026403c80b52d9a4afc3878e4b036a025c062800701c90316adb82171779030e0468099039602c401d409b811a026403480c3039600ec06280b1005606a404d9484818b028c01d40c3846e01ca048c07b2bf20242056c13f015900260c38008817f060c00440bb830a0022043c0870011020e04180088173056c00440b787d2002205ac665001102ce09180088163047c004408f811e0022057c169001102a608c8008814f046c00440a582420022051c113001102860708008813f039c004408d811a002204cc0990011027608a8008800b0014004409b840606b204bc5950af901ee2df807a812b16dc03d40918b7201ea043c09d00f502163d9807a810702a403d4081812a01ea03ec0a100f501de2c5807a80eb022c70f40738116337a037c08b18d901b60458c7480d7022c728406981162b1a033c08b15e901960458a9c80bf0004400405b8822074202ac6f70df203442714011ad7e00aa007c02715ed0036045805518d9002e00380510022003c006800b011601f402d8c6d039e53e41ff80771cf214d400f405b801e003402ac23300f901460828697009500460038009001e003402a400f801a002c003800f123a0392007c04b001a001c03b852b0116003c54380351b4239e2007c00d000e022c0078010809b01ec9578008801f0034045800715c2003c00581d7198e) (q (ReplayFast.packedGroup 4 0x40094017846a33aa009c005002a002c0458235197d00460028235002a002c0458cbf0002004400a800d0116301401a866b0d9a002c65f8a6d0e1a1b440af81b31e6a004c09a879b000a01fc0718ceb110e036431c9495031a281c7d8401384c20f9c014845b0e9658cc14687851ce2073c0e48887146e109a008c005002a022c0078cef000e038c676814919d5003e11a8004801b08f400240098116001c0718e6e800b02d400a800b01164afc071800d197e37346e8804b000a002c0458007006200d44298233186e018405c81350036167a002c08b0016005400680e31b9a012c95f8dd1006a002406a804f0142027c0038005006202ec23a813d011201c40484009800a0022006c00f001a012c02780a1013e02dc05d80a7002613e40088019257e005a00cc6d52d9a5afc37686ef2b4a00aa00bc04b009e02dc00b80190269004e025804f00260066130804705dd003e006804b01c6003c00c80d5257e00d417a821b033e00740418012803b01e495f8049000e007200cc00f001a010c02592bf01c60dfc03a84f901420044010804d05ea006464a82270fa6008c1298110804700d44298301002a022c26e80390a1a591a00cc0750031008603a804b09f20044180800d0142010c37686ef00b656940158019811e04d4007804b257e) (ReplayFast.packedGroup 3 0x5101c6001c025800501ae01d43608001214e006c3eb88250005000600080050c7218dc0044001800e001406b8075006e1b040168013214e00040b3907e800f004401b8005002a022c00b800d021e001400380150116003c676863501b20064008802d0096002c0098035001a00840448cef0ac21b144c6856700e607cc0cc801d0436007c242400b802200d43cb8019001a0084025802d000a0054005808b07fe08d465f8cef003a54a4242801f1651008604280ab02950076002801501164afc11a952926d633ba00dc005002a015a006c00d000a00540458eea8033)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38504 : (runProg 6 (evenMask 217) (s38504,get4 s38504 0) p38504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h112 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have u124 := (R u128 (R u120 (R u112 Z3307 112) 120) 128)
  have u96 := (R u128 (R u120 (R u112 Z3310 112) 120) 128)
  have good : Claims4 f s38504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z2817 120),(R (R Z6839 u92 92) u94 94),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z3868,(R Z7697 u94 94),(R u45 Z634 45)⟩,⟨Z1267,Z4922,Z1267,Z1267⟩,⟨Z1991,(R (R Z5615 u96 96) u126 126),Z1991,Z1991⟩⟩,⟨⟨Z161,(R (R Z3047 u124 124) u127 127),Z6974,Z161⟩,⟨Z958,(R Z4248 u126 126),Z958,Z958⟩,⟨Z1404,(R Z5033 u124 124),Z1404,Z1404⟩,⟨Z2180,(R (R Z5776 u96 96) u124 124),Z2180,Z2180⟩⟩,⟨⟨Z305,Z3488,(R Z7218 u94 94),Z305⟩,⟨Z1070,(R Z4616 u126 126),Z1070,Z1070⟩,⟨Z1534,(R Z5290 u126 126),Z1534,Z1534⟩,⟨(R u45 Z2334 45),Z6182,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z402,Z3641,(R Z7523 u92 92),Z402⟩,⟨Z1161,Z4802,Z1161,Z1161⟩,⟨Z1781,Z5434,Z1781,Z1781⟩,⟨(R u49 Z2591 49),(R Z6586 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z2878 120),Z6869,(R u65 Z27 65)⟩,⟨Z750,Z3976,(R Z7750 u92 92),Z750⟩,⟨Z1302,Z4954,Z1302,Z1302⟩,⟨Z2035,Z5655,Z2035,Z2035⟩⟩,⟨⟨Z182,(R (R Z3153 u126 126) u127 127),(R Z6999 u92 92),Z182⟩,⟨Z986,Z4388,Z986,Z986⟩,⟨Z1423,(R Z5198 u96 96),Z1423,Z1423⟩,⟨(R u43 Z2218 43),(R Z5827 u127 127),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z335,Z3522,Z7406,Z335⟩,⟨Z1099,(R Z4682 u124 124),Z1099,Z1099⟩,⟨Z1582,Z5319,Z1582,Z1582⟩,⟨(R u49 Z2491 49),Z6358,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z475,Z3712,Z7572,Z475⟩,⟨Z1182,Z4827,Z1182,Z1182⟩,⟨Z1859,Z5475,Z1859,Z1859⟩,⟨(R Z2651 u56 56),Z6713,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2928 113),Z6905,(R u1 Z45 1)⟩,⟨(R u16 (R u14 Z791 14) 16),Z4068,(R Z7774 u94 94),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1320,Z4979,Z1320,Z1320⟩,⟨Z2076,(R (R Z5705 u124 124) u126 126),Z2076,Z2076⟩⟩,⟨⟨(R u65 Z221 65),Z3320,Z7025,(R u65 Z221 65)⟩,⟨Z1003,(R Z4508 u126 126),Z1003,Z1003⟩,⟨Z1466,Z5229,Z1466,Z1466⟩,⟨Z2242,Z5982,Z2242,Z2242⟩⟩,⟨⟨Z354,Z3560,(R Z7434 u92 92),Z354⟩,⟨Z1115,Z4740,Z1115,Z1115⟩,⟨(R Z1619 u96 96),Z5357,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3773,Z7613,(R Z511 u78 78)⟩,⟨Z1198,Z4851,Z1198,Z1198⟩,⟨Z1889,Z5526,Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z6760,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2970,(R Z6950 u94 94),(R u1 Z100 1)⟩,⟨Z920,Z4192,Z7803,Z920⟩,⟨(R Z1358 u94 94),Z5006,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u112 Z2093 112),(R (R Z5750 u124 124) u126 126),(R u112 Z2093 112),(R u112 Z2093 112)⟩⟩,⟨⟨Z276,Z3388,(R Z7133 u92 92),Z276⟩,⟨Z1031,(R Z4562 u96 96),Z1031,Z1031⟩,⟨(R Z1515 u94 94),Z5262,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),Z6074,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u16 Z370 16),Z3598,Z7464,(R u16 Z370 16)⟩,⟨(R Z1145 u94 94),Z4776,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5389 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z6518,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z571 16),Z3825,(R Z7658 u94 94),(R u16 Z571 16)⟩,⟨(R Z1225 u56 56),(R Z4875 u127 127),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1965,(R Z5574 u124 124),Z1965,Z1965⟩,⟨(R u120 Z2763 120),Z6803,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2832,(R Z6844 u92 92),(R u1 Z8 1)⟩,⟨(R u109 Z663 109),Z3876,(R (R Z7733 u92 92) u94 94),(R u109 Z663 109)⟩,⟨Z1279,(R Z4934 u124 124),Z1279,Z1279⟩,⟨Z1995,Z5626,Z1995,Z1995⟩⟩,⟨⟨Z166,(R Z3074 u64 64),Z6978,Z166⟩,⟨Z967,(R Z4274 u96 96),Z967,Z967⟩,⟨(R Z1410 u92 92),(R Z5039 u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2201,(R (R (R Z5787 u96 96) u124 124) u127 127),Z2201,Z2201⟩⟩,⟨⟨Z320,Z3495,(R Z7239 u94 94),Z320⟩,⟨Z1077,Z4628,Z1077,Z1077⟩,⟨(R u14 Z1539 14),(R Z5300 u124 124),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6198 u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z406,Z3671,(R Z7531 u94 94),Z406⟩,⟨Z1165,(R Z4810 u124 124),Z1165,Z1165⟩,⟨(R u107 Z1815 107),Z5455,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R Z6594 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2882 120),Z6874,(R u65 Z32 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4008,(R Z7756 u92 92),(R (R Z772 u80 80) u111 111)⟩,⟨Z1307,Z4958,Z1307,Z1307⟩,⟨(R Z2044 u111 111),(R Z5664 u96 96),(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩,⟨⟨Z186,(R Z3180 u64 64),(R Z7004 u94 94),Z186⟩,⟨Z991,(R Z4412 u124 124),Z991,Z991⟩,⟨Z1427,(R Z5206 u126 126),Z1427,Z1427⟩,⟨(R u43 Z2225 43),(R Z5840 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z342,Z3531,(R Z7414 u94 94),Z342⟩,⟨Z1103,(R Z4690 u127 127),Z1103,Z1103⟩,⟨Z1586,(R Z5325 u126 126),Z1586,Z1586⟩,⟨(R u49 Z2499 49),Z6378,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z488,Z3718,Z7584,Z488⟩,⟨Z1186,Z4831,Z1186,Z1186⟩,⟨Z1870,(R Z5485 u124 124),Z1870,Z1870⟩,⟨(R u120 Z2660 120),(R Z6721 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2946,Z6932,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4084 u96 96),(R Z7780 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1324,(R Z4989 u126 126),Z1324,Z1324⟩,⟨(R u120 Z2081 120),(R Z5710 u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩⟩,⟨⟨(R u65 Z231 65),Z3324,Z7031,(R u65 Z231 65)⟩,⟨Z1007,(R Z4516 u96 96),Z1007,Z1007⟩,⟨Z1477,(R Z5237 u96 96),Z1477,Z1477⟩,⟨(R u43 Z2250 43),Z6002,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u16 Z358 16),Z3574,(R Z7445 u92 92),(R u16 Z358 16)⟩,⟨Z1124,Z4744,Z1124,Z1124⟩,⟨(R (R Z1623 u96 96) u127 127),(R Z5370 u124 124),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u113 Z2519 113),(R Z6454 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3795,Z7628,(R u107 Z542 107)⟩,⟨Z1203,(R Z4858 u127 127),Z1203,Z1203⟩,⟨(R u109 Z1924 109),(R Z5541 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z6783 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2992,Z6959,(R u65 Z117 65)⟩,⟨Z924,Z4208,Z7823,Z924⟩,⟨Z1362,(R Z5012 u96 96),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5758 u96 96) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z286,Z3432,(R Z7140 u94 94),Z286⟩,⟨Z1038,(R Z4567 u96 96),Z1038,Z1038⟩,⟨Z1520,(R Z5268 u96 96),Z1520,Z1520⟩,⟨(R u109 Z2314 109),Z6094,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z380,Z3606,Z7474,Z380⟩,⟨Z1149,(R Z4783 u127 127),Z1149,Z1149⟩,⟨Z1742,(R Z5400 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R (R Z6534 u92 92) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3845,Z7663,(R u16 Z582 16)⟩,⟨Z1230,(R Z4881 u126 126),Z1230,Z1230⟩,⟨Z1973,Z5590,Z1973,Z1973⟩,⟨(R u120 Z2773 120),Z6811,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2870 120),(R Z6852 u94 94),(R u65 Z19 65)⟩,⟨(R u14 Z677 14),Z3881,(R (R Z7737 u92 92) u94 94),(R u14 Z677 14)⟩,⟨Z1286,Z4939,Z1286,Z1286⟩,⟨Z2017,(R Z5635 u124 124),Z2017,Z2017⟩⟩,⟨⟨Z174,(R Z3078 u64 64),Z6987,Z174⟩,⟨Z971,(R Z4304 u124 124),Z971,Z971⟩,⟨Z1415,(R Z5045 u126 126),Z1415,Z1415⟩,⟨Z2205,(R Z5804 u124 124),Z2205,Z2205⟩⟩,⟨⟨Z325,Z3501,(R Z7255 u92 92),Z325⟩,⟨Z1090,(R Z4644 u126 126),Z1090,Z1090⟩,⟨Z1574,(R (R Z5311 u124 124) u127 127),Z1574,Z1574⟩,⟨(R u109 Z2360 109),Z6226,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z437 65),Z3680,(R Z7536 u94 94),(R u65 Z437 65)⟩,⟨Z1173,Z4814,Z1173,Z1173⟩,⟨(R u107 Z1828 107),(R Z5464 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),Z6638,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R u120 Z2886 120) 128),Z6889,(R u1 Z37 1)⟩,⟨(R Z776 u111 111),Z4026,(R Z7763 u92 92),(R Z776 u111 111)⟩,⟨Z1311,(R Z4965 u127 127),Z1311,Z1311⟩,⟨Z2049,(R (R Z5670 u96 96) u126 126),Z2049,Z2049⟩⟩,⟨⟨Z190,(R Z3232 u64 64),Z7011,Z190⟩,⟨Z995,(R Z4430 u96 96),Z995,Z995⟩,⟨Z1431,Z5213,Z1431,Z1431⟩,⟨(R u107 Z2230 107),(R (R Z5860 u124 124) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z346,Z3547,(R Z7424 u92 92),Z346⟩,⟨Z1107,(R (R Z4728 u124 124) u127 127),Z1107,Z1107⟩,⟨Z1590,(R Z5337 u124 124),Z1590,Z1590⟩,⟨(R u113 Z2507 113),Z6402,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z500,Z3735,(R Z7597 u94 94),Z500⟩,⟨Z1190,(R Z4837 u127 127),Z1190,Z1190⟩,⟨Z1879,(R (R Z5506 u124 124) u126 126),Z1879,Z1879⟩,⟨Z2670,Z6725,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2957,(R Z6937 u94 94),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4098,(R Z7785 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1330,Z4994,Z1330,Z1330⟩,⟨(R u120 Z2085 120),(R (R Z5716 u96 96) u127 127),(R u120 Z2085 120),(R u120 Z2085 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3352,(R Z7086 u94 94),(R u65 Z239 65)⟩,⟨Z1016,Z4532,Z1016,Z1016⟩,⟨Z1504,(R Z5246 u127 127),Z1504,Z1504⟩,⟨(R u107 Z2272 107),Z6030,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u16 Z362 16),Z3582,(R Z7451 u92 92),(R u16 Z362 16)⟩,⟨Z1131,(R Z4750 u127 127),Z1131,Z1131⟩,⟨(R u16 Z1631 16),(R Z5375 u96 96),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3810,(R Z7647 u92 92),(R u107 Z551 107)⟩,⟨Z1209,(R Z4862 u96 96),Z1209,Z1209⟩,⟨Z1939,(R Z5545 u96 96),Z1939,Z1939⟩,⟨Z2731,Z6789,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2997 u126 126),Z6964,(R u65 Z127 65)⟩,⟨Z930,Z4228,Z930,Z930⟩,⟨Z1371,(R (R Z5018 u96 96) u124 124),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5762 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3452,Z7163,(R Z295 u78 78)⟩,⟨Z1042,(R (R Z4582 u96 96) u126 126),Z1042,Z1042⟩,⟨(R u14 Z1525 14),(R (R Z5274 u96 96) u124 124),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u109 Z2322 109),Z6126,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z386,Z3616,Z7483,Z386⟩,⟨Z1153,(R Z4789 u96 96),Z1153,Z1153⟩,⟨Z1768,(R (R Z5416 u124 124) u127 127),Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R Z6554 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3858,Z7671,(R Z613 u80 80)⟩,⟨(R u120 Z1237 120),(R Z4887 u126 126),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1982,(R Z5598 u96 96),Z1982,Z1982⟩,⟨Z2801,(R Z6819 u92 92),Z2801,Z2801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u120 Z2874 120) 128),Z6861,(R u65 Z23 65)⟩,⟨(R u14 Z688 14),Z3885,(R Z7742 u92 92),(R u14 Z688 14)⟩,⟨Z1293,Z4946,Z1293,Z1293⟩,⟨Z2022,(R Z5642 u127 127),Z2022,Z2022⟩⟩,⟨⟨Z178,(R u45 Z3119 45),(R Z6995 u92 92),Z178⟩,⟨Z982,(R Z4362 u126 126),Z982,Z982⟩,⟨Z1419,(R (R Z5056 u126 126) u127 127),Z1419,Z1419⟩,⟨(R u43 Z2213 43),Z5817,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z331,Z3512,Z7399,Z331⟩,⟨Z1095,(R Z4662 u124 124),Z1095,Z1095⟩,⟨Z1578,Z5315,Z1578,Z1578⟩,⟨(R u128 (R u112 Z2473 112) 128),Z6334,(R u128 (R u112 Z2473 112) 128),(R u128 (R u112 Z2473 112) 128)⟩⟩,⟨⟨Z459,Z3696,(R Z7568 u92 92),Z459⟩,⟨Z1178,Z4820,Z1178,Z1178⟩,⟨Z1850,(R (R Z5470 u96 96) u124 124),Z1850,Z1850⟩,⟨Z2636,Z6674,Z2636,Z2636⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u49 Z2908 49),Z6896,(R u1 Z41 1)⟩,⟨(R u16 Z782 16),(R Z4042 u126 126),(R Z7770 u94 94),(R u16 Z782 16)⟩,⟨Z1315,Z4973,Z1315,Z1315⟩,⟨Z2062,Z5681,Z2062,Z2062⟩⟩,⟨⟨Z194,Z3237,Z7018,Z194⟩,⟨Z999,(R Z4460 u124 124),Z999,Z999⟩,⟨Z1435,(R Z5221 u127 127),Z1435,Z1435⟩,⟨(R u107 Z2238 107),Z5907,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z350,Z3553,Z7428,Z350⟩,⟨Z1111,Z4735,Z1111,Z1111⟩,⟨Z1609,(R Z5349 u124 124),Z1609,Z1609⟩,⟨(R u113 Z2511 113),Z6418,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3763,(R Z7601 u94 94),(R Z507 u78 78)⟩,⟨Z1194,(R Z4846 u124 124),Z1194,Z1194⟩,⟨Z1885,(R Z5518 u124 124),Z1885,Z1885⟩,⟨(R u49 Z2682 49),Z6742,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨Z88,Z2962,Z6942,Z88⟩,⟨Z905,(R Z4112 u124 124),(R Z7792 u94 94),Z905⟩,⟨Z1353,(R Z5001 u127 127),Z1353,Z1353⟩,⟨(R u120 (R u112 Z2089 112) 120),(R Z5730 u126 126),(R u120 (R u112 Z2089 112) 120),(R u120 (R u112 Z2089 112) 120)⟩⟩,⟨⟨(R u14 Z262 14),Z3373,(R Z7109 u94 94),(R u14 Z262 14)⟩,⟨Z1022,(R Z4552 u127 127),Z1022,Z1022⟩,⟨Z1509,(R Z5255 u124 124),Z1509,Z1509⟩,⟨(R u45 Z2299 45),Z6054,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z366,Z3591,(R Z7456 u94 94),Z366⟩,⟨Z1140,Z4772,Z1140,Z1140⟩,⟨(R u16 Z1639 16),(R (R Z5381 u96 96) u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2528 49),(R Z6498 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3816,(R Z7654 u94 94),(R u107 Z558 107)⟩,⟨Z1218,Z4868,Z1218,Z1218⟩,⟨Z1955,Z5552,Z1955,Z1955⟩,⟨(R Z2755 u56 56),(R Z6797 u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨Z141,(R u43 Z3009 43),Z6968,Z141⟩,⟨Z934,(R Z4244 u124 124),Z934,Z934⟩,⟨Z1397,(R Z5026 u124 124),Z1397,Z1397⟩,⟨Z2175,(R Z5768 u96 96),Z2175,Z2175⟩⟩,⟨⟨(R Z299 u78 78),Z3462,Z7200,(R Z299 u78 78)⟩,⟨Z1064,Z4600,Z1064,Z1064⟩,⟨(R u14 Z1529 14),(R Z5283 u126 126),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u109 Z2326 109),Z6150,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z395,Z3632,(R Z7503 u94 94),Z395⟩,⟨Z1157,(R Z4796 u124 124),Z1157,Z1157⟩,⟨Z1774,(R Z5421 u96 96),Z1774,Z1774⟩,⟨Z2575,(R Z6577 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3862,Z7678,(R (R Z617 u80 80) u92 92)⟩,⟨(R u120 Z1246 120),(R Z4893 u127 127),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1987,(R Z5609 u96 96),Z1987,Z1987⟩,⟨(R Z2810 u56 56),Z6824,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z2819 120),(R Z6840 u92 92),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z3873,(R Z7701 u94 94),(R u109 Z657 109)⟩,⟨Z1275,Z4923,Z1275,Z1275⟩,⟨Z1992,(R (R Z5616 u96 96) u127 127),Z1992,Z1992⟩⟩,⟨⟨Z162,Z3067,Z6975,Z162⟩,⟨Z959,(R Z4250 u127 127),Z959,Z959⟩,⟨(R Z1407 u92 92),(R Z5034 u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2195,(R (R Z5777 u96 96) u126 126),Z2195,Z2195⟩⟩,⟨⟨Z308,Z3489,(R Z7229 u94 94),Z308⟩,⟨Z1071,(R Z4620 u127 127),Z1071,Z1071⟩,⟨(R u14 Z1535 14),(R Z5291 u127 127),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u45 Z2335 45),Z6186,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z403 u80 80),Z3652,(R Z7525 u92 92),(R Z403 u80 80)⟩,⟨Z1162,(R Z4803 u96 96),Z1162,Z1162⟩,⟨Z1782,(R Z5444 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2602 113),(R Z6587 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 Z2879 120),Z6870,(R u65 Z28 65)⟩,⟨Z761,Z3996,(R Z7751 u92 92),Z761⟩,⟨Z1304,Z4955,Z1304,Z1304⟩,⟨Z2038,(R Z5661 u126 126),Z2038,Z2038⟩⟩,⟨⟨Z183,Z3167,(R Z7001 u94 94),Z183⟩,⟨Z988,Z4392,Z988,Z988⟩,⟨Z1424,Z5201,Z1424,Z1424⟩,⟨(R u43 Z2222 43),(R (R Z5835 u124 124) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z336,Z3524,Z7407,Z336⟩,⟨Z1100,(R Z4684 u124 124),Z1100,Z1100⟩,⟨Z1583,Z5320,Z1583,Z1583⟩,⟨(R u49 Z2492 49),(R Z6362 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u14 Z477 14),Z3713,Z7573,(R u14 Z477 14)⟩,⟨Z1183,(R Z4828 u96 96),Z1183,Z1183⟩,⟨Z1861,(R Z5478 u124 124),Z1861,Z1861⟩,⟨Z2652,Z6716,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2934 113),(R Z6908 u94 94),(R u65 Z62 65)⟩,⟨(R (R u16 Z802 16) u48 48),Z4076,(R Z7776 u94 94),(R (R u16 Z802 16) u48 48)⟩,⟨Z1321,(R Z4981 u96 96),Z1321,Z1321⟩,⟨(R u112 Z2077 112),(R (R Z5707 u126 126) u127 127),(R u112 Z2077 112),(R u112 Z2077 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3321,Z7027,(R u65 Z225 65)⟩,⟨Z1004,(R Z4510 u127 127),Z1004,Z1004⟩,⟨Z1467,(R Z5232 u124 124),Z1467,Z1467⟩,⟨(R u43 Z2244 43),Z5986,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u16 Z355 16),Z3561,(R Z7435 u94 94),(R u16 Z355 16)⟩,⟨Z1120,(R Z4741 u96 96),Z1120,Z1120⟩,⟨(R (R Z1620 u96 96) u127 127),(R Z5360 u124 124),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R u113 Z2516 113),Z6438,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3774,Z7618,(R u43 Z522 43)⟩,⟨Z1199,Z4853,Z1199,Z1199⟩,⟨Z1890,(R Z5531 u127 127),Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z6779,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2971,Z6952,(R u1 Z101 1)⟩,⟨Z921,Z4200,Z7806,Z921⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5009 u124 124),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u120 Z2094 120),(R Z5753 u96 96),(R u120 Z2094 120),(R u120 Z2094 120)⟩⟩,⟨⟨Z277,Z3390,(R Z7137 u94 94),Z277⟩,⟨Z1034,(R Z4564 u96 96),Z1034,Z1034⟩,⟨(R Z1516 u94 94),(R Z5265 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),Z6078,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u16 Z371 16),Z3601,Z7466,(R u16 Z371 16)⟩,⟨(R Z1146 u94 94),Z4778,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5391,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z6522,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3830,Z7660,(R u16 Z576 16)⟩,⟨(R Z1226 u56 56),Z4876,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1966,(R Z5575 u126 126),Z1966,Z1966⟩,⟨(R u120 Z2764 120),Z6806,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2839 u127 127),(R Z6849 u94 94),(R u1 Z9 1)⟩,⟨(R u109 Z664 109),Z3878,(R (R Z7734 u92 92) u94 94),(R u109 Z664 109)⟩,⟨Z1281,(R Z4935 u126 126),Z1281,Z1281⟩,⟨Z1996,(R Z5629 u124 124),Z1996,Z1996⟩⟩,⟨⟨Z167,(R Z3075 u64 64),Z6979,Z167⟩,⟨Z968,(R Z4276 u96 96),Z968,Z968⟩,⟨(R Z1411 u92 92),(R Z5040 u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2202,(R (R (R Z5788 u96 96) u126 126) u127 127),Z2202,Z2202⟩⟩,⟨⟨Z321,Z3496,(R (R Z7248 u92 92) u94 94),Z321⟩,⟨Z1082,(R Z4638 u124 124),Z1082,Z1082⟩,⟨Z1541,(R Z5301 u126 126),Z1541,Z1541⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6206,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3672,(R Z7533 u94 94),(R u1 Z414 1)⟩,⟨Z1166,(R Z4811 u126 126),Z1166,Z1166⟩,⟨(R u107 Z1818 107),Z5458,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),Z6614,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u120 Z2883 120) 128),Z6875,(R u65 Z34 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4012 u96 96),(R Z7757 u92 92),(R (R Z773 u80 80) u111 111)⟩,⟨Z1308,Z4960,Z1308,Z1308⟩,⟨(R Z2046 u111 111),(R Z5665 u96 96),(R Z2046 u111 111),(R Z2046 u111 111)⟩⟩,⟨⟨Z187,(R Z3181 u64 64),(R Z7005 u94 94),Z187⟩,⟨Z992,(R Z4414 u126 126),Z992,Z992⟩,⟨Z1428,(R Z5207 u127 127),Z1428,Z1428⟩,⟨(R u107 Z2226 107),(R Z5841 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z343,Z3540,Z7417,Z343⟩,⟨Z1104,(R Z4692 u127 127),Z1104,Z1104⟩,⟨Z1587,(R Z5326 u127 127),Z1587,Z1587⟩,⟨(R u49 Z2502 49),Z6382,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z489,Z3719,(R (R Z7588 u92 92) u94 94),Z489⟩,⟨Z1187,Z4832,Z1187,Z1187⟩,⟨Z1873,(R Z5486 u126 126),Z1873,Z1873⟩,⟨(R u120 Z2661 120),(R Z6722 u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2947,Z6933,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4088,(R Z7782 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1325,Z4991,Z1325,Z1325⟩,⟨Z2082,(R Z5711 u96 96),Z2082,Z2082⟩⟩,⟨⟨(R u65 Z232 65),Z3325,Z7032,(R u65 Z232 65)⟩,⟨Z1008,Z4520,Z1008,Z1008⟩,⟨Z1489,Z5241,Z1489,Z1489⟩,⟨(R u43 Z2252 43),Z6006,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z359,Z3575,(R Z7448 u92 92),Z359⟩,⟨Z1125,Z4745,Z1125,Z1125⟩,⟨Z1626,(R Z5371 u126 126),Z1626,Z1626⟩,⟨(R u113 Z2521 113),(R Z6458 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3797,(R (R Z7643 u92 92) u94 94),(R u107 Z545 107)⟩,⟨Z1204,(R Z4859 u96 96),Z1204,Z1204⟩,⟨(R u109 Z1925 109),(R Z5542 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z6784 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z2993 u124 124) u126 126),(R Z6961 u92 92),(R u65 Z118 65)⟩,⟨Z926,Z4212,Z7833,Z926⟩,⟨Z1364,(R Z5013 u96 96),Z1364,Z1364⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5759 u96 96) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z289,Z3433,(R Z7141 u94 94),Z289⟩,⟨(R Z1039 u92 92),(R Z4568 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1521,(R Z5269 u96 96),Z1521,Z1521⟩,⟨(R u109 Z2315 109),Z6118,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z382,Z3608,Z7475,Z382⟩,⟨Z1150,Z4784,Z1150,Z1150⟩,⟨Z1754,(R Z5402 u127 127),Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R Z6542 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z589,Z3847,Z7665,Z589⟩,⟨(R u120 Z1231 120),(R Z4882 u127 127),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1975,(R Z5595 u124 124),Z1975,Z1975⟩,⟨(R u120 Z2776 120),Z6812,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u120 Z2871 120) 128),Z6856,(R u65 Z20 65)⟩,⟨(R u16 (R u14 Z682 14) 16),Z3882,(R (R Z7738 u92 92) u94 94),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1287,Z4940,Z1287,Z1287⟩,⟨Z2018,(R Z5636 u126 126),Z2018,Z2018⟩⟩,⟨⟨Z175,Z3105,(R (R Z6992 u92 92) u94 94),Z175⟩,⟨Z979,(R Z4330 u96 96),Z979,Z979⟩,⟨Z1416,(R Z5046 u127 127),Z1416,Z1416⟩,⟨Z2206,(R Z5805 u126 126),Z2206,Z2206⟩⟩,⟨⟨Z328,Z3503,(R Z7257 u94 94),Z328⟩,⟨Z1091,(R Z4646 u127 127),Z1091,Z1091⟩,⟨Z1575,(R (R Z5312 u126 126) u127 127),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6298,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3682,Z7544,(R u65 Z440 65)⟩,⟨Z1175,Z4815,Z1175,Z1175⟩,⟨Z1833,(R Z5465 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6646,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z2889 120),(R Z6891 u92 92),(R u1 Z38 1)⟩,⟨(R u16 (R u14 Z778 14) 16),Z4028,(R Z7764 u92 92),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1312,Z4967,Z1312,Z1312⟩,⟨Z2050,(R (R Z5671 u96 96) u127 127),Z2050,Z2050⟩⟩,⟨⟨Z191,(R Z3234 u64 64),Z7012,Z191⟩,⟨Z996,(R Z4432 u96 96),Z996,Z996⟩,⟨Z1432,Z5216,Z1432,Z1432⟩,⟨(R u107 Z2232 107),(R (R Z5861 u124 124) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z347,Z3548,(R Z7425 u94 94),Z347⟩,⟨Z1108,(R (R Z4730 u126 126) u127 127),Z1108,Z1108⟩,⟨Z1591,(R Z5342 u96 96),Z1591,Z1591⟩,⟨(R u113 Z2508 113),Z6406,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z501,Z3737,(R Z7598 u94 94),Z501⟩,⟨Z1191,(R Z4839 u96 96),Z1191,Z1191⟩,⟨Z1882,(R (R Z5508 u126 126) u127 127),Z1882,Z1882⟩,⟨(R u120 Z2673 120),Z6726,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2958,Z6938,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4100,(R Z7787 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1341,Z4996,Z1341,Z1341⟩,⟨(R u112 Z2086 112),(R Z5722 u124 124),(R u112 Z2086 112),(R u112 Z2086 112)⟩⟩,⟨⟨Z244,Z3353,(R Z7098 u94 94),Z244⟩,⟨Z1018,(R Z4544 u124 124),Z1018,Z1018⟩,⟨Z1505,Z5247,Z1505,Z1505⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6034,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z363,Z3585,(R Z7453 u94 94),Z363⟩,⟨Z1133,Z4769,Z1133,Z1133⟩,⟨(R u16 Z1633 16),(R Z5376 u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2525 49),Z6482,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3811,(R Z7648 u92 92),(R u107 Z554 107)⟩,⟨Z1212,(R (R Z4865 u96 96) u124 124),Z1212,Z1212⟩,⟨Z1943,(R (R Z5548 u96 96) u124 124),Z1943,Z1943⟩,⟨Z2734,Z6790,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2998 u124 124) u126 126),Z6965,(R u65 Z128 65)⟩,⟨Z931,Z4230,Z931,Z931⟩,⟨Z1382,(R (R Z5019 u96 96) u126 126),Z1382,Z1382⟩,⟨Z2155,(R (R Z5765 u96 96) u124 124),Z2155,Z2155⟩⟩,⟨⟨Z296,Z3454,Z7191,Z296⟩,⟨Z1044,(R (R Z4584 u96 96) u126 126),Z1044,Z1044⟩,⟨Z1526,(R (R Z5275 u96 96) u126 126),Z1526,Z1526⟩,⟨(R u109 Z2323 109),(R Z6130 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z389,Z3617,Z7484,Z389⟩,⟨Z1154,Z4791,Z1154,Z1154⟩,⟨Z1769,Z5418,Z1769,Z1769⟩,⟨(R u113 Z2557 113),(R Z6558 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3859,Z7673,(R (R Z614 u80 80) u92 92)⟩,⟨Z1239,(R Z4888 u127 127),Z1239,Z1239⟩,⟨Z1984,(R Z5606 u126 126),Z1984,Z1984⟩,⟨Z2802,(R Z6820 u94 94),Z2802,Z2802⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u120 Z2875 120) 128),Z6863,(R u65 Z24 65)⟩,⟨(R u14 Z696 14),Z3886,(R Z7744 u92 92),(R u14 Z696 14)⟩,⟨Z1296,(R Z4949 u124 124),Z1296,Z1296⟩,⟨Z2026,(R (R Z5651 u124 124) u127 127),Z2026,Z2026⟩⟩,⟨⟨Z179,(R u45 Z3121 45),(R Z6996 u92 92),Z179⟩,⟨Z983,(R Z4364 u126 126),Z983,Z983⟩,⟨Z1420,Z5193,Z1420,Z1420⟩,⟨(R u43 Z2214 43),(R Z5821 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z332,Z3517,(R Z7401 u92 92),Z332⟩,⟨Z1096,(R Z4664 u124 124),Z1096,Z1096⟩,⟨Z1579,Z5316,Z1579,Z1579⟩,⟨(R u128 (R u112 Z2475 112) 128),Z6350,(R u128 (R u112 Z2475 112) 128),(R u128 (R u112 Z2475 112) 128)⟩⟩,⟨⟨(R u14 Z466 14),Z3707,(R Z7569 u94 94),(R u14 Z466 14)⟩,⟨Z1179,(R Z4823 u124 124),Z1179,Z1179⟩,⟨Z1853,(R (R Z5471 u96 96) u126 126),Z1853,Z1853⟩,⟨Z2648,Z6682,Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u49 Z2911 49),Z6897,(R u1 Z42 1)⟩,⟨(R u16 Z785 16),(R Z4044 u126 126),(R Z7771 u94 94),(R u16 Z785 16)⟩,⟨Z1316,(R Z4976 u124 124),Z1316,Z1316⟩,⟨(R (R Z2070 u48 48) u56 56),(R Z5685 u126 126),(R (R Z2070 u48 48) u56 56),(R (R Z2070 u48 48) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3317,Z7022,(R u1 Z195 1)⟩,⟨Z1000,(R Z4476 u96 96),Z1000,Z1000⟩,⟨Z1436,Z5223,Z1436,Z1436⟩,⟨(R u107 Z2239 107),Z5954,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z351,Z3555,Z7429,Z351⟩,⟨Z1112,Z4737,Z1112,Z1112⟩,⟨Z1610,Z5352,Z1610,Z1610⟩,⟨(R u113 Z2512 113),Z6422,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3765,(R Z7602 u94 94),(R Z508 u78 78)⟩,⟨Z1195,(R Z4847 u126 126),Z1195,Z1195⟩,⟨Z1886,(R Z5519 u126 126),Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z6751,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2963,Z6943,(R u1 Z89 1)⟩,⟨Z906,(R Z4114 u126 126),Z7797,Z906⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5002 u96 96),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u112 Z2090 112),(R Z5731 u127 127),(R u112 Z2090 112),(R u112 Z2090 112)⟩⟩,⟨⟨Z263,Z3378,Z7112,Z263⟩,⟨Z1025,(R Z4554 u96 96),Z1025,Z1025⟩,⟨Z1510,(R Z5256 u126 126),Z1510,Z1510⟩,⟨(R u45 Z2300 45),Z6058,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u16 Z367 16),Z3593,(R Z7457 u94 94),(R u16 Z367 16)⟩,⟨(R Z1142 u94 94),Z4773,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u16 Z1642 16),Z5383,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2529 49),Z6506,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z559,Z3817,(R Z7655 u94 94),Z559⟩,⟨Z1222,Z4870,Z1222,Z1222⟩,⟨Z1956,Z5559,Z1956,Z1956⟩,⟨(R Z2756 u56 56),Z6800,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨Z158,(R u43 Z3018 43),Z6969,Z158⟩,⟨Z936,(R Z4245 u126 126),Z936,Z936⟩,⟨Z1400,(R Z5027 u126 126),Z1400,Z1400⟩,⟨Z2176,(R (R Z5771 u96 96) u124 124),Z2176,Z2176⟩⟩,⟨⟨Z300,Z3465,(R Z7206 u94 94),Z300⟩,⟨Z1065,(R Z4610 u124 124),Z1065,Z1065⟩,⟨(R u14 Z1531 14),(R Z5284 u127 127),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u109 Z2327 109),Z6154,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z398,Z3633,Z7506,Z398⟩,⟨Z1158,(R Z4797 u126 126),Z1158,Z1158⟩,⟨Z1778,(R Z5429 u126 126),Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z6578 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3863,Z7683,(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1248 u96 96),(R (R Z4901 u124 124) u126 126),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z1988,(R Z5610 u96 96),Z1988,Z1988⟩,⟨(R Z2811 u56 56),Z6825,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2820 120),(R Z6842 u92 92),(R u1 Z5 1)⟩,⟨(R u109 Z659 109),Z3874,(R Z7703 u94 94),(R u109 Z659 109)⟩,⟨Z1276,(R Z4927 u96 96),Z1276,Z1276⟩,⟨Z1993,(R Z5622 u124 124),Z1993,Z1993⟩⟩,⟨⟨Z164,Z3072,Z6976,Z164⟩,⟨Z960,(R Z4252 u127 127),Z960,Z960⟩,⟨(R Z1408 u92 92),(R Z5035 u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2197,(R (R Z5778 u96 96) u127 127),Z2197,Z2197⟩⟩,⟨⟨Z309,Z3491,Z7234,Z309⟩,⟨Z1072,Z4624,Z1072,Z1072⟩,⟨(R u14 Z1536 14),(R Z5295 u124 124),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6190,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3653,(R Z7526 u92 92),(R Z404 u80 80)⟩,⟨Z1163,Z4805,Z1163,Z1163⟩,⟨Z1784,(R Z5451 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z6590 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u120 Z2880 120) 128),Z6871,(R u65 Z29 65)⟩,⟨Z764,Z3997,(R Z7754 u92 92),Z764⟩,⟨Z1305,(R Z4956 u96 96),Z1305,Z1305⟩,⟨Z2041,(R Z5662 u127 127),Z2041,Z2041⟩⟩,⟨⟨Z184,Z3176,(R Z7002 u94 94),Z184⟩,⟨Z989,Z4398,Z989,Z989⟩,⟨Z1425,Z5202,Z1425,Z1425⟩,⟨(R u43 Z2223 43),(R (R Z5836 u124 124) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z340,Z3525,Z7411,Z340⟩,⟨Z1101,(R Z4686 u126 126),Z1101,Z1101⟩,⟨Z1584,Z5321,Z1584,Z1584⟩,⟨(R u49 Z2495 49),(R Z6366 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3715,Z7574,(R u14 Z478 14)⟩,⟨Z1184,Z4829,Z1184,Z1184⟩,⟨Z1862,(R Z5479 u126 126),Z1862,Z1862⟩,⟨(R Z2653 u56 56),Z6718,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2937 113),Z6912,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4080,(R Z7777 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1322,Z4985,Z1322,Z1322⟩,⟨(R u120 Z2078 120),(R Z5708 u96 96),(R u120 Z2078 120),(R u120 Z2078 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3322,Z7028,(R u65 Z226 65)⟩,⟨Z1005,(R Z4512 u127 127),Z1005,Z1005⟩,⟨Z1468,(R Z5233 u126 126),Z1468,Z1468⟩,⟨(R u43 Z2245 43),(R Z5990 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z356,Z3566,Z7442,Z356⟩,⟨Z1121,Z4742,Z1121,Z1121⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z5363 u96 96),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u113 Z2517 113),Z6442,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3793,Z7619,(R u43 Z531 43)⟩,⟨Z1200,(R Z4856 u124 124),Z1200,Z1200⟩,⟨(R u45 Z1892 45),(R Z5532 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z6780,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2972,Z6954,(R u65 Z115 65)⟩,⟨Z922,Z4204,Z7815,Z922⟩,⟨Z1360,(R Z5010 u126 126),Z1360,Z1360⟩,⟨(R u120 (R u112 Z2095 112) 120),(R Z5754 u96 96),(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩⟩,⟨⟨Z283,Z3417,(R Z7138 u94 94),Z283⟩,⟨(R Z1036 u92 92),(R Z4565 u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1517 u94 94),(R Z5266 u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),Z6082,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z372,Z3602,Z7469,Z372⟩,⟨(R Z1147 u94 94),(R Z4781 u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5394 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z6526,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3842,Z7661,(R u16 Z577 16)⟩,⟨(R Z1227 u56 56),Z4877,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1967,(R (R Z5584 u124 124) u126 126),Z1967,Z1967⟩,⟨Z2770,(R Z6808 u92 92),Z2770,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u120 Z2868 120) 128),(R Z6850 u94 94),(R u1 Z12 1)⟩,⟨(R u16 (R u14 Z672 14) 16),Z3879,(R (R Z7735 u92 92) u94 94),(R u16 (R u14 Z672 14) 16)⟩,⟨Z1283,(R Z4936 u127 127),Z1283,Z1283⟩,⟨Z2006,(R Z5630 u126 126),Z2006,Z2006⟩⟩,⟨⟨Z172,Z3076,Z6980,Z172⟩,⟨Z969,Z4290,Z969,Z969⟩,⟨Z1412,(R Z5041 u127 127),Z1412,Z1412⟩,⟨Z2203,(R Z5793 u124 124),Z2203,Z2203⟩⟩,⟨⟨Z323,Z3498,(R Z7253 u92 92),Z323⟩,⟨Z1083,(R Z4640 u124 124),Z1083,Z1083⟩,⟨Z1572,(R Z5302 u127 127),Z1572,Z1572⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6214,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨(R u1 Z420 1),Z3675,(R Z7534 u94 94),(R u1 Z420 1)⟩,⟨Z1167,(R Z4812 u127 127),Z1167,Z1167⟩,⟨(R u107 Z1819 107),(R Z5461 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z6630,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u120 Z2884 120) 128),Z6876,Z35⟩,⟨(R (R Z774 u80 80) u111 111),Z4016,(R Z7759 u92 92),(R (R Z774 u80 80) u111 111)⟩,⟨Z1309,(R Z4963 u124 124),Z1309,Z1309⟩,⟨(R Z2047 u111 111),(R Z5666 u96 96),(R Z2047 u111 111),(R Z2047 u111 111)⟩⟩,⟨⟨Z188,(R Z3182 u64 64),(R Z7006 u94 94),Z188⟩,⟨Z993,(R Z4416 u126 126),Z993,Z993⟩,⟨Z1429,Z5208,Z1429,Z1429⟩,⟨(R u107 Z2228 107),(R (R Z5850 u124 124) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z344,Z3545,Z7418,Z344⟩,⟨Z1105,(R (R Z4722 u124 124) u126 126),Z1105,Z1105⟩,⟨Z1588,(R Z5330 u96 96),Z1588,Z1588⟩,⟨(R u49 Z2505 49),Z6386,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z495,Z3722,(R Z7591 u92 92),Z495⟩,⟨Z1188,(R Z4835 u124 124),Z1188,Z1188⟩,⟨Z1875,(R Z5487 u127 127),Z1875,Z1875⟩,⟨(R u120 Z2666 120),Z6723,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2949,Z6934,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4092,(R Z7783 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1326,(R Z4992 u96 96),Z1326,Z1326⟩,⟨(R u120 (R u112 Z2083 112) 120),(R (R Z5714 u96 96) u124 124),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3328,(R Z7073 u94 94),(R u65 Z233 65)⟩,⟨Z1009,Z4524,Z1009,Z1009⟩,⟨Z1490,(R Z5244 u124 124),Z1490,Z1490⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6014,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z360,Z3579,(R Z7449 u92 92),Z360⟩,⟨Z1127,(R Z4748 u124 124),Z1127,Z1127⟩,⟨(R u16 Z1628 16),(R Z5373 u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2522,Z6466,Z2522,Z2522⟩⟩,⟨⟨(R u107 Z547 107),Z3799,(R Z7644 u92 92),(R u107 Z547 107)⟩,⟨Z1206,(R Z4860 u96 96),Z1206,Z1206⟩,⟨(R u109 Z1930 109),(R Z5543 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),Z6787,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2994 u124 124) u126 126),(R Z6962 u94 94),(R u65 Z125 65)⟩,⟨Z927,(R Z4214 u96 96),Z927,Z927⟩,⟨Z1365,(R Z5014 u96 96),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5760 u96 96) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z292,Z3434,(R Z7142 u94 94),Z292⟩,⟨(R Z1040 u92 92),(R (R Z4578 u96 96) u124 124),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u14 Z1522 14),(R Z5270 u96 96),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u109 Z2316 109),Z6121,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z383,Z3613,Z7479,Z383⟩,⟨Z1151,Z4785,Z1151,Z1151⟩,⟨Z1755,(R Z5405 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z6546 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z593,Z3849,Z7668,Z593⟩,⟨Z1233,Z4883,Z1233,Z1233⟩,⟨Z1979,(R Z5596 u126 126),Z1979,Z1979⟩,⟨(R Z2785 u126 126),Z6813,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2872 120),Z6857,(R u65 Z21 65)⟩,⟨(R u16 (R u14 Z683 14) 16),Z3883,(R (R Z7739 u92 92) u94 94),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1290,Z4941,Z1290,Z1290⟩,⟨Z2020,(R Z5640 u124 124),Z2020,Z2020⟩⟩,⟨⟨Z176,(R u45 Z3108 45),(R Z6993 u92 92),Z176⟩,⟨Z980,(R Z4332 u96 96),Z980,Z980⟩,⟨Z1417,(R (R Z5054 u124 124) u126 126),Z1417,Z1417⟩,⟨(R u43 Z2210 43),(R (R Z5814 u124 124) u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z329,Z3505,(R Z7261 u94 94),Z329⟩,⟨Z1093,(R Z4648 u127 127),Z1093,Z1093⟩,⟨Z1576,Z5313,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6302,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3684,Z7552,(R u65 Z446 65)⟩,⟨Z1176,(R Z4816 u96 96),Z1176,Z1176⟩,⟨Z1837,(R Z5466 u96 96),Z1837,Z1837⟩,⟨Z2626,Z6658,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2893,(R Z6892 u94 94),(R u1 Z39 1)⟩,⟨(R u16 (R u14 Z779 14) 16),(R Z4038 u124 124),(R Z7766 u92 92),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1313,Z4968,Z1313,Z1313⟩,⟨Z2053,Z5672,Z2053,Z2053⟩⟩,⟨⟨Z192,(R Z3235 u64 64),Z7014,Z192⟩,⟨Z997,Z4440,Z997,Z997⟩,⟨Z1433,(R Z5219 u124 124),Z1433,Z1433⟩,⟨(R u107 Z2233 107),(R (R Z5862 u126 126) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z348,Z3550,Z7426,Z348⟩,⟨Z1109,(R (R Z4732 u126 126) u127 127),Z1109,Z1109⟩,⟨Z1592,Z5343,Z1592,Z1592⟩,⟨(R u113 Z2509 113),(R Z6410 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z505,Z3739,(R Z7599 u94 94),Z505⟩,⟨Z1192,Z4840,Z1192,Z1192⟩,⟨Z1883,(R Z5511 u96 96),Z1883,Z1883⟩,⟨(R Z2678 u124 124),Z6736,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2959,Z6940,(R u65 Z71 65)⟩,⟨Z883,(R Z4109 u124 124),(R Z7788 u94 94),Z883⟩,⟨Z1342,(R Z4999 u124 124),Z1342,Z1342⟩,⟨(R u120 Z2087 120),(R Z5723 u126 126),(R u120 Z2087 120),(R u120 Z2087 120)⟩⟩,⟨⟨Z247,Z3357,Z7102,Z247⟩,⟨Z1019,(R Z4548 u126 126),Z1019,Z1019⟩,⟨Z1506,(R Z5248 u96 96),Z1506,Z1506⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6046,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨(R u16 Z364 16),Z3587,(R Z7454 u94 94),(R u16 Z364 16)⟩,⟨Z1134,Z4770,Z1134,Z1134⟩,⟨Z1636,(R (R Z5379 u96 96) u124 124),Z1636,Z1636⟩,⟨(R u49 Z2526 49),Z6486,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3813,(R Z7652 u94 94),(R u107 Z556 107)⟩,⟨Z1213,(R (R Z4866 u96 96) u126 126),Z1213,Z1213⟩,⟨Z1949,(R (R Z5549 u96 96) u126 126),Z1949,Z1949⟩,⟨Z2742,Z6794,Z2742,Z2742⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2999,Z6966,(R u65 Z130 65)⟩,⟨Z932,Z4232,Z932,Z932⟩,⟨Z1383,(R (R Z5020 u96 96) u127 127),Z1383,Z1383⟩,⟨Z2170,(R (R Z5766 u96 96) u126 126),Z2170,Z2170⟩⟩,⟨⟨(R Z297 u78 78),Z3456,(R Z7192 u92 92),(R Z297 u78 78)⟩,⟨Z1057,(R (R Z4586 u96 96) u127 127),Z1057,Z1057⟩,⟨(R u14 Z1527 14),(R (R Z5276 u96 96) u127 127),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u109 Z2324 109),(R Z6134 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z391,Z3619,(R Z7492 u94 94),Z391⟩,⟨Z1155,Z4792,Z1155,Z1155⟩,⟨Z1770,Z5419,Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R Z6562 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z615 u92 92),Z3860,Z7674,(R Z615 u92 92)⟩,⟨(R u120 Z1240 120),(R Z4891 u124 124),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1985,(R Z5607 u127 127),Z1985,Z1985⟩,⟨Z2807,Z6821,Z2807,Z2807⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2876 120),Z6864,(R u65 Z25 65)⟩,⟨Z724,Z3973,(R Z7748 u92 92),Z724⟩,⟨Z1299,(R Z4950 u126 126),Z1299,Z1299⟩,⟨Z2032,(R (R Z5652 u126 126) u127 127),Z2032,Z2032⟩⟩,⟨⟨Z180,(R u109 Z3150 109),(R Z6997 u92 92),Z180⟩,⟨Z984,(R Z4382 u96 96),Z984,Z984⟩,⟨Z1421,Z5194,Z1421,Z1421⟩,⟨(R u43 Z2216 43),(R Z5825 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z333,Z3519,(R Z7402 u94 94),Z333⟩,⟨Z1097,(R Z4666 u126 126),Z1097,Z1097⟩,⟨Z1580,(R Z5317 u96 96),Z1580,Z1580⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z6353,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u14 Z471 14),Z3708,Z7570,(R u14 Z471 14)⟩,⟨Z1180,(R Z4824 u126 126),Z1180,Z1180⟩,⟨Z1856,(R (R Z5472 u96 96) u127 127),Z1856,Z1856⟩,⟨(R Z2649 u56 56),Z6690,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2921 113),Z6902,(R u1 Z43 1)⟩,⟨(R u16 (R u14 Z788 14) 16),(R Z4048 u127 127),(R Z7772 u94 94),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1318,(R Z4977 u126 126),Z1318,Z1318⟩,⟨(R Z2072 u56 56),(R Z5686 u127 127),(R Z2072 u56 56),(R Z2072 u56 56)⟩⟩,⟨⟨(R u1 Z200 1),Z3318,Z7023,(R u1 Z200 1)⟩,⟨Z1001,Z4488,Z1001,Z1001⟩,⟨Z1437,Z5224,Z1437,Z1437⟩,⟨(R u107 Z2240 107),Z5974,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z352,Z3557,Z7430,Z352⟩,⟨Z1113,Z4738,Z1113,Z1113⟩,⟨Z1612,(R Z5353 u96 96),Z1612,Z1612⟩,⟨(R u113 Z2513 113),Z6426,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z509,Z3767,(R Z7603 u94 94),Z509⟩,⟨Z1196,(R Z4848 u127 127),Z1196,Z1196⟩,⟨Z1887,Z5521,Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R Z6755 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2965,Z6944,(R u1 Z91 1)⟩,⟨Z907,(R Z4116 u126 126),Z7798,Z907⟩,⟨(R (R Z1355 u92 92) u94 94),Z5003,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u120 Z2091 120),(R Z5740 u124 124),(R u120 Z2091 120),(R u120 Z2091 120)⟩⟩,⟨⟨(R u14 Z267 14),Z3382,(R (R Z7128 u92 92) u94 94),(R u14 Z267 14)⟩,⟨Z1027,(R Z4556 u96 96),Z1027,Z1027⟩,⟨(R Z1513 u94 94),(R Z5257 u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6062 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u16 Z368 16),Z3595,(R Z7458 u94 94),(R u16 Z368 16)⟩,⟨(R Z1143 u94 94),(R Z4774 u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1647 u64 64),Z5384,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2530 49),Z6510,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z565,Z3818,(R Z7656 u94 94),Z565⟩,⟨(R Z1223 u56 56),(R Z4873 u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1959,Z5560,Z1959,Z1959⟩,⟨(R Z2757 u56 56),Z6801,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨Z159,(R u107 Z3041 107),(R Z6972 u92 92),Z159⟩,⟨Z941,(R Z4246 u126 126),Z941,Z941⟩,⟨Z1401,(R Z5028 u127 127),Z1401,Z1401⟩,⟨Z2177,(R (R Z5772 u96 96) u126 126),Z2177,Z2177⟩⟩,⟨⟨Z302,Z3467,Z7208,Z302⟩,⟨Z1067,(R Z4612 u124 124),Z1067,Z1067⟩,⟨Z1532,Z5286,Z1532,Z1532⟩,⟨(R (R u109 Z2328 109) u111 111),Z6162,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R Z400 u80 80),Z3635,Z7507,(R Z400 u80 80)⟩,⟨Z1159,(R Z4798 u127 127),Z1159,Z1159⟩,⟨Z1779,Z5431,Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R Z6582 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z3864,(R (R Z7688 u92 92) u94 94),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1254,(R (R Z4902 u124 124) u127 127),Z1254,Z1254⟩,⟨Z1989,(R Z5611 u96 96),Z1989,Z1989⟩,⟨(R Z2812 u56 56),Z6827,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2823 120),(R Z6843 u92 92),(R u1 Z6 1)⟩,⟨(R u109 Z660 109),Z3875,Z7708,(R u109 Z660 109)⟩,⟨Z1278,Z4931,Z1278,Z1278⟩,⟨Z1994,(R Z5623 u126 126),Z1994,Z1994⟩⟩,⟨⟨Z165,(R Z3073 u64 64),Z6977,Z165⟩,⟨Z962,Z4254,Z962,Z962⟩,⟨(R Z1409 u92 92),Z5036,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2200,(R (R (R Z5786 u96 96) u124 124) u126 126),Z2200,Z2200⟩⟩,⟨⟨Z310,Z3493,(R Z7238 u92 92),Z310⟩,⟨Z1076,Z4626,Z1076,Z1076⟩,⟨(R u14 Z1538 14),(R Z5296 u126 126),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u45 Z2337 45),(R Z6194 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z405 u80 80),Z3656,(R Z7527 u92 92),(R Z405 u80 80)⟩,⟨Z1164,Z4807,Z1164,Z1164⟩,⟨(R u43 Z1789 43),(R Z5454 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z6593 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u120 Z2881 120) 128),Z6872,(R u65 Z30 65)⟩,⟨Z767,Z3999,(R Z7755 u92 92),Z767⟩,⟨Z1306,Z4957,Z1306,Z1306⟩,⟨(R Z2043 u111 111),(R Z5663 u96 96),(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩,⟨⟨Z185,(R Z3179 u64 64),(R Z7003 u94 94),Z185⟩,⟨Z990,Z4400,Z990,Z990⟩,⟨Z1426,(R Z5205 u124 124),Z1426,Z1426⟩,⟨(R u43 Z2224 43),(R (R Z5837 u126 126) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z341,Z3527,(R Z7413 u92 92),Z341⟩,⟨Z1102,(R Z4688 u126 126),Z1102,Z1102⟩,⟨Z1585,(R Z5324 u124 124),Z1585,Z1585⟩,⟨(R u49 Z2496 49),Z6374,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z483,Z3716,Z7576,Z483⟩,⟨Z1185,Z4830,Z1185,Z1185⟩,⟨Z1863,(R Z5480 u127 127),Z1863,Z1863⟩,⟨(R Z2654 u56 56),Z6719,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2942,Z6913,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4082 u96 96),(R Z7778 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1323,(R Z4988 u124 124),Z1323,Z1323⟩,⟨(R u112 Z2080 112),(R Z5709 u96 96),(R u112 Z2080 112),(R u112 Z2080 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3323,Z7029,(R u65 Z227 65)⟩,⟨Z1006,(R Z4514 u96 96),Z1006,Z1006⟩,⟨Z1471,(R Z5234 u127 127),Z1471,Z1471⟩,⟨(R u43 Z2246 43),(R Z5994 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z357,Z3572,(R (R Z7444 u92 92) u94 94),Z357⟩,⟨Z1122,Z4743,Z1122,Z1122⟩,⟨(R (R Z1622 u96 96) u127 127),Z5367,(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u113 Z2518 113),Z6450,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z533,Z3794,Z7623,Z533⟩,⟨Z1201,(R Z4857 u126 126),Z1201,Z1201⟩,⟨(R u109 Z1918 109),(R Z5539 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z6781,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2982,Z6955,(R u65 Z116 65)⟩,⟨Z923,Z4206,Z7821,Z923⟩,⟨Z1361,(R Z5011 u127 127),Z1361,Z1361⟩,⟨Z2102,(R Z5755 u96 96),Z2102,Z2102⟩⟩,⟨⟨Z285,Z3427,(R Z7139 u94 94),Z285⟩,⟨(R Z1037 u92 92),(R Z4566 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1518,(R Z5267 u127 127),Z1518,Z1518⟩,⟨(R u45 Z2312 45),Z6086,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u16 Z373 16),Z3604,Z7470,(R u16 Z373 16)⟩,⟨Z1148,(R Z4782 u126 126),Z1148,Z1148⟩,⟨Z1731,(R Z5396 u127 127),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R (R Z6533 u92 92) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z579,Z3843,Z7662,Z579⟩,⟨Z1228,(R Z4880 u124 124),Z1228,Z1228⟩,⟨Z1969,(R Z5588 u96 96),Z1969,Z1969⟩,⟨(R u120 Z2772 120),(R Z6809 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z2869 120),(R Z6851 u94 94),(R u1 Z18 1)⟩,⟨(R u14 Z676 14),Z3880,(R (R Z7736 u92 92) u94 94),(R u14 Z676 14)⟩,⟨Z1284,Z4937,Z1284,Z1284⟩,⟨Z2015,(R Z5631 u127 127),Z2015,Z2015⟩⟩,⟨⟨Z173,(R Z3077 u64 64),(R Z6983 u94 94),Z173⟩,⟨Z970,(R Z4302 u124 124),Z970,Z970⟩,⟨Z1414,(R Z5044 u124 124),Z1414,Z1414⟩,⟨Z2204,(R Z5795 u127 127),Z2204,Z2204⟩⟩,⟨⟨Z324,Z3500,(R Z7254 u92 92),Z324⟩,⟨Z1089,(R Z4642 u126 126),Z1089,Z1089⟩,⟨Z1573,(R (R Z5310 u124 124) u126 126),Z1573,Z1573⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6218,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩⟩,⟨⟨(R u65 Z434 65),Z3677,(R Z7535 u94 94),(R u65 Z434 65)⟩,⟨Z1168,Z4813,Z1168,Z1168⟩,⟨(R u107 Z1827 107),(R Z5462 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z6634,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z2885 120),Z6886,(R u1 Z36 1)⟩,⟨(R (R Z775 u80 80) u111 111),Z4024,(R Z7761 u92 92),(R (R Z775 u80 80) u111 111)⟩,⟨Z1310,(R Z4964 u126 126),Z1310,Z1310⟩,⟨(R Z2048 u111 111),(R (R Z5669 u96 96) u124 124),(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨Z189,(R Z3184 u64 64),(R Z7007 u94 94),Z189⟩,⟨Z994,(R Z4420 u127 127),Z994,Z994⟩,⟨Z1430,(R Z5212 u96 96),Z1430,Z1430⟩,⟨(R u107 Z2229 107),(R (R Z5851 u124 124) u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z345,Z3546,Z7419,Z345⟩,⟨Z1106,(R (R Z4726 u124 124) u127 127),Z1106,Z1106⟩,⟨Z1589,Z5333,Z1589,Z1589⟩,⟨(R u113 Z2506 113),Z6394,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z499,Z3733,(R Z7593 u92 92),Z499⟩,⟨Z1189,(R Z4836 u126 126),Z1189,Z1189⟩,⟨Z1876,(R Z5492 u126 126),Z1876,Z1876⟩,⟨(R u120 Z2667 120),Z6724,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2952,(R Z6936 u92 92),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4096,(R Z7784 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1327,Z4993,Z1327,Z1327⟩,⟨(R u112 Z2084 112),(R (R Z5715 u96 96) u126 126),(R u112 Z2084 112),(R u112 Z2084 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3351,Z7078,(R u65 Z237 65)⟩,⟨Z1015,Z4528,Z1015,Z1015⟩,⟨Z1503,(R Z5245 u126 126),Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z6022,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u16 Z361 16),Z3581,(R Z7450 u92 92),(R u16 Z361 16)⟩,⟨Z1128,(R Z4749 u126 126),Z1128,Z1128⟩,⟨Z1630,(R Z5374 u96 96),Z1630,Z1630⟩,⟨(R u49 Z2523 49),Z6470,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3800,(R Z7646 u92 92),(R u107 Z548 107)⟩,⟨Z1207,(R Z4861 u96 96),Z1207,Z1207⟩,⟨(R u109 Z1931 109),(R Z5544 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),Z6788,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2995 u124 124) u126 126),Z6963,(R u65 Z126 65)⟩,⟨Z929,(R Z4216 u96 96),Z929,Z929⟩,⟨Z1368,(R Z5015 u96 96),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5761 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3451,Z7146,(R Z294 u78 78)⟩,⟨(R Z1041 u92 92),(R (R Z4580 u96 96) u124 124),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1523,(R Z5271 u96 96),Z1523,Z1523⟩,⟨(R u109 Z2317 109),Z6122,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z385,Z3614,Z7480,Z385⟩,⟨Z1152,Z4786,Z1152,Z1152⟩,⟨Z1756,(R (R Z5415 u124 124) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R Z6550 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3854,Z7669,(R (R Z612 u80 80) u92 92)⟩,⟨(R u120 Z1234 120),(R Z4886 u124 124),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1981,(R Z5597 u127 127),Z1981,Z1981⟩,⟨Z2787,Z6814,Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2873 120),Z6858,(R u65 Z22 65)⟩,⟨(R u16 (R u14 Z685 14) 16),Z3884,(R Z7741 u92 92),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1292,(R Z4942 u96 96),Z1292,Z1292⟩,⟨Z2021,(R Z5641 u126 126),Z2021,Z2021⟩⟩,⟨⟨Z177,(R u45 Z3115 45),(R Z6994 u92 92),Z177⟩,⟨Z981,Z4338,Z981,Z981⟩,⟨Z1418,(R (R Z5055 u124 124) u127 127),Z1418,Z1418⟩,⟨(R u43 Z2212 43),(R (R Z5815 u124 124) u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z330,Z3506,(R Z7263 u94 94),Z330⟩,⟨Z1094,Z4652,Z1094,Z1094⟩,⟨Z1577,Z5314,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6314 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z455,Z3690,Z7558,Z455⟩,⟨Z1177,Z4819,Z1177,Z1177⟩,⟨Z1849,(R Z5467 u96 96),Z1849,Z1849⟩,⟨Z2628,Z6666,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u49 Z2902 49),Z6895,(R u1 Z40 1)⟩,⟨(R u16 (R u14 Z780 14) 16),(R Z4040 u124 124),(R Z7769 u94 94),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1314,(R Z4969 u96 96),Z1314,Z1314⟩,⟨Z2056,(R Z5678 u126 126),Z2056,Z2056⟩⟩,⟨⟨Z193,(R Z3236 u64 64),Z7017,Z193⟩,⟨Z998,(R Z4458 u124 124),Z998,Z998⟩,⟨Z1434,(R Z5220 u126 126),Z1434,Z1434⟩,⟨(R u107 Z2234 107),(R (R (R Z5872 u124 124) u126 126) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z349,Z3551,Z7427,Z349⟩,⟨Z1110,Z4734,Z1110,Z1110⟩,⟨Z1593,Z5346,Z1593,Z1593⟩,⟨(R u113 Z2510 113),(R Z6414 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3756,(R Z7600 u94 94),(R Z506 u78 78)⟩,⟨Z1193,Z4843,Z1193,Z1193⟩,⟨Z1884,Z5515,Z1884,Z1884⟩,⟨Z2681,(R Z6739 u94 94),Z2681,Z2681⟩⟩⟩,⟨⟨⟨Z87,Z2960,Z6941,Z87⟩,⟨Z904,(R Z4111 u124 124),(R Z7791 u94 94),Z904⟩,⟨Z1343,(R Z5000 u126 126),Z1343,Z1343⟩,⟨Z2088,Z5726,Z2088,Z2088⟩⟩,⟨⟨(R u14 Z261 14),Z3359,(R Z7108 u92 92),(R u14 Z261 14)⟩,⟨Z1021,(R Z4550 u127 127),Z1021,Z1021⟩,⟨Z1507,Z5252,Z1507,Z1507⟩,⟨(R u107 Z2277 107),Z6050,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z365,Z3589,(R Z7455 u94 94),Z365⟩,⟨Z1137,Z4771,Z1137,Z1137⟩,⟨(R u16 Z1637 16),(R (R Z5380 u96 96) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2527 49),(R Z6494 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3814,(R Z7653 u94 94),(R u107 Z557 107)⟩,⟨Z1215,(R (R Z4867 u96 96) u127 127),Z1215,Z1215⟩,⟨Z1950,(R (R Z5550 u96 96) u127 127),Z1950,Z1950⟩,⟨Z2754,(R Z6796 u92 92),Z2754,Z2754⟩⟩⟩,⟨⟨⟨Z139,(R u43 Z3005 43),Z6967,Z139⟩,⟨Z933,(R Z4242 u124 124),Z933,Z933⟩,⟨Z1385,Z5023,Z1385,Z1385⟩,⟨Z2173,(R (R Z5767 u96 96) u127 127),Z2173,Z2173⟩⟩,⟨⟨(R Z298 u78 78),Z3458,(R Z7193 u94 94),(R Z298 u78 78)⟩,⟨Z1063,(R (R Z4588 u96 96) u127 127),Z1063,Z1063⟩,⟨Z1528,Z5279,Z1528,Z1528⟩,⟨(R u109 Z2325 109),Z6142,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z392,Z3620,(R Z7502 u92 92),Z392⟩,⟨Z1156,Z4793,Z1156,Z1156⟩,⟨Z1772,Z5420,Z1772,Z1772⟩,⟨Z2574,(R Z6574 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3861,Z7676,(R (R Z616 u80 80) u92 92)⟩,⟨(R u120 Z1243 120),(R Z4892 u126 126),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1986,(R Z5608 u96 96),Z1986,Z1986⟩,⟨(R Z2809 u56 56),Z6823,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u120 Z2877 120) 128),Z6865,(R u65 Z26 65)⟩,⟨(R u16 Z732 16),Z3975,(R Z7749 u92 92),(R u16 Z732 16)⟩,⟨Z1301,(R Z4951 u127 127),Z1301,Z1301⟩,⟨Z2034,(R Z5653 u96 96),Z2034,Z2034⟩⟩,⟨⟨Z181,(R u109 Z3151 109),(R Z6998 u92 92),Z181⟩,⟨Z985,(R Z4384 u96 96),Z985,Z985⟩,⟨Z1422,Z5196,Z1422,Z1422⟩,⟨(R u43 Z2217 43),(R Z5826 u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z334,Z3521,Z7405,Z334⟩,⟨Z1098,(R Z4672 u127 127),Z1098,Z1098⟩,⟨Z1581,Z5318,Z1581,Z1581⟩,⟨(R u49 Z2490 49),Z6354,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3710,Z7571,(R u14 Z472 14)⟩,⟨Z1181,Z4826,Z1181,Z1181⟩,⟨Z1858,Z5473,Z1858,Z1858⟩,⟨(R Z2650 u56 56),Z6694,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2924 113),Z6903,(R u1 Z44 1)⟩,⟨(R u16 (R u14 Z789 14) 16),Z4056,(R Z7773 u94 94),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1319,(R Z4978 u127 127),Z1319,Z1319⟩,⟨(R (R Z2074 u48 48) u56 56),(R Z5695 u124 124),(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z3319,Z7024,(R u1 Z206 1)⟩,⟨Z1002,Z4492,Z1002,Z1002⟩,⟨Z1439,(R Z5225 u96 96),Z1439,Z1439⟩,⟨(R (R u107 Z2241 107) u111 111),Z5978,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z353,Z3559,Z7432,Z353⟩,⟨Z1114,Z4739,Z1114,Z1114⟩,⟨Z1615,Z5356,Z1615,Z1615⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3771,Z7608,(R Z510 u78 78)⟩,⟨Z1197,(R Z4849 u96 96),Z1197,Z1197⟩,⟨Z1888,(R Z5522 u96 96),Z1888,Z1888⟩,⟨(R u113 Z2708 113),Z6758,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2968,(R Z6949 u92 92),(R u1 Z99 1)⟩,⟨Z908,(R Z4120 u127 127),Z7801,Z908⟩,⟨(R (R Z1356 u92 92) u94 94),Z5004,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u120 (R u112 Z2092 112) 120),(R Z5741 u126 126),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩⟩,⟨⟨Z270,Z3385,(R Z7131 u92 92),Z270⟩,⟨Z1028,(R Z4560 u96 96),Z1028,Z1028⟩,⟨(R Z1514 u94 94),(R Z5258 u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2306 45),(R Z6066 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z369,Z3596,(R Z7459 u94 94),Z369⟩,⟨Z1144,Z4775,Z1144,Z1144⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5387 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z6514,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z568,Z3823,(R Z7657 u94 94),Z568⟩,⟨(R Z1224 u56 56),(R Z4874 u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1962,(R Z5565 u127 127),Z1962,Z1962⟩,⟨Z2759,Z6802,Z2759,Z2759⟩⟩⟩,⟨⟨⟨Z160,(R u107 Z3045 107),(R Z6973 u94 94),Z160⟩,⟨Z957,(R Z4247 u126 126),Z957,Z957⟩,⟨Z1403,Z5030,Z1403,Z1403⟩,⟨Z2178,(R (R Z5773 u96 96) u127 127),Z2178,Z2178⟩⟩,⟨⟨Z303,Z3472,(R Z7217 u92 92),Z303⟩,⟨Z1068,(R Z4614 u126 126),Z1068,Z1068⟩,⟨(R u14 Z1533 14),(R Z5289 u124 124),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨Z2329,Z6178,Z2329,Z2329⟩⟩,⟨⟨(R Z401 u80 80),Z3639,(R (R Z7522 u92 92) u94 94),(R Z401 u80 80)⟩,⟨Z1160,Z4800,Z1160,Z1160⟩,⟨Z1780,(R Z5433 u96 96),Z1780,Z1780⟩,⟨(R u49 Z2588 49),(R Z6585 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z3866,(R Z7695 u92 92),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1255,(R (R Z4903 u126 126) u127 127),Z1255,Z1255⟩,⟨Z1990,(R (R Z5614 u96 96) u124 124),Z1990,Z1990⟩,⟨(R u120 Z2816 120),Z6833,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38504 ok38504)
