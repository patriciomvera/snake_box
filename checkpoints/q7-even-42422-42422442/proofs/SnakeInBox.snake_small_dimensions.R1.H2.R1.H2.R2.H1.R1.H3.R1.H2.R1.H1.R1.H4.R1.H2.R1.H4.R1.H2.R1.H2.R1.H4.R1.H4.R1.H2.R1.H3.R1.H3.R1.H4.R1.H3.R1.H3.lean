import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s34907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358887615) (lf 8560136017098110894116) (lf 57349)) (node (lf 1908873) (lf 954870335063883822) (lf 1908873) (lf 1908873)) (node (lf 114912455598217) (lf 1144024264971190300) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 8707628889501600137224) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004101) (lf 3211559) (lf 9003083055948826001446) (lf 13490004101)) (node (lf 61027123585067) (lf 7526983229984559317008) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412361) (lf 8265042159511796252716) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824868412175078228012) (lf 855775192826560524) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44531361898505) (lf 3473751) (lf 1098986069003108400) (lf 44531361898505)) (node (lf 11437512784544503480342) (lf 927836086473162776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974937) (lf 9372081019704308629600) (lf 974937) (lf 974937)) (node (lf 62129722695761) (lf 7674512145478718750734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85837127663780156267462668) (lf 1080971122617221136) (lf 8560172060188781084734) (lf 85837127663780156267462668)) (node (lf 140200551866543) (lf 86865042718748) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389369941) (lf 107758515421232) (lf 8389369941) (lf 8389369941)) (node (lf 2105589) (lf 7010564470111323176980) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597575) (lf 8658067569) (lf 9445777891021384646692) (lf 1597575)) (node (lf 8633913991695816810658) (lf 918844288233209928) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13758980235) (lf 1080987063388209180) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 7674692286165279014920) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 3195187) (lf 7231970447087142141994) (lf 24740957888523)) (node (lf 855780147877691534) (lf 7600959357463881646096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858317001) (lf 1008901980485500974) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307497500845) (lf 97859890708492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13959831694) (lf 3195235) (lf 1153055653616320560) (lf 13959831694)) (node (lf 105015911276699) (lf 112155286732824) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728663) (lf 5570428940) (lf 1728663) (lf 1728663)) (node (lf 132507192074449) (lf 1044913185855242254) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 794655) (lf 116561319460888) (lf 9445804930211334963268) (lf 794655)) (node (lf 1056817) (lf 927836086473162780) (lf 1056817) (lf 1056817)) (node (lf 1827023) (lf 1153044112770859068) (lf 1827023) (lf 1827023)) (node (lf 16980598971) (lf 9445615752638705991700) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 1044926379994775590) (lf 10000343173)) (node (lf 26941055082509) (lf 1144046259834699888) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1008893184392478750) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257865) (lf 9445795890026731372552) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863553039) (lf 3473729) (lf 8707908131370195288106) (lf 43433863553039)) (node (lf 32439284441139) (lf 94560953008152) (lf 32439284441139) (lf 32439284441139)) (node (lf 132506252353737) (lf 1135030259721961524) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 882808885621522444) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 3342703) (lf 9003056040948131495986) (lf 46732801155093)) (node (lf 33539064504349) (lf 954865381221548056) (lf 33539064504349) (lf 33539064504349)) (node (lf 1777877) (lf 116008409235476) (lf 1777877) (lf 1777877)) (node (lf 16846332147) (lf 9445615749340171108366) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 123156241842204) (lf 9445831974898843418734) (lf 1368227)) (node (lf 117111747289221) (lf 1144009971319816220) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 846751500762972168) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 8781397866791225835556) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3293453) (lf 8781496947082539794470) (lf 11208351879)) (node (lf 129754989961386) (lf 1143993478645219344) (lf 129754989961386) (lf 129754989961386)) (node (lf 100949364644899552838074382) (lf 7527055302971760164908) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 747687700647411724) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955787) (lf 3457357) (lf 936852081955274800) (lf 113810124955787)) (node (lf 33538661834773) (lf 86865042718744) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728659) (lf 9371954905720602493000) (lf 1728659) (lf 1728659)) (node (lf 8855513644349823500462) (lf 1044949469739221004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677893641) (lf 3441021) (lf 9445615774628938547260) (lf 1677893641)) (node (lf 16912982188) (lf 1080977167783411736) (lf 16912982188) (lf 16912982188)) (node (lf 1827019) (lf 950357389318963242) (lf 1827019) (lf 1827019)) (node (lf 16980549861) (lf 8707610881700160389140) (lf 16980549861) (lf 16980549861))) (node (node (lf 10847144907794593103878) (lf 94568939159596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 138546787041308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 8707529810309797806088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104127525053) (lf 936838887815643172) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 548871) (lf 9445881521099734106334) (lf 9002866882067200196644) (lf 548871)) (node (lf 90067113590792198824411146) (lf 1144021519413788718) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668971721) (lf 1080976068271767580) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 882780298319101960) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3162411) (lf 882798990016774186) (lf 1006739467)) (node (lf 61026049777679) (lf 7527046280379342618640) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 8265096202707324796972) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 1098969576328445964) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175837705) (lf 3440987) (lf 1071971067906097200) (lf 26939175837705)) (node (lf 94902964506261946789871642) (lf 1135001672419213336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 679959) (lf 116007603929096) (lf 679959) (lf 679959)) (node (lf 70926084153425) (lf 7010501416418004992014) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 105014032031887) (lf 107212987154456) (lf 9445777905315035807806) (lf 105014032031887)) (node (lf 139650796044462) (lf 927828389891653660) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389369885) (lf 127558314950704) (lf 8389369885) (lf 8389369885)) (node (lf 17248887001) (lf 7010609506107596963860) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1597587) (lf 141304359002353) (lf 9445804912619148918820) (lf 1597587)) (node (lf 1417261) (lf 1080976073842098252) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1144046255204073500) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 9445579717244617195528) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143965709) (lf 3506485) (lf 8781496949281563050026) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 8265060158517142978576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709085573321) (lf 8265069182209072152622) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855504637150434525356) (lf 114354578391052) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3422724115) (lf 3178857) (lf 8781496953679609561138) (lf 3422724115)) (node (lf 138001260109995) (lf 138546787024920) (lf 138001260109995) (lf 138001260109995)) (node (lf 1630359) (lf 116011093688332) (lf 1630359) (lf 1630359)) (node (lf 141303419347153) (lf 6936777490517815869454) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 237585) (lf 138551552344088) (lf 9445777915210640457808) (lf 237585)) (node (lf 1630403) (lf 1135001672419213340) (lf 1630403) (lf 1630403)) (node (lf 8657838161) (lf 1153044114113036368) (lf 8657838161) (lf 8657838161)) (node (lf 16846315707) (lf 9445669795834234535956) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 1153012772662280230) (lf 13221666949)) (node (lf 59926672416781) (lf 774698303697911824) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 8264979101420431556638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241481) (lf 801718802353078284) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370723245044590043146) (lf 3178821) (lf 8781713122063677227050) (lf 81605370723245044590043146)) (node (lf 32439284424723) (lf 102258473926680) (lf 32439284424723) (lf 32439284424723)) (node (lf 8855446076609906966728) (lf 1144052852273938486) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192058031) (lf 1071960072789655564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10000416900) (lf 3482023) (lf 9445831941913494585394) (lf 10000416900)) (node (lf 4094074909) (lf 1144016568389681176) (lf 4094074909) (lf 4094074909)) (node (lf 761931) (lf 122606552743972) (lf 761931) (lf 761931)) (node (lf 16846315699) (lf 9445795893325266255886) (lf 16846315699) (lf 16846315699))) (node (node (lf 10773132750418740527108) (lf 131948912074780) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 112155286732828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 1044909887320064008) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 6936741473815424745508) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7305658333200028598407) (lf 3178773) (lf 9445588740936546369574) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 79168327090192) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717199) (lf 1008900880973856812) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 846766893925957644) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600770206283894702214) (lf 3440975) (lf 1098981670956531760) (lf 7600770206283894702214)) (node (lf 64324987412501) (lf 927828389891653656) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 8855365009061525962828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 1153035862406725644) (lf 1974385) (lf 1974385))) (node (node (lf 3959644171) (lf 3359103) (lf 9002947960054632546364) (lf 3959644171)) (node (lf 4228341791) (lf 1080980466318344216) (lf 4228341791) (lf 4228341791)) (node (lf 2056403) (lf 950367284923760682) (lf 2056403) (lf 2056403)) (node (lf 1135041812513980628) (lf 7674611227969055965204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15503581351) (lf 878304193461829676) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 927843783054671900) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 6936714436824497684488) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513899808129212) (lf 1098968476816900132) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 9002893903664964468772) (lf 1106053)) (node (lf 96218878664843) (lf 139651063988278) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560226109437932765320) (lf 1008919572671741980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 1071931485487235080) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3457327) (lf 1071950177184907306) (lf 2885804043)) (node (lf 131403384971431) (lf 8264925050528321617936) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388905489) (lf 9298239971626505338924) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091621) (lf 846770192460890124) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398541) (lf 3375457) (lf 1071984262045827120) (lf 44533509398541)) (node (lf 105016045559979) (lf 837765192095219736) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038938879508502) (lf 950373879711924232) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111225898279995991999184976) (lf 747675606690611214) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 999903581552459918) (lf 10939170840) (lf 9445804926912800079934) (lf 999903581552459918)) (node (lf 4228358193) (lf 1134993975837704220) (lf 4228358193) (lf 4228358193)) (node (lf 14832804045) (lf 140752454680624) (lf 14832804045) (lf 14832804045)) (node (lf 1153056760913527000) (lf 8707709960891962720276) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 2483101701) (lf 141304358904033) (lf 6936741474914936373286) (lf 2483101701)) (node (lf 59926672416811) (lf 1080980471888609364) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947140) (lf 9297933719155262193694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 8560226073697495678984) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000833945388945089052676) (lf 3424567) (lf 7674728333653995716650) (lf 81000833945388945089052676)) (node (lf 3288719377) (lf 8855364976076177129488) (lf 3288719377) (lf 3288719377)) (node (lf 123709085573265) (lf 9298167915131978907694) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 134148203610124) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3342697) (lf 9002866889763781591090) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 113254932594712) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288981) (lf 116011630624780) (lf 6510288981) (lf 6510288981)) (node (lf 1153054011731837136) (lf 7674692289463813898254) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6509764625) (lf 13086670876) (lf 9445831958406169002064) (lf 6509764625)) (node (lf 97926681079912863791333380) (lf 837765192095219740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191888) (lf 1153051255569743955) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70926889607277) (lf 9003083046053221351444) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 8560090982201348735014) (lf 1006706695)) (node (lf 59927477723149) (lf 837748699420622864) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472097464516) (lf 8265042151815214858270) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1908937) (lf 738671705165299724) (lf 1908937) (lf 1908937))) (node (node (lf 113809185431691) (lf 3293509) (lf 882803388063301680) (lf 113809185431691)) (node (lf 92487031319405306755432466) (lf 116553869918232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8855446076609906933904) (lf 8265060189303468556360) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773485263) (lf 1044939574134423564) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558232961156) (lf 3277173) (lf 8707718990081450033212) (lf 116558232961156)) (node (lf 8389107741) (lf 1144024264971190296) (lf 8389107741) (lf 8389107741)) (node (lf 1007691) (lf 1062972118612672548) (lf 1007691) (lf 1007691)) (node (lf 13724936101522781798484) (lf 7010501419716539875348) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88255274414894044026257412) (lf 139651063988252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6912860231) (lf 138546787024924) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 6051171642093026263048) (lf 1925351) (lf 1925351)) (node (lf 141304224719069) (lf 8707628904894762926116) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9740205143286557491204) (lf 3522845) (lf 8781587019075087368230) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 918813493921284112) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 1008900880973873196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792478797) (lf 1062939679260966924) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7600842271574514024582) (lf 3375445) (lf 1044939574134423600) (lf 7600842271574514024582)) (node (lf 64324987297813) (lf 1134993975837704216) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 9372081008709192351820) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946225) (lf 1153049056546455564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550627475) (lf 3473791) (lf 9003056046445689634876) (lf 12550627475)) (node (lf 8523341879) (lf 1135030259721961496) (lf 8523341879) (lf 8523341879)) (node (lf 2056347) (lf 1071972721200316458) (lf 2056347) (lf 2056347)) (node (lf 2089207) (lf 846758097833033748) (lf 2089207) (lf 2089207))) (node (node (lf 11208532105) (lf 1008900885470511148) (lf 11208532105) (lf 11208532105)) (node (lf 99135164195684672269221896) (lf 1135009369000722460) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 9445471630853560107016) (lf 7315693605) (lf 7315693605)) (node (lf 115457138711704186634747998) (lf 7674647265562168016932) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1597573) (lf 8658083965) (lf 9002947946860493013028) (lf 1597573)) (node (lf 129204227498123) (lf 1008913531397734458) (lf 129204227498123) (lf 129204227498123)) (node (lf 1663051) (lf 1008922871206674460) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 7674647250169005228040) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3244337) (lf 8560090984400371990570) (lf 11476885643)) (node (lf 105015105872015) (lf 1008885487811067920) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 954858784151732270) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091565) (lf 1062942977795899404) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697059465) (lf 3490145) (lf 1099008059235991600) (lf 114908697059465)) (node (lf 103916399648923) (lf 1080959575597105176) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023641) (lf 116009617113100) (lf 2023641) (lf 2023641)) (node (lf 111225898279994892218925104) (lf 846754799298150414) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6509813789) (lf 107214866432024) (lf 8707908145663846449220) (lf 6509813789)) (node (lf 1056831) (lf 94561624227868) (lf 1056831) (lf 1056831)) (node (lf 794719) (lf 936852082156765244) (lf 794719) (lf 794719)) (node (lf 8523833403) (lf 8707718968091217477652) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 17248952545) (lf 801731996492890150) (lf 4630618117)) (node (lf 33538124898317) (lf 1135030264486920288) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114897932) (lf 9371729702649489375262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 9445669789237164769288) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098436) (lf 3277117) (lf 8560226092389193351210) (lf 81000834017453136398098436)) (node (lf 62125695672337) (lf 9298239956233342550032) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724066449) (lf 9372080992216517935150) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438094895) (lf 1062947375842476044) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 3309933) (lf 9002947954557074407474) (lf 1220629)) (node (lf 4094124085) (lf 139646432886808) (lf 4094124085) (lf 4094124085)) (node (lf 6510288921) (lf 129756532932620) (lf 6510288921) (lf 6510288921)) (node (lf 7986913395) (lf 9002857862773317533710) (lf 7986913395) (lf 7986913395))) (node (node (lf 319523) (lf 112163272884252) (lf 9003083092232709718120) (lf 319523)) (node (lf 125907840344261) (lf 954858784151683100) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909264) (lf 738665108095467528) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 68727329235005) (lf 747687701318516772) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 7231970444888118886438) (lf 10134560903)) (node (lf 130304812884133) (lf 954842291477086224) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 8265069173412979130398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 882786895388639244) (lf 7449960491) (lf 7449960491))) (node (node (lf 96217938927759) (lf 3424585) (lf 1071954575231434800) (lf 96217938927759)) (node (lf 133052920774802) (lf 139646432673816) (lf 133052920774802) (lf 133052920774802)) (node (lf 942163) (lf 8855365006862502707272) (lf 942163) (lf 942163)) (node (lf 131407143362735) (lf 1062957271447273484) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10671546515) (lf 3219847) (lf 7674728343549600366652) (lf 10671546515)) (node (lf 12685099180) (lf 1135019264605519896) (lf 12685099180) (lf 12685099180)) (node (lf 1810643) (lf 1062965521677123622) (lf 1810643) (lf 1810643)) (node (lf 13724936101521842143284) (lf 9002749779680795328532) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1026915284114751620) (lf 954870333990141982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512007) (lf 113254932594716) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 9445372551661757775880) (lf 1990891) (lf 1990891)) (node (lf 141304224522429) (lf 801730896981262372) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 110510650499207) (lf 3260709) (lf 9445777892120896274470) (lf 110510650499207)) (node (lf 34637770743847) (lf 1080943082922541072) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523156041) (lf 9297996777246626889772) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792429645) (lf 765703198936973324) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 26939175854093) (lf 3490133) (lf 936856480001851440) (lf 26939175854093)) (node (lf 34638307680295) (lf 94561624227864) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 9371954912317672259668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084202577) (lf 1153052355081388044) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1946329101) (lf 89619861569552) (lf 9445795918614033694780) (lf 1946329101)) (node (lf 69823216705591) (lf 1144052852273938456) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 122608163455024) (lf 6510321741) (lf 6510321741)) (node (lf 2023669) (lf 1062930883168043028) (lf 2023669) (lf 2023669))) (node (node (lf 15637733513) (lf 95662008336430) (lf 15637733513) (lf 15637733513)) (node (lf 110514274869385) (lf 954873077803057180) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709733) (lf 6936741458422261956616) (lf 15906709733) (lf 15906709733)) (node (lf 115457101795695841518534718) (lf 9445534696641506197540) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 90117) (lf 140204578889919) (lf 8707709969688055742500) (lf 90117)) (node (lf 127554490237064) (lf 1008913530592428078) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107668906181) (lf 927853678659469340) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 801715503818473480) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490069641) (lf 3227943) (lf 801734195516145706) (lf 13490069641)) (node (lf 61026049810447) (lf 8264852992934283558928) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434569) (lf 8265060173910305767468) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623227781164) (lf 882796790993436684) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3288473615) (lf 3490135) (lf 1153029265336860720) (lf 3288473615)) (node (lf 1531963) (lf 954857684640038936) (lf 1531963) (lf 1531963)) (node (lf 729111) (lf 9372081028500401651824) (lf 729111) (lf 729111)) (node (lf 62129722695729) (lf 6125057700878335901710) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302559) (lf 10938974232) (lf 8707746012778725933118) (lf 1302559)) (node (lf 140200551866527) (lf 837756396002066460) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 122608700391472) (lf 6241820701) (lf 6241820701)) (node (lf 16443580633) (lf 7674647256766074994708) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1204363) (lf 8658067553) (lf 8781713118765142343716) (lf 1204363)) (node (lf 8633859947400709554314) (lf 927851487487967304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893197963) (lf 1135030259721961500) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 8560136001704948105224) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 3227955) (lf 7674692304856976687146) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 8265042144118633463824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085573325) (lf 9371783754641110941742) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127393965) (lf 103358119936012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114358941237384) (lf 3228003) (lf 7010609522600271380530) (lf 114358941237384)) (node (lf 105015911211163) (lf 113254932578328) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 14160363532) (lf 1827015) (lf 1827015)) (node (lf 141303419363537) (lf 1062927584633159694) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1946361873) (lf 123156241842200) (lf 8707908152260916215888) (lf 1946361873)) (node (lf 1441222253663977520) (lf 954857684640038940) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 2089183) (lf 1044951124778221630) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 8560226080294565445652) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 1062940778772693030) (lf 11074084997)) (node (lf 59926672416805) (lf 1144052856904466556) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 1080950779504148510) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 9445804897225986129928) (lf 16175145189) (lf 16175145189))) (node (node (lf 43433863667727) (lf 3506497) (lf 8781695107665167712298) (lf 43433863667727)) (node (lf 30240126951443) (lf 95660598853656) (lf 30240126951443) (lf 30240126951443)) (node (lf 123709085524113) (lf 1144016568389681206) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192090799) (lf 936852081955274764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 3375473) (lf 9445777898717966041138) (lf 46732801187861)) (node (lf 68723570860085) (lf 1008908577555300376) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272265) (lf 1153044110086504468) (lf 15101272265) (lf 15101272265)) (node (lf 16443662515) (lf 9002947934765865107470) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 123151745310748) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 3624304668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 855758700151930888) (lf 942187) (lf 942187)) (node (lf 114852675792886373586534460) (lf 9445480653445977653284) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355835527) (lf 3326221) (lf 9002857875967457067046) (lf 13355835527)) (node (lf 1062952877763674276) (lf 711647907975233552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405666967755) (lf 837764092583641132) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 765702099425329164) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938911367) (lf 3490125) (lf 1044938474622779440) (lf 96217938911367)) (node (lf 64325524299827) (lf 837756396002066456) (lf 64325524299827) (lf 64325524299827)) (node (lf 1744981) (lf 9298239987019668127816) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 1062963868517138444) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330573011789929414664) (lf 3473789) (lf 8560226102284798001212) (lf 10330573011789929414664)) (node (lf 1564735) (lf 1135020364117164056) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 950362886877184042) (lf 2056415) (lf 2056415)) (node (lf 16980549845) (lf 9445480644649884631060) (lf 16980549845) (lf 16980549845))) (node (node (lf 10847144912192639614982) (lf 107213926858796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 139646432886812) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 6125057697579801018376) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 1044925280483147812) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 155659) (lf 9445881521099733975230) (lf 9445588739837034741796) (lf 155659)) (node (lf 90068884532267570048622626) (lf 131952334995508) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107132035209) (lf 1135019264605519900) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 936823494652854280) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812045835) (lf 3195179) (lf 936842186350526506) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 7600833256674315042832) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 8855446056262632734764) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127639757) (lf 1153012772662198284) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361882121) (lf 3490139) (lf 1098992666072973360) (lf 44531361882121)) (node (lf 94905178124558541550665770) (lf 1144008871808172056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 974919) (lf 122604673695752) (lf 974919) (lf 974919)) (node (lf 70926084153393) (lf 7231862345302922264590) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 105014031999119) (lf 94568939094040) (lf 8781713133058793504830) (lf 105014031999119)) (node (lf 139650796044446) (lf 954849988058529820) (lf 139650796044446) (lf 139650796044446)) (node (lf 15101305045) (lf 129756532932656) (lf 15101305045) (lf 15101305045)) (node (lf 2105577) (lf 7231970434992514236436) (lf 2105577) (lf 2105577)))) (node (node (node (lf 7158066364012550996100) (lf 141304359002337) (lf 9445831934216913190948) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1135019269370642508) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1144052852273938460) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 7674701293364533772296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 3522869) (lf 9002857878166480322602) (lf 42334217707533)) (node (lf 3288719405) (lf 8855355968876922372112) (lf 3288719405) (lf 3288719405)) (node (lf 132505178595529) (lf 8855364992568851546158) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368015970476) (lf 127550328537100) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10134659219) (lf 3211625) (lf 9002857882564526833714) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 139646432870424) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023575) (lf 122608163454988) (lf 2023575) (lf 2023575)) (node (lf 141303419314385) (lf 7674647253467540111374) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6509797393) (lf 107212987154460) (lf 8781713142954398154832) (lf 6509797393)) (node (lf 1663171) (lf 1144008871808172060) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537232) (lf 1062977069569114216) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16846250171) (lf 8707908119275567382548) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 6936777503711955402790) (lf 13221798021)) (node (lf 33538124849165) (lf 783705503086870544) (lf 33538124849165) (lf 33538124849165)) (node (lf 990906280989769924) (lf 8855274911780210950174) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175145161) (lf 846754799297871884) (lf 16175145161) (lf 16175145161))) (node (node (lf 81605370723245044590043142) (lf 3195205) (lf 9003074050948594499626) (lf 81605370723245044590043142)) (node (lf 63225878470707) (lf 109955994845208) (lf 63225878470707) (lf 63225878470707)) (node (lf 8265082710607389065360) (lf 8265096210403906191418) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203907735759) (lf 1098981670956531724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116558232961156) (lf 3506545) (lf 7231979464182001549372) (lf 116558232961156)) (node (lf 8389107765) (lf 1008916274136809496) (lf 8389107765) (lf 8389107765)) (node (lf 1007709) (lf 950362886474530852) (lf 1007709) (lf 1007709)) (node (lf 9224480056519836713138) (lf 738671705970737172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348927599370608674) (lf 131954482479132) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172895966150788) (lf 113254932578332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 1062924286097981448) (lf 1925349) (lf 1925349)) (node (lf 139105067245757) (lf 7231889378995314442276) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1122313) (lf 3227925) (lf 8560172046994641551398) (lf 1122313)) (node (lf 26941189349391) (lf 79168461307920) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 1080958476085526572) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 882795691481792524) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842263877932630150) (lf 3457359) (lf 1153024867290284080) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 954849988058529816) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 8855446073854818779212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 1062977062656868364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 3383707) (lf 9445669817824467091516) (lf 10671579283)) (node (lf 8523341883) (lf 1135023662652096536) (lf 8523341883) (lf 8523341883)) (node (lf 1728667) (lf 950373881993625642) (lf 1728667) (lf 1728667)) (node (lf 7986896951) (lf 8707628896098669903892) (lf 7986896951) (lf 7986896951))) (node (node (lf 15503515783) (lf 918828887084204067) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 954865381221548060) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 7231862342004387381256) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 1153011673150652452) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 8560226089090658467876) (lf 1138821)) (node (lf 129204361732267) (lf 900827140340645946) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560262138234951729288) (lf 1080977167783411740) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 1098953083654111240) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 3522863) (lf 1098971775351783466) (lf 10403045515)) (node (lf 105015105904783) (lf 8855220860888101011472) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192781) (lf 9372026947921477763116) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 855777391849848844) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3288473609) (lf 3408225) (lf 1099005860212703280) (lf 3288473609)) (node (lf 105016045559963) (lf 918829986595848216) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777875) (lf 1004417075240370184) (lf 1777875) (lf 1777875)) (node (lf 111225898279995991999184944) (lf 6936723447322287325198) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 999903581552427150) (lf 10939187224) (lf 9445831948510564352062) (lf 999903581552427150)) (node (lf 516157) (lf 1144001175226662940) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 1153044112099770418) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 8781496937186935144468) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 17249050865) (lf 8560054953404329705510) (lf 4630585349)) (node (lf 33538124898341) (lf 1080987066810892384) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344237589254090412032012) (lf 783713200071098398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059760200) (lf 8707800026287440527368) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 8560172049193664806954) (lf 81000834017446539126980612)) (node (lf 7583703087) (lf 8855446040869469945872) (lf 7583703087) (lf 7583703087)) (node (lf 132505178595473) (lf 9371954891426951331886) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826572574799) (lf 140746078683148) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 3178861) (lf 8560172053591711318066) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 123151745204248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385289) (lf 122608700391436) (lf 5973385289) (lf 5973385289)) (node (lf 1153054011731804368) (lf 8560136005003482988558) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 794649) (lf 102265520603164) (lf 8781713156148537688168) (lf 794649)) (node (lf 97926681115941660810297348) (lf 900815587817930780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 1153052360651571310) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 68727732084797) (lf 9445804903823055896596) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 8707664934791293583398) (lf 2617319431)) (node (lf 103915460059301) (lf 900799095143333904) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472298815684) (lf 8855337962174994251806) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1925227) (lf 765693303332175884) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 3342661) (lf 936846584397054000) (lf 87420906365063)) (node (lf 133603213598867) (lf 123151744991256) (lf 133603213598867) (lf 133603213598867)) (node (lf 8855446076609772716176) (lf 8855355999663247949896) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773485231) (lf 1062953972912341004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14228299908) (lf 3252619) (lf 8781505966376422457404) (lf 14228299908)) (node (lf 68723570810909) (lf 954875276826345496) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007643) (lf 1153044111160246308) (lf 1007643) (lf 1007643)) (node (lf 13724936101522781798452) (lf 7231862348601457147924) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11611185285) (lf 878297595452440606) (lf 11611185285) (lf 11611185285)) (node (lf 5302181895) (lf 139646432870428) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 639585917098639368) (lf 1990887) (lf 1990887)) (node (lf 141304224719037) (lf 8781415881189735350308) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740205143287027277830) (lf 3178789) (lf 9002947947960004640806) (lf 9740205143287027277830)) (node (lf 61026184060967) (lf 927820693310242832) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 1135001672419295276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 1071946878649925644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 3391829) (lf 1062953972912341040) (lf 1187857)) (node (lf 11363464594523139899412) (lf 1144001175226662936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 134704470204565) (lf 8855446074954330406990) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084202601) (lf 1071986461069115404) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12550627467) (lf 3506559) (lf 9445777904215524180028) (lf 12550627467)) (node (lf 4228243487) (lf 1144037459110920216) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956932425629850) (lf 1098994318964588586) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023655) (lf 882786895388868628) (lf 2023655) (lf 2023655))) (node (node (lf 15637733541) (lf 1008913530458210348) (lf 15637733541) (lf 15637733541)) (node (lf 99135754527527676485877768) (lf 1144016568389681180) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 6936723444023752441864) (lf 7852564549) (lf 7852564549)) (node (lf 115457138711704186634616894) (lf 8560090981101837107236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1138823) (lf 70927023743073) (lf 9445669804630327558180) (lf 1138823)) (node (lf 102816082649227) (lf 1080971125435793466) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302231115) (lf 1080980466318344220) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 8707664918298619166728) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3309873) (lf 8707664936990316838954) (lf 13624500363)) (node (lf 131404458746023) (lf 1080943082922737680) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750363153) (lf 1080959575597154350) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057627309) (lf 1071950177184858124) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731948680) (lf 3514795) (lf 1153051255569743920) (lf 9731948680)) (node (lf 138001394393267) (lf 1135002771930857496) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777815) (lf 122606686879756) (lf 1777815) (lf 1777815)) (node (lf 132507192107241) (lf 855761998687109134) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253977) (lf 109964249595928) (lf 9003056050843736145988) (lf 253977)) (node (lf 499761) (lf 837764092583575580) (lf 499761) (lf 499761)) (node (lf 778319) (lf 1044951124644003900) (lf 778319) (lf 778319)) (node (lf 17114833147) (lf 9002866873271107174420) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483200005) (lf 1157564759124345056) (lf 846767993437683750) (lf 2483200005)) (node (lf 59927477723179) (lf 1144037463741677664) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912724082885) (lf 86865042898974) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 9003056017858387312648) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3350935) (lf 8781587021274110623786) (lf 1171471)) (node (lf 7583703057) (lf 9372026932528314974224) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353741) (lf 1008908577555300404) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332567834670) (lf 1071954575231434764) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 29139004497941) (lf 3342701) (lf 9445669812326908952626) (lf 29139004497941)) (node (lf 4094124077) (lf 900822184887795736) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 140751649374220) (lf 5973286937) (lf 5973286937)) (node (lf 7852679219) (lf 9445579720543152078862) (lf 7852679219) (lf 7852679219))) (node (node (lf 352291) (lf 113262784528412) (lf 9445804950002544263272) (lf 352291)) (node (lf 112713432342661) (lf 1008901980485435420) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 765686706262343688) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 6936723459416915230756) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 7674692302657953431590) (lf 11208302727)) (node (lf 103365704237220) (lf 1008885487810838544) (lf 103365704237220) (lf 103365704237220)) (node (lf 100948774286038799349235726) (lf 8855364983772758523934) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 936830091722391564) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124972175) (lf 3375437) (lf 1153019369732063280) (lf 113810124972175)) (node (lf 1089973376418857106) (lf 774706000279355416) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1745107) (lf 8855392028460266979400) (lf 1745107) (lf 1745107)) (node (lf 140203773255855) (lf 1071964470836232204) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671546503) (lf 3375485) (lf 8560172059089269456956) (lf 10671546503)) (node (lf 138551150198956) (lf 1144026463994478616) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810635) (lf 1062972118746890278) (lf 1810635) (lf 1810635)) (node (lf 16980549875) (lf 9445471637450629873684) (lf 16980549875) (lf 16980549875))) (node (node (lf 30239724199943) (lf 1080971123556745246) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503843527) (lf 116553870131228) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 666607514862911496) (lf 1925315) (lf 1925315)) (node (lf 139104664527069) (lf 846766893926055972) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13490004103) (lf 3309861) (lf 8781713119864653971494) (lf 13490004103)) (node (lf 25841409253391) (lf 1134986279256293392) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 9371783753541599313964) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792233005) (lf 91262686642188) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 3539285) (lf 1044942872669356080) (lf 44531361898509)) (node (lf 11437260579116744491030) (lf 837764092583575576) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9002984002601856041108) (lf 9372081013107238862932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926084202545) (lf 1153055653616320524) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 4093878293) (lf 107212047613968) (lf 9003083068043453907004) (lf 4093878293)) (node (lf 69823216672815) (lf 774706000279355420) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389402717) (lf 122608297689136) (lf 8389402717) (lf 8389402717)) (node (lf 17249001705) (lf 1098959680723877908) (lf 17249001705) (lf 17249001705))) (node (node (lf 1351817) (lf 107214061092910) (lf 1351817) (lf 1351817)) (node (lf 128107132035271) (lf 1008916274136809500) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 7231889363602151653384) (lf 16443580645) (lf 16443580645)) (node (lf 141304358985967) (lf 7010609514903689986084) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 90119) (lf 140204578824383) (lf 9002857874867945439268) (lf 90119)) (node (lf 1400875) (lf 1080971124630487086) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 954875276826345500) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 846751500763267080) (lf 15906676901) (lf 15906676901))) (node (node (lf 900799099506311300) (lf 3309863) (lf 846770192460939306) (lf 900799099506311300)) (node (lf 34637770711055) (lf 8855148803294062952464) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523123217) (lf 8855355984270085161004) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091627) (lf 1044926379994693644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398543) (lf 3359067) (lf 1044949469739221040) (lf 44533509398543)) (node (lf 34638710399027) (lf 1008900880973791256) (lf 34638710399027) (lf 34638710399027)) (node (lf 680007) (lf 116009886015530) (lf 680007) (lf 680007)) (node (lf 70926084186161) (lf 738668407435853838) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 4228112399) (lf 4496523288) (lf 9445669818923978719294) (lf 4228112399)) (node (lf 140200551768223) (lf 900806791724777500) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389369933) (lf 114354779979824) (lf 8389369933) (lf 8389369933)) (node (lf 2007273) (lf 9002812830075578630164) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1597579) (lf 8657969249) (lf 9003074047650059616292) (lf 1597579)) (node (lf 8633913990596238000266) (lf 1080973874818842696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 1144037459110920220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 8707709954294892953608) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217674763) (lf 3375413) (lf 8560136020396645777450) (lf 42334217674763)) (node (lf 1071952929991475342) (lf 8855337954478412857360) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178595533) (lf 7600959373956556062766) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167116) (lf 104457765781516) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13959831688) (lf 3309923) (lf 7674692309255023198258) (lf 13959831688)) (node (lf 138001528610987) (lf 123151745187864) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 14965669900) (lf 1826967) (lf 1826967)) (node (lf 141303419347177) (lf 1098956382188994574) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 237593) (lf 123158389325848) (lf 8781695128555888640080) (lf 237593)) (node (lf 565315) (lf 1008900880973791260) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 1044957721847988286) (lf 1826975) (lf 1826975)) (node (lf 17114816747) (lf 8781587009179482718228) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 1071947978161651750) (lf 13221568645)) (node (lf 33538393350157) (lf 79166716444688) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960662733) (lf 1144001175226859550) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145189) (lf 738668406630367244) (lf 16175145189) (lf 16175145189))) (node (node (lf 81604190059559036492267526) (lf 3522881) (lf 9003056036550084984874) (lf 81604190059559036492267526)) (node (lf 63225610018867) (lf 3489890328) (lf 63225610018867) (lf 63225610018867)) (node (lf 132505178546321) (lf 1135030259721961526) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735783) (lf 1044938474622779404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801122309) (lf 3408241) (lf 9445795913116475555890) (lf 46732801122309)) (node (lf 68723570860061) (lf 1080966172666970136) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843417) (lf 950352990869733412) (lf 1843417) (lf 1843417)) (node (lf 16846348531) (lf 9445669792535699652622) (lf 16846348531) (lf 16846348531))) (node (node (lf 1466531) (lf 123158389325852) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 102258474123292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876611) (lf 882780298318807048) (lf 876611) (lf 876611)) (node (lf 141304224768237) (lf 765702099828031524) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208417415) (lf 3162383) (lf 9445579733737291612198) (lf 11208417415)) (node (lf 129754989961380) (lf 774698303697944592) (lf 129754989961380) (lf 129754989961380)) (node (lf 131405666967751) (lf 918828887084269612) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 90163174998028) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198828687) (lf 3359055) (lf 1062952873400696880) (lf 113811198828687)) (node (lf 29140480991253) (lf 900806791724777496) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 9372081006510169096264) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762097385646) (lf 1071971067906097164) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 3506557) (lf 8707800054874742849596) (lf 1269787)) (node (lf 4228341815) (lf 1144027563506122776) (lf 4228341815) (lf 4228341815)) (node (lf 1826971) (lf 1004406082405629994) (lf 1826971) (lf 1826971)) (node (lf 16443547861) (lf 765693303735009300) (lf 16443547861) (lf 16443547861))) (node (node (lf 88859811120685952352403462) (lf 94568939175980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 900822184887795740) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 6272631650169745866760) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345131196) (lf 1062939679261065252) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 548875) (lf 9445881521099197104318) (lf 7674728330355460833316) (lf 548875)) (node (lf 90068884478223274941366282) (lf 131948912074804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769540) (lf 1144026463994478620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 1044909887320358920) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3244331) (lf 1044928579018031146) (lf 2885787659)) (node (lf 105015105904807) (lf 8264916043329066860560) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750395977) (lf 9298167914032467279916) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 93461709930508) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288473613) (lf 3539291) (lf 1153035862406725680) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 95661001654296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 581655) (lf 950362884595482632) (lf 581655) (lf 581655)) (node (lf 62129454063665) (lf 8781388847497343172622) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 999886538786652302) (lf 107213926793240) (lf 9003074061943710777406) (lf 999886538786652302)) (node (lf 139650795946142) (lf 1008893184392282140) (lf 139650795946142) (lf 139650795946142)) (node (lf 15101305037) (lf 130856044576816) (lf 15101305037) (lf 15101305037)) (node (lf 2105561) (lf 7674692292762348781588) (lf 2105561) (lf 2105561)))) (node (node (node (lf 1089541) (lf 17249067249) (lf 765703199339659302) (lf 1089541)) (node (lf 33538393350187) (lf 1144026468625399884) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928820162573) (lf 8264916051025648255006) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 8707718961494147710984) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3359031) (lf 9445579735936314867754) (lf 42334217805837)) (node (lf 26941189365777) (lf 9298077826646756917264) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858284177) (lf 9298086850338686091310) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298226494919463764140) (lf 129749620228108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 3228009) (lf 9445579740334361378866) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 102258474139672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002143725928598) (lf 116011227922444) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153054011731837160) (lf 7010609502809062080526) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 794653) (lf 107214061027356) (lf 9003074071839315427408) (lf 794653)) (node (lf 1613893) (lf 95661001654300) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 1062977070374420584) (lf 141302345474257) (lf 141302345474257)) (node (lf 9372081034555501134010) (lf 9445777882225291624468) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 882795696851320965) (lf 3350935) (lf 7231925408891845099558) (lf 882795696851320965)) (node (lf 59927477723173) (lf 79168327057424) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062963875027697860) (lf 9371783745845017919518) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974505) (lf 936826793187459084) (lf 1974505) (lf 1974505))) (node (node (lf 87420906365067) (lf 3227973) (lf 9445795908718429044778) (lf 87420906365067)) (node (lf 92484965266054652776169490) (lf 112155286536216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8855378520966094717072) (lf 9298167921729048674362) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735727) (lf 1153024867290284044) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14228299922) (lf 3391859) (lf 7674701321951836094524) (lf 14228299922)) (node (lf 4094009373) (lf 1080973869248479256) (lf 4094009373) (lf 4094009373)) (node (lf 680011) (lf 1004406082002976804) (lf 680011) (lf 680011)) (node (lf 2007157) (lf 6567779561946705330196) (lf 2007157) (lf 2007157))) (node (node (lf 10773348923200854310916) (lf 138549404860444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 123151745187868) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1098953083653816328) (lf 1990885) (lf 1990885)) (node (lf 139105067180221) (lf 7674611236765148987428) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9739988966106397196292) (lf 3277077) (lf 9002893904764476096550) (lf 9739988966106397196292)) (node (lf 61026184060971) (lf 837748699420655632) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297862) (lf 1135001672419278892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 936838887815544844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842271574581174410) (lf 3490127) (lf 882809985133166640) (lf 7600842271574581174410)) (node (lf 64325524299813) (lf 1008893184392282136) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307415701) (lf 9298167931624653324364) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084202605) (lf 1071984262045827084) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671579275) (lf 3408255) (lf 8707908141265799938108) (lf 10671579275)) (node (lf 4228309039) (lf 1144030862041055256) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 1044951123436044330) (lf 2056395) (lf 2056395)) (node (lf 8523800631) (lf 9445498659048394145812) (lf 8523800631) (lf 8523800631))) (node (node (lf 1035923583015338118) (lf 918828892922937388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 1008908577555300380) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 7674584199774221926408) (lf 7852630117) (lf 7852630117)) (node (lf 9445872510601273245884) (lf 6936777502612443775012) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1204357) (lf 70927023841393) (lf 8707800041680603316260) (lf 1204357)) (node (lf 102815948431499) (lf 918841538850160698) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 1135020364117164060) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798631) (lf 1152996279987863560) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3178801) (lf 1153014971685535786) (lf 11476787339)) (node (lf 131404458746027) (lf 9297942718657935556624) (lf 131404458746027) (lf 131404458746027)) (node (lf 53331750395921) (lf 9372080991117006307372) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823917) (lf 882798990016725004) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5435957257) (lf 3440993) (lf 1153049056546455600) (lf 5435957257)) (node (lf 138001528627387) (lf 927837185984806936) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827033) (lf 116009482878988) (lf 1827033) (lf 1827033)) (node (lf 111225898279995991998988336) (lf 6936741461720796839950) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 8191210140077751713934) (lf 13086670872) (lf 8781587035567761784900) (lf 8191210140077751713934)) (node (lf 516145) (lf 783720896249823260) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 855787288863948860) (lf 16980353229) (lf 16980353229)) (node (lf 8523849851) (lf 9002857866071852417044) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409392645) (lf 17249050849) (lf 8707628905994274553894) (lf 1409392645)) (node (lf 24741897609229) (lf 1080987068958376032) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 783713200205316126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621357445551800392) (lf 8781587002582412951560) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 81000834017453136398098442) (lf 3440955) (lf 8707746001783609655338) (lf 81000834017453136398098442)) (node (lf 3288702993) (lf 9298167898639304491024) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556937) (lf 9298239972726016966702) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574767) (lf 846774590507466764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013756563) (lf 3195245) (lf 8707746006181656166450) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 131948911968280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 127557509644300) (lf 5973385241) (lf 5973385241)) (node (lf 1153054011597586640) (lf 8707709957593427836942) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 794641) (lf 107214866432028) (lf 9003074085033454960744) (lf 794641)) (node (lf 97926681115943859833552900) (lf 918829986595848220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942040) (lf 1153052361456877678) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889558125) (lf 9445831925420820168724) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 8781451911086266007590) (lf 2617368583)) (node (lf 130303739125925) (lf 918813493921251344) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 8265060166213724373022) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 81367081844748) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 3375433) (lf 1044932977064558640) (lf 96216999387271)) (node (lf 102266595197074) (lf 131948911755288) (lf 102266595197074) (lf 102266595197074)) (node (lf 1728595) (lf 9371864833728054919240) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 1153025966801928204) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 3449251) (lf 9002866895261339729980) (lf 1237015)) (node (lf 95509714816837451367415836) (lf 1008918473160097816) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 104576584825608356753915930) (lf 950352991003951142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13724904574675183108148) (lf 7674584206371291693076) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15369347237) (lf 878304192522305566) (lf 15369347237) (lf 15369347237)) (node (lf 13893181639) (lf 102258474139676) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 6936615357632695353352) (lf 1892547) (lf 1892547)) (node (lf 141304224653533) (lf 9002776810074652622884) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9740205143287027277828) (lf 3195173) (lf 8781695105466144456742) (lf 9740205143287027277828)) (node (lf 34637904994319) (lf 954842291477118992) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 8264979109117012951084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 1098968476816801804) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9346855575561) (lf 3424597) (lf 1071961172301299760) (lf 9346855575561)) (node (lf 11363716799950764785684) (lf 783720896249823256) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9003002018649834406084) (lf 9372081009808703979598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 1099008059235991564) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 837756402512576650) (lf 3539327) (lf 8781713131959281877052) (lf 837756402512576650)) (node (lf 8523341871) (lf 1135039055815114776) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 1153037514493132842) (lf 1810525) (lf 1810525)) (node (lf 17114783987) (lf 936830091722620948) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368201) (lf 1135001675037114412) (lf 1368201) (lf 1368201)) (node (lf 114912455614661) (lf 918844280247222300) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517)) (node (lf 115457138711704186097745982) (lf 8707664933691781955620) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1204359) (lf 8658083953) (lf 8707908128071660404772) (lf 1204359)) (node (lf 129205167055019) (lf 1135014320964337722) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893214411) (lf 1135023662652096540) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 7010609499510527197192) (lf 15638257863) (lf 15638257863))) (node (node (lf 909820593553129611) (lf 3326257) (lf 9445534699940041080874) (lf 909820593553129611)) (node (lf 131403384938639) (lf 1134986279256490000) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843385361) (lf 1135002771930906670) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127590605) (lf 1098971775351734284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358941237384) (lf 3539297) (lf 1099009158747635760) (lf 114358941237384)) (node (lf 103916399583387) (lf 1144009971319816216) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728711) (lf 116009885581324) (lf 1728711) (lf 1728711)) (node (lf 141303419363565) (lf 882783596853985294) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6509813785) (lf 112163272884248) (lf 9003074065242245660740) (lf 6509813785)) (node (lf 8657543217) (lf 900814488306286620) (lf 8657543217) (lf 8657543217)) (node (lf 1040479) (lf 1062965523153518652) (lf 1040479) (lf 1040479)) (node (lf 16980599027) (lf 9445588731040941719572) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 882796790993518630) (lf 4630683653)) (node (lf 59926403964941) (lf 1135039058432458864) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 1080950779504132126) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 9445777875628221857800) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 3375425) (lf 9002947950159027896362) (lf 25840603766799)) (node (lf 11216124826914795126800) (lf 9372080975723843518480) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 1080966172666970164) (lf 123709085556881) (lf 123709085556881)) (node (lf 110620845065368920025317422) (lf 1153019369732063244) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190542357) (lf 3211631) (lf 8707908135768241799218) (lf 46731190542357)) (node (lf 4094124061) (lf 918836583665713176) (lf 4094124061) (lf 4094124061)) (node (lf 15101272277) (lf 950352989393338382) (lf 15101272277) (lf 15101272277)) (node (lf 111830139851395719213236274) (lf 9445588727742406836238) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 417827) (lf 116559171977244) (lf 9445804952201567518828) (lf 417827)) (node (lf 125908377215173) (lf 1080959575597105180) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 74770012012552) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 7674593222366639472676) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355786375) (lf 3195149) (lf 8560136018197622521894) (lf 13355786375)) (node (lf 1062952877763674276) (lf 1080943082922508304) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 9298167906335885885470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1062930883167813644) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198713999) (lf 3391821) (lf 855787287454646320) (lf 113811198713999)) (node (lf 1089973376418857106) (lf 783713199668314136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728707) (lf 8855446071655795523656) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 1098986069003108364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86871553228934) (lf 3391869) (lf 8707746011679214305340) (lf 86871553228934)) (node (lf 16912982202) (lf 954876376337989656) (lf 16912982202) (lf 16912982202)) (node (lf 2056413) (lf 116009885630506) (lf 2056413) (lf 2056413)) (node (lf 16443662549) (lf 6936723450620822208532) (lf 16443662549) (lf 16443662549))) (node (node (lf 10846928735012479320070) (lf 1135014319085289502) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893165191) (lf 123151745204252) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 6936642379230459625480) (lf 1925283) (lf 1925283)) (node (lf 139104664527037) (lf 855774093315014692) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9731907717) (lf 3326245) (lf 9003074048749571244070) (lf 9731907717)) (node (lf 61026049810471) (lf 1143993478645252112) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434573) (lf 7527172396562072010796) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630630956) (lf 801731996492808204) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973577) (lf 3359063) (lf 1062957271447273520) (lf 1140973577)) (node (lf 11437512784544503578662) (lf 900814488306286616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 9298240000213807661152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856716849) (lf 666610813397794830) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4093878285) (lf 878288798419763216) (lf 9445804925813288452156) (lf 4093878285)) (node (lf 69823216672799) (lf 783713199668314140) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321693) (lf 107757710114864) (lf 6510321693) (lf 6510321693)) (node (lf 2105591) (lf 1153002877057630228) (lf 2105591) (lf 2105591))) (node (node (lf 1908901) (lf 900827139535339566) (lf 1908901) (lf 1908901)) (node (lf 114912455614601) (lf 1080973869248479260) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 7674611221371986198536) (lf 15638241477) (lf 15638241477)) (node (lf 141304358985919) (lf 7231970443788607258660) (lf 141304358985919) (lf 141304358985919)))))) (node (node (node (node (node (lf 155655) (lf 140204310388927) (lf 9445579732637779984420) (lf 155655)) (node (lf 58827026571307) (lf 1135014320159031342) (lf 58827026571307) (lf 58827026571307)) (node (lf 128106595131529) (lf 1008918473160097820) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 855758700152225800) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3326247) (lf 855777391849898026) (lf 1138699)) (node (lf 61027123585063) (lf 774698304234946576) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192783) (lf 8265069181109560524844) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 1062940778772611084) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140957193) (lf 3391835) (lf 1062963868517138480) (lf 1140957193)) (node (lf 33539064487979) (lf 1080958476085461016) (lf 33539064487979) (lf 33539064487979)) (node (lf 974931) (lf 950352988990685192) (lf 974931) (lf 974931)) (node (lf 62129722499121) (lf 6936714440123032567822) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87421577519247) (lf 13086457880) (lf 8707908142365311565886) (lf 87421577519247)) (node (lf 105015844126878) (lf 918821190502694940) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241755165) (lf 127557509644336) (lf 6241755165) (lf 6241755165)) (node (lf 2007257) (lf 9445534687845413175316) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1335443) (lf 17249067261) (lf 9445795905419894161444) (lf 1335443)) (node (lf 8633913991695749628042) (lf 927853686511222860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 1135039055815114780) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 8781496930589865377800) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 3424565) (lf 8707709972986590625834) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 7600977371862391160848) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912858316945) (lf 8855337970971087274030) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368016167084) (lf 107756703318028) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 3342691) (lf 8560136024794692288562) (lf 1204243)) (node (lf 102816351084699) (lf 131948911951896) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023623) (lf 103359663538188) (lf 2023623) (lf 2023623)) (node (lf 132507057856721) (lf 1152999578522746894) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6509797401) (lf 131954482479128) (lf 9003056057440805912656) (lf 6509797401)) (node (lf 1614019) (lf 1080958476085461020) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1153044113307729988) (lf 1843297) (lf 1843297)) (node (lf 17114816699) (lf 9002947938064399990804) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074183301) (lf 3260675) (lf 1098969576328527910) (lf 11074183301)) (node (lf 59927477755949) (lf 711647907975200784) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306960629957) (lf 7822257243650597011486) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908965) (lf 78068546912268) (lf 1908965) (lf 1908965))) (node (node (lf 81605370723237347941498886) (lf 3547567) (lf 9445777894319919530026) (lf 81605370723237347941498886)) (node (lf 63225878454323) (lf 3624108056) (lf 63225878454323) (lf 63225878454323)) (node (lf 132506252353681) (lf 1144037459110920246) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192058063) (lf 1062952873400696844) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83418980840616371454885892) (lf 3457393) (lf 9445804920315730313266) (lf 83418980840616371454885892)) (node (lf 4094074925) (lf 1135009369000722456) (lf 4094074925) (lf 4094074925)) (node (lf 1777865) (lf 116009482977316) (lf 1777865) (lf 1777865)) (node (lf 16577880243) (lf 9445777878926756741134) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 131948911812636) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 109955995041820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 936823494652559368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224768189) (lf 6567806592340562624548) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13356032135) (lf 3293455) (lf 8707718977986822127654) (lf 13356032135)) (node (lf 1433647) (lf 783705503086903312) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 954857684640104492) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 801730896981164044) (lf 16040943787) (lf 16040943787))) (node (node (lf 6420178585566483398790) (lf 3408207) (lf 1071960072789655600) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 918821190502694936) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 8265069198701746569292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372022478413690945710) (lf 1098992666072973324) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3959660571) (lf 3539325) (lf 8781587031169715273788) (lf 3959660571)) (node (lf 4228341807) (lf 1008922871206674456) (lf 4228341807) (lf 4228341807)) (node (lf 1728715) (lf 1004407181917274154) (lf 1728715) (lf 1728715)) (node (lf 139104664461525) (lf 6936741465019331723284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745419399) (lf 837764099630121004) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874309) (lf 918836583665713180) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 738665108900970504) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345000124) (lf 1071946878650023972) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881518900173848766) (lf 8781532974780047196196) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 112163272884278) (lf 102816082665643) (lf 102816082665643)) (node (lf 7969930299079227113608) (lf 954876376337989660) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 1062924286098276360) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033271307) (lf 3326251) (lf 1062942977795948586) (lf 5033271307)) (node (lf 96218744414351) (lf 783705503489703952) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 9371954890327439704108) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 801734195516096524) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435957261) (lf 3318163) (lf 1062977062656868400) (lf 5435957261)) (node (lf 105016045559987) (lf 95661135872024) (lf 105016045559987) (lf 105016045559987)) (node (lf 974871) (lf 1004407179635572744) (lf 974871) (lf 974871)) (node (lf 70926083956785) (lf 9445471634152094990350) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 999903581552459926) (lf 107214061027352) (lf 9445795919713545322558) (lf 999903581552459926)) (node (lf 1144019321196232862) (lf 1080950779503951900) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16980386013) (lf 140751649374256) (lf 16980386013) (lf 16980386013)) (node (lf 1908953) (lf 8560136008302017871892) (lf 1908953) (lf 1908953)))) (node (node (node (lf 872488965) (lf 17249067233) (lf 6567806593440074252326) (lf 872488965)) (node (lf 26941055131661) (lf 1008922877850550356) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 8855211861385427648542) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551800420) (lf 7674728314962298044424) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 80999653353768227677749252) (lf 3408183) (lf 8707718980185845383210) (lf 80999653353768227677749252)) (node (lf 62125695688749) (lf 8265069165716397735952) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353743) (lf 8855446057362144362542) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007367613317292) (lf 130849266073612) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 3309929) (lf 8707718984583891894322) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 112155286749208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 122608297689100) (lf 1777753) (lf 1777753)) (node (lf 1085498367919587536) (lf 7231970431693979353102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 204817) (lf 10939187228) (lf 9445804936808404729936) (lf 204817)) (node (lf 46734412161093) (lf 95661135872028) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 1153049062921994344) (lf 141302345441489) (lf 141302345441489)) (node (lf 2072701) (lf 9445795896623801139220) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3514795) (lf 7674647266661679644710) (lf 1105927)) (node (lf 59926403915789) (lf 79168461275152) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298815690) (lf 7600959365160463040542) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16175145161) (lf 1152999578522468364) (lf 16175145161) (lf 16175145161))) (node (node (lf 96216999387275) (lf 3260741) (lf 846774590507466800) (lf 96216999387275)) (node (lf 92487031319406406334308386) (lf 113254932381720) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8855446076609906966672) (lf 7600977402648716738632) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191861423) (lf 882809985133166604) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 116558232961156) (lf 3178869) (lf 8560145037491505184828) (lf 116558232961156)) (node (lf 8389107757) (lf 1135017065582231576) (lf 8389107757) (lf 8389107757)) (node (lf 1007699) (lf 1062965521542905892) (lf 1007699) (lf 1007699)) (node (lf 68727329169461) (lf 6936714443421567451156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10773348927598900822020) (lf 138551552344092) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302198343) (lf 131948911951900) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 1152996279987568648) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 8560054952304818077732) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9740205138888510980100) (lf 3424537) (lf 8560226090190170095654) (lf 9740205138888510980100)) (node (lf 34637904994343) (lf 900799095143366672) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191291231262545068174) (lf 1144008871808237612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 1044925280483049484) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174406) (lf 3539279) (lf 936853181466918960) (lf 7600842271574581174406)) (node (lf 64325524299797) (lf 1080950779503951896) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704738771093) (lf 9371954907919625748556) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1099005860212703244) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550660251) (lf 3441023) (lf 8781695117560772362300) (lf 12550660251)) (node (lf 4228309023) (lf 1080987063388209176) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1062965521945559082) (lf 1663131) (lf 1663131)) (node (lf 2023667) (lf 801722100888240148) (lf 2023667) (lf 2023667))) (node (node (lf 1368229) (lf 918828887084392492) (lf 1368229) (lf 1368229)) (node (lf 99135754527527676485877828) (lf 1080966172666970140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 8781388844198808289288) (lf 7315693637) (lf 7315693637)) (node (lf 2089087) (lf 7010564478907416199204) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 70927023841377) (lf 8781587017975575740452) (lf 1335429)) (node (lf 129205167038635) (lf 954870335869190202) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 1144027563506122780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 6936777487219280986120) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3211569) (lf 6936777505910978658346) (lf 13624270987)) (node (lf 131403384971407) (lf 837748699420852240) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418129) (lf 837765192095268910) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091597) (lf 1044928579017981964) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398537) (lf 3473761) (lf 1071986461069115440) (lf 44533509398537)) (node (lf 103916399648939) (lf 1008901980485435416) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777863) (lf 122606552645644) (lf 1777863) (lf 1777863)) (node (lf 111225898279995991730552880) (lf 801718802353356814) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 253981) (lf 102265520603160) (lf 9445669822222513602628) (lf 253981)) (node (lf 8657559601) (lf 94561490010140) (lf 8657559601) (lf 8657559601)) (node (lf 1135030266232471756) (lf 950367286131720252) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8389615675) (lf 9445579723841686962196) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 141304224686305) (lf 9002776811174164250662) (lf 2483134469)) (node (lf 59926403964965) (lf 1135030262339436640) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 6862972508620426952734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621357445551784008) (lf 9002947931467330224136) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 81000834017453136196747268) (lf 3522875) (lf 9445615764733333897258) (lf 81000834017453136196747268)) (node (lf 7583703085) (lf 9371954874934276915216) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579145) (lf 9372026949020989390894) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856700463) (lf 1044932977064558604) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 8560226096787239862322) (lf 7748434236364146507923)) (node (lf 1548349) (lf 138546787041304) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 127558314950668) (lf 6510288969) (lf 6510288969)) (node (lf 1990771) (lf 8781496933888400261134) (lf 1990771) (lf 1990771))) (node (node (lf 303139) (lf 109964249595932) (lf 9445795942803289505896) (lf 303139)) (node (lf 117111747322053) (lf 927837185984806940) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 639585914816921608) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 68727329366077) (lf 6272640672762163413028) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 7010609516003201613862) (lf 9597689991)) (node (lf 130304812884139) (lf 927820693310210064) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028331806735) (lf 8855355976573503766558) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 846758097832804364) (lf 7315742763) (lf 7315742763))) (node (node (lf 113809185431687) (lf 3408201) (lf 1062947375842476080) (lf 113809185431687)) (node (lf 133053390676130) (lf 138546786828312) (lf 133053390676130) (lf 133053390676130)) (node (lf 696403) (lf 8265069196502723313736) (lf 696403) (lf 696403)) (node (lf 140203773452463) (lf 1044942872669356044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691192343) (lf 3187075) (lf 9445588753031174275132) (lf 3691192343)) (node (lf 139100906021037) (lf 1080976068271767576) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827037) (lf 1004407181648838694) (lf 1827037) (lf 1827037)) (node (lf 112434676543674628493180980) (lf 8560027921910960783380) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15369281669) (lf 918841536971112478) (lf 15369281669) (lf 15369281669)) (node (lf 15503794375) (lf 112155286749212) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 7674485120582419595272) (lf 1892515) (lf 1892515)) (node (lf 141304224653501) (lf 9445498667844487168036) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9731907719) (lf 3227941) (lf 9003056034351061729318) (lf 9731907719)) (node (lf 61026184060943) (lf 1008885487810871312) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 8855274919476792344620) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 1153011673150554124) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140973581) (lf 3473749) (lf 1153025966801928240) (lf 1140973581)) (node (lf 11363716799950764670996) (lf 94561490010136) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8117540287063797563540) (lf 9298167936022699835476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 1153051255569743884) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944730714125) (lf 107212047581200) (lf 9003074060844199149628) (lf 15944730714125)) (node (lf 8523341855) (lf 1144046255204073496) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 116011093688368) (lf 6510321749) (lf 6510321749)) (node (lf 17114783975) (lf 1044916484390125588) (lf 17114783975) (lf 17114783975))) (node (node (lf 1908903) (lf 1135014320024813612) (lf 1908903) (lf 1908903)) (node (lf 128106595147973) (lf 927851479636181020) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 765686706665242632) (lf 6778560549) (lf 6778560549)) (node (lf 115457138711701987074490430) (lf 9002812838871671652388) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1335431) (lf 8658083937) (lf 8781695104366632828964) (lf 1335431)) (node (lf 6862972516324592599178) (lf 1144021520219095098) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772262603) (lf 1144030862041055260) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 7231970428395444469768) (lf 15638257831) (lf 15638257831))) (node (node (lf 42332338626571) (lf 3162419) (lf 7010609518202224869418) (lf 42332338626571)) (node (lf 131404458745999) (lf 7527172381168909221904) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192721) (lf 837765192095285294) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590573) (lf 1153014971685486604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114358941237384) (lf 3162467) (lf 1153052355081388080) (lf 114358941237384)) (node (lf 105015911276715) (lf 102258474123288) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 122606955347980) (lf 2023635) (lf 2023635)) (node (lf 132507192107217) (lf 936826793187737614) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253969) (lf 113262784528408) (lf 9445795923012080205892) (lf 253969)) (node (lf 1056829) (lf 918828887084204060) (lf 1056829) (lf 1056829)) (node (lf 1843423) (lf 1153037515701092412) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 8707745989688981749780) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 936839987327270950) (lf 4630814725)) (node (lf 33538393350181) (lf 1135039060579942512) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886871749) (lf 837756396002263070) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908967) (lf 9003074032256896827400) (lf 1908967) (lf 1908967))) (node (node (lf 43432789811215) (lf 3408193) (lf 9445669807928862441514) (lf 43432789811215)) (node (lf 1466419) (lf 86863432089624) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1135009369000722484) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735787) (lf 855787287454646284) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46730922074117) (lf 3285391) (lf 8781695112063214223410) (lf 46730922074117)) (node (lf 8389107771) (lf 927843783054671896) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 950352989795991572) (lf 14564368585) (lf 14564368585)) (node (lf 16577896691) (lf 7674728318260832927758) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 116561319460892) (lf 9445831973799331790956) (lf 1351843)) (node (lf 125908377247941) (lf 1135002771930857500) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 801715503818178568) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 8560036937906308562980) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134610055) (lf 3244301) (lf 8707709970787567370278) (lf 10134610055)) (node (lf 129753983303844) (lf 1134986279256260624) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644900102929432590) (lf 783720896652492844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 1153002877057400844) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3440973) (lf 882808885621522480) (lf 96217938911371)) (node (lf 33538661834789) (lf 86864908501016) (lf 33538661834789) (lf 33538661834789)) (node (lf 1990867) (lf 9298167929425630068808) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017710) (lf 1153029265336860684) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677910025) (lf 3416479) (lf 8781532987974186729532) (lf 1677910025)) (node (lf 138551150198956) (lf 1008919572671741976) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810587) (lf 122606955397162) (lf 1810587) (lf 1810587)) (node (lf 139104664576213) (lf 7674593213570546450452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10847144912193109418018) (lf 1144021518340046878) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503777927) (lf 131948911968284) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 7674512142180183867400) (lf 1990851) (lf 1990851)) (node (lf 139104664395965) (lf 882795691481890852) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 110510650499205) (lf 3162407) (lf 9445795906519405789222) (lf 110510650499205)) (node (lf 34637770743823) (lf 7379409277394614468624) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523155985) (lf 7822320301741961707564) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016382146554406048989228) (lf 846767993437601804) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854089) (lf 3424599) (lf 1071964470836232240) (lf 26939175854089)) (node (lf 11437512784544503578646) (lf 918828887084204056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729159) (lf 9372026976508780085344) (lf 729159) (lf 729159)) (node (lf 70926084186217) (lf 6936642382528994508814) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 33537050976269) (lf 878297594512916496) (lf 9445831947411052724284) (lf 33537050976269)) (node (lf 105015911243935) (lf 86864908501020) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241820749) (lf 116011630624816) (lf 6241820749) (lf 6241820749)) (node (lf 17248985321) (lf 6936777493816350752788) (lf 17248985321) (lf 17248985321))) (node (node (lf 15637717129) (lf 918841538044854318) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035269) (lf 1135017065582231580) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 8560054936911655288840) (lf 15638241445) (lf 15638241445)) (node (lf 141304358953199) (lf 7674692301558441803812) (lf 141304358953199) (lf 141304358953199)))))))
set_option maxRecDepth 524288 in
private def p34907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10bc4228e3312461f742e386530d5949ee71785e90c2227ac33087dd044a1a9c18886e91c560be40ef9221a44221fa4f5ce2f1b8e38cc226842f13d549e691181fd1c6207bc6fa861124e20b6c70c81bf03b2178c302860b0c1238cc7178e37074a1cec49389ef1bf92a26422888293df06fc0ec860b1c5e18147198e0b1b8e113421789ef1511249e9328657111e171c4268926a447382c93c92231bf949e611481fd1c6207bc6fa861124e20b6c70c8e0b037e49d493c8e3524f607642e585e30c0a182c30482251c6638bc71b82470caa0e9439d8e210b8e0c444908e2b10860be444081dea4f749e411481fd05b6386470581d7008e371c6ef8249048a0ba47198e211c6e19843ee86a70f021cca93cd275045207bc6fa927105b638640df866704460a5c14a8dd71c56015417c81dd10fe220441f88431252210493c81d9005a012c0238dc71c5e377c04483a50252003a93cc1fd1c6207bc6fa86111c16178c3028e3324ef1c0c31752758452382c0df801303b249ce6e38605049238ca938d26703de4812937c67f24db109c21791f11c5d499e1338e0b037e499c71581ef1bea09cc1388e351bae199c04a8227062249ae710839b1c1549a61d4806308d6188c1f052679c1609bc92bc1ef1be90b6e0df82db1bbe011c92b81d90b9a4712630cc611bf9499632b820aa4af0b6c6ef8e0b037e495c6fe81ef03fa37d49028e31249618448e2888b111a1cdc3a18843108a38dc44089230bce078400485c70cae38cc12c926387363882930c6e90e161b7c4008e38a4bf1a9492ec65d0cbe15ca925d24b1c15496e0df82d4a49b49346fe525785b6377c09781bf05aa094c710925b1c151d4643f895711290b6e70587511bfa0b6c1298e2105de38dc92b925b863e49661c88e2aa4af1d0c0df82d685b706fc92b85cb0b9a182471b82ef1c420c5c16d80230449495e0df81d90026005492b82db0bb2089292bc3171c420bbc92a8e36a46f371c0098e0b037e09141248e211c660c5c91b47519c161d44911c22f1b8d485e30281d88ea3488c0fe8e31040a07bc9028df51c161d44302860b242e38cc717842f1b8d253e44a82bc8ea3495471b85e70c22382c0df81d9002a00b402582d91b8e38bc2ec873724920e9427292271112109c217883f1c66253c35687af0ea149560df86090e86076400a82d8a4470814705822903de07f46fa92051c62184492a8e330cae179438192230415495670582591c420bbc71b878124a1494e3e79251873a38e2927c205249b382c0f781fd1bea4814718861103be2204421888b2497371c924c08d045e0822923c881248b2564445524382520b32920c1df247f48bc166523da466216a909c1bf242548ee1d3804b0c160f1a91cc3a70096182c1e452378cc2089291ac54109f548ce4ab8888a4631984354522f9102256445044538036088a226c4530ab61132916c93910c3243c430522b90be23364a988cca4371d0c16d4c65926e27b64a9887693d731944f682e51bda076470581fd03de27ac7184c858cd6026c1124c61862e38824f7c0950c5a27b40ec85cb0c0a088c71982970e061cbc64249eb98c237d4316921b1c563194308826713d627b44f78015005a012c0eb80471b8e2a247178ddf0bd2489c6fe82971c6a1bdc642872f0e66198435687d724530e447105227811a487441f887f1112077c10482c106060b5470c521d90b6232405b81430769486e308826713d627b490d8dfd243a07640258dc7151238bc046829f0bd238d432c86f7244b0834911c889244320fc90fc9290c5d4876308862d0bc6181471986570e0619fc64289330e5e20fc14f887f01de375a90dc293151131866fa89ed18c2481490cc27104e6375c71a80950cce088a90bc5e30c0a38cc32b87030416485633f888912ae24ca909c30f24230b5416b80150b9a0762544cdc71bae047c07c8a888d5f162c29e85b28d571aac2e586ae81df06ec02a827b03c103b6076801b01dd483e6f68e2105d6377a550caa12422483c247847915612a86909920f154a11f45505213a426334c23f8cd8a427125c2458ccea4231274248848519d1483e5538aab09062a7a7abd20f1eae0bbc800520f85da0bc47c7520d80a618440f0520b8bc21b1c35452098a2a144c04980970ae5481e04a8661044d48166fa8e0b04d237f2901c59f0a86130c2d9520185760ac458c51ff8b3e136c29e852ca3fb16848f44403852247ea1fbc40307ee14b28fdc6670dc147e66968d2f0a5947de3348222a3eb1eac3d485e0a3e7476c0ca841782da00aa208c4170a2e10428f8c3a709e6181c1e546658cca198c2b9463792be23ca31ac6370b7618d28f7c16d013923b620d84329007168c29688030ae5213e42788eca3db16841ea841d094211ba8f5c7a1041e0d5c19851e987aa11ca8f3c3d50b3e12a423751e58f4e20328f1c59f096a16342d851e18f421faa372c667044d1b8e37285d10dc5477e0b38341061947763358572865b0c7404c822486570cb42b8832aa3b705640b58194a3b30a740f651d78d161a742f051d5a3aa2fb419d8ba4a3ab0cf41a68c74a3a71a3434f85e0a3a305bc0c751cf86ca0b0417f51cd85820ce417a51cb9c6a38cc3788e0aa39317742e591c7808e07628e2c12f05b1470e0db81cc9b8b470c01b80311b89470e735802f1bd5) (ReplayFast.packedGroup 6 0x196471a924f24c2326a64bcdf503fa38c430889ef010e0b349028dfd037607940eb8e1918c638841838c97041205cc444888b111a0ccc41f8843108a1e844948881114632740f0800705a216fc39d8e370f0218bc4108e3898c707f471882cd240a37f40dd81e503ae382c12c8dc71c66195c38185e5041a222441f889512660af433f80a917592a5e2ec86de941b18440fe8e3093df0b3490288a0907b20f400748a183ca075c62f42cf9b8e07940eb8e0b1bae047c07c8a86859b382c0df82cd06060b3c33389ef04a638844508227052a4962450c9ef03de37d41088095114127be1678667059a0c0c0fe8e3103ca06fc112801313dd227e420800e859f07f47188e0b1c6a1bdc166830303ca075c0df82cf18d61cbc302866103b2004c11242cf83fa38c47058e350dee0b340eb825304aa388471992190e5e371c1678e19060a38ac1498dd70fdb047c07c8a9a859f075c0fe8e311c161bdc50685e5060607bc6fa81b903ca06fc19f87ed0e6e0b5a166c1ef1bea2a5c16682cf04aa4862166ca9703fa38c47058e350dee075c1668255041e1cbc65e42cd83fa38c47058a971c6a1bdc1668e1903ca075c0df8c6318d60c5c3978e210c0a07640238dc7113e377a54bc2cd1c3207bc6fa81e503ae382c91188a1052a38ac54b8c63062e48a2921c6050d4d2a5e6eb81d71c16083c6e3811f01f22a5a911c1ef1bea075c70581bf012a0a5c372831f1b8e38ac1378a8f824a043454752199c1607f47188e330e0607bc6fa81d71c6a1cbc1398c9a9143371c0eb8e0b1bae047c07c8271151d0b360f78df503fa38c430882cd107e21fc9209223059f07940eb8e0b037e486462f42cd83de37d416682f91c5607f41678dc71c6207940eb89ef18c6011c1888ddf1c42227e0bf8b96859f24a40f78df503fa38c430892671c150b3644f81fd1c6207bc6fa8611037207940eb8e0b037e0b3c92182cd0b7e170c39d8ddf000e38dc02381e30c12076443f8255107e38cc6e389330e0649ba44fc1fd1c6207bc6fa86110372382c45088431102227c715826f05f2077a44fc1ef1bea07f471886111142210c4409241113e20fc4948e0b037e496c13882731bae38d404a86670446499e12a8e330e061794317525b83de37d40fe8e310c22228442188812482075c7058c970622498a92bc18b01cd49060dc826703be078417c80551c560a4c6eb41e59c1649cc70581e51c4209146e3523f8c1e1bdc31741e5845206fc0f2802d03b1079670581e51c6609246e352378cd215ca0f2c1e51b8d21ae0df81d890d30e942f984e50769079611491c71bbe075c70581bf045e37f433088691c6e1f740ec92750d5a48dc1118225084e38641338303062206f40948e2b03ca21ac07c8dd7052e0a3c71a8df50c260be4920486ba38e377c0eb817910d507960de8267000a02246eb8297051e38d46fa861305f248fc0f2486b825206f4058886b10b6138c41f8769113e1cdc16851c7837e471a434c2291c1608bc6fe81bf0cc221a40ec486b828e02c4435895310bd494e223843f0ae521a6705822f1bfa08a40eb81bf0026012c91b82251c5e386418183a50be613940de873b02520b4444f883f10d223240a380ad076949364ab889ea48f15b422752278eae109c91347ed8caa183c33e85c71266255c48f47e58fca15743f6522789c613941e58e2ea44b0e9c1e5521580ce14b24f5c93f12a10b1e32b81bb011a10bc163493b90ba256444b42c7a42a08320ebc93b249a075c1818e0b037e07bc0fe8df51c621844163860903b20054016804b008e486c6e38e2f1bbe38641d285e905c238844f58dfd240a08bc913842f06b61f7471949eb837e49340eb83030c12076400a921b1c32011c6ef8dc70096004c70582250cc238cc12489ea858f38dc16392251c310b1e0fe8e310bce07bc6fa8611127649340eb81bf058e0b041748ddf008e0764302860b1c6638bc1d292471bfa481432b81df0b8e22044ac8920a48f4724023924d03ae0c0c0df822524ea27ba912c93b249a075c1819211837e484249dd24d03ae382c0df8229127637f49238e1903de07f46fa92051c6218449298e2104b2371c719808d0cae17943819224a4a70c0c16b82d50e8604bc71b82ef1bbd491e49d8dfd045249340eb82c1060e388412c8dc71c66023432b8dfd03de07f46fa92051c6218440ef9247041924ee0e98229249a075c705825504a638cc7108dc70686494c70c82e124ce0b8c1608ddf1c6e07bc0fe926d1bea38c430881df0bca1c0c4438683109b213449d5253a49a075c18181bf24a604bc6ef82ef1c6e1d0c16b5253a49a075c181925aa4a3255c43f524d8372495a16dc7851c61075e0eb82db2447094c93542dba44607f471881ef1bea184493882db1c3237f4926924b058a222c421888103c200249288e330bca249a928c1ef1bea07f4718861124e2075c6fe924b1116210c44081e100120014000888d108a248c444883f05b6386492682c503a607549118e0b04b238846e382e105c6377c71b92511c5e13cc0a9525190b617a42e386530cb238d49279251021a02ca928c42724a61a92927c71d24a1075e91181fd1c6207bc6fa861124e20b6c70c8e0b037e49e40098015005a012c0eb80471b8e38bc6ef83a50bd20b841748e211c6e49ec6fe924f2492489c162888d084e)) (q (ReplayFast.packedGroup 6 0x1cbc3f68dc69147071401182d48d03071413386811087006c01181ed0ba60b72340c267038a1a040f6801d00c20b746eb85d904d6228a340c2670ba218941138e3504da37f20bfce0b038a37d40bf826704e24814139826f1bae38d471580950cce0c7c113417f9c16001c6f681b702fe255c43986810eae0734016803b1bbe04bc0a44757800e210c6f64681800e37b433ec2411b8d171601b8dc68797195433e41df811203e4057417f9bea382c0e280071bda05fc16a893d000e37b418181b7125a073e444887f041608242e0800503c105fe4448e0b038a001c6f681b7004600540148127026a04cc0978ddf0076077c2e282d70b9a176439b87490e8e1d0c71b85f505e2073c43b887912a624fc49b886d12a227bc4fc822502fe388412b8e3307961d5c3d7835c8797001c6f685f51a22344c27184e51c5e0f241e583f7084e38c4381867e82ff001c6f682f10bea05fc71987b7244e1a020bfc0071bda0bc401d8d111a26371c0bf814709c613947179253079527e60038ded036e22246fe8c9d041927be0038ded045208ac1128dfc8b8b001c6f685c5127b08fc1158c608b8b0c0c0038ded036e082c49641df800e37b4444887f1bea382c0db85c103be078400280551bae17141818845125b37f418f8927862e48a47154845836e08ac10445c5800e04cc0118e0b038a0b5c2e98747108a38cc2e28202908b194c32b88451147089c6fe45c58ca6344468988a3044e37f432c8e350e361b8423585c49147001c6f681b70ca6228c6fe8659045638d4104829f06ca38aa451c293044a38ac12b922891431ba435248458cae19546fe82971c69210e2fa85eb05b638da420c5f1238520fe2f582da8d7b14fc29645c58f1e14b22e1c1b7039116fe01b83918bd6470a167c2cf1c5d0c1e314852c859f001c6f682e505ce377c71b82cd809247c2163c1c1000e37b4710920f05be0bb470c8e370e864712003c1ef000d0036106800d0b8d07964a9892c83b3196c353404f82e605c401540079c16498c00381e5059a37f46fa920503fa38c4308804f141a20fc49989291c1609647198dc70e06179416386310cfe38bc1f184272475001e00392131c16075e1ca8e2a809f0b349028dfd03ca075c70586530cae19647198e350c0a013c62f82cf1c560e4471083971c721f5c38e86a6809f0b346fe86591c6a195c71985c5000e37d40fe8e310c2248140dd82591c42371c046804f03b238ac14f8dd700aa03bc4408c971086049c097884113dd07661c88e0a809f371c166920503ae2a3c70540079bea07f47188611059a48146fe81bb03ae3864493888b111a210c42288811146077c0f080ef05f200140038dd71c56013c2e1865905a238d4183829f1c42318c450404f9bea38641668dfd037648140fe8e310c22249c44588431102077c17c8e2b01de375c444883f112a0794705804f03b20a7c71a86f713f20af20ecc2cd240a37f40dd8df503fa38c43088e19124e222c421888103c2001c002888d108a228c444883f1252075c7058c631c420c1c16885bf0e7638dc3c0862f0e1638e2027c2cd240a07940eb8c5f1bea0b346fe81bb240a07f47188611124e222c421888103be0be471580ef1bae0784027893d111220fc44a81d903ca382c14f8e350dee0af435e80f308aa03a41bf839b242d249e6fa81fd1c62184416692051bfa07940eb8927197a0c0c183921786b23882167c2cd1bfa19641678e34997b06ec10582090b86001400581e1245e0b42493c2cd1bfa249c64ec08d1b8d0b3e14f82ce941b06ec43f888903c2001410649f9821a371a42ec95910b927be00780351bbd248e2ca87e683b327bc70c89230046004c0df81d90b9a0b624f7c923010e004c16692051bfa06ec0f281bf13de2204421888b041a195c90b8e3293df021c4fc892313de004c16692051bea37f40dd81e503ae382c0df81df03c203bc17c80071bae38ac06f81fd053e38c471a86f70cb20834445888d1086211449e88a30d761fbc1c5830305a21cec0ec86091c6d248e6fa8a0d059a481404389231c32249c44688451146222c421893d1102222441f892913de37d46fe81bb03ae382c0ef81e101de0be40038dd71c56037c0fe829f1c6238d437b86590d761fbc1c5830305a216fc3174927859a37f40dd81e52496083418386571c4209647194923859a249c49182609937223454480ee924727e449381d513de021c012802300260b349028df51bfa06ec0f281bf1a22344c64b81e101de00246eb82d505b2025c04983030f520cc42ec87370e8615cc104829f1c6e223471a88450cb2248c2e385e70be638c4717925324760f2c32785930d49325e1668dfd037606fc4408843111632724fcca0d1be9249e0438023059a48146fe81bb03ca09647198657041a222c421888104b238cc16692051bea37f40f281bf05aa0b6418187370e8638dc2f68a0d03760784004892693df021c01182cd240a37d46fe81bb03ca075c0df89ef13f207f47188611192e326c71082591c66195c2f2820d111a211416c89230e6e171a64dcc9700460b349028dfd037606fc64d8c9da4960c0c16a4c9b866e325c6fa81fd1c621844166920503ae27bc4fc80231bfa06ec70581bf1116223442188451102248c0778dd705aa0b6404985d30bb21cdc3d4874304c20cc471b85e70b8e) (q (ReplayFast.packedGroup 6 0x49b2955c6850bc14aa636791e8a54f167c2c788370b6925a64b5859d12d21fca933c59f24cd22ce3cc859d06f21db43f9487f90fe22ca952c79906f2477a936c59f24d9484e2d283d5095a484a951c8e511a947a62d280e523d113d626b84e8877b13d48f883bd0d514a862cf85b487e70f3c1f944f98a8213e2424c00f121e212294fc5f90bc14a7606e91e6a537246c47c48e592d6239294cc6190db9344e0e18d12a52f20dc93944f989b613e28f8c4db23e10b6e26d82daa51306b494449479292251a94ac5950d2e1f8a949c7730c721e42948c5950fc54a3e3d08383251b168c4138771101513e63b184f8a51720cc39851d18b4a4742944c1a516094a1e2ca87e89127231c449489192922242942c951117d4a0e20e8572a5030d0c3df527f8aba157c197527d915e49ee4af88b289cf135c1d784e6915b25ac45652798da649d247ec96b11fa144293ac7750eee1782939c59f0982150c2d848c5918e2312938c97111d72524475526f8d2e12fc227526d898e16da8efc2c123bd49ae2d2838323a1499e2c785b4a4cb14dc24c85aaa4c7137c2b952618f3a1f9a92dc4b308e549662c684bb0b61493e342879f0fc513e62c984f8927b136c49e524b8b1a12f42d9524185fe22c64aa88b090df255443752358f2248be3b9876f0bc125764af895d0f811abe3578968a4531e943d185e0a44f137c3d1874aa447136c91a52198506439a90bc5a30f4e0e0c408521381b611ba907c4db0b2213e2902c4db09f147c61db84f4a397129c20e844a9c7317e43534e3789b613d248cc91b1231072632d871b039138ce09782d49c63168c1c286cd101d38be2c787e69c571b4c36b85e09bbf20b43b885a30eb61d843cd8dde9c331e5c19f87be9beb0b048914ddf9012375e35f86c50bc1371e0b680cd0319344e33082229a23244465ec96b12d132763d08c978b2a1a5c3f4467d86a219f2631c59d0eda0dc43f94c6182de16948e8832f02b20b6261dc76d06e2222a3abc59f0ead2a3e1ea841492a3257c4ae493392c22234275492d91ea1efc4aa8960924f0b0417a48f391e6235e4af88d6911b255447a488b8b3a1e5440c867d0fe6220e4ae887f92be25b23abc5450ead21de30c8808907f1d6c3b085e08eaf163c41a85b48d5f25ac45e467d903217163ca87be860f167c35741cd807e073216dc591076e13da167c06f10fe255c42842998cce1b7a0ebc8d10e8600a42f041cf8ee60c1a006ce0b001a075a0e4c5f90d5100360068e19000e37b40db81cf1bea0a3414d82991c1637f471a8dd704562a3c446895310ee07241738e37107e24b20e7c267001a38640038ded036e0b3c6fe85c51c6617c432b82370cfa0b9c71b81cf05820b6c4a9888d041a000c00281cd0fda077216dc1b710ee220c0e6800103b9073e0038ded046e17c40db9265039e22344ab895310e6220c0e6800103c2184416d45c5859e37f40038ded0eae222c71085c5062a0c4c18182cf1bfa099c0068e19000e37b40db867d039e0b9417389571bbe38dc4398c3b124d222e1678dfd001a38640038ded05be08cc33e45c5801a38640038ded0b8a19f41738e370fba0d7233ec2cf1bfa001c6f681c9111621cc6eb8957053e254471a45c5859e37f400387571bd90b3e0068e19000e37b414a8e0b1c6a184c920887f12ae24cc439867d1c6a003470c80071bda06dc0e482e705be38dc71083110b8a38cc8e585f10caa19fc0e68427007e0b3a2e2c2570fba0d6a0e4c0071bda06dc2e281c89877001c6f68d111a2630ea62fc0990ae5210e0e28842987717dc2f88e2f1c66012492991f088a71894333845303d9254632c89509867196c1314a8f8cb20a0c048820c9117015413d81b7111607842dd85c10396247c4f7488b836e21fc440895712b221cc44581cb0b7a27ba506c05f0a5922e649f88b893f3186436f49ef812209ec106495184fa184c506493d8b1613e249bc3a5085e0ed248fd23310e523460e2874305b1222648788d08fdb49444394757846a371a39bc3d708291a063ee836087971bac1e542c787b200aa105c08d016d05fe1d284e50765003670580071bda06dc0bf868106060b1c13387ed1bfa08ac0fb87571c62082c39b892d10e6255c444891f108a00340488e35053a375a496c0071bda06dc493c5c50399082e0038ded0456099c0e281b7238a082c6ef8e3500760a740e68dd710e602444ab888904111fb6705817f0d020b1c1468926858f0c0c0e280071bda0b1c3f681ed03ee18947188e350bd624b4105c1c5000e37b40db822b04da1964105888d12a621dc0e6803b238a377a3f6c1c5003a0b62163c303038a344c2e982d30e8607b471b801100ca01846eb87ed1bfa0c5c18f8327058e38ac0ca8275030a30ca3f6c0071bda17d40db826b04560244104888d12a621dc0e582f10292377a340c17f038a1a0416b85d30fda07b216bc1c505ad228e0e285d10bb207b400e82dc8fdb007416a46819c1605fc34081c5000e37b40db8d1303ee38c42f587ed1bfa08ac16b82d50e6e1d0c09a8133025e38dc6ef803b05e2072443989571112247c0068e3505360a7471581951bae0244422836906ca30ea006c6590c1e00323f6ce0b02fe228c148828f051a38ac9148e311c1638d437b8dd7038a001c6f682d705aa17643a1812f044a38dc6ef825705e2) (ReplayFast.packedGroup 6 0x2292493d29b11510d0e1a18926a6fb146c0c7524191660de40ab82c10eda49044b7527d85820de43b692a524fa0bfa922d245112d4dee1ea84ab08294d8e9b1840c92d31b34407415392d224420a6c153002a05329bcc5470c9610329bbc4bf023d4dd60098084a6e714cc96f53718d6a1fda9b7c09500554db623791faa6d717e43f2536981ca11d29b3c79511bd4d9633382910445490e3309242a6c701149125361875615ca9afc9f11bbd4d76365846ca5031d3c940535b875e4562324c6192451190632086490bc14d6630093578cb61782940c79725014d563d3832e853b0a743705353a4560ec29a8c1d1269f234c43e534d8daa1b442f0534b8c060f1a9a4c3e10a594d1e30383c2a68b193c260841492cf22dc4b35343884211429a0c7a710214cfe1ea846ca63319cc98c8430a67b0a5c8fd533b8ede1d2a99cc697097e1cd299bc60707914cd61e7924881c7035c01540df81be038c01545ab80c216aa999c8270f364cc63b888088fe71db43f9532f8c8e1782996c60b24494cae4758916a65311ec924532787aa133a369c6d70da620fa992c65b0d514c8e2b687eaa64323ac4b887f6a63f1d248e2531d8b3a055c3b6884b12e61fc298dc45924e21fc298cc5510f754c5e2c081410e9e13aa98ac56d08a14b2632892c8a627015c042531187064c2a987c085261b00740a4530b8f4e202a984c96f02ae23fa983d2af0ae54c1635a87f4a607107c2f053018aa21fc24a6c53d12994bfe1948572a5fb05bc0ca52fb8082021297cc02302914bde332846908494bd61ea846ea5274a4c979d2af0fcd4bc61e7845a921318bc484892aa5df01141e252ed8c021a9a975c0db02414ba60418124a5cf151441c85b8a5cb151492552e38a8a20d42d852bd8106151c32892bca5c349c422c52df875e13d421888e111ed4b762318572a5b70e1494648f38afe0ebc47984f4a5b3116438892d7909e252a96ac15900551fce3ca87f2a5a706340b78388a5a31adc22f52cf8836116a09bc159026d4b3631281eca59721242e352c98bfa0f1a963c6eb08b14b16025860b10d54b0e3cd880aa4b71e6c40452498836116290ec049078d482e20e846ea3e71ad41bd87f6a3b310f42b949ef8d6611624b5c6510821257e43d88610171256644f885292af010402284f692ab01742964953877e38da4a6c58b0b61252602384fa928311f4339893f8862116449bc8e511b524d61d2921c877b136c1de49318cb6482a492c5a523e5075e0e281d69243168492d41cd8bee073233ec5890cf90f2e2f283ca923706e44f7490f8bde24da229c1c308a5231e0dd924883bb06e40ee45ab83824762168c1bd05a107860dc81e0841b06ec1064209837608221d8c3a507610ece1d283b2876b0e941da41cb836e072a0e8c1b703a1116e2cd845a89d7135c27545998b3216aa3f9c59d0fe51fd62ce87f48fe316743f847f98b3a1fe2230c59b08c1117e2cd845e88b3166c22c445d8b36117245bc8c7116d22ae46388aa920b246c482484b9236212a42ac95310a924264ac8908913f256444f48cb92b2232a43ac95910e924364ac893491c3252447048ff92aa23fa453c955114d1cf64af873c9203257c48048dd92be2372481c96b120522ee45d8940921722ec49848d39176234a433c90f10cd215e487885690db24fc436483d92ae20f2432c95710c91cf64a6873c8b8f24942e349099242171a2aac90d0aa9241e4848554920b242c2aa4903920a1552480c9070aa91446480851091ff23fc288484b92061442007c84b001d211e423800e83c718440dc81e2a4cb166493252c18e8604cc16c51f18a7e16448f847f78b3a1fda43bc5a310ed492e2cf924aa4db20dc93652a989564aa2719c1c51c6521a601e8868a40f070c903521b838a486a201c625080547de0e191f6a3cb168c8f246e583861b921e1c3a707850f261d383c88e97137c3a5432d83860cb209bc4e1026d07b60e081ec843f070c10f45b78b3e16da2d9c59f0b6516c62cf85b089fb136c27e44f789b613da27dc4db09f510961d58424878b0e9c1e243c7874e0f1a237c5a108dd16e62cf85b887c30ea41f042278386089a110c1c3044108960e182248447070c11144718b4211c2236c5a108d911ce2d0847288eb168423a48118b462042404c5a3101120362d1880c9bdb001c6f642dd838a0b7216cc1c505b10b560e282d4a38b07148e241938b4a064a0c6c5a50319063e2d2818e9017168c405480f8b46203a274c54309d14a363cd928ca44f1dd49134c85838632128f1c54323c5476e2d291da8b6b167c2a285b4832b16940ca52bf87ae14b295ec3d5095a105295dc01d029d4ade20e844e9b8f151c41989338c961e4247cc0d911eb05bc1bf81918b4a064243bc77710ed238e2d28dc691bf1d3c49944e98b3e4ada0bec59f0a8e20e495d417b8a66135c2c48673075e05ec27488f911ea246c4aa896511be1f040be843882f716240bd81790f8210e44b2891b11c524ce26b858906a624ca92cc59f24b1235e1e788ed07e2235c46e49338f7e050c49948f391e60fba95dc4c10b714ae606680d300554ade2c684b50b654ad60d28b06a567069458552b18d5e0e8a957c79f0f3a178246cc95511b14ab62f0883f0ede1e42955c691255521c64638870949306a40d28a48a52f163c94b526d8b1e)))) (q (q (ReplayFast.packedGroup 6 0x1ef63de854b0f8552de33a8714a89f0254333944e9a2334443fa54b58d921b0c2f054b3888648eaa58c011002603c2a57c74b0bc148360cd8aca8ea301543a841e783724832034c1e700d152b69e5862ea957066c61654a9834a06b45764d4d8e760b4268bcd4d1a4a34ac11f8d169a9b52a46a482451a99527601b949ca95309041258d78a94f323440f8c94a94b215c43d54a38ba21aa25bdc19b16f55286117945698fb10bc63e4d039a06207c67e549f806e0224a4ed48903a1526632b820c995b1acc656547fa8fe5262a4dc6550cfd52662d185a52932328e6518377186d52662d185a506d20dac61c54979046206465945578ac6155c9d9549587c61322a49c1ad03522a0aa48cb8d036a298aa47c19f032e068453b47538bea1cec3a9548b8b4a522ca46c37706e20dac61f548b8b461694a458cc306d23112a45c5a30b4a0d941b78c4ca9134e8405754878aca158c2d185a507160e341078332a90b2184057548382f202ba4b2c28f12c9520602994709a03209440e88211a0151fe2d185a506ea0dcc1b38c4ca8fb0fb4318547b8cb20832a3cc6f70c1e18c2a3bc4f30c3951d602a828928e151ce30c85a10b46196c38d86dca8e3184c0f0546f8dd250faa36c68f0bc151ae39186e2a8d3025437254678c6251964858886a8c7015c0745461821a515a4b2c5a10b4a0254287c06101e10bf60a1896485f70bf428782faa8bf02541478222a8bb00e41d8922b0161516e01891c2a8b3019c030846e98cb17c4a2a8c650cfd4f3630793cca8af0234a2853cd8bd64f34a2a429d8cb6189438f84670539515601b91c2a8a7100491d54518cb209b415e92450419513602a944ca89f0a5c111493b857a24ec059544d8c221d4613882bd0ea207822ddc5bb0b8219fa42cc8d310b1512e04682690419512635c87f4a88f0f3c240845aa88b14ac404880b2887189414d81ec99b33364669848119d1333e2498ccea88311f42418cd0999f121c24c8cce99b311ec2468cd8a87f196c352543d8232134aa1dc5410b261d8c71b44498d8e0f6c23643bf8b2210742528693077e1122070c0e123dd4c1e2ca9306880f101c2fe8045079150e62fc86010f2150de29b94358af61662a19c06127f950c624386b309fe1fc4280850b0b324cac22c44ff92e225cc475891908b213fc2cc53218d6627bc3b69320a85f3a8c7ed824f21c950b61328220a85701142fe8407078d50a6330860504aa1aa2a13c5930b2a4892a12c6030c0e1f92a11c3e719a550867f5824b1d65507e7f4824b1d615076a0e90011d8a0904871541da83a3aac11f8e6ea83b092c1228fe2a82b165434e87e89f9350547e48e91046e39a27e4c23d1f9150567639003046a429a119c2330472092c7e842339d3208cc7384e59802650524f2c03b007e00dc72c49e193c2279416089e6a837128c2d854199ffe3b0c12090e09f93093c7e454118cb61814a08886aa82f0b9c7da50279fd639dc12490269feb199c1104fc79f8e3fd411b82351d713fd67fa823d1ccd3f1e84d8fc7049e3a3aa0ac02302a1504e06d86e0a823005c00c92748303161c05681808b5718942d5540f8b1614f4950537b8c9e4deaa06c5790b31502e2bc848d0b31502639a84670e59501e0e081bf0405501602384fca807011c02584f6a80317542ed86e0a7ff172c37053fd83da1ddc3128810a7f712dc34b87348c7718ec3648732a7f3154422c53f79c6e4fc490253f585ae1d243a3880aa7e7481471b812f27e301240a453ef8aba157c19853ed898a193c20a53eb83d218aa9f4c4c524754f9e0e781eca7cb476c9f28195124a15bc1ee846ea7cb14a40ad846f084600aa9f1c47308e214a42b7819485b714fc16d53e18cbe1092970c6b9079e106c97087f8a5734f1495c531f86624c7c19553df8bf2080a9eec1e705414ae695c8417a78a064c0c8815b082d4f6e93a880ea7b3033c06a802aa7af01f403b802aa7ab1e5c3df53d3a45249e6405927910194f469628202a79f020c09153cd8c624f2e485887ca79305bc0c853c787ba035c23747ed8bd6470c3f681e0a73b020c9ce53c582d605640c753c38eda0bfa09bc16b026d4f062ca86a30fd14efe318806f10ae24ba974c4c525d14ef6952887f11654eee0b58572a773119c26753b7883611729dac2ad1d454ece34c87e8a763050c7ca53af841e0caa9a2c54326894b7e3d0832ea5ab056c96a49ef891e106c1e789eea58f123c20d92c725bd16de2c685b682f7123c0bd4f8185be3e029d6c265240e096a9d5c6cd0e594ea62a184c30b7116de25e85b6a74f1e5c33987c0a74b150c26085b89f37176435449658e9e3e6a482c90512c9249e3d2881085eb13ac49382f4a74746c489d82e720354e864f6885ea73f249c1a1539d8c9e1314208539b8a364a829ccd399273a4e6c842824b1d194e761158241047e3a429cdc233046a3a8a9ccd3991fb6399411c8fc4a7334e6473182451f914e66117822d1cd14e5e095815ca72b43a4758823921254aee00892baa727011c9c8c60910d5187602492248813037409143fb88120fec296461b8c3a186c296538f8dba0a929c6c57709d54e2e29885350a662d2a9b5c5fb26d54e260dd822b03994e1e3b6815382a616621c7c5a50b460e3a9c2c3af09e94e0e25785b6a703083c1984217842e17829bfc8b3197a) (ReplayFast.packedGroup 6 0xf6c23755c98a82483a6bfcd7f0ae5571e210809ca6c313749b055c584724252ae1c57b0f81550e3949542ab830374adfc4a72b7b107423855bb8d461faa991c44d089e13cc99148cf90da233a941c5a125054cfe465892a89431074250933eab730e0493c55b78b421124931c5e123ea498a937c59524dd56d69ec811aaa5715e4a9555b3a44e375aad8c8e911b20fc2ad7c48308b1009e00b80270291566e041959aab5b481427e853f2475539ea73880aab57180c91255a9825e011c0a855a788ee0482997c049265d327e1b78c9eab4b145c23755a38b2a1a8cac255a186de0ddc5f1559f8236049405d847708b5330e1bb8cc2ab3b2f341a38ba4865707140e1832aab3712e4092559990521e6c94a559781ba1b3c49055958aba202a1dfc5a1083a0efc22491f50ae64f1c02743f1879e11e41f855938c06180471b52d789060f3c06186b725ad564640588090d9a0e1aaa4c5270a32193caa4520b894e482aac7c5d10d4d13ae2c084eaa5a30f3c96843c18782112aaa8c5812aa128360318a0ca633161498c558d897e0492ac5cc1d17fe0ebc6055589897a0c1a8f3c55b23cd561e25f844c993f0dcc64f5585883a129c227558383362b52ac0c58d097616caabfc5f703a11eee5fc8479181d10c621895530f754e0e9c186cb095e156c2ae846d0a4e2022abec479266948069008a4b05662972abdc19b158955e60cd8accaaef066c0d0819715a555d615983a2aae7128c2d9557189860c1a336c41f043a19b2ab7c34917e14b5e38b92d708bd52de15b94b6aadb16143e085510861258e4a38962aad7131439a5569841e097a461d2690a59213e42788c2aacf19cc610556586720e8aab1ceb31c2a03d479355618c060f0a70cc5851c31557e1ea84a90a864d8c20686072aae1faaaaeca8910bd556e2a184a90b61543e91d950f078d556619893b38cd6109249ec53d12790b1e1d482c6906f20dc9d9550f8c0609729b1c4a907aa150c9b1950eaaaf180c2fc840caaab2174429538390624e0aaa9c3ad0e9a537aaa8c14109d5553e20d8900859f079c02982ceaa9b2124442554b895a47f2aa4c0830829141620d88e5120614149245547824a119c08d553184be1ca409254d38b9254c29c7c1c1271d364e2ea83a90bb60eaca6940e780ae039a6a1cd531a860b946c9532d80964cb2aa2c661044d550e38f8808920f23fc4835541a84a0f0aa9fc293240d54f60239522aa7719dc15c80ab1d5954e604d82269f3717347cd5537990a15caa9ac661044910e60df81c304b510d621a8549087154ce33086a4aa631744352552f8e821eb228ac5150ae554b62e685d90d4954ae20d847b0d7254a627f87f6aa4f1984110552588f65032a91c60510d5548606e91fc81c70344071551f81ba0482a8ec2150661546e06e8470aa33083c1515517812a0aa2a8ac6890bc14c9e20993270821544e301861c954b123455243bd8a7e0ef2a46c9471181330e1b7836919852abea468aaf18994a161d192850f794ede35b93b725ae1c529dbc6b7276d5446008801301cd543e2a184a9151d543619c833f067631b29c7c5d7038617749c7550b844a172c4355507aa0e11ec5fb5509935606844e2550788f212346085491a91e5242a82d505222a1c9c88d55058e561ca488755039df60b9c75e55019d62139472a54ffa9fe092411790b4a9ff43f411e908880d303541ec8068988b437c87484e51ee12abe1b48c44881f105420785fd244926fe3cd86cd105220224dec497092611f455749b192da49ec186490189ae15fc48049af937a26fc0154075936226bc015407380e6000403a54fd8d661fdc93893b6a9f70dfc8e8539b8322064c2af939aa5eb12b497a54f98eea0b62a7bc543095216caa7ac1930322146c2af85b2a9e70dac1b28be2a9e31acc23e8714a9df13149e754ed896216cc28b851b08de15bc0c653858afe4e12622c36506d63112a75c1af297706cc53b4c65849e31929d3c585274d025e2ad809691e714cc479544b845e512a66ccccf19b151062439440a3e71db48f9473d82b2063226cc4d90e7951162bb94baa65f181c9974c638f2a318aa0dc58d2835108e032944481c3108c07053178a6a4c5a0e6c1b70399243e01c890e88a70a4422954e98e8e17642e986e10e922042a5cc53d29714b8e2c792e2a7f31acc9fc87f4a9cf1ddc3ba92291bae203235ec4db0d79539624083cf08b14bde2b98097812e4bda49fc41b127d250620d8585128124de49b8430a9c705bc2d287a10b2a15caa70c16f0319511e20d9446a8631e64a18492d867e4e9a275c74f125a13aaa6fc53d0b1638daa6ac3ab0bb60ea42ea84b129aa11baa6ec54529b7163495054d9844e096aa6bd1a3220a1bc48d254d581ba1b7c23654d38dbe11d2a68c6b91409533e35b86b3141153360ce8199130d532ea009330944f071c7e4824d0465288e19185729443288423d848d14452886513848114414d76259935ca6b711e49ad535d87560ea49ae5379874e0ea49bc54c7904a531aa64c54109ed531ea6185e0a98b057429654c3934a53060d289c4a97f20b499854bda87e1a9432e8808a58f0f3c2c3853b075e04f427a88f311e2239496354bb8a621662a5cc58b09ed4cbe27983c898c72064631430b87024c2a184c30b0aa60c223e1c63f265d198e30c86630bc1)) (q (ReplayFast.packedGroup 6 0x2ea2649c8131042208c40c8c93191e2c141c294aa9927324c5859689160d324e0cd8c2f2d1206945d54c2f985e0e1464956898ee2151432692590d9a4cc4396865d28721ab29adc3e32ac24d6ab43c385033630c2b42c5f90e361a9aa11c42b28455a0e18782d6ad0303144338884a8cf32bc411881f196a4ccc65b417f8c220fac01985ef2006079c33b9466807b00f40bf567f8c2242c2b3ec045269559ee2938790acf31e443b782d8acef17643b45675a67e18d2b39c5d90d5959c61f18084acdf30340d28b5aa32b38d41f59194a69f4d3c0e6566d834a2f32b32d665270950160259404acd74b54296559f879e106cacf53878f324e1a449c89311dd59a62ca86a31fd9599e2c984db09f21d8ca1d87e30092494c9a5566591e22394abe5663905e59863b8930a97bf0364b3092b8966b2cd40d28bdeacc3255c08d52ff82de15ca193c32725fd597e3e18790acbb0edc206565b8ee24c42b2cc771105e4c42b2bc5930ae51b4e3699332acab207c1ba952aaca720bc18556518bfa1e42b1cc5c90c321da43c844ff8af211ec27f42dbac72580c16d56398ade157c25c83bb089557e62a38414ab2b119c37152218ee25654a9c4cab8bd257e2653c16f0f4e0e0c198491b8c26196413e963881df494491980ef0b82246a652cca5091e11e46554ca5994e11f465250b1a4420782721ce4323760fac8d04dfda1620fac6fe564f80663712b26c5f90d49592e2a285b8993f0e1407288110ada15c423a85290329312e40b8a7c988732143308c5f044930fe91e820c987b30f462582c1188530de17783a2909f213c1d14c35993e30dc61f8367186930de1b2836d186d592691580b6ac8f03f407b8dbcac8b0faca2e56439d56041c7064c9f86d2327ab20c23d1f89563e2e4958eac7f374c0838e46ac7b19942318424ac7715041e4557382da0632aa1c6190cb6531a9a8c03f26a20ec2a8ec02b009e5472a49c5f1049e515253ac58f14e91fc64728cbd2492142c3f854918b1a55caa47c04102a14c1644193a693630b044d888b2861b1e5c1a2816706194b4e3ca930489ff1ae420d84ff289147ae0b791ea94eb29d497151eb86fe47aa53ac79b0ee2550c6ef87e294b329640d28a74a2570dfc1974ff7a4ea496a7f6c7a106ae1fa27cac7a70f360d6a64dcc9b12353e163b8880e9eb3200414f86e29e9f17f41e4442988520fa41d84f4d87fe0f0a469c2290d51233e4118c8a908f4b4c1c64233a91e524ca4841b7908e06dc11982ed05be3e12423c847119e40141748fec919f0b841778ff6908f3d347a782e31eb108ce0db8f7f05ce3e520dbc2f105d60b9489540a5867a0d4463c40a39f9208cc128823b1cc50286378949a801f0bc427281b70be60e9405181d10142003c42388d310da21a405681468143028405288cf028d028e27283a510e621e443d883d10da22240a380a310d1529601994a500dd58e60f08005041958de2b88194ac6b2064aed56338986150c2d8437d86fa4c82b18c67305664edab17c16b031953b625894eca9fb11f4a7e562d835a06a452d48cf919e0ed2b15c79b25ee2022543caf7035e2a1a993d623264e134ab14d6292c563d6c1708ff8ac570bac16f8f86ac53401c7cb82e52259589e71483eb22c158961eb8412ac47151c2a284d2ac431bdc38191bca7631d3c9d854a5a94a0732b0fc095044d58761c1816f26164794295944f0329586e04a821eac33586488a86f52219586637e86f72351585e3a182d6ac2b014401780f500dd400e2f481e70762232c440424d849a400aa8bc2212a2e0892a19c16f0f4e485ca278330a7fb4ff4a19815b0329584e3348224a603239465e9300abbf1b2c3cd94bea85f53243b44f5384a60c5cafe82dd0046542a059c0890165394602a827103c127964f28f531ca200f47354f53806a00e47a9424d849a50bc11f82411d8d50be1268ead049650ba126c24d049e090c7515003a006577c7328251285d577e12395dea0073f947388245200558460e79348ac1f1e6c2c7882b0fcd58363b68300ac1719a41105609a96a1cb2b03c76d103e054ab02c5930f361f8ab01c12d0291580626d84df0ed14dc61ba9370abff036408f530188be11742859300a9db036ca76855b0abe11bc938c529031911863fb927108c1227e3d3880880e301c40a083b2813f0e9444088851196227c42b83b1013e01baafec01500260c5c12982250bb20b72afdc02f0bca10bcafcc3eb076157de18f86e4abeb0954a9155f385aa0b5c00e85d303d957c626392e6aa73151441792a0911714044454b958cd6088a57acb95034a2bd267dcddf2b31339640f882319f5330e4118ce492a71d942a0895280d3020c0344aaf99862abaa75c1a529d524b6410892c812f15bc04b538d8a624e329c2c53327091cf60b5873c914719aca9c4843851a0c7c42188a3044d24d601c8934a5c311e497048d788f2235a630c32b18c150c640d9430a58f11f4963492d8b0a24b2af7c63d0f2157b63a18768abd7207c4128abaabd30cbc19982930719579e39587250899552631e83d70819192e2a3864b2a921e42672c81f19c957961c09340abc71b34a5f55e1890e52daaefc2491cd157763008768abb71e543e055d99c9a042478f55d789c2137c16c55d5905a574e3b895d18c9a1e42ae7c7950fe9573610d809cab97) (q (ReplayFast.packedGroup 6 0x13fc52149af903a26ba949c1b325252be63cb859b08362be292cd259130d4c5e0cd89869107220cb1a530fa9724e4ca6f52b58356261a4dbc481090e26dc6fa89ca944f25dc0d3897a8147289c0514a2f821252822bec57d138a16242c18a2e8afb15ec2be52a38ae21f8a64ac7712b212686af88a58920b4a8c64a890513414ace3a78c3a934326944d395f1130e06a44bb4905a54632544cf859b134a15144dd89871342059c26b8583256625dc9258757133a26a420d879712094ace0d48986995720744108a42920b241449649af86d632aa2bec57d0aee26ba952c1ad13a14a8e64a9293835a261a93ec3af0a6a5994abe81612b6128c61d38a31287628fa92cc1af12f547762a295809beb13149bc4c959bea3252655c7990d661fd264acc95034a273c3ab8caa945f0e9c5174c95803200a40128021034a274464a854500ea318c4b681af12a225ecaf8924b139624b44dc4df59bea066c0d289aa945f28e4a1d8a2e935f0e9c00c8029004a00844d7943b139d37d66fa8caa9f371dc44168e309beb20bc0d281af2a7248844bd855d070a57c4a654cfb834e28e2655c1b3298132560d989c493770e9c00c8029029252e24cfc9bb133d324e3d08c8e937706944dd4c918a6a0d2caa84c8f8b4a05bc9b04c8d80fe0492644c66128bd321e2c98e36990316342d84c7b8d2a545263cc58f0b6131de2f383eb007931d62a2882f0f2125061e783af128131ce30495ec98e3094c18b950a98df195ca254c6d8ab611d2634cbb3176a0ebc5dc4b03879e0ebc20d83f12546116a09dc13b074e50ea46ac64d0e5914462cd83cf09ae0ebc47e851111aa23ac581413b8a8204ea633cb1b034e2efa618c69b0e6130be7cb81611c5130b63268734975306cc5604b9b86f654aa5ccc18d0ade484a585c97111d655f21ddd48d0e290b1e20a841107760b1a584c4650dc52c1e009886a95ff20c49c148cf919e2ea257ec47d0ce61e54b1a86b30fe2256a57cc905274d0d7e1af8afd034a2e72524c0e511e90d7e583835f15822be42c7920314912be62748aff1582161c58483510ce62e645cd8b0b2c6a256c65e8c6315f12e6e41793a897332924560435f86be480c0d2834286bf2c1c0d28b7b0dd213a42c786ab173e2e642d681af14ca20bc5d58ba90ce61ba4a768ba108fa1acc8d586e311f22e6c1af833f22c92e669d48342960f2c1c0be8ba6960f05f495a4b0387e201acacf4b018f2a2bee3b6837b25c12bd6a01939095b71634a9c442388462a1e90a961093ef13849dd49f5916a22349c2487f8eda1e64952887f0ff127ce8ee833493e31d0c8e249e9915a473a491c79d12463e6a4f3c041261d27860198caa931b12e422746498ee23e14324880a91af1574a9c48ab8e42592a283d03b1e3209ec84243c5875e235a1adc5692661067602483c4827750ec3b18593284a4a4a052c9e1033a141c4c688ab06b2204c0528b9717362eac1b2833905824fd489140a5833a141c4c688ab06b2151440989e9251a3e143b893f5014a279c40588210f460d6c0a689f11f1204ec57b813d18cd27c60ce928d0a0e204c1b6836515ea5a2463b413b9f12448c09d82c115f527a66378c7b06920d9416091231c662c2c09d8f8893cf325463c8c6d014a4fd44f1c3651be922ae40996611155278657c81a51731263640c898b93161d5c5d4498b8eae233e0d28b0886b74a344c5950d06b60d9489189e10582278c4678c6a931727a44f38c77119f57543b28dd691574acc5d545078a0e262c0d98c931315141e455850718622bda455c8ab191a209464848ab9042233a283c81315b606743b8930b27ea0d6c7c286cd15ea141c455882306962c1463889f119120db43a79154915731cc63c836d2a1a37d2283cadb033a204c7c286cd15ea1dc440587a326161504aea87650a0e208c4fb89f51bad141e58289f119190d0e0d78a64833b26342838a87033a06cc646419d931a06745438adb0a0e204c4108823191631a463889f32baa146c2a08c8902821d3c98b819b11f630b4455926b068631d24f9c9f1070652aa4f8c74d18d20d2c63889f113e60d6c63a82c1160232240a0939f262d2c0613387650eba375c16b93312252582c84b826d219d2b6ea5388231032323a543cadb18da208463595f1150d2b6e2838adb034a2ea256dc34b0a0e204c2da858b06c2053464088b787423dc22aac75d1bad14262ae92a08a0f204c57b8b091042208c40c8b07160a2c2c28393831601141e2a2925915fe161457c859b0836141c56d81971581141e1b1838315f62b043cb82c1061a059c45a88b70aaa22c42848507239d26366178757131726344c58af7160a209440f8b07161633ec99987711bbe2bfc35886cb2baa371c580854115fa2c0cb328143158130be617881f0eae324a617c757185d32060a0813b174530be93e8c2f104a324a617cc2f26be4ccc3658c80985f30bc0d98c86985f4d7c99986b1185d4d7e0d98c8e985f30bc640c1b3191530be6409599185d32060d989f326bd30be3b895d51b8e30bc0d98c80985f15040d98c2f19065994644527d8eae30c60d98c68833b30c43ab8c3115ea06745828c93834a2e92617c139028213e4644419d904a207c0ce81b31615067699986cd160e06746174c3195ea324c5848c6d18e6055cb438c95033630c41bf8c7924fa) (ReplayFast.packedGroup 6 0x21f448585590a2635ac2d886831b271c341f6863499a7136c1f183eb1ad2110cab04cab839608a48e185f50bd635cc3c28d6c993f18646474c6b89b61384a47490587d624120e5cd5d193e072c6b98a951ade090c05287811ae9072e6ae81cb048234721e5c2d91ac1072e0528d750796072c341c78b1ad90f2e17395d71ac1072e2fa8d5d039621f442680a51aea327c65588cf0fae35bc38183cb0d0635c468e842d1ad61c8c6354cab8f5e0d8464fc39b1ac5324e3c58d74991f137c26e85f926ad31d632d86e098e3014407f806e952b1f7454a45158a261452619c88510ce031a5cac22d1d8d2b6e56d8b951d1a08ec7514b9584a208f48424adb9d5a423c11c90e495632ac41208249045e3f42558cab11ce208ac74c4ab18462090c7314a958c025802549c5c90b961b7a548c49b093e334a273c53309cd29d653a849709262a8a53aca9f093e3342515c55b08d9288e36f82991865281e1f1934a940b27fc4734a038b1a163ca1f4a01952620844128a950b1e2a424ffc325144527f6017810b00dd274ea75962d15a606d452249adaa023a9a4c7c98f22221bfc88b498f8dda1bcc88745db82de4d520d5c3c3268e59420d1d34d2665066601085db131e066450184b3035506660d1898f140600841d583a908de036c0cc498f8042176c4bfc4af25cd176e4e985db13fe28ac0d145db93a61d5c5028a070ce6173c2ed84270d4a263c4e98021074e20bca07964b140212c425489ad12fe27f405483af1db1263e4e989df034725fc4c781a31359274e50181ad135906664e98199135906ae4bf81ab1359290e3d395b8906320c453a400f8076003a516c383286524160199002822b04544824a218b124d8209dc833027521fe1bc887e885317bc214475385ce1d4a50fc24128a9287640e937094371c2cb1043b58bee0ed2048c2310121286612a9242942f57f46384a158ee231d2509c65b2d092846035964e941f20bc910403d8be600f2504c2952bed27ee6c9802093bf535401040978ace025a4eec09b2765276e04d8b9492a716444a949d9a6ba0082325c4c50c95275e2c7955e93ab164c99145058b3614124e7c821296d26ee2d39506936f15fc9b949b58b024a024d5c08327d920de2c78836876b00fc1da49a9871e07b40329214812309ac0489498934f0c6409a921a933f0b94174902a933b1334a6d84d093370364b0d49998a4206324cac5a50ae614840c749898b9659da4c3c47b156125f60e18013004a025420b497bac36087c0b6819092ef2cbc5668b3d277a2d6a482c113020e3aa2480ce7b1d5e0a2472348e7852e51a22ead57729522afc0d98b8c8b0f20841ba92d28a9f1b6c64f44ff897a53d2219c593192506c635c83750fed05de90b852b24d500a6abe88e711ba161c20d859b075e5994480817708650086010890509fe27540d8899f0bb617544bd854f0dba277c4d5897b12ee276c40e86b3005220d44ee83510b122bf451589d680530064014898913764fe44ec497babe226ac4bbc1a912f916b61a88c3a8a9f06c42ed85d50ee220bc44f96530dc1152e1c0966289ff065c98b437b8d6620743fb41538b020d2c9594021804201d603a81a924b101d64bb81a512f5008603a8905133e00840a981b10eae57c41bd88f909fe1acca68437b8fde286c50e837b136913fe3ab95f10fde13fc5028a07135a0dee655858506f513fe3ab95f109fe06944e789cb10321e5423e82b30ce61fc44a194f089ff261c2c387ef134e26a4655837b86a22bf20d8c0752985054ea618545249626e40d2899c804301d4010815314764b94516415380ea24141bd8a1915b62852010c075120a267c010837b14322664af8882f1376286c9d489b5142e4b1c5094021884e01d4482899f0bb617542e780211476287c50895f114821b743ab88f903da11f46558a430d4a2824a67867305660db48de91ab276e41ec8c585ad04f6323c19290c880eb06c44db807502a64a941bdc8f92705054e482815280eb241403a8153835a26d203ac075036226dc27f899f103e11ec2bc841b132a27ec3b695290eda26541bd847b0af2166c359899b0a72055c2cc81531222153c47e83cf11f2152a4cdc99506f6266c29b83cf08f615e42cd859902a6244448a854f11ca511c47f80bb02aa4bf41bf898e9337269c6fa899a93f70dec47c89fa932b0d8c1bd847b0af223e49e4898f017614e42cc891111ca4c04a2386b30a974e7c4fe437b88f61ae4285952b06c60dec9e480bb26022444a9285391329142e23d85790a02142c2cc932b249113fe482899f142a152c47c8a0f270627fc51686b906f61db440f84ff0fee25cc48c85990a7226722a5c99f090e28846fa8a2889ff169c2ba854b0af6324c27f5401922251129fcc14b027a3eca513c771105a227a0d8c1b1144d4ad62a3841280eb06c403a8a26836306c495a53f58ee220b41854075920a01d44da890500ea069c4cc53bb86e24fe29cfcdf5140933ee2c894c880eb01d44dbd4cd035a26aa2bec771061501d64cf88f92706169c2be83ab09ba538c00c8029004a008467d81ad136e274403a83710f2a581c29c8986a7071dc49af9401242d33ee4e789a90b4e33ea9bcc81f1046290a9b0c3512c694d7e3b8882d262128ae1d383ab097a163422544f78b260e9c00c8029029213da27fca391456))))) (q (q (q (ReplayFast.packedGroup 6 0x16542254cb59046209465a4d6f80421b849e986dc9adb491415e4d638962546a12ec25d1f9202926b0c28f023535569fb814c99971e8c3d28e2b27b5328629e93f698bb07040e182a298931e8c3d28dd727b5311e008930c9883503c0a64b8380264be22fdc5410bf61d943c845fb8bfa17ec71b41a7834e235c5c18ac5035a2c925c1c1a711ae06ccb364b2396422be45914b81839e26a2596c541029922d612d939901490bee02a861104e242c20d3c1a70aba54e43d382fb0ffb2fb43c9c1b315910bee3d387a305ae069c62e834b0f360d7417d882303661e4c4f18ac68f271ff489682c1158d0bee3d387a305ae069c2ae953918ba0d2c3cd835d17ba278c16087fd225a0e8486741a7834e06942ae95390f4e06b45a141a78aba54e40d38c5d06961e6c3d3835d0f461e4c16b81a5035a0bec4f18b3285f71574a9c81a5035a1e9c3d182d706961e944028385165a0c3489488b511622ccc17d8d61162d2cb62ae953905822cca3c9c55d2a7217521ccc14115a50dbe31183e0834f0d8c1cc836706de1e6c3d3835d18ba0d2c3d182d713c615c42ae95390f26069c0c88b1181b2274a0d3cbaf161e069c6504793970206b462043998aba54e41cc44eb905e503a1cccc5d06962cb4275879316221e9c3d182d706c61e6c1ae85710aba063c0c893c50a564fdc3c08b8305f20e646234b83873244b2588c36f0f4e2c445c1479386de1e9c3c98b8311ae2c460d68c488f272cb41b185710aba0644a9c87a70f262fac66581a716811e4e1b68c5d0f4e1e4c4e9839901b2324458844eb86c615c428d818f09d5311e4078c3d8b564192275c5710f4e31741a5836f1aaa14bc28c83630f2630d45c18c470b12050c3a784eb05ea204c41089691879355628d83630a7a063c2ea4b2d8f4e2f540d28b2c86df1e9c1b78369032e2f5262ecd551ac61e6c2ae953918b935ae0d28af0851340ec14490e698bb06b40cb8c5c9ad318149ef4d639aaa1e9c3cd8d63034a2d1a6b1cd550f4e1e8c16b879b1a7a0d746b182c1034a2cda6b1c79b034a2cdc3d2879b0f4e1e4c1b291df224622d44028385116244a417d8b1b1ac30a2413e8f292c3e425a6aac79b0aba35546aec1b315ad3556a9c8c229a8b05047c44d3f833e29ea69ec3392add34761a8833f1789341e25192b68fe70dc495887f29a0b19cc5cf440989621022669c2932c3532de1b68371196d32ae3ee92ec992717f47a64c8f82220af263fc819185131f61248d9c98ef17bc5054c6b8f0a1f9a54dc10d0171282e3788655085e19fa26ec1c309be1374330929e91fb55740bc48c9852a094c1888ff490d3179433f475388ce1c8c7ac46158bea07420eec4df09ba4d620e2c8bb0d75053e136947a815302a46a281fb015235140fe80a91a8a07146838d5d1ada347408481dd045209646b785e50e06053c6b483eb2bf610bc4448939125e16ec318414f815235142b384db09c2156499692390096113c0a784b7097234fc52e8a9b028229620eecd6d015235140e28d070a3a144c9628d6908260fac30a8a952a7a35cc0ee8d3e8c2b35a468e8d5d0ace15646b78451049231f20eecd07015235149628d6907d6357426d84e518ee31fc46481ef24a2355415581e683974cfc31841c59ac60e6c6ae40a9815234fc63581c482f3184472840a9815235cc01d81dd1ada17ac0e281cb038e32ac43e890b03ea35746aa861104b62a5493b8d6e815300ec0ee8d6d0bd607140e58229038e136c2ac851305e2074443d8861111202a407986150232347412f8d6b0b6605e401e80b91ad2109c30bc0452b55185669e80a901e6072c114803b03ba35b42f582f103a221ec4308d1d0112520a054c1cb045200ec0ee8d6d0bd60bc40e880a91ad218546aa81dd1ada0714022887d1216072c0e384db1aba185c1e483e3080216c43868d6a8c2f180c12f461583ea07122d8c5eb0797184431840a9839608a401d81dd1ada17ac17881d110f6222443c886d09be136c27084e510d2296468e80a9028e04a41e541dd8402071201ec4e510d200f42468c18838b35746838031195621cc43e9251121607146b581dd1ae21a0c6aa81f71ada17ac1f6947883bb341c0e28d6b006232ac43e890b03ba364c6b644d5836601ca0eecd07038a35ac08b8031195621ec42b84db0c32400c64781c1002e3554029806f07c60fa47a78d68838b341c0188cab10ea225c43d885710f227ac439925108ee35d46698d6d141616c469e805101fe01b429d8df51ada072c1148d0509aa394413886170c2a077415e815711fa250c0e28d6f0e0a324a0e2cd6d0c321ac43378c8f0e221e140e288211ae61d4c6b045b19a0e35d46698d6d14161c841f18031195621ec42b88610b62072c114846703ee13442648d5501e6109c0298d1d017206940364a0b9a0e35d46698a0b1ad935d66838031195621ec42b81cb038e31c469e8d1d04be042403780531aaa35d414e8d6d1a0e282e7e88d708b63341c01881c71aba32ac43d88570b62282c6b68cd318e234f41018d759aba072c11481c71a3a097c14e8d710dee4f32669c1cb038e334c12f4a0b9aba16c40188cab10f227ac7e88d710c321c848018c8f038a1e2c3c28d611aea35cc17387531042282a801c1cb038e097a7e8c031195621cc92886831beb07dc6aa468384e652022d8c0311956) (ReplayFast.packedGroup 6 0x16e60d485b88e271d5c3894963867a0d2458f47138e26208449fc1a511d306a452f47138eae069438992012cb220bc0d495392c96297c528855d0b1a11dc9988a550d6219cc49689630e291c4e1c28a0e8b73065c52342fd93a600a62c1871305fa59643ab8545105e53b49d494cf0b7254e423b855d26621ac40d28b3b00522c8c4108b63169e2d64abe83cf0a660ebc474893f11b21bfc1f74b23905e1514a6785b908ee54e42ae93310d62069459d8b2300532d845a68b7516ae1e5c0144b23905e4cc43588b3b067a059c2c184e309ae05341ae8f9702862c8c5944b3b968a2d1c59f8b3b12822cf217ec71305fa06b40d2877110264c4497f933325b62dbc58b82b316662d0c271814d164a050c1608f6f05aa0b5c0ac816b0ba61764a09818ca717151c3c852918bb21b8246fc6a325210bf60d68713034a2dbc17e88df16e2209c96d94db162e0acc271814d1ef9237e5a1938b11bd539e06d95bea7171e5c19e81670b06135c57c8b5f02f64af45a548df96861e5c5aa959b2716237c59242fd8e2623e417e54db82862c9217ec1a507062ccc58b836d251e2dc43b8931109c60534592878105f9482e06d920a8e271c4c0d285d50a8a20bca67819715cd535619e8351168d533e25e8c808e271c4ca6793330d6206940cb8aef104a2bb497184c309622b94574966502862b7aa67c1a5032e2bc44108aeea5ff2dbc4108b709ad72cd4412882119891c4e38988c18eae1752389c1ad299e53540cb8d6b0ee20d440d28aef15da0acc4179663113e0d8c35883a30ce622fc4608951128e488497f8712a9ab533c0d68197034a2b742a58aeca9a319cc38954cf835a160c26b8197034a2b8c5788aef15da059c19e8af9105e53045744d63905e1b6c6b1856d266152361a4948ca99b254446e867324421394ab646458d2a191439a43bb87760e8aa65c383279147b607291ec99b7124c2468cda919f19dc46754c987ae1b9a6b2cd650dcd5306258964aa97b1dc4a5bd43929792e6e3b68b9aa96b156c2b687e6a95f1bd48714c499892539aa55c1b315a152a62ae856d08954ce64199338a94f069ca5f40cf884205cc06795cca5f30d5c97c46af8d5e47caa51c47500414c062439300a9371a3c1098260a91f1dc4408534f81b24dda98ec52925f93016b0e8ca696a730145a9531ba2060fac70a4c05834a301297fc74d0c5a285267ac26504b6564ca9947f193ba27fa2a6d31b0a9a4c72218c6b30f2a1614339841b0fe2236c4ad8430995b32b467a86b7197132b635a8cac876b4d3c1da4af795ee1a645944d3d8b4a0b6416a95d70e924bfa68ec34b1a7932fe68e8bd1067a32faa46cb2906a22b12a41cc251032308aa40c83f0fc90476020811ca7c70dfc36793e2a8f71b2c490547381b612cc09049c1934606944e049838366260a490c0db096611c449092718ade49c2a34c55f0665507ea34941f047e0904765541fa83e43a2a34d0051fd2091473a54479e960bbc7f44ff7ab663fdaa19c6910d2e50ec91780491b8e4d2aa10d52327221f929dfc0530c224efaa01c5e705f54fe685482771e294fb63d0833299330eac64c53dfa11a3aac11c90e2a7a71b2436380f0a76f08bc12290a4a7674ecc85682451d3d4ece117822d1d994e7e69582a288db0ea41d5846d00414e56b0987e8a70707fc08d50a78a2e59ea6bcc75f0bc1139e2bf84e69acb1cc430c87348ebf164c3ce875f0fcd32661d48c990041357e6af9421047e091473b4d5f9d9a401c12090ea9a571b3c01094b49a4b166caa74d1fa72a347c765822f2155347e122822d1d392e565ca8d791a4a08e46af4b95972a35941228d1e972b08bc1168d2a95b72b6c9c190a7045e2e52853d383214e091474c5383848e09241188e90a6e709c4818537189b6595a746c04302353266259846e961b037c20b4435891e0ebc21a413d99322eb409e8b0c95632ac47465363843e586c9b0c09903194d762c984fc960f2c1c117823d1ef12c1e72a82311cb9172e110821f0b962c1a57acaf51c6d4d6611582411d3d3f967f59095046a3aca4fcc65b0e3627e2746cfe51d1a093cb204e8d9cca08dc74653579cee3fac1178fd6a6ab01040a453498eb61d843269608a68f0b5c16a85d90046089299fc41b136d4c8e08b80ff2bb1409e813824304823bda98bc01d02624d22986c6d70eee5792982c6e315264d8a0a8d40f02a12a5e2e98a96a5f31e84969c5952b754b1e3b8880aa56f1dc40d3880aa56716442a08e36a54b12e4351844ca53f15142d9528191660d1498252778f36209c3f4525986e2581a92bc7a706693f965588fe5211e08d475652498446276c11081730ae50cb619695369267151c3b8882d1265491628f8665245d490ea6f921d1279488633988210f79176e1c185daa4370a5c02b8467023244b290ac6eb2935462e2f78039076144b604a80eaa1632b4c2498ad4a12f2b5456186b7159d41ee60381b31599400e32c827d04193f462e494a29f9309f41674cd599d606b46044cd199a2207c66a4f598eb61d2a7a7c595089d0b3e01782ce9e9b58043c84caf996a32bc6fac821196136760e18a09295d364e2a0852c9aeb186432d86df100e2014a3985fd1aea062c02f9511012615cc9299427287d35d62fe83f70a5a15041e495612a2206249294d738a5a017e02f92569ae3)) (q (ReplayFast.packedGroup 6 0x2cfa662d43b074e13e43b18593198933e6412882315713326913850096c71b2ca5f406380c611ac8964b598c4614b25a7cb6316b22d3c5b7c371264121fea1d83a709f21d8c2c9802716862c949de887f102620743588b6f198b493c32694330e5930b64688334967b1ae45859448960b1ae428596549607136cac9925e94af2da44108b6a924313e401387e389f21d8c2c984db0b4a05bc3d089210fce1f8c1ab925d28660ef252acce519f1294ea16825c945b11bc01044fba42e0e0c1b08ca70bb628b44ed86670446476c0098b8305b213ec2e694e925ea0f1a4fac78b040525269628948927f132408f49218b4a05bc3d0966682b7164406c80cf06fe326497e91db02b623ec0158957269d23ee0e081c3054123a635b95ae91171a3ca6c4871897255223fcd25d0d4d16e60668421042a47ba2c1c51b0319154e299847916050cf601093d8823b1dcc3b78c7a805300a408e81a50baa57c42dc42f59a560eac9b48020830302b455441438ad60652014c11d02861514953811d028600a40c081a5067a57c48ee82f5035225fc5278a5f127e295c631879502ce2cf219ed5f1111506060d2811d028606040be91dd2be20bd4474859d2be2135c3ca81a912fe293c5298a5718c61db42998afb079e25bc52588ff02aa53ea17ac1a914a906060d2811d028657c4014888a828704740148cc5030206b40d28b43067a160c59982f5034a2ccc2a98b5519922d0c1b587991066274c592864b0286477c4fa8b4a8e27146c29587908aa706945a1833d0b062ccc2a982f58e9a0bd4592455390664a542b6926f13a5060608e8cc5005233240d281ad164a0d240a184e3029a20cc5998371185a2d544e98b47162e1c4c582818125d22d2a0c0c76d270a23c447d8cbd10e206042a987f915f62482389c3570e2530b6419869713a612fc6164d018fea5124490c6b112422d7a664c1a51991331666281a5035a2cca664c1ad16e5331601481a5035a2dcc5b8815316492b966628ae4998f2af44118ab6998b206440f8cc495cb33244118cc6823b04743ab8ae49677138c59d4ae595ca32b2357c375103a0acc3574ae595ca00a40d281ad16e62c5c5928b331a02207415991f306924ac28e5d1f312ea2314159837507452b9608e875715ca32b60d281ad16dd2d1e47c89d295cb04740148ae50eae207441281a516e52b9608e875715ca00a40d281ad16862dcc5998b3fa77a2c92590c11b23de01f49eb92d52c5d2bb62ca91ca95cb0474571c75715c3274c47c85d4927f069452843b99c56113422783b92605240e8f3955a8d5f1abc1d1488b8352298208ec88b023a24fa445c11d111606a44814add81ca56f2481c903034a293a481c1a502a62932445c11d005206a40d28a6082f705bc1bf9380823b0474570854515da06940cb94d502f62dd45a38af102ce2cfa0bdc5452496065c0d285830f2a2b8c0b3817b15de2d5ca768b61166a34944b68c6282f7059c40c87950a8a492c0cb81a50b3a160c26b888b15ce2bf49d3817b15d2256c5728cbd1206161c20c929d15b9222e1b5888b0b0653b458dc81916362c82571cb45162a2b8a59fc79929da2d8c92589af16b22cf6692896c96372bf49408b30962b2064a768b3f24962bf459e4aed95c2151408e80290b06135c0d2819729aa2d245bc8b7715e6059c41094ed16ca492c57c966e95c3047401481a5035a2dc45b98b4306d6222c592411d80520472445c81906a2160c3a7888b26cd19f69588586823b065c0d28aed0a8a492c08e8af1166e2de45ba8b5929da23e41b8881d0dc632b45b18b1b264211f41598b4f0986442208ec5452496160c1a8811d15c253b447c867d166a054c593467d86a2160c589858712da254433e8a210e9e19cc5904b1390322c4c57e8b149a030dd41b88b0e95c32bbc5708d0115cd04762718b7715e62d6c41094ed11f219cc5b286e3163a11f435b82b32c621c544a080bb128a2d44a7094cd098605647d2811d02952bb60cb81ad034a33fc5998b7316e22bb45b78c6306e20d4447c8975162e2314aba4d0198c619cc4414cff9a0233fa681cfa91f661bf47be4cff9a06208c40c8cfea4030f3c23c88e5259d4736327956a9c571a84a3648f3879e11e44794777a622265c3bb91fa9a0f16346834ddf8c06104259dc14302792ca61c28b29278a00845864b29870a153c072852b0325258e4b1921696474ecc8754af7a4b61a3493a4adf9e324864842499787064792144c2891e31203e407880d0a5658da4c9c385054d26469888963870614ac97e48b7870605bc19a4713916e3e5a1a6c6e511ce4d82014c02912c6065c0d28713069a1514aea874d2be206a42c18a4d149e0bd45284713834e52fc35891dd15fe20b43b8931102fa2b7c5728ae90e262b9a1a6c1a7297e1b2c010882d066e0d341a48351291a2bdc4c88ddf0fc9258e0148b1f034a258c0d394bf0d9600842c18b2316521d346ef8991132e0bd44c94b29834e52fc36586b1126656640d68b2516be2d2c3898b549647160c591874d035a2c9459982f516852c8e1ae84e3029a06b459293b116450bd60a182f4964706945b84b1f905a283e3b889e9a6221752389c1432cc9140e2e992908a031b6c0108e2a85fb48a499842f58582473417a88a50a0614044f4402980520bf40d2871303522972389c1a50e26) (q (ReplayFast.packedGroup 6 0x2d364608bed169a2f741b29157070a30945a7cad324822f325a6cc2116972eec15990ea8cd319a4b0f4b49a882335c2478ce69667123c55448c191822ccc5018cf68a13151428495e29543044476640c381862a825a1cbb515862edc93e8bb2818703b479d80bf817a29cc0618a66817b02f405f8bb695432df45c48a6301da2d0a460c8c115412d165c38b85075e2e2a5a1c0c11e752d066148bc10d6e305a59fcc0d075e3002526c26904d609b45264b398cc2228c59bcc5f044d2cce61a838722ad2c2e9969161007210bc58591789663067c53840ad8d5602b48bc4b2f8ee2588ca5b4aa1965e2cc42ea8b8f170e2a845c84b31965e066cabb8ad715aa2b34550c673166245e2266caa1099a45aa598c7710a8a52da597c5d5164a503c9d48b31171e2e1c5c88b8b165e2e12598c19b15ae2b6456a8acd2c96190c2588ace965f19cc1d78b2ba2f255848b04b278b0a576a592cb1d14c606bc55f4b1d833e066c5224b1b8d5619ec8bc4b19821a3b3258bca7d0d6a299a33dcb17174e302433d8c26962f2c5c4c5867718152c5e33a8d04962b1bdc8b948cf914648da056c0ad19fa233c6764b139846559c6034b0b8d5608a4a148605215a50fc046917d015e2ab691e814e815b2c2c64586731905029e05380ad155917662e685d90d4d1eb633487ac961719d433d8cea95fb162452c436184520d823fcd5930ff116263ca858895f309a47b14aeb84522baa579c5cd2ce52bc673882e71d712bbe73482e71d692bae12693992b2648c2091c4c302452b9e3b1814c94bb120c2a64a5782564fda2a6c53b0eda1532218c47d0861153635983cf0a9929461f690e08ccb19946b24a4f8dee40a2526d17d149730f479d4a479c0a43841f490de9443436c1728fea943f008406d8c9913f506060538180943b1acc98049f586e20dea320c68d23a61904b1249b183d24e7a4d5c2b3143a0dd495846438b0a190a1bcc79906f116e62b385b88cdb1eac33649a581ca4f8a4d1cd1d197d25de2f2921483530ea40d44063852e018a45bc7a7116d259e0188390924710bc8c549218ede3d62214c033085123a62f58a1e812f158404b48c38d8a1afc36580210bc122fe99986bf0d8a577c010883e813f00bc04f48bd903a4eea43fc42726b5213e2d1962a901f2094af0464390322bf22e2c5f92a850de61bc89b08b73156cb1e45ad92461f922c4c5352aa1155607c8dd889f71c0c8b94461a58a4c3a1a8c7752b210bd61c2816683631ae458581b0835b106c8f741a98b9e177c17a41a5870a1b3406c880e832f0ea41d594a282cf332c93c4029805206a40b38197107257c4a078a58832f059c0d681a5005217544e98b67134a268c0cb84fb06a22dc427c943b10660124490838925710d460d281ad166606b40d285d5162e13ec5b9858906a220643ca837513a634044b689510b8a1d34510866f12ea23142a089a3134a1db42aa864d0e5e1ac459f83a316860aac94485ad16aa4bac5af841b167a2d2ca7789ab01760f3423045ad82de150426d85a512a616448f8920f256616e4922804902424b544614555897e13142598b5516962bec5af44fb8a82268c4d28554869320b43b886430eba375ca534197835a06940148b670baa059c7cd8b4716e62ccc0cb887f16e1065e0d681a50baa059c7cd8b73168e2d0c5998819167d059e0cb81a9034a00a40b38348861b554c91041678eae059c2c5940f060e54e44098477061a291c5778af115e656242588ae708622ba2186c4fb281e204c2c59539061a2ddc59a8b45277a2c9a186d40f1026162ca9c830d14a2293c53093bd14990c363ab830708ee503c409858b2a724b94ab885ad16722d241b2830c8b5b4b94a7694d5117a4b94a7685450b122c5458d93bd12ee10c4598430d96f22cac59c8b5b16920b044968967061913eea0788130b1654e43ab84fb0b5a2c645bb8b35196e29745ba94ed25ca55c43ca8b6116ae2cf45a645ad89f6162ca9c8757291a16b45278a4b0d5e29822d6c757291a503c409858b2a7253b497295710b5a213c45ecb4f166d213e2c48b130b0e25b44a88a210ce61abc59745ad96722c745b28b5b16a20acc1b686b7109e55f227dc58b2a721d5c47c837f14be293c53093c50b1216b43a68ca082cf1d5c5b48aeb16d6296452b83510b1253b49728b5d16a619cc57e8b6d2cb220bca9c8b410aba059c57c93310eca36c21a4c1ad034a2d9c65681ad034a2ccc27d8b73164a20742ea81ad034a0d249de86af16862d1c58b44fb8ee206940d68b330a82268c4d289d30baa32b45ef8b1705660db459281a7004e0d245b892ff0b120e8c45e88bf11ca254492788e916aa24b45a1816f0706596c27d93fd257201f40e989f4a49f2dc43a693d516861e04b2d48e98b22136c2d293f723e2483c0b5812b169615cc941852d08322d7c1e688e897bf03641c281910abe2f7a90cc839281d280e0d395e290ef020c4b54765905e1dc42a294391405009ea1d83a709f21d8c2c985410ee24a34999879b104e58142fd87910fce196c43b87651eb2009c2f04765861e38ca2aac771105a529caea86430aa911b601084b308d9190e2a087650c861e428f7c47925e133de1c58aaf22ad257638892d9128a15444ae4ce58a02579252aca5519ca206467b51e785221b9a8efc37f01ca4c742374b3f834a) (ReplayFast.packedGroup 6 0x51e479d917d0232320e38f93b8987b00e4088842b26a602e2104c0fb041130d601c9649076130ce205921b22e625dc8be4c2f83ca2154a3c806f18e245f40298f3b053a41925efc3e31c5204245a6917900720eb48b58411085602e442f885b119a48cc1d885bd16aa42b45eac64f28512d56a2581f320c92d3601c8249085e248c91580b896973b3487581090072401c6af81cd294a21ec0029484963702240bc805518652c66856808d029d2c2e0e69006954b053c8be4a9f9d9a00e487580ad0b4e401c6af81cd10f621840ef8f3b153e50f48b54a9f82222c6405c4a0b8dd245e42f790eb049200e405685a709962a7c79d80f903be218c4268a0b22fa1c848b981f116992a7e0ff9408932f45ac0178109015a169c12485ef085e02e442f885b10c62334432884d13c2282c8b9917d0e42132422a84671e76014404480c704e224de0fb90648dcf00144fe445b821252848568661005e0fac2f49479277e24ac497906510ea215c4749615200e3cec12a945e8187030c2498aa484130f9c21585e928b906762f2842f2c89030e5558499153d02b606180ad010602b476686e7180e030c079819d08b613148b5811f085645841048ba5258a357a104d16b085a45e48758e29005e08245dd893704aa293485649378c9e1ccc257c5ab0405116e8758ecd1c5200bc3738c07018603cc0ce8c2108b6082449b40ad9d9a1b9c0568b0b21d6265c2578ba4932f030c3738c07163245ac08c8f3b21d603cc0ce899717622eec38f827722f92c66216842b22f259f48b04b0b815a1b9c5fd8ecd180e030c079819d1842123c8b590eb08b6265c49bcba50cee2c8c6af942922f1116e61082b3177502b63738bfb1d9a38a4056845b174a43ac6af8249247645e48b0962707d245cc393916a88b702b47668e29005e1b9c5fd8c07018603cc0ce820921d62ec45dd866f0d32308c2c28b0b08ee12cc393871f182245cc8be841b079e0fac13b893708b52c2e09280c2815b1b9c5fd8ecd180e030c0ce8c2116322e94056867722f22c2ca1285f916d12c666108e29005e03cc1048b4a8dcf030c37384c72c951b9e0618b1927521b9a58cd0eb033a2c6c3d7858f0f421f9c4c587e90c021aa4460c66127651b9e76686e721d6030c079819d118212c408c89971e76503c977916118d22d545ea48c1a2d623045ae8c0922f21c3437e9173163245f2373c0c327521b9a5bcc6a52c9a377a5aec42d0e0e3022373c6e71d992d560ce820f18d209c413b9065080645f258cc5f90cb64b8c35246e7833a1b9c58d87af0b1e1e843f387e913161804585d23116451b9e714802f21d6030c079819d060608a437390ad011a02bc42d9233149a231a373c19d1c5200bc06180f3041208a4875940f0dce2ec412a9561200e458463481cd10f621840578005294a0ebc1598c1a8dcf30241598bb481873b3487580c3021a29da061d0eb0dce030c7668b1914ca12be5918d5f0492010cafa917881871b9c58c8a71018612bc93984c10b1645ac7668b77085645e430b9160895f3b340618b1914e21b9c0ce88c1132e12ba061cecd16f21b9c58c819d14e229e45ae854321d6096c58584a9132e030c6538b549617253463c8b0a96f32c640ce8a7921d6083c5ef4b5d94f229c4875819d16ba45ac61789971d992dce48f81cc932f083c104825b0072514c8b046e7a1d638a43738ecd021229c45328b231abe09248bc860528521984356929714de230491d8b728dcf3b3471490eb033a04240178209186a12bc2a184c122d62d3c8bc8689268a193c9bd852707ae1ccc06193110dcd12be538819d17622304257871f018645f44cb8b78986b43ac7148109033a00bc617820984520c0c133820f215a0234104923d015d30be53c8bdf8566299a5eac26b21592ec68bc8265085e2caa5bcca6714e61ae453e4b77885a10bc8b5840122c123064a688c122d52d3e2168b4e96eb45f490d8f3a96af022407a80ae969f042c5384b2ba476458258acf3b01de41924d4c083273a193c9e845118a661442460c42d08562caa0d2c467267906760ce81a52be24e94a078b1914e229145378a59075e45849778b56834b23045ba81a501b22eec06990eb149a42b4b0f88e71629069679d8b7517da067446090eb135206946128b4f17b926a66cf8bbb04ea09ac13b827122ae42b48be9065069a189428d852b13512dd653b8b19963243aa4a7d251129d2dce3938b68969b51348324b158ba245f40f684cd84e641920cec8c1169a13349d4940f033a53b458a8b5501b24e3c5b980d929da008428d815924ce4a8458d855b02364f5c1088b2096e70084471818d02d64f5c08d4b15899a4ea4a07819d16862c520cecc0917fa306c1d7916125de06746178ad4968703641c2939a962b13349d4940f29da43ac1598bb517662ee465283af22d645845a18c9316292d86a798bf306e22f52266d0eb099a2c6453c44cda1d62d845b984cd072a455a266c0e5099a0a7c8be86f70ca245ca5b9d0eb1e764e6c081838514fa29b45b8ca4514d649045344b6d835e2b625b3cb6717620d945d74b6b96d60d9c1ba8bf296d72ec41b58bc096d3589c8b94b6786ce0db45ea4b6196c229e45b2c1af15a92d868758b5f85660aec5334b5d892e123c5374b5b835e29c25abc19d185d2d56371917d16a32d0435986b5176d)))) (q (q (ReplayFast.packedGroup 6 0x10a60398031039243ac71481e51d9a00bc213916b022e02e442f8a8910b648cc21490ad16aa17040f9906500a6115e13481e088530724039803121d638a40f28ecd005e109c8b581170172217c544885b246610a438d886504aa513c50c8f3b023e07cc3d78051011241944c58271151a30cc24080c688533b3471490eb22fa1a0c8328b1922fa43ac714916b022e09546448f3b023e56f422b8a8a83cb01cc213844322c23b3401981090172217c42d8a89119a215491989e122e607cc83280530d0645f421490ad16aa09a42e081e0839300c471490eb00e6109c8bc8ecd005e092408480b910be216c431886103ca2a2446688552466213444d84cd215a07248b587070b7607f48b985e528f91336124865716aa45cc38188688393109c12481c922fa04246cf8da1085245cc38189e10b760af48b0843b088207bc8328e5104de3cec502915688532194084802f0e4218640d28f3b00a202240f9906504e201b40cd80c483931a0c4bb81c8881707f401841c9a0ca07cc8b940319c5243ac0398427200e00c47668d5f021202e442f89ed11d224e4a2d40ad83662b3a039c07303f643ac0398429200e02b48b58ecd1abe00dc0e49161285659f48b983e30e1a23a49e6887b10fa45f4430890b03be16c452541c9a00e00dc550842b0172217c4f68b0a815b401c8758073085202b42d38ecd1abe00dc0e483e3081645cc2f58c8a839301cc2148ecd1abe43acb3e916116162a7c43a86e90e3e225c8be810d057a07d426640739c5210a405690eb0b863b34039916b126e072420883a7265a14fc547841507ae135444488c10dcd135649b83e3021200bc21480ad132e217c42a84d4839338a42e18ecd00e645ac49b842921d607245ea93b2839301cc8b590eb0852272c0e4917d0dfa38a42e18ecd126e193c5d349cb9c52170c766807322d624dc8758109005e10a430281bf045209544cb8bdf215a216c8b0808d24660e9c996814f22fa1c6c30c943f0ebe474a49bd23b22c210ac1f48bf480e738a48758ecd021200bc2e18429126e0f8c4e5917314161314a1490ad16460234057885f10aa30bc03985e90bce05848b0917f059a3e5a505ce2921d6170c766802f021224dc4e5917307c610a43028a0b186a45f422d92c522c1282e084802f085202b42d3822904aa265c61990ad10b63cec046923319062a924e5c3e308ee3b342148605037e43ac33780ad0c5a1c9c1ff942922c242b4591808d015e217c42d88cd24662d540a786530b7a45f41d98619288a245c4a3871114f2272c25686e10dba0bd40d08b8e926f38a48758ecd021200bc21485c30c0a48ec8b0893722e6589c2f48c2f10be265c61a917d08b71bdc22d499784520954057808d215924de76690eb085202b42d38727285213248568b23011a02bc42d9233029e45f423381f31629222630281bf1af21ab2373cb9f08f62e822e1d0eb1c52401c44480f30b860f8c49b916b1d9a357c373887b11d2515449cd1730bea1e148bf493787c603cc8759007006210a47668d5f169645841ff91730bd623a4617887b10be24e22e1c88901e638a487590070b8645ac7668d5f126e45cc1f688e90dce21ea49bc0ad126e2fd4249864d17f924de056848d0932193460445c3911203cc71490eb200e00c42148ecd1abe170c8b988e910f6218442b80af000a01b4037962702c2180c90e8f968b8702b42d384291abe3b3471490eb200e00c42fc8727099224dca2a81cd0b8617d48b0917f2ac24d2c90e875d002a0b64b14493790e621ec928886116ae3cec233917d0d0624da444ce2921d6401c21480ad0b4e3b346af810914ca29c44cb83e316964584444916b0dce124c43d8a7911d2193c8b9488987c60ffc4444997815a29c42bc84290cde169c537848d0a6e45ac2cc84d312261c9c34c88dd12a245cc53d83eb2ad922268b98aab12cd21ae114886a89570ffc91d44299d9a45e48758249111245ac2168b5d173e1cd413281ff1d9a45e48758249111245ac2168b9f04ca2d7439a85ff095603cc714802f0172217c466842903a6193c1e3916091133b348bc80ad0b4e2224714899728a64584217907a932f12ac4448e2902323cec766917921d609248038265006e2e7c0ef842f10be45844f6942b11d245ca444c477095603cc766917921d602b40178889132e0f8c5a6916107fe45cc38185e5277e32b24cbcecd22f2265c59548899d9a00bc079917921d60924803949310f6218442b80af000a06cc03644aba1d63b348bc84ab22d62a842168a70895712ac71490eb1d9a45e405685a7169e0994a2991611112282c2694b4f895638a4766917921d6092405685a714ca2e7c07c842f16ee3cec8b084d3099650aca0444ab9d9a45e48758249005e04245a78a7114ca45ac2178bb104c245841f183ff22e61c0c2f293bf14f230cc83284ab0e5a3cec0308291225932b60f79064994b09a42f586110b6224a4495925110ea078400091c2994309a48324c998cb61cca61ac71f26492aae2f5803110f621f442b890b18e251e479d8c8322f9030e0618a91892a2a424c3c98715551b9e017886110ae1b9c0574c33805e2d5caaa8c709273215c0578923800a01ba444c3e316ee17bc4918249169a222461e8c3501f224e48b5808d1e7630cc856420981120822645c8e910f621f4430890b03be) (ReplayFast.packedGroup 6 0x29d61c2823294a7151cafc8a8f299128f60148bba946f32d46fa484dac4621349934a3380a659fa4e5c821104a28da4dcc49d14e9208e51e8823146522be20e94589157169411948978a3e3d32420ce211b8203ec6ea427f9082456c1f68e1e84f709fc13d484187ce0fa471147b59c963c4c79986691e0d09fe13f8f1304f23c5213fc28504fe40c213dcf2d20ae09ec84f47b181ee041c6ea476b9d9239fc13e8e908cd318442f5862f27965152331ca270cd24cc22e0c809113e582a2deccc3155a206467045b18bd652b44b344d9a92e32c440f8cb88957136c6c9428789560a1c8308279215112ae84f915304fa415a143c287050240c21e3c475256a132a12ec3af14a908861ed84ca83f31364110858f0fd207e42b687e5078e478c228804b281e4cda0fcc0310b7a210411084d903f2163c3f4879d0fca439412e83c70c1212ac87186ff181216c4b19923b139516c642085bd09b208842c787e90fca0f1c304803104ba07e4872879b0f3a12ac87186ff181229e42d885432ab631e43718ea30b8210bc14b90df1e32514c55245b180621bfc6048bfd2476437c1d7940f183512ae33189b909563a8a26cc22129ba0f1c0fc884121ca00c42d890e30dfe17944e389c91812309c33887b10f6a206461492b7179e0d8c0f7903b0c22242456a8b3502ae1dac16284d9115e0bfa376c29502cd12ee1338291155640ea0fcc8410442225c39a84c1097600c40fc923b21be438c8728ea3085e1bb45fa4897844222ac2de42219082439401882210b62438c37f8a530fca1d8c44b8c1a94a700c442090e50b62438c37f82211539271640f8c28912f2f3c56a814d02823dc2110c03104ba16f411086c90d9e1b34361802129021b9a110c9c51082439444b80310b7a1afc32690e30bca1ba42ea935f03de07ec81d8e050c2218bc495885d1d461704017822111ce08a45ab8f18938b225c01885bd141e294a487c7851b39225e01885bd1082271437381f921ca193487185e50fca1d8c3748ea30b822a8430688970c5e4ce48e6892b265a232c86f890f085e2cfc40f8c0692731b449a694c71271067604480f503392ae6308862e955b330c66f4aab80aa59fa552c0f51c09225e363825d0fca1d843ad8d2b0ec61cd444b93fb03f24cb451d48978996165464e8a531146225a4e8cbbb103e2f024e2c9c5103e274212ec1bf03860972550c1c30cce52023c1c7830a592a7e36d802103860a543244a9d984e208c6104a5384ba199c52941f396be07ca54dc9dd0fe22cda54cca7b103229f2546c21525a9170e4bb85c29517066c5c84a65a98e257a530c5d30c4258e252fc5d32c71296e851826920b5292e67c8ab294832a644118a9c947f297c4118a5a902f298452f881714b528ee2a381fb2c4928e676080f91e5d282e2469158940b1694b3548c3a6f228ec40c8a388d8b4b540ca44238d96008436286bf0b46230c93a922909be108a4fec0ed2622239a135c26b1e2a09a4789426b84d64dca4bbc11702123b0a46acfbb1e0e4004a0190049113199c31291e68ddb0fac4bb45bd8b7a53742de88d51082439487380310dda222461045bd91aa2104872803121ce1bb44fe85bd184d27f646a884121ca00c487386ed18120f1c3f28763265a272e86f842f1d45265e40f882318524ccc613497783f638124afca41103e28d249cca3f104628d249bc3eb21bd2306a3281e6895710bc21690df0956438244dcb7d017a299a44bd23908a12226411881f184e30a42ca9276910329dc6258a7a8173012c22840b5816a000c05c48698f4e1e9491493db03d20e1a431cabb10322ae242ac02f00dd2136166879090830e8401846e7a906208c40f8c2a8c9f193c677881919d9193e411881f19e1017e04a829300bd17c6831905909ca3d722e1cdc10222001a2e0c26115b602922dec031103230a42ddc1a7266116c60fe83c689ab2a2420544cd8a2e1e4222dd233123510a69fc826d04d63cda205c27328e10f1e0fc803084170f8c1e341f9849a099405241f394f20ac45de40c7a5721752039c07327425152039c037041500c60188d5f00e502862de944a80e702848b590eb00e6109c063900681430284018c1fb006102de0468aad016d028605080731abe3b342219161007243ac2138b0b10f6218454d41e581f25132050c03103f6028201ec8cd007902868bc90eb00e6109c8038243014245ac063c0c722e63b34088803712be23a20e4c625052207b2063c201006102868bc90eb200e090c03984271d9a099401b80a120ca031c8b9870311d2319443d86550cae21848be90ad016e021c9b240a1806e43ac12185f1006201cc213884110e621ec43e923310c2213463780a0818f07e401840a183be02845ba90ac806343ac03984271c5200c40e481e50452031c8b581171d9a4ecc330840b22e60fb40f98f3b289e517c8be906504e60b3a0f9c02f01125854aaa80b0818f08a430281bf00e6109c22191611d9a4ecc01981090cc210a48be871f289e3cec02880890162217c42d88cd10ca27848b981f30c32419413880c708aa35bc14a86e0885319840398ecd0212110c8b08033088a109c22d91730e4e38e40f990650d06220442e80b1010e54d43d08c6a83cb07240188e2921d601cc21381e522d6045c766802f0172217c42a842922e60fb44fe80531959)) (q (ReplayFast.packedGroup 6 0x4940758b1514b224c43ad82ab1889205e40b81fb0442020414b88b4902f07e440b86990d36193c34a80810d9e0084110829f0e3e1c6c10181d3280e34ac08e84a5244a21fc1cb8a38902f02041108297102e28fe0fd88b4902f020436780210d92088414b829f03f21c7c38d865b102e06fc3028d2b245e129455b8a55258a471c2e184110b7a291c0928a41147e0e5c6a24ab7837e4abc5ba892127de484251ccc651d4521fe8a68ebf0856452a40bc1f901020a1e38d8202844307e4040871f0e36196c1d58221037e1814143869904aa1a6c135864f245e136469584a5265a205c0fd8410902f16f443f825d1e5d0a1e0fc82210102196c143881709b209ac11180132a45205e0fc8221102e010ca914817850e02040fc871b044206fc32d871f075618149178d2b094a295413386ad084e4b148e380fd26ee205c52081411eba3e3c6ee89051f150a1e11081fb050e07e411080810e3e13dc00980fd023e344c1358b14850f088414381fb03f208840df80810c0a1c7c1d586c9052a1c6c32d811f245e20fc5ba87910abe4df41194287844207e4040871f07561b240df8605255e34ac15084f71242010c08f8287242108860fc80810e3e0eac110868a945b476c2ea487f94aa16f412e887f21be3b0482c915b14722c6a236c46d283912962a0875d0f210eae1d483ab145908860fc8699014a1a5c34880810e361c7c374865b094a22d40e182231a2e2744a0e801312ee1f6ca13941f044223549178dc718ca438486f83e719a112960fc86990d22020438d82030cb61b2445a81c31a564abc917883f12421e449a3851b0436129416993d68b772adc72540818b760202331c66305263e124cecf1901f643824cbcabb207525de330899d2a4d020604089770dce265c4e548d5848223521fec0f907f92ade75181051d8511b6110941e850f0dfc11941a9985e57ac40e8ab6810325dc0fc82870cc2070c040860504aa1ccc5bb846d097e1ab427b922f002606a46899535176353ec2ea4b778d160a1c0fc808104aa18144bb8661038613dc00980191a2654d491781a9094b53ec119408192ee07e414380810d261a6c0528733097e12dc252843d088a345c4e88203004219840e1922f0996344ca9a89ff0552518c0b7926329f614a431544cb80364dd21fed03b1fb619a4871408181021a2a110cea31cfe500c725408192ee07e4143866103861a4434c8733040602042368119245e06a411094e10ba90886a8b822511c60e2a0d4c51b0a522f543c8408183f21a6410187330d2219840e18b770f42088404a8d13052608cc0d493c501be039404084ca8443065c9178221107e1e446e387e70a2e31b426542218c560ff41104b778386545c1128c8519a6004c0128c6f245e0ff45ea8dc692ef0a1c0fc89770c9a09542fc863f0d5125de100897681673f6c6328f1921be00dc0e693a1016528de08880f91e6127466a58d77048234a24bbc64d03f217e41438661038618fc4bb85df14c925de14381f90bf21934328863f12ee33fc35486a309a6132433081c30bc24abc490875f19260534026811b0386037407182d3240d1aa667f866103861aa42d68a6523ad25de6358977024a30ba4cec7a1249125de4ce89d121c225dc71049d182160444702499d9d4625dc6e046e79916325a143c2870dce1dae2dd8cfe8dcf0a1ca53868b80521b9a143c8b503f60a1a27bc69928410a1e0fc88b519624ccc30281bf13a22ec4345876b0d461a340e9828709ee13e49968125133a28dc06a80d901ba0e2c01084c90f42013caf495b50a8e0b4c320499d87422dda27bc14d0ec6150427b9234850f0a8c1438a368ed72ec4052876b18f228da345c9d103f222d465893330c0a06fc659868b0d461a3499383a7265a48bc42684f88d1722d499981f9196227446598605037e16b4a1092c50032312c3458c3323ae48bc3c3862b2c4a0f6c4ce4cb38b8631ac6174c4ba6663f44993896b189527460fc93330d3202944e98cb30ed62742659cc79054932c60fe88b498cb437c21590e0989718140df8cb118ca531c34584d3189532c60df8c2f12be170c8eb84d2995b00a464ec81d104a309264bd0e70de6438a645c6fb0e1645ba641ce571d82139476545c38b863814751810b21c11dae5bb876b045e40c413990a898f303642ea4c6f810a132c02e847498d7312c632c6f90e1e439a625d0e10df6459a619c68b0d3a475c91784cd899a18aa617d5eb156516b63ad85ac97bf00a453b4bd58c5620fa5d8c26b054a28da5bbd03b210a09f48734af78d3e2bda5bac83f25e528dea338a3726662d7e412881d1965265e0148996956b208455a4b0b8006053a56fc427167d0a663128291053110a62148ade90832c2c4204b5da84e0f1a5abc7870fc922060148880806300a40184b559fb60ed486f4b4f863e0b525a6c57313fe026437241f9805207e25a5c2711e612cfe1f5967513c12a760148a9c966f1e6c9e04b2b87c6134a58cc61908ce47ea58ac02914cd2c2e5858ec301ea3cc2585c10b0202392a53cc029177925560148a788a0f01644aa426b84d6141a0f0c00103c12aee86782f921b91ec6029885481fb1ec472580fd1b812ab62a0854724712aae2ae9246954b157498a4aa180522b52547cc970ada3d3a4e8c02913a116a62d489cb80523082411c9cb1045) (q (ReplayFast.packedGroup 6 0x10f422288230b4602042fc8619193e194426886db127232bc2ef87a304d62d3432441dd80c600640fc80810cb6077419180a50d561a9c97684a70b92181437088b5283a15f411082951ad64d1c38589968647018c411801903f2020419186a1088a129c21e802107f632bc13585d5256e2644423852106990fee00c82f50ba90c8e08d808300c600640fc80810cb61a94a5e84c90c0a144c2a086db08c60c8c45a43a7a1c641741388f328647168c0d38597169a4ada0eec01900c607e4040865b0bf21864b2684a70dc22a7c9c188b483331a8c269869f0ee2213499385cf09f20e9c912875b002e474a099d4b52b49039e36d802103861bb204bca750541018e00c80810266025c0cc8323116a018c30c86d50c4221fc4fe85f080c70c8c45a81f90102196c00c85a30f3604cc3208199012e0fec47380952cb6018c073820280c707e426e8081289e1a7c473865b0dc211a403181c30f5e00643b8928d03ba0c7c6ba884708921f6c46a43fb83f2020432d81330dc20c8c45a81c30032168c3cd864103320eac3b8928d107e52d4237851728720fec99243238332025c099801903f2020432d81bf0c0a0c8c01086e124ea186443f85f113fa170c53c45f188da2552191c1f90c0a066404083230d4610744ce432383f250a404080190daa18140df8199012e04cc32d875108d607f419181fb2bf10c8e0cc887f03f2020432d8133037e1814a14932503a61ebca878449287620fc53c814d19aa272c19185f119b51d461d5846d04d628045ba4199812e04cc00c879b0b4607e4040865b033222d432084cf09a61b5423181dd83864a3432885cf0fb607744234199812e04cc0fc80810cb606fc3028751264a110c0cc86e109a2186451d419980321e6c04081f9264a16543f385a30cb61b5423381dd249209ac0cc85ad03451d460df8097026600640fc80810cb61a8c12a84cf2772134c36a826b0332194441f85ce8b8716a419144f799b23374675847919e50c8e52d90e0812f03cc09980190f36168c0fc80810cb64a3404b85c3116a0c8c3708619040621fc03b80830c8213dc4738095070603c2320c8b50b2a1a8c05289d1249113de3068fd12cfa08a405984f70f6a1d4482e8e7f2846416a191c5c3116a070c04b8019251a1e6c3d785a303f2020432d86d5257a1904068846911ce513c50483230d461a7c49093710346558422446418ee20eac08f883f296a11bc28b943904024ab22e1c0970b7511262ef94c7145228c45128a35075e282a04bc019251a04cc3cd85a303f2020432d8097116a112437086190406020c26485950d4610f45a689d10149112604b88b50266006404086d508923fd460285d4889307e445a8019251a1dc43cd808107f6009437283830ba90fee34f81c30cb620fc6ce88d50046085416a409780324a343b880f302661e6c2d181f90102196c1fd86e10ba6183430c86230c82109c2ca86a308861f9c052939328420044009801500861e1c4688d13012e03c40c5852d1aee02a41178d28812f09ac2e18449012e08bc51b46418c0a06fc26480830c810fee0fc8081094e119ca14826b14f200a44128bba8267020400c86db00421b5c3cd85a303f2196c96d87710afa4a3414f8295116a06fc302850116ea20fc26f89210b2a0b5409983fb024208ca1fdc4c907f6230a293c5170a4e50e2059c0b31d45257e3878b4b20b504f609e8b3b02822b0a2f8cc450be209a48508f6709ca42aa423c5a3100a2d32354c70b20ba09a485245cf8ee24e2a063c65b037e18146b7401980321aa4063887f1471031e00c89d303f2020432d8a3f010601f40fd8119116a031c37186df13f6129c7e885d50386105c4238a8d0711031e45a81c3052a173c2538021018d173e45a82950386196c26486d912be4c942e780c692bf33fc34f8a4112be031a520d4c70bbe031a51fc6a913a6006404081f9040628fc3719595094e50a41358930947f274c63c8a3e8c83008432d9325118613243c38763265a190251fc11b13a528de81890a1120a37e2516c13305a91aa600c81f9010227e44e9865b0c321b7406e85f9147e07fc45a81c3052a1aa451b82110bbe28b49eb4a3f803207e404089d30cb61864aa386dc9473272c01489c4946f29943e1499da58a35c49924449a1c63ccc04484491e6524de8b18e2107d6456204bc097126e381243fc87f0e1e1c24871493196be29e246ad2af0e96474a461c021099248bc9c5487fa1c21c2c8b14817999e2d222e1ce7f1d8a37044828ec08b7707ec09244bb9cfe09bc75f446d8b7628dc4ce4449a0ba456c8938f8f0372015472883a5007204a4aa64221a83a4e64236941f11aa179c25d8f18812f40ec75190e3059e381200cc1f90102205c00c85c303f608840fc8081102e00642e180570d321a6c327809711861a54114871f0e361ba432d825b0872025408e844900fa020c9eb92692cfa16f427084f704ba15042528a0527a6178227bcec120b23ff4334915a8893015c32788c303f244b422485e1094a185c27b45c38d321a6c327871f0e36196c5298203247613de1d08a3880330884040944f147e0062143c0ab27690066040881703f21c7c38d865b050e294c00c85bd258a0e8452340198102205c0fc871f0cb61c6c52980a504420a1c30281bf0d2e04ec27b95410b8600440098019008e) (ReplayFast.packedGroup 6 0x4ce566864308462b3c4ad84b1197a161c3fa8ac30d62037409946cb80522c72354c4e9178d19b60148b870c862e22331c029171519060148a6c8be300a453145df80522e12040c02914dd017e02f80808207040cb23963e8207044c081810d1b6d143e04a828f0a1d171626d87f88b87513c9e445ada78a2c32229c4bd02490eee986838118ba57943ba8e2b0cda38ac2f081d52ad1048e2a283bb249620bc014812316da29f2091c45302460eec2a28813066e11263ca802908922b1c52282bb0fe5149e4aa84dd80522d92224c58d005206bc2749491253e29ac5378a7308ee15321ddc82f02461ebc014883910260cdc224835d09ba0db41dd8b9303362b621ddc02907761026566802903362e1a1ddc0290846190c4ad8cbd0b0e318c5ec8409175d0db601494ed11f2149c6068c1716822f8c5e0867308fa0acc1b683ba8a4f00a425d8bd70d5e2ed226ec02918522f3c60483c709a71e5401494ed11f2304c59a8bbd02a62bec60d957117f912eea7680290846190c4ad8cbd08d3318c5ec4449905e048c409833708a611a425d84d312a20c3422444d3805225b456c802918c62b1a25dc029181a29c415d87f317ad11a619b8813024620bc2298463097611244a8846889770cdc4098123105e114c231830d08d311a4236c96d0052318c0fc4469805206bc535446380522d6a224c029084648845e9874f183d0c360148951061a108c24b8a7c861b19cc4a8830d0891114e014883915aa20e40d78954889323744a8956c884719cc593440f81b2046a091c83500520fec41c8337184e20bc0cd8b91024600a44178c2b102606bc53d83fd91f22f848e58bbe824700a46138c2b03362e445f88029035e29eca7692e5182a302c35989af08fa106c4b888eb13de11745ff80bb02450fee41a8ad6878f2b5401483c583362e3a191c57f078909fe1e782218b3a1db49848c62822b0454705810f1b7907e60d78a7c83bb06bc53d41c18b0a30ea0d4c58516a5068e08281111b6d06660858e46832f0ddc5be413388e611c428b855b0b6502ce29494fa80bf017c11b82351de502068648e9b049e3f4a02fd023047a39ca018c031003307e400c805f010207bc2d580b3116a198c34540b38d32322445a409784fe24da040c01900be16ac3b5801900be16ac99980b280bf00640fa805e80c71724099405f810203f404b805f032e529c031419781fa025c1fd40818032068c04b80fd00be018c0cb877103f21c7c1d5871b003218940e086950d3631ec62484a5010222d442195b328861e1c0088067081e108a0cbc1f90e3e1c6c32d8097032e294c2de83a11c0a29448714097812e19340fc86990032066439981a383de114c45a4199812e19340fc8699014a00640e086970d22065c02f871f078e18a40f788b513a2345c68989db12ee004c5ae4097832e017c00c81c103f20c8c0cc83ab108206a4999865b0c4a1b8404b822103b90666191819700be00640e081f901fa06a4999865b0c4a1b840cc85ad08a622d430281a3298e26020cbc01903ea065a12ec25d0b790fee02f8880832f07e400c81c100be0c8c0f483fb07fa0f1c07e81971f0a11220cbc0fd03f200640e0805f064607a41fd83fd078e065c14688b50c0a0bf444043c78e66065c34886970d0a331411092ad0a2e151cab083c687fb0fec00c81e900be07040fc871f0d9a0a4414d83ab10820ff4224c3a115ca43741b88cc687fb196c348869925562adc45a43fb80be11241fe933307f5112602f80fd00c50ff600c829b00be4a341fdc0fd03510e9e4c38ab2864707dc00c4221907e52d20eec52708dd04ce2e886ac81a305bc2ea40c79bd237741728e16816707dc3738a38810307bc00c405f803207d408d401993a60064040805f0d961b340fc871b0166031c10188b500ee239c04a965b01e1031e0fd805f03f2020438f81248167017c0fc80810e3e048204bc3ab0dc24ab441f813280c7292c67c8ab480bf025c00c87710102017c45a89e911cd017e063805f10fe018c0fc80810032025c0598caf1432170a02fc1f90102006404b80b300c61dc441185a30cb617e430c8c9f0ca21b8493489390bbe1e8c32480d103fa22d402f80950f063672068c01903f217e403188230102186432d809701661b8449c85df0c921e8c3b880d103ba243c45a41dd83fe551a059c6db0165031e04b801900c61dc40fc80810cb6119c0598caf0dc21864a6984270886031c26889fd147622d2063cd6b01e604641018a19018e1aa454e40c7a0763a8c86f90e31c0a076c2f4803307d60ec442c885481671b5c14f8297018e22d204bc01900c61dc40fc80810cb6025c05980a514261a9c976887f0b921814a1c88b50442145c4ed936c8167025c236801900c61dc441181f90102196c11481dd149621fc2e286192c9a0c8c65786e104d6257c20e82550166111c1fd432383f20204031809708da0774525887f003217e454f8cb083bb048404bc063003207e4040865b03ba0c8c04b86a725da18146b485cf116a134426586db1a25025e0ee832303f200640318b2f088610f422284270ee2020432d82290d42025c657826b074e09541fd844909a21b842a3889714c2211c2718b5509761c2c52583fd0f69112641186d512710fee26f87a3108e202a04bc1dd003202040738096864707e400c8063165e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e13180a301490d7e651837306ea31321a1c8c10c61029601489ef17422ea45d2898b0f5e02141a180a506be130c26384bd173a2e9c355867b173e27a45d5882f13e645e24f4c98b08621acc4f4435f97522e942a2834324962ea45d283432be22ea45d2835f13161ebc04286ab0cf645944f9c34b172d27a64a089e893df2b045d48ba5068653b45bd435f97522e941a189ef13e62e845d48ba50a8a0d7ca48848f173d27ce5d48ba506860d7caf88483174d27beaf88ba686870d0c56049e980522e8a4d7c9af1371278e4e5867713af00a460349c98052300a10bc1c3042d271e2108f4e938b586488f91bb0e1a46ba377c859220a443c377911090b3216438086f5222d216642c91069373535c37e8707236526be37b870d235526ae37d8705236526761168e5309ca3a524cbc24504723d9427290889303094488d495f8472421a4abc7b72345226e9628af4911714e429b8aca82e705cc10a93ec876f16441db48379116099219ec0dd0679030e41b80c315462ccc55940c1ac2e498416b40bd913602f40608b888c3715a42b1861b255d24e60148bd2926f00a4538492180522b1a41bca91106e33742488cea87a3558c1e880ff0212393a467c8cf044d243e38090e28d8f151c36348718d1a474c91795ee9037125443843538cf245ca1a2ca6b14ee291440d924086830d14666834119810d161a983451975236e2b7855f0895230e5dd86b5184122d62218264912f49d49854893981a30a43398c2a804b1d1c8e2401b804a006c009802310fd220e243849f14e522067fd82e5224521fe195951c8ff3092487043b98cb61b721dbc3b723e21fe425c875d077121c624f8c5690c7036c5cc48598dd64422363c773257d1b0636386c12901213606c837f054d211e2ca920b0a3a4a0a421c699151d170e1c181770b86329a186d61d061904f6271813c845708ac652484181f22c6a05bc22f016d20fe40e89aa8ea315943a846ed8a3e1bb240bc0292b390eae1d593e489ef205c27b483781e626e2411c0f313a5205614b8b188ff3151c43847f3849231da2dcc5610b711f8e01495088f6b00a4a7944a58ede12923d5c085106d1e763ce89208f070214b07477590664d223b5c6671b390e3e1c78b808eb71eac4f9475189c24c5a376c5131e991b9e04289d6886710cc3f14431902a10c236ac33913c5037e072802101bd1a469cc953504991a16715826480330064875467990260062338c8290fba1a443428ff68a6314c429c8ad08cdb05940c845c1805220944e2445f8516224c22f45b580522f722c0c029172515f67f2935926ad15562628c8c8a6700a45c64527805230aa269ca6701ca29ca25dc1b3158d11b60d98ad886cb0d941b38b0e88c700a40d98ad4889342c456644239ef243f42729118881315043c843d38052308a1bbc4bf18610c367fa93630a5617020d4c5d5010b00a40424123a6661ebc4c5879b2bc620c40df830c810b1d5c1bb80850352048c19b835d2be2151495b857d297a0d8c187840908460f4cabc8449281e0534ac188210ce60acc7d7914505d24a12224c19b15850f4e5e48bcf07a62eb2211c19b15ad10261ae8123010a06a41bb85452be252f42be965b170e2e445c78b7d07a7208433982b322350dde3ab8123010a0d74b2d8b2486db2b2c1d78ad0861b1c7c7fa8ab083f3480446d40858052021209fc815084502163ab8084826705047d040858a8a07e40d48337010a30ac1bb8c29027e0d741b68b932b42066c0994085866e048c0d481f9010a10241bb964b09620c341e98ad6861b0c345454377abe207e2186c19b0619021609181f9066e4ea4af8940f06ee53b40428c1517fe309c5f0881d16dd0216a76813f07a612ec0428c1a83f31d5c0fc43238a660c8a1fec8b3158d0f4e567864315a907e60fc8ad907a607e4091940f158a2b440a98ac687a72b5c0fcc1f9035e2a621e8c5551b9d07e60fc8123066e06bca078a6915fa29ea1e3c7950f322fc21bbc1a902460ddca078b5286ef06a41e3837718150f1e1e381a915990f1e19b81a9181630342c48bc886ef2064606430d8cda2e3a165c029182909fe0148c26844300a45c841dd90c620744108abc8353163409185b482d32074920413f904231fa042c53509ae304c5fe8c2904fe2cd202ec5810351016629e8957010a016402e91fe824720e401481dd105e30a441a8c27061a048c29392e51812134c5e74123861a0774014882f185220d46138ad5138e2724091806b066e2fbc1bb94ed25ca304c6048585166a055c6318c3b12da25bc3a6895110de58d433c8671027e306c49e957102722ff429d8162827f0dac3b6815718c625bc45882ff05960b24437896d0f2a135c29a8d250442058c0b483d107a604fc965437783ba149a186c1dd00520f1a0eec835105e07741bb86e90246204c19b830d06ba0ff4972836c87fb15140148b9316fe2afc2c48b8b24960c1c258866c861b00a44098c2b172253b49728c1518160c341fe8bf0861b00a44d7897111d627bc0418bfe83bb20bc41a833710261b5401481dd005207e42a28029035e29a4535858908da2964224830d08c51b560148813066e2b5c5228ad905761fcc56346cb9106318a1fdc4bd08990dde4178376826700a456c8795249604ca1bbc19b0d9600a4409833707f62b641bb879525ca) (ReplayFast.packedGroup 6 0x26763b78773157628ec3f544dd89ba118c5af44dd836a13721dec835077908a6114899c93df08a44f745c38452170a0ecc22903b125261148af28bbb08a42ee417384522522052c17301491a461148690842f085c05243b7876e029241bc8370149226e114889a98974ebc0524c49a75a029245ac8b50149006e00d80a490ff21fc05240638452018a342c6850149210e42180a4861b08a4186437786ee0292091c2290245310e114958e87770eec05245c58452171246ac8d5014925de1148976966f2cdc05245d9845217624d4c229135130ee11491c6986b08a461a467b845219ea230c22908c130ceab480a4823b04740524b1b963602920bdc17b01492bde57b80a4986308a468946458c8a029246fc8df014930be9e080a4985708a4a104c29a9360292613c2291fa1172e11485ca984308a49244c1bab46029260ad2a501490cb6114832c92f708a44bd4c0d8452310a602c2291c712fbe1148caa9447288c052499b8452266a5f1c2292a692bf657e80a497ab08a46444bcf84524c92509c22914251a061148680977b08a49624badacd202925d5cfed01492ea61148f94974f47ac0524ba58452584a5d1c2292c152e86a8c80a4973f08a4b0d49db8452276a5cec22927212e6611492ec902f08a440b47ab8f5602925cbd53101492e4e1149522971708a4a9e4b818452549a5bed4870149155e2ab80a496f708a47fa4b77845250425bac229289d2dbe114939296db08a46424b6584524952553c22923ed28ee55380a48d1f1a3c052468d8d1a0292438c2292391096612c80a483a7074c052435786ae029212bc2570149095612a80a484a7094c0524213842602923b3c22923a9084610880a484330864052421f8452087a344c68901491a6e34d80a48d5708a435546ad84521ab2112c2290449088e114822284cb0994052425f84be0292350c6a101491a7e34f80a483ab075405246958d2a029212dc25b01491a9e11486a686b308a41ac420f841e029210ac21501491d7e96980a48d471a8c05244dd89ba2d7a1dec94d0b1614f404284f90ec650ec3af876714761f94024879f08864d2c43883bc8ecf0214a12876729bd2d7e4e583c516be1d5c40c827e95d72bac67a80a4966b00a460d4afb810a1d8ca1d942524850f164e58955154200a4614875704fe1e545048c911836162c1e294ed25ca480c6098c0917fa2cd49208afb17de23e45de4b5f805230a25aec50314cd2d6e33c90ac96ab0cfc0184b4b86e24f0a5a4c8132cb633fa212c57324ba10925a0d10b1eea0bc47f04b3baae600aa599c26f02fd2cbe5f682c117b90e661cc8bcc9643373c76f8e8b120a3bc24ced535272908ee11d908688472c842118245048e3b6477a84e51cb9265e68f8997188a320c1178f6709ca4282211c42304a226b24cbc997133a26b2591ca6b058229b222dd25108b52c866228c8304923e448ae84e522ed261e33c91788487261c121461b8cce1782010c0210c35085e0108216876f00841db4871804221c244bc021112d21fe010887e8d8300843604671804219c2342c0210d09048e0108122877700841dd45ad804216b246ac02111a92c7601092ac90d300844344a0580422812362c0210d890bf601082fc85eb008417a434980420d2208ec02102392c6e0108e2a963300845904af780422bda589c02129012c3e01095b28eeb00843ba4b0d804248ba3b5c0210ed52c1e0108c4882cf00840b34afd804231ea57ac02127ad1926010864881c700840714af180424b52521c021148520c6010883095cb0084b044adb804256da3e1c0210f852b560109306809f00840274ac180424ae220bc021082d1b4e01086d2957b00849a64abb80424aba55bc02124e92ad60109228956700848fa492580422492554c02123ad2a9e01091d28bc300842f0402b804200aa1dfc021097e164426d83be9547443c87182511d552a7ea238fda953b05240a68049190d2a6604287d710752a460148b86951f00a45894a8d94c62342545d1db11a129e630095ec94eb0444a504a67a78a0b6445b49958ae64a0c2d186dc830f4f244ca818723a129960148bfa94c74f1418781368bbb0084ac786a70bba196c17e4a5b846208f46de4a559b9e092470a4a5187d60b3a525d0d71d7208bc84d4a47821a0fac13782ce94832c1c7b549498a82252251fc4f10b2d26f67ea9025047a39d24c3c241049e446417390d68487261c57882e704863a824c3cef504863ac21d3c9bd130e0e9c23f848919d50e9e1d389bd937a28fc243848b155128fe4de8aa7093e339a4c3ccf3130e12546744a3b810a38ba51cd02d049239e251bd4ff1d2928d609b80de9307008421c965e8d331a64052467d85660dd433e4439887200a44c1499f933e505c7ad4a31ac521e040db44399382021421c41c18696070221cc1c3037e10e49cc80a494534be40524a258042196c31092af0bc21cfc3f34a1f8a8e555a505c5c927fd28260148bce940300a44fec1b3158927ee01081c326dd27ce0148bac93df1e84b0549df8cf2455a4ecc0291799262e0d98c208753262c5914075900211d2010c0212526530a010c3a900ea008425889df0fc720bcb2543a9804225fc1d4802100ea565c4ec8a1f0fc527a629b940a93174eccae28eb29183069c5b1439d873a19e2130cadb04c20292131c39f0cf1)) (q (ReplayFast.packedGroup 6 0x5b44be95c6812300f425380db083a482c9e38529015a08a43fd8801032a157c0484229a9da036c106c9910052308c5aa8bec815b107425393c7007a16543cd8847012305b44fb403d805208a42dd84dd015a16dc01e8cff01221ac4a738b5107ee15ec10684b914c649944888cbd076e1acc47c835d16aa2fca1dbc469182d08362dd84dd01221ac4a73840f16a1024604880d9045216ec26e80ad0b6e00f467f820d0f2a0edc1f78121094e12e46088bfb15a615345ee43ef81b2569a1dbc09101b2569c1db41d98c0a07621dbc0ad007a16dc2dd8cff0452024410683b70af61e5444588f90b322d8468843b781b20eda106c09101b2083460083b789724f3a106c0ad0b6e30942dd84dd007a33fc1148091076e305c243857b01b2099c07981bf0306109c1e792651222245c472894708b2203c2a883ef041a447c614866706ba322c0e98af129f50fbe612857b24ca245446c891312a214dc49c834b0f7e1f043a6874f0e06307c1f783ad2565103e06c8120876f16dc61284a7083a484c8ef8c0106ba2fcc24c833f22d502462dd84dd015a16dc01e8cff01222f0461282b3076e129c20e92131802126488643b789ba2f0415982db8dc6447a048c2290f2a16ec26e80ad0b6e00f467f81bf01220edc294920b0dc60b6c2bd85cb15862edc5d78539090e496216dccff0ca5024622985b719fe05bc1ae82db17da0cfc048917c85b71e542db8cff02de2dac3fa8973123215bc26e857b24ca06cc20782db15950ede2db8cff10ee137445e8911036615ec9328acb0972218c37183b7159d22f63ca8cbd0fea161c1b181950176036c50e8bb690ef13742db8cff17762f341a5867c88a716dc67f859108a630642db879519fe2b4c6488bcc8ca713745dd85cb8566447a229c5910aea156c26e840f8a62103c0d99265286a2b2c2438421a4262b3a207c911197a318c2c38bae876f121c8d74229815a16dc01e80291aba308a106ceb3223e3c9c05a808910b6219406480c508aa015436e8625209102c6181838881231b8c5498a97241656141ed81d9163500f605685b7007a02b41148c1b0d4600a41db85bb09ba03cc213842101223acc88d80b5011a216c919949904ce1b8c5a8911e812300a407982b301223bdc05a808d10b648cc106814f0ca646f436e80b10dc5024607986f10cae1c0c0488ef9016a023461f409181e61b8c06c840f1de23d1c05a923d0121103e37181ff081d108684a90cd0e0607f486340b18c4a036483f80ef1e9100f601483b70b7613741148595015a03cc21382b7177a10841ac90951d66363c881823d00720234a71911b0162107c21e8b8b17262fbc42f910d1efa4484a02803c884302b41db822907510ede2dd85c10b76114c26e436f837e05340239603076e254c3b185412cce00843c8422986de108411488f906b1114e014881d184908a6210836f01b216540568228889f34ec1228d8e865f05bc1bf92de845330ac00982290f4205bc1bf87e715160cba210c595015a1a8c12987e5185e15b4210436f8b2a02b41b786a304a62eb43f28c2f11461086552898d265e13e491c436f8b2a02b44f785cb06de1fa420ccc3100262e4a1b7c9db0622061a056c36f0086114c22785bb08420dbc025943b15da16544098877066e1f5c014844d08a211dc20c84dd135e02b46128c1117f60fdc1e7845911de23141d1846d86e216d2056c029117a02b42368c7e917b5114a55446d8052244447294e50d6611b243bc029102616ec210836f00962bb4a1d844f09ba21dc4d789c700962bb42dd84dd2956174445e8a4a94c730043598bf6949751144898637122223942ca87150cde114455284190fd61d349c68a4b159605045e34a4ba9ca02b24e3c5bb08420dbc025943b0b2a13744d7881315da113c43b85d107ee1c543378aa5149526be15b81d2917b11b435980ac90ef17444a188e5197a21dc6128c1117f60f3c45e85b490ef252c48c894311ca511460f8c0f17f21acc932854929c917462e88c1109062fea2e8c499090e2fda227c36f0096010c25c896a87ef30943598c1086df16ec210836f09720fdc5de887687ef12e42ca85bb037e16943518c151836113c4e3860b09ba159c20f8af1161a1b1c1fb86dd0ddd1086972883a86df0dbc2ca85d10d461144552856f084226bc525c7810fd526be1ab81bf15e2063406c8389158117461b7943b0b2a06fc5c98b9d268617442ca84510ade10ec06989af005526e68418a4b047a3a824d7c14d14c60d622e8c595154a1faa21dcaf103190dbe2dd92392b1220ec3b18aad2b920dbc0118a9c86df16ec91c958910760dbc3b18aad0b2200749fb436f837e2bc491c85bb2b1220ec3b195c909b6182c2d2802b177a05ac09784dd0d46306c3ce85d109561f0c1b781fb15aa10ec377c6ef135e1c0c4dc4ad5ab1220ec3b18a290d4616949b887c704c2103c113416995a630945ee8bcd02d22fb22e8c5d1083e2b52255cb0d0955322e0b695c69913010c08f45bb897e16ea643c62b0bc132162368c2498ff06cc5654c7b958606cc51e4c77a1ba3afc117909e93ef16944fb81bf0056012c2254bf1869e0cec5f84c6f8cf2367a636c5e907d64efa635cebd1cbe0ba477d43c183422a421dfc591096610741e083be98cb207c60f4c5780523062626c54116052bce4b788b11695) (q (ReplayFast.packedGroup 6 0x33c23b80850d36272c24e848b0912172c2508c50891300a40428add182111ce2388029053e15ba238c1b507de0a7c49b847100520a7c441829f0d362552238c0cf08ee1224072847124e211ca244c3ef09f60a7c06784890936128440d8a8089130fbc27d829f0d3606d454043ef89f60a7c067847707de122424a848d23d217c2246c48908f61254014829f14e51226014829f0ade0fbc27d8029010a125c23f89cb18224aa45c643ef80520a7c04283ef091212445fd4489853e02145ef83ef892a1234040429f853e12242e880cf04ae13ec1f74489853e033c0428427005213ec24489cb08fa123c29c80d91822552c5fd453988ee02142e7952118a1122627d829f019e095c34c83ef810a0d744268532853f033c14f835d0a720fbc244453984ae033c14f835d109a11dc29c847b2a3e00a427d8b888a731a6c2db449f956e5792244c4dd070214e21f7c0cf08ee02141f795c1058e4f3c06c81a887df0a7c1ae80cf08ee121c06e811f03ea0fba14fc0cf08ee10e435187d715ee194c2498499090e00a406e91fd17e9033e3258489053e1b3c067847709ba127c24c951f01021b743b3c4fb0be11b768f6893689371b7424f849b18a51b7653f84991509192e244829f08ee1744042835d13ae107427d91df0a65174604286a313ad122614f86cf08ee021424489cb092e00a4a8f856e89130a7c36780cf0926137214fc0cf053e174432986b10cde021419b84dd0d921c74366848913ae00a46128c23164e1e544ad8cbd08da1fd2244c4390d2a0d7455982570dba11ec240848906ba00a427d8bf514e22e1c1bf816f278a30b432546dd86ba272424a802909f629cc47c8b888d9b021434546538d3213722e8c5d1090f124c24389c88ba3021427bc9d7005211f4608429f819e1a6c26e80cf010a00a42e8865b0d361b7431186190c421a8c042883b08ee151cb2e8a5e819f196c21c86db0d9a0a7c3eb87ff0ff613dc28080cf287d172e3b3848b0b950b1e01485d0819f15ec3eb847708720d743c0878d0f16033c3a582d315ea0b1caff87be89ef11dc04286a10eee13dc04183a68b9f194c23e8766853f1b3436d8085053e1a8430085f90b9e13da14fc6db0d9a10e417a87bf02ce0a7c23b808509f6201c407876709164f3c2e5480f890e06cc574480788c6272a3dfc08509f61efc4e58c530902316a3dfc0850f7e1d9c2418c508f7f12642438c4e8eef1a8434f8b7909ed1d9e04284fb18b1194e04284fb18a9172e04284fb150516de27d8a908af702144e9456f810a29da2a8c085147915361d7903c8a731dc49a044ff905a4b1a27dc0852aed0fbe152831105510f2e0428a0113b10dbe5de845086ab00a456281af14d108ee0148bc4845300a41aa416d8bca0f2a07ad3232bb203d475440b980522fb2056c6050d4d024601e85bb005202e40568091100208ec0b68ca706de07645b3822886df00f4413809082db024405680b902da0d8211dcb7516f6276c97e836f0a42176ca718360845308a411d90f3045a42ba11dc247047508a68a8909f04624372048c0ad012200a42d3803d037e08a4302865b156e4c441ac8031068e0cec5e24229807a4adc05680910b4e00f4402838306b24a1c1148030815b02442d3803d015a0fbc1c1880109df0d744d1803088d300a444543ef83a606fc5604341976e0acc60940ad83a606fc56080b90b7602b42818341007a069c0e981bf100e200446f82d707de034c066802b2b36138409b9269140a13bc0a643ef807a200459b825307dd11663c3852c868300f43cd838306ae318205cc0d91d1a00f40df80d9070a105a048c03d0b76024406c838509fe272c1a080b909f607642348781177a4acc0a6845889f700f41c280d923b61b5c0df81d505ea2ad40bd82d5041b1e0466440b9807a0e1406c81bf0b2a02e435181d304c2084410686c4817300f43cd85950dae06fc27d87eb0c1214044358743017209842ed8b6c89f700f42ca838501b2476c0df860515520bd43e792271726322421e8d3c841b15bc1064469870a06fc0b389910bfe09ec33c801909f6261a22cc42318ad083601e838501b206fc1064341807a02441a092db06c10d0601e838501b206fc129825919160d042af856f01722bc49ee8924868303640df81d30d89024601e85bb01220d041b0835d04a605bc1c1925706de036c5ae4453a1de40fc13c908a881f4464885870122250dbe97e91db0a520b649058502868300f4048928d11920fbc1a0803d01224a3c1ac85bb015a140c16b928d0ee206fc2d280d3019a062c1b7813703a600aa1f7cc8b037e1cf41dbcaf502350d06413803c841b02e420b416d807a20042dd80ad0a0616540d385a506b205bc0b691db25fa0b6429088b7032b1d6c610416d96ea299a048c03d0122209c01e80910f3616540df85b7166e1fa4a0a8a2526221d9c0184091812200f42dd816d0b6e28f40ca8a190cb6329c370827b0c4a006433c8ca116b506560b68091032a083213dc34118460cfc5f6420d807a05b42db820c832b00f42dd80cd04c21ddc372416d8b7605b4066827b032a0764130427b807a06fc0e98801158105b601e8801037e05b4008841682db00f440084ff147a476c2dd8091037e05b401581d3032a329c114827b0c4a1b8432d8260845300a45f841958cce088a0b6c03d1002) (ReplayFast.packedGroup 6 0xe240c687e10d46213a16cc3cb072a1232153d683278a0b620c7d2c10e86269cb41818e85433fac7be82f122410a7e7f5912105ce436a05bc439029a150405b87dd0d461a7c3eb868d28762c3402492c90f2102de0a6854104ae02141ae82a1016e2a6445b85d4816f05342a082a106ba311c21c829f0abe04b40278d55008202da150c14d13e247149f985912a590a7e153835d019e013412c83cb010a02dc2ea89d32cb600a4092811b09ba565406d8b512052451c17391c0816f05342a084db09c6311c067804d04ae096404284f30f0a080c0f694d30c4a109c15093e7272e00a405b89d3076a046c0c5829e854f02144e980831706311c21c8041005604ac100835d029a096404282a708121dc42ea84dd29c2036c08c82c70b6d0a9e0418b83188e10e4020802b025608041ae814d0a82136c06780850ef213c4153831503521694b2d94e1140a31341dd84dd01b649a4b0c82c7235d0a9e04291d10ba90286050945484f3144c54a8790826322bc0f640cf819e0d7404280cf16921752067c813009a10e43ee87cd0fc20d5c351869f0d1a09e457b8ab71016033c30c8c9f11aa0e1c09a8a2d109e0632067c131019e1f741ab84390d3e1a3413c8ab7054e2a84409804d04b20f2c2048b3502820c641f78f552be611c218cc0850b5104c63ee80cf04b20f2c09882a7902610e434f868d04f22adc3ee849a84f31a3434f87dd019e204c12c84390796194c58682790f2215040a6813182622d043848f7722260bc47f1413190261c3c385813108e509e6042804d1262194c1ab80cf04ae27e413c870f0df642ec13481f720e109e64fc838903ee114c37c90f5208a09e484840cf9026021406782a719fe14e42b785130a8e13243b885a3010a0d742cb81a7256e0c4c96e889e854f0d5c15386530b8205a2153c3570fc2033c409804d08722bdc01382a7104a118a153c14d00520f2c0428a3d13962b4c5978c19056605046a08f6f026a0a9c16a80230b71033e40980850d461a843478cff0b4610e4586835d019e227c64f86ec854f168c09a85730f4e1d2416b429f9fd60e5480540cf88722adc98581a706260eea05bcdc5220642dc8d080b71dbd013602680cf00820a7c351808506ba05240958bb082bb36d437b8dae819f01340a6815d053e033c22182590872080c95981e90eba2c6a150cd53076a369a0aec29f019e110c026878502b9033e150829f0d1e1a84351869b019e099c12b825908720d741818319054e2adc52181a719ca1e0499d431985420a7c35086a30d36033c12c84390f16290c3c285b68543013414f868f0d421a8c34d80cf04ce095c12c8439010a0d741818319061e0c6c150878b092a059c58d8cff09be36a480d8ee9217e443492988c716e6465a150c35d0606099c21c82a714861e0415042a7810a33fc54c901b1dd242fc88691a911d2247c46342a186ba0c6c18c84390b462adc67284df24a60576959814c809b01343c5829f0d3601343c084390d422a642d18427019e099c12b8259079605743fd85011992137c09a925307760a8418182a6877711148ec42a793ca0a9c09885eb238621cc91983bb05e23b9c88588c721790eee7b48e5b1eea023442242a79cda3f347f08f5520264064806808d118e179c919893485430a7c351835c82bb0a7c34d804d15321a8c1dd835c8263469c1788fa2809b0a7c3508439010a1a6c351804d19fe290c1ae404d853e1a3c35086a30d36095c12c86cf088a10f4153804d0262174c26f8749132a04d618c813505a904c614f86cf088a110c35186a104b2095c34d868f054e013409884fd08722c6cb41862505421b6430c86250c42021452f854709a2046410141318e8650ba026c43d088a110c1e583451a862a54a1787410ae60f2c1a2873f0ba6350c21c87870c4e35bc2338465054214b4032813103ea057402685ac854f0a7c367843d088a110c35086a304ae096421c83cb0a2a0d146a18a95285e1d042b9862705460a9c03081f5009a013c1ae462786260d7228ac29f0d9e10f422284430d46095c12c84390c4e1d243a187470c960a8c153806103ee07d43c8804d2412145409a802a8c4f0a7c367843d088a110c35086a304ae10e458d942f2d060b5c24a82a306320c6c31385150f211b3e14f868f0d421a8c067825704b210e41e5901b1b523ea417882e5236244ecaf692c10e8612ac58d96830c4618a4151464b861e0d7231cca211ef9187e34c835c8ba32adc43488088b9f37947eb8fcf1f960fac2de45cb823a18e457e874b0f520d722dbc3cb010a33fc54c93a28adf150429cc813297a33fa250d0b328ee43121a2c99f1ff20d148a4449b965a1e4224ac6190c3e0a8a246d19320160bc47ce429f853e06a2238c47105e23d7c72d86691f450fbe1f790191fe20ba47aa44719dce469c334907287df11c489c82e51f4d0bd645b835c853f0a7c17a83ee891305bc1ae4469a0363ea4172913a868b0bc47c342f58d3e10e43eb82f50ca61a641ab84890052033c5b0834501b2046c2e081b3159a2b245638ad9010611a42bc9386868b00a41e58085036a29f41a28a6c8913122434f84390fae0bd4042869913960d5c0b4c029010a05a2244c29f07dd11ce80d90130e163f82238c2e705e23e0a1f7c8f506b90a7e0428b10819f02141f7847113ae11cc23884fb053e)))) (q (q (ReplayFast.packedGroup 6 0x48cc928891b04e6398c6478fcc80e73fa47e28fb91fce179c308845b243d000612c80730c5a00041018001019e01cc08280b70dd201341e580670bd607b430685b10c5e24ac43a94550259019e34a86890872019c03292bb03d62bf499d8563095500060fa81050082000403980b70dd2095c1e581c504ba0b9c150829f0c2219a475d8e8f0cb208ac64d83e32626392214fd055205e0a7c73e42a180e60714067862d020a02dc34d84390e3a1c7c1508e7d209e0c6408e84092a264132150c0b7019e1c740e2825707960c6c74782a12a05097603981c5020a033c05b86950d361ba412b825d0e3a1c7c16c831b1d3a3bec150c26905410c6e03980b70dd219a216cc073038a033c3168105016e1a6c21c8e8920e60c6408e84092a2641b212ec25d206e3a24840829f811a0cd4474425d8bd609740e694551dba3a7490e83e30455097630894ac838b033c03985eb04ae0f2c0e2829f05ce424c758911d04ba411a14fc5eb20724364750908304bb116c4399454838b033c039862d020a02dc34a869b0d32096421c83cb010a1c74587829f0c9e047420487912a26151c12e81c4800302dc03982d90e521a641ae80cf0bd6041434a869b0dd2095c21c811d01c21834317812503ea020c90e800085b302dc06780730c5a041421c811d093504b66e682e71b7d033e05b81050d360b3403985eb05b2033c43e890b02590b6618d8105016e1a6c16680730bd61ba412b82d9068a1834312862f125224ac919887528aa470c74a8b0b1db50d1605b843915fa1d740a68104820302dc21c8100866b247c0a742d9839a21f4485810505b201ca18dc10500e6095c05b869b059a000416cc5eb025900062f589291256494443a81cd28aa470c0678e831d2a00043088456825b02dc37484390c5e1834080cafd0eba0532067c1cd28aa3a9a039c07303ee02dc37482570796033c08082e7218a444c777812d234e1c7c8dc94a1021207d471d412d80e607dc06783cb02020b9c777911304ae431408280b70d361ba421c8111063252848cd91b92a261c7431284a515f90406067807303ee041405b86950d36095c21c91411d6e435484c85f5006e02348e188732466053c89f871d0e3e040490e811d2715040689b8eb722660c6486a40cf952a01cc0fb80b7009a095c21c82d9019e019c03281eb15fa1cfc22c40cf84ae013403981f705b22a5406785190a564f9a067c073016e1a5434c804d04ae033c17a81ed02021894513410188720e1c08040cf84ae01cc0fb80b70d3204b406794430f021b3439991151de211dc18d412d83ea02dc34a86890d321ba412b84392a5e2acc3c086250d9a46ec88a8e3d1de228bc86340cf84ae02dc34c80cf09120cd41ae40cf84ae013403981f705b2041405b869b059a2a541a280cf066a04b40f686290f0e53121a2d0f11da2460418c83a106350b662d285a30ac615941c6833528fe3692039c0a100e5071688082e721a1028605b869908721e142e54073838a041405b869b04ae0f2c05090d51d5642341739113059a43ec2fb842b005201ca050c1c5020a02dc34d83cb0142414474282e720ee0b3418c906a8143071408280b70d2a1a6c374825707960b640888319068a09a415e8899112a27b491980a0868b426417384a08633044421581cd10f600a443080b485b3041405b869b04ae0f2c75b8e9705ce09a477782cd1dae4e24439845b1dda1c7418c41c5816e095c13e81c51d563b84742872905b20c6677882a186320a8213ec64d016d071605b86990dd2013412b866f010a0d148829041211a1c7ca82808d222209f430986592006136444787ef03890d1605b8257068a0d7c16c831b0543041405b86950d32013421c8085102613640808387062a0a841a4814c86bf02dc34a86990dd2013412b8439010a41bc819871f0e52023483a907904da19640a784d9111e0bf43f788bb0c1a1aea1a2c0b704ae0d1483790330e3e1ca483a907904da0c621a2c0b704ae0b6418c831b8dd20c6c8d490c70e3e0234086945123750c6e37487290e3a42e4a3091a4838302dc41681c0863302dc34c804d010a204c0e084d885b309a413990b90e3e430a0e0c0b70d32070209ac3e702690a9e41681a90383596c1ae41358bd230f2082c0b70d321a6c09a81a90e9a0214153935f005241ec1e58085190a04145ee81c1184504160428c85079635740d981c1158d04064168b0681f7041407d8dbc81eb040407a4199abb2045c0cc42a78c3e02da150cb0f266104d60d48137016e10e41e582590d32095c042835d26be274c098868b068904c63948b970242033457a40e18d2a2bf4559874a819f0d7c1b5836709f630e205bc0e1035202dc067804d04ae09641e5813106ba22dc54c84dd005218e40f983450c0204d423486fd054e0a8481442a78cb61b7c371943f07b6482a150cd0305ca451a09ac259016e033c1e58a99068a18040798639005204c402682570f0a0a8415381351f5a1bdc7d942a7949e4082150cb090dc6482ca1f413580760b9484e8ebd22860234a4488e882630f2c3ee87d7068903860d485a5009a095c12c8439010a04d43eb8a990f160d740d3838302de0a9c2e984df2a5a53a416983bb01c204c41018af513a5063ea4491c2826b06a405b80cf04b20f2c0c782a105b20a9c26f8747009a0c3c09a835d145a) (ReplayFast.packedGroup 6 0x48c97141f98d3e23520fbc295169907165a884dc833f067c5a240ff88fe0ebc0e2810901fe07e447641eb82fa078c099883900524774042897f03d62b445668acb159e1d5c56b81f7022607120fbc02921d60d2c56241eb835e04ca0f1c133103200a40d7875715ad04ce01495f1026620643ab8a7a826757c497384c1010200a48ee8a711072021452281e314f62becaa08a59075e29a40a6813283c757c40148a450f2a486452c8c9114d1072e5a98c0f17f21eec99a41c58aa603e419141c1849a09920ddc55d28d1068e1c6931e833300a45fb41978ba617244d840fb80522ffa07ac3290f5902de02b89fa800f03d400380b701f6374a082c029020a065c5e0418b83a60992082c37306ea1602006c0f5001a03ec0828dd281eb03d40cc416d883a1a4c56d413180522c92094cee3048e3aa2080c6a3089903460278332816f04149918006814300a45da407180e20d8204fc1e7110e242c44288570c22014c2f483eb120a18c4a9d806e80e307f40f7868101a22e74021802d00262dbc3e587d30fbe0d6405080711ef2410c0dc809f142e0c4486b90f305f204a4080409f8fa6027a038c7d300e2027e5b2809e80e3068c5ce8013005a010c068868103de07f43e587d30fbe0d640508bbd00e2364488a91032092363c2b9817f04ce276a038c609173a004c016804301a21a040f781fd0f961f4c3ef8359014202140df802900e205b40988c9d016d01c60d18681173a004c016804301a207bc0fe87cb0fa61f7c1ac80a100e22ef437f80b7031610bc59f40b78fa61a0430481bf016d068e3048b9d002600b402180d10d0207bc0fe87cb0fa61f7c1ac80a1037e383c7068a5b1c2a068c6fb86ff016f276c098877509b902865de80a1142e0c4405b81bb049229541cb8dc2837738b41cb8e40816f2ef405083110376070408480b7038a09bc0e58a51072e467a0e5c397236d07161cb907e83833b4c77b8ed91d0e3bac38585e907d618441378342837709240dd81c10eb6308413381c51da23a040bf8ece838b09240e581c5072e3b7a0e5c3971de10716133824902fe0e5c74541c1849234d46988d19166634b20ddc2491a5e346c6998b331a6d068e6858d090ae5062e6c18d7e82db361c6c48572813f07f40f78681173a010c0168bbd014201c44dc94ff013e08f451c85ef085e42548468df70c22278437f83eb0395027e3408bbd00e253fc1d281bd03fa07bc5ce8043005a0f2c5b78a41211e383c821910f025202341f580530c2217a40808849013e0b140f382070b8d02860b68249045e02840848e0082db04d40c5870502d9062e74c8dcb1db23a1c775826907d617a4308870b068505b61188a39146e3a5c6dd817f056231b209ace9f04623bda098c66b16da276c55b830a820b4c8c0d140a1845e53fc86090cd206a02847004101973a010c5de80711c1e43f4821910f00a6078c2f483eb013d034604280d106b102de8c78e2d2306461c83380a18e1631b2039c6190c3501c65de8ea71d5a17bc5ce80431b7a2dbc72a802d07960d843e98eb303fa07bc7558e7b07d61bfc029816d125624bc465885700e1019e1a48932809b0d1c19d823a8013368c6d2852c800306a402680b70d3200040048a8d06b9013600089f1001306a412b80b70d320d7421c8009010a09f412c91d1278a146c29587910262274a004c0b70d32192c000c00900e6000408280b70d361a64374804d04ae09640428067059a1e1c3c0878503ea028409a86252c4a04042e7413588722bf40f684a52575040608084d90b7a09b480f812da01e0fac6f741019cee37c4814808d02125142050c78100e602dc34a86890d32095c21c81010259019e03380b708720474039810503ee126a033c00900e6000408280b70d2a1a6c374804d04ae096439487250e3a07d403381ed0c1a18a4afc8029243a02848098e6f1f9e29d480f40a1826a02847e69017145e37b209ace751ce639ac7338e630bce1cec32c83a5037a2422050c13502223f2ca2b900e801301cc00080b70dd2095c12c8e651f8a3f640dd80a11fd61ca4392871d1fc23f8c7f3860f0cb2062c7f485e70e7607d46f383ed021624243178009125e215c42a418b84b2000405087811fd502860008259016e028438f8fe10e363f8c03986890d32013404281f51bce0fb40808a530b7904060398625016e041434a843902022c3a050c81304ae01cc05b86950d121a6421c80a1025b0bd42e840a184b2013405b8699020a000403982571f8a3f9c6a48d47010a136414182811e0a3f74030838d031607b459681ce80e701cc00080b70d321ba412b825906ba0c0c0508fe31f7e39bc7e78269021a35b446340e1956e227a067cab5102101ce08280cf165a01ca067ca95020a02dc34a869b0d32013421c80850f02033c2d18b0703820e1c18a831316c628fc1a485731cb24f82067c00107960cdc08281390e9a02dc3c082f7114e258434c86cd016e1a64026825704b219bc19b8fc31fae3fac3de826918ce1542039c0b7087204743168001020a1a5434d86990dd2095c12c87910e521c74096820300e6020c067921d06ba0384306862f0bce17a4808412d8c5a000408280b70dd2095c12c820300e6033c31a83e313cd033e485889d019e3f047e990171ce609a464740cf819e3ef47db8a751cc1033e485889d1252)) (q (ReplayFast.packedGroup 6 0xbda280c591113513f627e81fd03de142401a85051c7e46d483e919d0a024632284cfab1f3e3e646f08a471ec1141601a82e9226a44f4829912f1c361406137809e89fb44647bc82e921ad13ae117824909d508de11b823521960bc47b5419d87d618440ce863289d7432c5de90b50be607ec700803903fa07bc8609035211e0fac308809f033a0abc318423789b20bc472e82371ca5136674e82371de913464829048863b167c45540d581aa08ca0cac311062e0c740ca42178cce085c5868b58899b30bc3518aa489430014a52449f893e40241718fee893f0bb416f9130893706fc0e180a2892b55642b9446b805219ea22cc4591d51116e8f2880b0cb62ada1f7c7a117490f862b88c0c843b070c10e849e86db2adc4044315a28a0ba47d742b1975220320d5c30f06b106761f5892b125e232c42b89e101561ec205fc5e90bce17948ce4067898e1cd200ec029035603fca9c855d062a162c2a2882f14c202141308067258e0a548fd85a30ee202fc2ac836d12061634158932d003a07cc17b819d2cb60f841a58d3f04410f868728ea321be10bc5988b4486db0a5423580951ae5067617b826111ce1e140fd8d1d1c0a067475142b1835609f604281c0833b43948718f19033a437a07fc08501fd06aea9c80670aba1d9418a417da1be38148718905207503b622d89d1048a092c6a340bf89d6019c4178757003a02fc5a194ed2a7215740764123824609f205fc7e308ee130c41781a7062a1ac4158801d0a8a533c6b187570e9a019c01481ab02fa066c5508469017e2b32158c2b1105e5302158c8d700ce1d5c00e80ed862a140c07641ab97122a445c28b8f17222504331417da41a177a07fc58f24ed03b65058768817f0ebc27388f111ee223447288e112c255f416588212631007650a87830872019c41787710a8a02142d180bf03fa18fc3238649156a0bf409187c301fe137c91382d507de007401183e10ed6506c07641238cce196c05140ff8a9620bc21c8a150c7e191c17e864903fa1e0c0338545010a1f0c370922728360c7c076d4bd014502fe3288a1480cf019c17b812301fe151404280bf2be22964aea8489029a585c0a08f7f00522c8a05fc0671406048c07f91dd15fe20bc3b88545010a4d7caf885f101da02fc0be8a590356020479783af126d019e21c8067094102fe01480be824700a407f819f024625e493689cc824703fc2a282072be229ea07fc0ff0246067e1a582f6824703fc014877102fa20bc2a291dd094206ac0798aff02464d7c2a580bd01da067c1cf8f40824703fc09189a281ff00a43b8817d105e15148ee84a103562bfc04280ff0562048c5ff82cb18163074ac5857f0929048e3cd81230f550ac607f80290ee205f4417854523ba12840d580f315fe02149af854b017a03b4797819fab1610e441840ff80521dc40be882f0a8a477425081ab01e62bfc04280ff26be152c05e80ed033e3cba07fc17d0942477402e82b100521dc4417854503562bfc0428be917d62f945f380ff075e437a158c17d067e00a48ee8aff105e1dc42a28085094201740d584cd09360ac40d790df06da2b32266c82f0a1112868ee882f0ee2162c2fd924308720d2224dcc69176a2edc5d98bb9092b03fc86f448d8a8a5242244c029148907760ee8029103e29da0eec7ef02661d5c0ee447f8cce1cb2238c5690ab21824b0087810fd108e611c84db08e24cb2239c4731a5234e41238d2288e711cc63e8d7688e709141288d8a88271c9ca1442398a3a144c0fd81fd082502a605482391a5208b46914239847208bc6bb44718ad615a42b385210ab213a44e985d50972238c0c680d313ed11a60148ad088cf041c52882af04d9116e22d89d088cb2aec60641818302301c0558a7687b70f6c4af435f9d2e0d7c762446388c608b476286f71d91118e74d86f71d2d0dce63b83db1d49029e1b980a71815116e691823f1a291166870824b1fc1115e33c917e88a708fc7354409836e0bda1f7c78f145a14b21edc245045a3a4a0c3c9db12f625f4553818686df276c20c836e876b47444be8af086e7029c0558a7a86d7198430286ac86bf08b4755421f93b62e8c62f821e86ab00644c08eb2868b1c9c0e04343903e2c1219dc0951861065e0cb8ab2866b27749f080a286471a6432688330e590c6e4138b36862b20bc99842f780520bdcabd8b7e85ef00a417b89fd17990bde1aa82f72be2282217cc839281e07aa17bc029158a0be417b430b8eda27d217cc02905f20d54a768bcb08fa120c18542f980520be45e594ed06a90be601482f917924b941aa42f986aa00a418a882105f10c5618d80290eae0c545e882b30b0a27cc47c80d90476268c3cb892d0c86256c5e98505070a19b218dc0290d661adc5e989f3063320bc5a14315883600a45e1875717a219cc38a8943128a239465e895108ba318c49680bb17a6532c5e2430b8d522f2217cc75717a10bde0d98bcc85eb20740f184dc85b3238c39e8af4858b306427c8c2280b3162c02c42a18ee6133214fc8190cf90a0e1c18a66817b03cc05e4281897e210a13ed42d0145065e2eb819684db00cc636425d88f24cfa12dc48325a10966138884084af1a0400040f58e9203d2126c03f2afd01ce0e18072814b0d5c052423d8e422052118cab104bd08ae9cc825a840f20a445f95d28247) (q (ReplayFast.packedGroup 6 0x22c40aa8b4a817f0f2c042817e8157208440e8526814f174c2e68abb0ebd020625884a90101018e87094af21cd00960128545254d009605f883905ee47742a2808500c6138c05581c112921984aee86ad283e50e43a7827d2be200941a380a715dd09f605f80850382477405586610d5a0bdc031894909c65774a0f874f0c060d1c64195f1014d02ae05f80850455018e05f91dd0872021413e894900c602ac30185e10cc208aa055c0bf010a08ac8ee827d017e20e417b8545010a198435686012872537c5a98347283e1184012851301562682289ce6905e2395a230d1dd16a60bdc04295f114b202ac577427d84fa02fe41c854508c2193428a80bf0c0a1cb403381fb010a09845ba814d177a118404284230206296205fc8390a8a193423085150f222ef417b91dd0872021461d886b161a0054289967908fe19844cb8a5916a602ac15a80be88ff11fc130451588c24774042898918e62e7430486ad002609843968223044a0a5493f92a08a2720e48ee8085098e07ec08f851304c22dd439845138c0a1ab43268c98843f180427e41718046276c10f8aa702e215ca27ec6610d4d071601481c489f700a44dd4355826a0d5227ad103048a3b7a276c8290fc913ae573835c89773a2c2898ef70e063bc2231ccad09b9117e0148b608893157c95143fd8fc249721edc813256d0dce00e89d281971a4c58340c981920014065405f8dd6439c128805e86c709146e5435f848e09446de432d90021b8a18bc3170e0e243a18bd1630e064382184d0e522da1bdc8ba42e985720452157c35f276e4f7a141c463045e1bdc12290a884a74cb42749238849f31dc1ed837284871c0438690e4846f010c5c94235844e1b944934033806606a20acc51d09be321a019c033010a0d745a3803306c200041ae81590872021440989d328e620b4014823515820c4411b81cb20f616ec118423786ba10e404289d306c251cc014823515820c441b18001184628f46128c110b6a1e543b6823703f608c211bc08513a6563483d92e1033908d64e9855500fa563483d81cb184628f46128c110b6a076e5808bfa839706cc6428ac3159e2e6c490418793162a820acc033010a20ec0ac94cb06b90566042803310761dc43c5818702b20d741b0921713a616ac21c80d9019a036c281828304a6072a0c3c085006620ec935835c82d302e41b38a3c806700a4413803306ae2d840c38205010a0cdc4098833028a13740b481db061249ec4b68c8503660ff20edc3cb058212ea0e5caf50405061e4138187005200cc0428c2506ae02e41e5881315a649042da419da5d22fea0c3c827030e1f5c019825f102600cc1ab81c70052051425d802907960cdc16081b305e64dfc56c41959caa3de42178f72830f1f5c019825f00660d5c1e58085005213ec0c384e3073205042988577157e2b24419882715b21e640da8489007a112492c8920830f00a409c818709f22b420c3c13900521ebc04281b30589051601480850ff904f609e8bb8817f3a8475882e91ca9027e0428337147a16d43578c2480bf1bac757403386b215ec3ec8033062206a447c8186806700cc2bd87d70fb20214419882709ba19dc2ea88f9005241ecac2803d0dc6071402f40338fae1f4c1e58033013e0d6405f8317048502fe1e5809f00661f5c3e98235046e0b9c7e3812f029a2a74276943a813f1f5c019823106b200cc3eb8d4f1aa21f1c3ec808515c20652019c57b01e605145de87d703f607bc05f8ead1d0e3b646e5826d00660abc04f40bf86b21f4c3eb8bbd028a15ec0fd811b08720f2c04281cb017e0c4418b84fd008e2b042ea40bf977a02fc27594ff033a383a0e5c35903de1f5c3e387d90fa602146ac8d5b208613ac63c8194828b1f4c3eb878b1dd6072c0a2810d221d072e43880470fae1e2c7758dab1b5a1f1c3ec87d30872021488784eb065a0c441da85d4828b3bac5de9199236a0f2c9ae8fab09ca0ba452c913d03f6443c08d84eb012a285a036c3830a2a000406680d30872074c01584e1024e0754473944303122014400836301b602ec0e3801d0d6203cc2d2809106ba4bdc01385750fbe509c0a68137057e0b5c28186e90c9a4ba439a820708ee14bc0008029028a093c28c892108d22b2c566806d0a99051601483cb066e051428c82f3114a22a4472929b039613d463483a115f23db20a2c02908d22b2c5698acf159a106ca7288e507425002036c1b9005200041e5824f0a3211a45618acb130a2b3c5668145135a076c1e7845f0aa601b404689588a3300a41e5817f828205fa127cf791ee639547b28657049d14561ac8801003a013401844d983662482127c5ef085e19fc91680b4846b26f426c8235049e432a233cab710210e960ac8d54862b047c0038766805f00bc03641bda78a17520bfc1b3183104d68138315026a3bdc0de82471df23b345ba88c900e2393c76a8bbd0a2a09d476f886b0bfe3bc40fd81ef1b9e05fc7454315849209141179179219a0f2c03891bf074a011cafe8314874b09245de919f10d617fc8db81fb03de3904233907e837b409c09a8ef70de219541238ecd00e22ef477d8edf0bda0e9428a886b0b9a17fc7a98ef11d7a183c0de873b121114561e580472bfa31aa289ce4f289a3bc2284c4a3003a51aa0fbc1c30fbe1b4c94687cb06ae228c0fb4505868e) (ReplayFast.packedGroup 6 0x3a8a1b0c0011c090d760008f2886b7000479c435980023cca1abc0011e0d0d460008e4a86670004199434d800242b219bc00121090c560008df88627000478c431180023b32187c00122d50c26000917285c3000483242c5800238a2158c00122fd0aae0008f3a854f000487542a1848a092401940ad800202b450c865d0cbe2e540548572853f0d7c707417d800200cc33b82790e0605f2094c00102521fe4761412984a204a213ed107048a3b8a0e7c00108e5027e0e7809e84f300047628249154509de0008abb15524a1a138c41d2b95098e3ab89d28457000411542578002095c4408f8884af095c7a882e11fdd095e1758f8080cb0f7c29680650c55078630889ed151207841c842438002357a11ec0011abe1a6a0edc7a306a106ae0148b66827f089c55b9216818b00042764033827e03140d58033032b00a40998172827f000406281ab032a45d401989550a8a00740148a7d03ba45e441a8a7b03b6573c4b68951027e29c411e94910dc508f600080330356031400e802914fa06540ed915122ea0a5413041db80520dc453541c181120154138968102f106ae00090e5038200040d590e5032a45d4763826101f2486c79a41c1822638920d5c0011d8e043c8b240a3800218940d280a2832b00040c28e2521ca044c0c686b103fa07bc8b6830920be09cc341826d24a2457444a804b0c1621ac15e418583f60632062c9d30067000401981c080db00740a94033800207bc82f800121ca00cc8ba806d000206ac79a803322ea51d4928889503f607f40008e2503563cd4872803322ea09dc07980c480db1bec184878b22f100ce000818d0066000403681db04023892036c00100da0982062c00121ca065415e406d800245b400090e503563cd40bc888510ce09c402a806d01e63b1c0448259018a11540c29151052a1b8c400801d130d076e035811b0357000487281ab047a076c3a9839522a1076e00081c103b607f4184423d800206ac13081c102323894872806d01e6261c8bc940f0b4e094c8ae823d22ea1bec11fc01d16bd08f60009179047a16ac8b6905f0e1609b20d5c001035645940ed82430f1645b20edc1ab102601b407988070b4e00741e241ab800243941d09178835300a45fa419d84e624ec15e800509aa22620c6c001038101b600081c1000201b4000818d0dd203cc0fe81ef22da417c136915d25d248ea0cac00122da09b45de915c83270c1c2ea418d800216ec0e041878002170a0b9c01d14f905660c280c881c30004070941882a702ac26e414586760482070c00108b208fc1228e6c817f3f8416f90d2810b147c0ac407180021e345ab406d83f63892019c1ef20bd00861318001810a06740108463005206a40ce83db07060d7401387af000209f41c28033034e4cc40a2808513a60244996907b00da01c451e82c505660e640ca4071833a2094036c021010a061a000c021028a00cc00086050bba00040a2803300da0ac45bb92c280db00041ac81450c0a168c21c803307020e0c189806d06b60ff4070406d8b46008412b8001175205145c9801500da489c0fe80430c0a10e45e78abd29620c540d583ba80db00cca7c82d5061e4b0a010c145087200cc03680010c0a01c40108193160d01c6153814500da00045c9807102e602fa036c0850baa10e4010815307060d74103851b117e069ca5f8a03028a02144e9806d031906ae019851f04f10636019818d08920d720a2c1450041064e21c81ab0ce105160ed8145032509f61ae803304f9076e0198085141e0d620cec19d035215ec0ed803302a600843b881a710120e14036811a84fb13acb02814c84bf4cac4f441f795e253820cec145006606720edc145006607ec0cec57d0327000412f417f91ce064c14a834c828b06740bf835703b606a401085a5028a4ccc47386e503ee02644cc41db82fe06a496d802082ff05fc1ae41cf931e1c2c4d5409f813e46ec8db86f12229063e01b818e833b0d640bfc31102a5056e8538d2b161a4fac2f0415380664adc0104145800200cc01092b7034e1dc4188933106ba199c47382950892089c1c3802305aa489c2c18982813f286c88d86eb0e06447a010c1a9017e1504010835d09f21d8c54e873d0af602fc2a0802106ba13e43b18a9d03524f1406c83888043051401981a9087202fc21983610002021434580210052274c6428b4720f6036c04f81cb09ba308c6088bbb17ba47340ed4145806606a421c80bf08660d8404293c90622274c000811b03f6097a010c0bf0a8206a4010836106ba00042bd803d028a1374619809f810a00a419b809f1aba32140d9829f158500864a985910a82136c2d28439006610cc27c876306b20e9446f879f1576008425581cf0c460a820a2c00102de136c2d284390066056c2c884bf077e19941bb40bf810a02fc0a2802915a6207c56c4145810a02fc231864d0052051434581a913a632140d9947326722f74608907b02ae1db4288819c828b319460c40bf810a02fc19b81a9005205341e58c8502a606cc60c8589184600cc1e581b30052021464289d317ba49040a280b917760d5c1558f7c82a700a40a940bf805202fc0a9cad1010a0cdc0d4802915a632144e983cb1242054c56b814515861abc26e864d28e64ce40b2c1cb20f505161e5833711f203640a282c106f222cc0b2896f031a))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c186c91a5612940a686630a3e075c17882b0800717ac91f8929125648cc43a814f00060e420adc5eb062223a4334887d05c2242c148923f0b0504f6184856f0bd60a9c37482310e5a0a4414b82e105f60aaa046c4390dd2056c046813d0c9a1cb436486c30cfa09841078291052e268c33c801906a60c4417081e5055504f6046815b087204f432681d5094a2b9209ec1fb029a47749968545011a056c06284390c9a074c0ea872d00ce2b9436486c3032a1dbc58e879103de075c0dd813d146a268c07e41bb84ce1ba4950830d13460b12046c15b0d320e2c21c811d011a1514326879118e607ec12a832f0376268a1c5d40f01190cbe0ad869b265a02342a282550872047434c8267018a1ba432681d30f2205340f78c7303760b14af88a3501fa0652162caaf071618342f985e709aa17a451941bb83764a82077d5f1032902360ad86990d2a095413380c508721ba419782c500320c444e985d50dda03cc09e80d908be0234a2882bd05561b342c1889501de0a6c17042c588720b12197c4390cf20b164d1813d0ba9056e17b802503f62ef42498b930c9a004c0ad82c5068e19e2162c3a917c6274c2ea94fb01b20dfc1978a8b0e25056e37485050cf21784162835315be056a249c0250903141433c835486d7178416283e9061d0d2625d91891e7a0794834430d841e06ea103c2ed05d63ed20cbd02b0ade0bbc7ad415b87520dac121413d86fe083c0cb817a818b20b406287712ba2529c35f882d256e280c0d388c108720314103801d0b460bdc1a4815b0cf213b400c8373029a175428f935f2c2e00a4331813d0b761a0c2cb8a9b0699056e21c80c5040e007458f89a2818b031400e80210052150428d882d02b60e1c9af94a7029a268c0bf851f00320d34341813c82b70c340628541105a1dc421c8e3127ea056c4b4430d803a00844168a030619031600e8021105a1dc421c89bf018a0c362ea830d07510e1e00e85d4818b1a6445f80c483b7047423f8b0c82b719340ed8c95070e1e949d586952bba056a216c78b0c9109f6263827d084f00a483d427d831a109c216872127d204a6094827d006506a6249849903510b1e163802917fa304c24089ca89eb0bdc16a866c89a343c470383eb21d90dbe010836f043f090c115818d0f9e087a227c44f0df10dbe0108b6f177a1cc45ce8043084e1cd42ca836f04ce1e0401881fd03de13d459082451c2a134488a4735804228643c083548e630ea413087cf0bb233ecaee46498c921e1431e8abb0c1d1c8621782510492175a38dc1351d65103e20791a70e0646b222dceb11d5a1edc1bb40a78f4e116a000c001014d0a26000828880c7000403140978002025a18bc001062d0a0e000828286ab00041aa405f8002017a23fc00108fd11c600084708153000405444578002115a1a9c00106a50abe00082ae8937000424d470f800244aa091c001024503b600080ec892b000424a44cd80021332382c001172910260008408868b00041a2418b8002062a18dc00106350cd60008334834700040d141bb800206ea068c00101a11bfe00093988df7000461546f9800231ba376c00116b51b860008b68849f000412744238002108a0bdc00102f51b76000899c865f000419746d980021d7a1cec00107391b560008aa28da7000454f46cf800228c2366c00113bd1a4600086908183000406046c1800220da00cc00100311aee0008c4a8d670004624426580020992357c0011169006e000801a8d5b000443f46a980021b02342c0010d090a0600082808cf3000433c4031800200c2214c00108510a1e0008286818f000406340fd800203f2345c00118891a0e0008a4c875300041d4468180024fb233fc001185119f60008b128cf70004a0f467180022baa336c0010da919ae0008a2284c3000413045db8002176a09dc001027509ae000826a8ccb000465341b7800206da331c0012c51196600091e08caf00044ea432b80020caa32ac0012a81194e0008d168c9f00045be45578002155a325c00128391926000936a8c8f00046304643800249fa31cc0011ead18d60008d988c670004693462f800239fa314c0011f75189e0008d288c4b000476246218002366a30fc00120b9186e00090008c2700048b4460f80021f9a306c001229d17ee00091548beb000475f45f38002415a2f7c0011d8117b60008f2e8bcf00048a545e1800245822efc0011c3d177600090a08baf000486f45d18002456a2e7c00120b1173600091588b9700046cb45c980021faa2e3c0010fc9170e00087e88b83000479845bd8002457a2dcc00122cd16de00090e68b63000471345ad800245ea2d5c00122dd16a60008ec88b0700048be458180023cda2bfc0011f2515f600091288af700046a5456f8002401a2b4c0011cd1158e0008ffc8abb00047fd45558002395a2a9c001224d15460008f708a9b0004892454b8002437229cc001229914be0008efe8a3f00047cb45198002448a28ac0011f19144e0008d0c8a2300046ca44ed8002367a198c001066113ae00090ce89ab000470e44a98002458a239c00121c5118e000917088c300048744459800240ea224c0011fb510ce00090e087fb000476143df800237021edc0011ffd0f2e0008e20878b00047c743bf80023c4a1d2c00120950e860008df286f300047ae43778002) (ReplayFast.packedGroup 6 0x296426b802914d605bc1cd8393073e065411f859f0b3a1fbc3b691f312da25bc4b88975091218dc4588947118a055c29a82ff11fe0afc1e6817b14e2087c07d9305010229cca7894fd0ce602ec53d94e12792163c34085210fe1020607d8081145653da10fc19905ed05ee0f484e901f60f3c2468a7282ab07a4098817114b2135c0148a6b07260e7c0ca823f29f6292447a848902aa29cc05d85350b3605ec53e876d06f653f44b78a7111fe13a41e780fa82f71e9c0c3817a83e700a4535839b073e07a40b9802903d2065411f86b523e625c44a3871708ee1d5c0eb8a7b29a229c20f4c489005252ea0b8c1e90c8205c424441e9832a00a44bc83bd005207a4538816f032a08fc29e858b0b4a29ec5818673033e00ca0f4c16f0b4a00a40f9837f0912007453e821f0f4229ec14486bb057e07a4535421f805207cc00e8a7d03ba05bc29e858b032a1c3c0bd93f30a02087a144c195047e14f42c5802914f6171412ec67504b907ce00e816909122c540148a7d032a08fc58b81f312f20ef453d858712e2251c144847703ad0a26014819512f20ef453d879503ba08fc38a866f1a0e29cc52e8a6a82e30bdca75802912f206540b883bd003a02ac53e924114d5098e2a180fa818b031411fc4dd003a201a0b8c5a7047d05b64aa849100523022095c029159903d60148c1680cb07ec115403ba3ba00ec2b585650ae20a045de822b00b2175201dcbbd05021a5c01d82630dfe0bdc409882d01ea1b3c0328b8317c5019601d881323ba0a0430186870d2e10e413186ff05ee20b407a86cf0f1a2c3439280ed0886194c38e844702da2acc1928065051204ac0b886c7150e080c1548c7925f50a2613180f527e21b3a01dcbbd00750a065de818c84c7194c0c680ed24a5081e2a3963a83b7136c11c923880e319e4370406784c61a640c681fb0d3209840c688330512171c3b182810caa10e410380f30ec2031400185570dd2193419181d303b6019c23f88890cfa188c03884710a5a4b041638bab042a190c578838c858f098407d88e708be0e24268839d06910a2634c91cc813b00ac0278215013909761a78032847b0974b3286eb11e5083620880fa83c700a45f44199a70a30dc273416989d203ea091c6e10e52025a048c4d90b69008e062801d100e007401182c70042078c0cc802901f602441c293c502d2048c5f684f517b9048e0918537286a245c4a386b10e2a273c337849b03162ca20b4c091070a0dcc9e280d90046078c15b88fb02460bdc95b82d502d2075410641698dae00743c081b7244e4d54342893e82470e140d3948e8123024400e829a8123008c0f181990f5e05a404889a3056600a42db81b3212d024600e802100460b1c0cc80fb02d214dca1a8917128e0acc0f183730f5e1ac438a866f0246268c2198091099105a60f1801d03321ebc13d82b30052008c60886b70b6e078c00e81990f5e09ec01081690479008e1b9947b06e6036c3b8854f03c600740cc802305f20a6c40382b300522d9c2a5829b0852228c40384750566145c294851d071e0a2214dc02918f5008e14d87710a9e078c0cc87af00522d9c01182e11002268c29c42e1803a00844d1830e80471dc42a781e303321ebc1b9801d0042036c17086e50026008c17b82d502921b3c172837285f31ebc014833f0f2609ea172c1fb02350b8636884a7058b098411582bd8c0a1a9214dc47725d60dca11ec54b10020a9a0f1c38327920dcc1c1935f01b2036c2ed94e90f4e191a051c29d014506660cc8029003a308c010801d251e02e401388270052306417b814d07320ce428f4199805206cc56b85a7004206cc94792db0356009c01480fb15922b0c56880c50aee2a8493282b3123a2314ab282f681f703ec0148c01003a08f207dc0fb0eae0a6a07dc29b00522b2c07d802903c60af40cc8bfc83c700a4565802917f203ec3ca81e319220bda15ec2f90535078e40c8021103a078c6714199860e00a40d78a6f010256240cc843117e90ac63f782f50cf103fe41a8002814f0e0441580ff0f061804053429b805208f663f8a64840f12cc41986990d524a2a0f4cc6302ae2bca0f0c4390275075e2c6929e83771c94393836a82b71e2c018411d87d61892063c5df085e0f7a046c043031901662af816f181900ee0c691dd0d3608f42828678804b147c1788456800702340c6808d02b600ec22480030cf200942a2864d05ee10e434c811d0f22031c4a684a509822bf40f48203098e0162063c14d14f2154417284ea8077000c0ad8679004a1514326808d05ee10e437481bb018e0b9401d818d0d3204743c881d7281e29e20ebc5530bd60e4443e890b157248fc1cb83a50afa0a6c28c40c783761934001815b0cf2009404680c7032a063462083c503ae15fc38f8515022215520ebc5eb247e24ac43a85bf0aa9031e0dd800302b619e401285450c9a023413382f708721ba407984c700ce0af431d8645188204743448899078a1e444f681e103ae259c1bc81f5018d06ee001815b0cf202342b495f1021a06520adc2f7068e19340dd808d02b506ee0468439040d000e326808d0872000c0dd820784621cb436486c30cfa14140f2c20f134506ee001808d0486056e34c89a3029f083c115413d840e065a001c64d011a0bdc21c86e90ade0a9c184813d04861a2434a815b069a)) (q (ReplayFast.packedGroup 6 0x56c0c641818006201a0adc58f00421f54121412981f606a424789d680bf056c0c685930b2a08840ad82a10252163c010835504fe09143e8808d03fe060411f811904c24cb40df86d5036a1c8402f81a116a608bc72c8422836b06d401942458442163c010815b06aa1f442c98071048a09440dad119036a56a486b82e305ed06d6122825122323de417782f6830302040da818082b7163c3ea828302b607ec143c02104850a0e3ea858f0042164c2ca932d0485056e3ea858f0042090c1108071048a1f54094858f00421654881815b08260ea20adc22100e209143ea81290b1e00842ca83a91c2a4454a1483eb01f613140ad41298442163c01081290faa0c3c122910c848f3a9c76c82470bdd0a062c789d28443088404082b50a0a0dda13fc58f000508862c780030b1e008411f82b704423acc2c7859513c61f5440b80328443088411f80290b1e00842c985950aea156c2988599122623740d9907b08d219dc21a843701f6106c21042218b1e17520cdc0291aba308c56b819b035e088404094ed05960a045df831911f203645f08527078e0bd4099827f14ba0a0c07d42819aba308c56b81af0102066c11094ed05960a0429382f5026609fc9728c0b17c20dd43b6932129fa03ec05d828389864f3a140cd5d003a308a13ec01d0041092e28280708427127c2fd855d05ce14620cbc213045504f67378e4502f23982033c24504963f7a012c021032e04f4012400380ce000c4198480800720cc00180210d32090c20c83a884e703cc119426d892e122c601424980522afa117caf103ee05fa0d0ca910342275a111c3e309f611e4049421f807652a20f3d11107d643fa085c10b0065067687c83eb220905f632880fa82eb20ec018415b820e020208ec2f705ba06da088c48709ed024e0148c1080e3067403880330492024c08880fb045e056c33c835502ea561c13e872b023a17ba0bac15b00e219e41aa8093006608fc33a8175154a0dbc0be883b07a601c401986750222008c0d0822082fb16542e4417580e200cc0ce823f0cee056c11781110992278c08d80db0781056e117809300e206741fd84c700661d5c2354111833a04940ce84c5047e067425684c5012601c40c68261006607f40f7810b02fa199c133822314160a1a049c28100e301c4115822f022252cc08880fb00e2024c157810903ce0fac10f4111823601c4117819d098a08ac30284b90986309c61a83e301260abc079823f05060d8408885d500c203640f6412381b2061c0c481ab049d024e11780930e4e067425c86ab024610e4216409381261d5c0ad4093845e1c9c038822b0c0a02a4382819d08721aac5098c051886176422284bd094e197492e803110761dec3c4948f0ea2046c0498189141a03c46728174845f04940ce421f87be08bc18a41e78bde08bc2ee41238b1e1f540184071833a079c0388097023e2f545de820280e301c40f3819d0246087c1398443087a12e407d826d143209e415694e30ba90ab63028661044a0a1e009886a84f3144c2e583eb0c4109b60ce80710246087c13984b903ce09b441d80230ba909b6222826c84e70674038812303ce1aaca1487d504db05cc6b08202843f12f441a86aa824701c40f38661033a03cc01885a7098612f407d88d30d5650a430186010486192c08487830e162d7a038c1e7033a087c13684c500e2131c07d8679048648ec091426d823e2dd4399421f83ce06743948097023e00ec5ea830c83cf0674092819d0bf2198439388d3097a056a0ddc135054d0676040819d0226079c040419d856a0d82038c4430e4e1ca425b91dd00e203ea085c21f0b6e1c0c2d5410986c206ec23940c782161ca40198723031a04240638081033a07ce08981e7820e0dda0cec08106c204341ef40c78dd203cc25f84c5247603ec0f9821903ce0d841ef85df018e00e40ce41e780a6079c239826d0bad079e139894f081504260858729031a00cc3918279021203ec12483eb03ce12fc13e923b0bdd09261b0824907bd079e0408729006609e41f581130502175a084c03304f2179437483e3098a020414081090c2218c4494892b24a22434465832303ce0ab414389e10bad0c8e1b085df07be1fcc2d8410987421164084862e82170494085430d935248ec10141178ca615ca088c47308b20cdc2db8fc906ed042e0408111022e10cc0858376822f045c08483fc82230d841e5811107bd0c2e0c6860102e10bfe1cd862e81c7038c04042f9831a54fc11542e58e5220ea158d48f1075046e08d82b085c315bc1cd8fea858f358414782b182060202144c6110fd9094e1e285d109ca118a0ddc3eb0bad048e0dd8122843f1bc43758472843316c42de83eb0b5507ce1d085cf07d6187a04bc411012e03ea0f4c4c501f5077639e8b3a832b0bb430a417b860e094a0b9c22b0ca603b44bb4171831a54cc115407b80f603ea0aac3d501f504c65cf82350432587a040c0810c8200a40988a7d03ba2dc2040c02903d202040aa82b102e5055601481e902aa29ac3b6817282ab00a45358081005207a40ca823f02aa122401481e902e6099c0ab81e9033617c40b8837f14b214d41b880810a22167401481e9032a08fc9e480bb09a653f41858a7112de05ec47f4155962a20fc0b94131803a07a2040c02903d205cc0aa8b1503e618b40f4813102e2) (q (ReplayFast.packedGroup 6 0xc360f4823e81df03bc11f42f582aa11ba079c0f32ce104960798b2a81d303cc07440eb81e603aa040c1250101048609080808437086c04041f983f2020203fc07f010107a60f48080845f08bc040407980f20202177c4bf01010ba625e808085bb129c04042d989660202167c4b101010b2e263808082330464040407d80fa020206ec0dd0101036606c808080ef01dc04040d381a6020206bc0d70101036e06d8080819b0334040413f838604fa056c023015902fe05f8432856b00a464241c180421b3a07cc0f9038109de21c8276855f070c1da42ad8656225a152c2410cad000601180008543008c27e429f80461332141c2f5004104060118100827704ec1de41d980460762140c2411e9d09fe0118c0484db008c5cc426980461a9a132c023145109460118ba6849f008c5d6424780461aaa122c0230db1029601180a48483008c351423987c60f0a119c3e3079103ee20a80fa844b103407d422187fe03ea10ec40101f5086e25c80fa83f312b407d407f80fe03ea0f8c3f901f507861fa80fa839f18f407d41cb880a03ea03cc07901f506ee29f80fa83730f6407d41a987ae03ea0d1c54701f506860148bd6830b00a45f3417380522b220b6c029159d05a60148bd882b700a456c414380522fca09ac029136504a634886c0823f01540dc8089107a216c057c029015d045e07d92030101043601086e31076160a081c0fb0986020207fc4c101f50396001819a813b1d5c0cd406980460c6a02fc4b501f500260418023037e012c30581db265a48eca1381fd03de1d8c27c86dd00d238cc3ce809d07ae18ac00488e7023500260f781fd0ec613e471981e1037e0ef429f800900be1b1a04ec023157603fa004c3e30046149429185a12916193cafc84cf1aae343c0048d7b1ace03cc13482cf23f101a6996804b0c16509c0fe876303c206fc1de84f9004e48ec04180230cb2095407285a50a4a148c2b085650b42068cafc8681099e04bc034833d01390396011804b0c16509c99687630cb207f40df86dd247614fc04180e507ea017c35e40ff94761722076c31700650396011853f037e1cdc9f981f8800f001c061c11f010102ce0f98360814f044c0868dc88107020c0fd802304c9026601481ca810759f41fc804500461a7ca1386170ec614fc902843900461a7c3468083063a295c255405f94ae56b2011c023030a040a02cc71b026a26040dd40238206008c010805903f6090a02cc0a700b21984112809916da040c02f87c5046e03b408b4023814e0164081805f0b3e008c3e28c0d03f603b2011c05f0046040c02c80a70cc2089495085430995029e11581fb0205016608181fb0f42068421c80230102017c11581730c96198407f80e10286016405380b311a6180c300806729be0f9c07d86e702521372059c05f02e610e402c80a701fe050c070802302d2020202cc0ff00be05cc07081430352030c0d0864b01da194c3d0822b00b2494c03383e701f6151c059840c8187008c06183a701ca056a0a1c0ff01c208ac02f81730436194c07687a100461a5c0a181a900b20dfc4d2849482874a5c0b640ff80be05cc0a1872901fe0a1a0a1c22b00be05cc01181f1039e133c0d4837f01ca050a0e7c7a100be08ac33081f111a6180441a860e82db05b407d416989ba12740b441a18402040a0cec04d00e1040e0d0818d045619840ce810311a617e402f81b502e5040e0d0822b004602040e781030d21073e0d0818d039e07c621e80ed0046538c3ab8232839f06840c6869d0456008c040805f02e6003404a869116ea08740ce82e909b906860d088350046274a0d4c023046506860d0819d00be06a4a1485c307de004c37d41a983421d5c0ce80230102017c010836f07a2183c04a83ee834306841d44103812a040a0cec757000506466fe83e707da37ea0a2d0b921660fa46ff4123882203ec0918145033a382a0a2c3e707da3822091c411024603ea033c14500ce114c75341458bde158c12085d68247441470683e921f502a6110807080471d5c0118261039e017c2ea85a50152048c2b989db15c22db2091c439013205bc0b5899b076d02a62ea802304c206a43d0899b007b07ec08d402383521d5c011803d097206442ea403d80461d5c0f881a90c0a017c01e84c50472234ca14879f0cbe1c142b985d5010605bc08d8189024600a45b5824e807b008c3ab81f10baa06a430284390b4a00f439488d32852132432f80db163100f6010805f089e25dc1d440238eae00840f881a90872017c0928121028a010c0418705075202a42ea87c501b603345608023031200f421241f18eae17540d486050872017c2d280d911f2048408d81f103fe010c59482d9007a1484294852b186a18ac23282a48353017c0768653031a08ac4bb8ae3035106d616382028353017c60687c5048606863ab80208323008c01e41438b4a4f240c883e10a42050a0b6c081090a124424e816d12fe27220adc3d523fa287c5e74129805209b202fc1a10b2a017c0ad8593265a06a40da8281025208be04180fa825316542c7805f07c604a40c041b588ee10440da41a98342164c2ca815b265a017c0ff81a9036b03ec03881b507d2088614f835f06c506d612382a104a243f20d4c15b03fe164c2ca932d00be11dc4b541a182b61f542ca858f00420ea4001942882b7) (ReplayFast.packedGroup 6 0x1ccc11f400d800602cc0068c5d010a033c3c5816681ab0bdc16a81b6819f000c0598085019e1e1406a804901be08e40be40df8006002412282f681ab08cc0be40cf810a1e140678003001a0a8c62e82a9010a080407480d5127a052206ac049060e037c06a89fa81d30024067800d174203a449e81bc81d304bc17b845f04250216067800d054608441548c5d000602cc004819702e6080c022805701fa1a6c30b820b037607c41178b0d010a2814074897f04e503f6067800d1742000c0048203016603f4041817080f7464487b86fd2309003607f80cf001a0dfc00180b30012065c022807b09b604941058439045606ec0f88211161a2812092c20101fb000c0b9869b048203f411f407b808a169400180b30012065c1158407046648940e1821102e602140e581f100f6111c21f824115e200ac0b5834c81ff000c05980ff001a01142038233244a05cc1178447026a09ca006c003001208ac149800c81ff000c0c940fd9346018a067c009000608ac14781f5001b003406140c7956e033a059c6030bfa05ca001c0f70012000c059805f01fe031c3ab80b281d705dc05c40b3904602ca06ec2c7045502ce00181f903d2088410e8009040602cc06e823108061e0404f40dd8006087400481f90442080c10d80b3059a07a406e811b00c208ac4fd82c7012a143c075954481bb181c0108013066a08ac0c6811b06160b1c201850f2a8a19843c089650f921f6c09f816f038a36cc2b940b3800608740048221040607a40fc821b05ee08ac0c6811b13ba0b1c301920712ca143c03081710f4205bc0f693710ba6187418d81b6804b07146c64011804205942138093147a06c4152400380060024115400383b6004400480b30006181c105801511a203f2001c011024a000c06e81db0012102418f832909fe0bdc01282e50319049600486af03b600240c6860302e213e411c40fd83820bda075c2af063e04da06ec0eb001203f402280dd068a06d4aa2818c81bb03f402280eb00220024357818d02360494a4a80dd2a8903ae004801301d606320edc04901fb03ac07bc009031903ae301823a80231d5c00480f7047e47744bf82cb03b6063434a87270416004400980450456080c07e828f01d5078602b80ea8157007405540f783b603da0bdc2ed05ed03de374800901ee0ba40bd82390b1614f4338417b8012180c0c640f7833602cc37481af01ee00cc339812a81ef0024063c60302e102ce35780098c16012c00480c702f602cc10591dd05d208fc0ed82bb06ee07cc07b83610626015c07941db833e066a059c17b018e002417b821d01fe040c11f819b06960aec059417b82f6031a0e7c1cf05b1018e12780630e1a1bf42d540c783f6031c0a4c8230101031e025860b040e07ec1b9800903360bdc0f781fd0f021df42ea81490696031a0a4c3730012012c41d8149134619941c182ae829300241b9883b034e1694025860b03b606fc4118149141a033406c8af1140a00ac93581e102d6082c1dd817e829308fc1b98823001220ec0cd804b047a042c01988010ce6476c0a4826b04362a3c14dc1b3025509ae025860b0416483c119423d84aa08f4135899305350dce004819b06df0bdc1b5c34b00610d8e1848703054d0d36296857313fe200c1a64009800200221afc383017105fe130817f119e11042c88081080e05ca1aad10f08e61edc88943538bb617520a2c1450419064601c81de828b06440a2434d8e8a1eb21a4c4d507d6179a014c02929390d1e014949e82cb00a40b2418f8052063a1a0c02907ed0cf60148340817b00a405e43378052224a197c02911850cae0148530841300a410443258052425a191c0292161077e01481de828f00a40a340b5805202d218ec02917b50c5e0148ac2862b00a456942d78052307a152c02918490a0601489c284ef00a45dc42658c0609a212bd0d3060a43ba127c06309521bdc2dc40fb834603ea122c78b0f1e3204012418b84ba066a080c1a30449000600080c1a5c6030427c82450ec20404411822f0629040612080230202062c11942458002090418b828081830004152814c80d320d414f400184ca00a4000876101821e743b18069048a0bdc18e8241049e09dc31f814d16c2095c1c48295013d09963c08000848b0004011860903a6091410d876306450916122829f106a208a053c0a72c85091601181d30002182412282d709f208ca122c00109e60532000c2410b8e20d417b8241048a1e7c13280b90872000418e882305de08fc0c687c303f6046c19c88e702150c8e1198781053d0c76120826085af017c41140c185ae093c2ca80c085af1e0416b431b863e191a16bc4390002099416b4319841e02e218bc55b0ada1722128c25101710c5610d808085b306a407d42878c0a0a8412a423d8e3e18142218009287d08ee221820a813f027c396823e843f1c948ee8286822b045404041e3825e4d520c2c2d9047d05ce377872f047d050e555821f0d3504ee112808301f504d6131805f0b65039601095cf01c902e609a80b9036605ca09ac31b003a050c0b98135062e0c6411d814102764b8c08182e9059e061411e81e28277066c05589a30b1104d618c801d063604d409d819b062a050a18dc319047e00740998142863306bc0b9431780522faa18ac307059e0ba40f184310309038e16e80e30185)))) (q (q (ReplayFast.packedGroup 6 0x2c342d7859f016600540208043004b01943c080d48027477400f801b0d1e000402f8017161a08fc15d843d0946004c00e85090049004e8ee823f00020aec2d784a300be16342cf80b30026010c0f08129045627fc9e480bd1e360074082401f8036000c034805f000200ec00b858d0036000c228841f0ace4774251859f00b2007c2d78b0d011a02ca01dc1ff0319007e11f801f00760d8c019401f847e0aec00e81c505b5005e00f801701e5019600d814e809f1bcc98d403d9ba63c741f58f208037006c01180590002092c282823705ee08ac12186610e5209a4136823f0cf60ae422482f112a605342a8401b831a07ec011819b003600040ce80a9009e477411f82b90079016601091dd00d9013e5a38272807b19d40838eac8037006c018c8230001006e00091dd0946007411f82b90046066c0e286e3069e16da000c0010062006c01e404581ba080a00dc01b05d210e402281350235011603e8148807b006c17782e902ea00c400d82e915c2268a01dc1e504c100c600d82ef05d2008416e80310dc6071441d810d0736447a018c01b05d200ec115818d006217540c38b808063006c17482ef006200ec115804f031a110c02c84450b4600f4aa28087008a069c59c40458af6172c0228626807b070c2d187a7042a00f202cc11b0406481c2ea80a302ed013e01d801b05ba0bbc0cd822b0386168c018834f067e02e40c687a7042a00f408d8203014605dc287403d803601dc03e804f005613841dd403b8062006c17782e905ba069c01d826103f6046c04a803d0a061b942ea83830c8d00f60d3823f0216027c15889a3063e0d4a01dc03d00360bbc1438443034e00c410d8119007615ac13c95d70666268a01dc01b0232110c0d385a300620ba410d83bb0baa19940c489a3035600ea022c5f7031d00ee1a4860c8063000402280310cfe006c16e82ef0336016494c803b031a08ac2fc878b01cd00ee000819b00b21ac4316801b05de08fc174802105ba086c23b82f700ca0984337871112962464a1b809306960f3c01d92d880cb00040cd805903fe011414b811a80b30114018867f0872006c00182ef05d20164552818d04c217fc10780650f160db2032c7af107613ba02cc7af00360ba402c82e506dd01663c585f90062011421c867f034e0db2022c01b05ba0bbc022866f047e18b4174802108ee086c120819b02e600c402c81b5286e245c4a38711038a168c19e86b71226254421c868f0bf2000c586863f0f86137c17e80c7156a1dfc1dd874b25660c8413b80b9136a0bda02cc19b00421c644a1894b11ca32f448c9437147a024c96b85870d6e096c29982a50b6e02ec4b1827a808b07f40c6403b8a922572018c0ff01fa063200dc1d7003601942ea401b8062006c0c9803b0182054c02c800900ce175201dc01b006204dc226803b0d1e075c02286e30dbe065c13840458062006c0eb8193008a03040a9823f026e0194082807a808b075c022803b003604dc1c680678062006c09b80650dc619ac06d827080cb00c400d81930182054c03c813700ca036cade4065847e071488f80e1235d0116060819b0062006c0eb8193027e07fc040403b889a006c060803102a601e4074822b0752236c056858d032500c603c8137019e00ec226803100e207ec0334031819e00ec22691dd004204dcaf3821f075207fc071401b8872006c0a180cf0076113434986870062032c38e84668063006c067803b089a0e1c09b838301022e04032401b870e168c21c81370036048404080d3019a01140158af101f613840b5926b02fe0be422380ad0011006e21c844d00f200c411580e90d4219840a28ab7026e006c009823500fa01ca00dd4a908721134018822b0cc201e407486a1156e05144058467024a0e1c2d1878d01be04742ed801b0d5a0b4c5788216823b52a421c844d006208ac330807901d21a8455b814510161e049598467070e04dc09881290756476c72c85030239051603c844d006208ac0748387026e0e0c3598120806308fc226838700f20a1c0b3812101b6075c0a280c1070e02040eb8665047e00c440089a303fe018a0b3c8db089a0a1c1c384390102010c07d95c70d8903ee02b80cd278a00aa039c43901f61a843478ab7055a1e9c9a0807302ce236c12a833082cf08ac3c5816680e71e9c21c80fb0d421a3c55b9341055a168c223843f001208ac03981678406100c45792cc80e7327c03983270efe4cea074c661050e09fc132806680e3030c19d807081c70cec06140cf8d3603ea018c0fb0d421a3c060819b087204dc115800929520db409f861901d207fc0e98b1b083a033c071803102ce268a09fc021047e067c09f4145828a1264241809282cf0b4c068407982ce068c0d88009026e08bc0be8203039e01e40f641b182fa06c20dac2b3147906c6117820c832f036c2ea4193800220ea0b9c61918e903a650585030c3201cc63a80e90899059e117824a828b0adc011819b069e10ca038c071024608b40a241499652175209fc2a706121c34187413783ae048409ac0d90ba904962ac8567089503fe0ff824a81fb17e410f82a1045503ee07b844c81d3002411840e1890612641598ca880b301640ec824280cf038403383e70c95037e2838a0d0185035e10a80b880f301e40dc80fa819f0f7406b846e8167141c0794085938a) (ReplayFast.packedGroup 6 0xbb40ca802910e6021c002800b249a003c77e805b07263c6c00a8d4d1e2d016e02080bd0386038413382891e22016c146802b1e3604bc1828f16802700dc05e80430386046404a910b05da06540148873000a002c926801280af1f3c071401380ae003c7ba8041005604bc869873b05a2037c12b4011a1f2046478e40078c5a11dc040809901f2004c00380bd0cc2010c03580830bae440c87f8ea71fbe043c2f5803701260d1c0e88f1d10f221ec03888b910c208a405a87af0726031400890ec8127175c1768781220101ae04c84770229019602184ae800f001c04c8013012603dc87e404b8112063a003c0130132024c23b813521fa2dd40c68ead0c16012c003810f000208ba009c099012611dc0098065026a2dd479182091d5901962f483e700ca004c04c80931d59004e1f385e90132020405e80651d5e02f404c80430bd20f9c0328e6506ee03e406084770c5a004c3d7813b0f9e3a9475882ed049a4d44439887900d6031c45c8865045201c41b383690192391a032c10f085600e403240c19d663fac01b810f085601961d8922b0169004e05e862d075a11dc1f3806700260c6406081550201004e03383e7075a11dc316807100ca03f4009806701f6007408840fd81f2026475982091e4d004e36d815501fa004a032c0710182019417a413b900205a40d1813a82d306a40aa80fa80232004033801101f6055407e40838106180c07241679246063a0b2c16505d60bb47be87cf1ef505967f587cf0da50136026819b0eae208a026c1af009a056c06780ef0b0a0bdc1a586cb1241013600e8822806b09f4026815a8047008c018c035033500460188010809f013c00840fb81f600420b1c1b5002103ce0798010815702ac008415d86c60042000c001041503a6008800101d1018e031801082a7062c008414f800208e2073c0e7002104ee000813a81db03b400840838002020a0a4c0010341038e008800101c50516000816481bb004400080dc8143000405040d5800203540084111802200040884143881e0042069c0110002034a051c0a3002104fe0ae8010826f0d0400840c18182004205ec001017a0042059c0010166004209ac859002104ce00089d6815300040548010814f029c008405d8002017204fc09f002102360468010826320fc008412b86fa004203cc079002101ce039801080db0044000806c80cf0044000806680bf000402f8010825350c40084125a3e6004208ec011000251ba021c0110002010a012c0250021044e37b8010821b1bcc008410b8e16004207cc709002103d6381801081df19cc00840e58002228400840d980022d4a067c001025503363838010818f11f400840c5891e004204cc70d0021024e380801081031bd4008406b892e004202cc2b30021013640e80108027004c00840358002004405e825c8023004401a80c7281e0332008c823002100d600e815b035e004606280ef0baa000400880ef13ae0a9401a80bb01b603640498a3d08360dd435c80e512e223ac22e81ad08ee08bc0404035802200d407782a4806b0004008859d0506033c4eb8281021611b407a80930836043402c85b511661db44b7897112e625d446c886f116223ac462809908ee0c3497883cf01f2046c035831502ae14ecb0683a31696212c0b1804d0592348401a811e81f30c3406780f5012611b408d83cf08ee16d43b681830b3a01ac18a81570a76583442583f301f20e6c3194099800216d407a809313ae0c540ab809904460f3c29d884b0c6a0e6c6c2410d8002033c07a809308da275c51e810d03361e5459e8098821b033c0c0410b819e1752008c00100220a6a04cc30d0219004608e810b0022026406c80f5830a048204cc1b302d9004600880db0b4e008404c40118002042c2d38121030a0c3407a81690eda0042085c113023a042c05d811b00d6048418685370b4e00844f4891511b20fc423d83f300b21ed42f485a7004202ec090830d13d2244c4a8818103361e5c19f8e192b861d34337842f04c2116c2fa828d05f60bfa08ec5a70ba9044e0d98104821b08bc061410b88f6169c010810b061a06cc2ea810501b23c7c1cd85c08217097c0d641078002281a082c3170686056a056c0ad018500c64008012800300c42c68001253d03fe89082a70f6e446a07ec263044903ee37483b881e71ba419640e581ca08fa074c6e92929039e37481c481c71ba418540e18606551206fc30305f10376374817081ab1ba416240d38dd20af205cc1f70171028e37480a281a32b8405c40cf826608fa066c1eb047d032e06880b8818f20e411f404d86060132060c6e918e902f6374824681671ba454740a5814a02e2056c3030d6502a63748336814f1ba4197409f8dd20a62046c6e9034901ee34080b880f31ba419240738dd20c8a038c30311cd01b6374925e80d34a3c05c40678dd2534a032c3031145017e374952c80b323d405c40438dd250a201dc303240d00963748402803f0c0c372401b82de02e200bc303044d005618f80b880271ba441d400180360004350818d00360754000c0011046004c02f801b0006005c0008015020e044c7538eb307d61e2c053401790260a7c02c4015802600540cd91dd047e000417b82bb06960d8200ac01b000601a2009d4dd003e004c00a84e126aa07ec012401580361a3c000805f002e)) (q (ReplayFast.packedGroup 6 0xd2c01980ef01b2537c05981b3019d0006002819b001619bc05e805f001a00040e381bf0086034c004865d0022004c09c804705ee0d2c623814d238a032ca6f85410f2e38dc2ba87c112c2229c17982c10121004e004922300ba0bdc234831d06961b2c16b801d001f06cc62b40018002003c006805f0026186c17b863905ce47142a94013801a003c000805f05ee18e417682e3238a3fca008c74f05ed000617b819b001a0004089805f00220d2c224401185da0bc417384eb238a1542000c00f001a019c0cd822b01ba178c30182f7017a004402680010696189430d85ab011a012c1ac4011802201340004011869618e404b861b03c60b9c2a9400d801a003e2fc81fd01b90036026800b001a118c1cd9112801b066c00080d50cb60bdc1a58461022616b2005c00b017a00143c087850c020474042800305ee066c02f95dd001a52e41b5400d81c6002c00287810f0a180408e800d00be5774b0084f1008e580c036400d827e3642005c0050f0a1e040cd82f700160d2c019400b86960572002c0ab00410006002839b0001001605e80110bd60004002804b0226042c00385a907fa0c4400185ef039a21cc928886502f218bc012809f08aa20042fa827502b1001600081130016003408c800507361602002c00d017a002c000801100fa01dc08c80030bd6042c02181c30026035c015812707360d4415585ed11d2063c02b8873000a0d6c926800f0a5e04bc00b835c802700041cd800b001a046400885eb017a0d4401b818f010e001400f826705220a241df400d8016046c05e800300020044089810b008618b404a801504060b1c01d8013001a0864721805728760bdc0a682eb05da3ec2006c061020607e40b1800d01e1004e0218203058e018403381ec8017000400885eb022602f4003862d0026030c00c88e9006e21ec42b800b02ce019471a400b8002044c06180070c5a002c0329194801700040088113017a030c00c88e910f221b42f5818f001600dc003862d0c06041c0a7804909c601940318fa505d6051a00cc0070c5a01947724013800200440218661000e070c0418077045e01f400980b700320e6c1fe4019824e000400885eb021602f402180070c5a23a40c78873000a49341cd830f00c6173402b80710c26003c28a812f0a9a005e1738d4c802717ac08580bd0cde17047268f451e7e23a40c7805710f221ec04380050016023c7a189eb10c200ac00782ed016a3c044db812f0eaa1cec7954011800e010c008800107360f6a008c6610022020c0008113017a010c08c8013201e3c34739819110be2a240bc81f51f81004e0098001072a005c000810b00860e6c170855d0ad218a414a80f308aa096200bc04300220464000839b06ad004e0088077039100460008113017a010c31680110026000c096811b002b0a7410140138002044c02180070c5a004a008c0010226010c003862d0022004e0618065202d0046000810b017a010c3168003020607e40088013004a00546e88deb1b72378c01c88fd03bd0056085862d142200547878e451e06005c5288f0a802f099c13780f31e110056638885110a6494442e81df0279004e089900f1bde3c34739803918e255540ef40118086080c02280a30a1e058c01d800d81d60512000c0bd0086001c31680011fc2000c7ef800d1bce0fac0fc811b04060114051850f007600647f3400d817a000402180071fc2000c7ef85e90232003403b807d002202f473280031fbe00e408c8f05011202bc42f8a890baa0b3c3ab801d00ce03ec7f3947503ea3ee2008c043017a070c20b81dd0a522bc406b809b042202c400e802101d201d47f5400d817a39940018fdf007204647828089015e217c466807f02060ecc01085d509c63fac39e814b00ae3d2c2728fe8800302f400080071d5200346de81191c8e000c753803f06ee070c03e81f51cf601541448267050a2404752801101ae02e41c68801073e3aca008c0b110023acc01087570155003605e8001000e3aa40018ea7008619841f5810303f25294010805300a239ec723828f0146025428780171d5e03ac0a28136800302f40218661000e18b401b8011002610cc0918e0b018600543018967000a039443c887b0f5e019445c8857001a442403780ad021a0004114804902c9004e05e8015010e18b405e80430bd600440018013006e19bc0038005011e022404585bf005221e443d8d811afa3c7470489eb10c2215c017806f016a14ec0af83e502c2080c4db80a303ce013c02b809322021d643aa87b30f721ce448340298112002c002862d017a010c2f580110006004c2df887910f627ac43080b500520fac01e83af0406028c708804f00ae384c176800f0eaa376c39d83931c06381c0978b4e805302f4021866103f252946e98203058e009428780171c22006607580e680270d8408485d70942063a008c0430026038c02b80110eae0062008c043017a004c07187af00ae19840418037000e00a4043800501120044020824d10f222e411480e104ce0a2402d8119073e3c9a02dcf1f051e40fa020c04305d60b7c02d806b1e3e3dd402080b680d704647938efd004201040a8405b80b6046478b812f1df9016e05f812f1ee900a605e80158bd6063a009c5eb017a012c0038013062604642194013800e02f43308083002200dc2f580131e4a) (q (ReplayFast.packedGroup 4 0xbdc4138021000e147c0a0800e800f000417b928d06720d7c2ea40039242000401a8005062a013400b800302da002403c8013000e0054005824900d2009c195800d122222b447280110a1a473c17b40098002013400b800302da001418a800b0492094400492db02b5005e0008005062a00d400582490032244465e801702b6007418b82511166248200ec035000a0c5400c8911002e056c65e81251241005e0008035000a0c5400c891d118a244c31b800b049201a496d8027062e0d942348059003e0bda001c1f90005002eabb804d004a002c00e815b006a05b400b892080170004026800a804b0b3c0014007820a001a00fc199000d00664f48006802f04ac003401580e6001a009c50b000d00469948006801b50340034003809a048406d800303364b8c2ea400b8b1e045a004c0070af2106c0944007819e00140d98132800b0274001c7af00030bdc005819b000a0004001878b01fe001c00e803100b20d2c01981fd01de02a411880cf014205249208318800f1e2c1b740038002054c005819b0002001c0068003002200240768355019a40740bd91b4800f0034000819b001600c40048003046203b400381430f6e05ec80a40118952255c8d3400d801a138c0a680010336002c17b834b00661a2c07a8252801b00040cd800b05ee) (ReplayFast.packedGroup 2 0x5000606bc001800700020084048924105ed001e00181b3000e0a92000c0030002008c0d980070042175415a809105022704068801b014e055c3b6837102c628f43fb813112de25c4458889116960c0415f80a500f6081414580bb05ee10ec16f82c3005a074c08f8e64800f00040018027029a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34907 : (runProg 6 (evenMask 217) (s34907,get4 s34907 0) p34907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h88 h92 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3246,Z7456,(R u1 Z3 1)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z4400,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1876,(R Z5164 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2553 113),Z6814,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3500,Z7564,(R u84 Z183 84)⟩,⟨Z1163,Z4776,Z1163,Z1163⟩,⟨Z2054,Z5476,Z2054,Z2054⟩,⟨Z2759,(R Z6951 u70 70),Z2759,Z2759⟩⟩,⟨⟨Z360,Z3721,(R Z7671 u88 88),Z360⟩,⟨(R Z1385 u28 28),(R Z4959 u76 76),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2213 43),Z5868,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2852,Z7047,Z2852,Z2852⟩⟩,⟨⟨Z696,Z4036,Z7798,Z696⟩,⟨Z1613,(R (R Z5061 u78 78) u91 91),Z1613,Z1613⟩,⟨(R u45 Z2335 45),(R Z6467 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7240,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z3279 32),Z7482,(R u65 Z27 65)⟩,⟨Z1090,Z4592,Z1090,Z1090⟩,⟨(R u109 Z1925 109),(R Z5183 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),Z6850,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,Z3555,Z7598,Z255⟩,⟨(R Z1195 u88 88),Z4869,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2076,(R Z5527 u91 91),Z2076,Z2076⟩,⟨Z2779,(R (R Z6971 u70 70) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3767,(R Z7687 u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1504,(R (R Z4983 u76 76) u90 90),Z1504,Z1504⟩,⟨(R u107 Z2234 107),(R (R Z6053 u70 70) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2872,(R Z7113 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4100 u76 76),Z7831,(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 (R u16 Z1645 16) 32),(R Z5095 u78 78),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6600,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3141 109),Z7277,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,(R Z7507 u88 88),(R u65 Z63 65)⟩,⟨Z1107,Z4720,Z1107,Z1107⟩,⟨Z1980,(R Z5253 u91 91),Z1980,Z1980⟩,⟨(R u84 Z2664 84),Z6880,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z310,Z3617,Z7623,Z310⟩,⟨Z1255,(R (R Z4906 u76 76) u78 78),Z1255,Z1255⟩,⟨Z2092,(R Z5645 u90 90),Z2092,Z2092⟩,⟨Z2816,(R Z7002 u70 70),Z2816,Z2816⟩⟩,⟨⟨Z475,Z3825,Z7725,Z475⟩,⟨Z1525,(R Z5006 u76 76),Z1525,Z1525⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6186 u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u113 Z2924 113),Z7157,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4170 u78 78),Z7852,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R Z5114 u78 78),Z1775,Z1775⟩,⟨(R u49 Z2495 49),(R Z6722 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3182,Z7408,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3378,Z7536,(R u65 Z126 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4750 u76 76),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2022,Z5423,Z2022,Z2022⟩,⟨(R u113 Z2714 113),(R Z6932 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z341,Z3675,(R Z7654 u88 88),Z341⟩,⟨Z1313,(R (R Z4925 u76 76) u91 91),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5810,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2836,(R Z7022 u70 70),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z576 16),Z3876,Z7781,(R u16 Z576 16)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R Z5038 u76 76),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2319 109),Z6406,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2983 124),Z7211,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4318 u90 90),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,(R (R Z5136 u78 78) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6760,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3204,(R Z7428 u88 88),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3258,Z7466,(R u1 Z11 1)⟩,⟨Z1063,Z4420,Z1063,Z1063⟩,⟨Z1880,(R Z5168 u78 78),Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R Z6822 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3517,(R Z7571 u88 88),(R u1 Z195 1)⟩,⟨Z1167,Z4805,Z1167,Z1167⟩,⟨Z2058,Z5494,Z2058,Z2058⟩,⟨Z2764,(R Z6957 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z365,Z3737,(R Z7675 u88 88),Z365⟩,⟨Z1487,(R Z4964 u76 76),Z1487,Z1487⟩,⟨(R u43 Z2218 43),(R Z5982 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2857,Z7074,Z2857,Z2857⟩⟩,⟨⟨Z764,(R Z4056 u76 76),Z7811,Z764⟩,⟨(R (R Z1620 u91 91) u96 96),(R Z5066 u78 78),(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨(R u45 Z2339 45),(R Z6476 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3095 124),Z7257,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3292,Z7487,(R u65 Z32 65)⟩,⟨Z1095,Z4636,Z1095,Z1095⟩,⟨Z1955,(R Z5189 u78 78),Z1955,Z1955⟩,⟨(R u113 Z2617 113),Z6855,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z262,Z3569,Z7602,Z262⟩,⟨(R Z1199 u88 88),Z4878,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2080,Z5567,Z2080,Z2080⟩,⟨Z2783,(R (R Z6976 u70 70) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z414 1),Z3793,Z7702,(R u1 Z414 1)⟩,⟨Z1510,(R (R Z4989 u76 76) u90 90),Z1510,Z1510⟩,⟨(R u107 Z2239 107),(R Z6066 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2880,Z7119,Z2880,Z2880⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R Z4116 u76 76),Z7836,(R u32 (R u16 Z791 16) 32)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5100 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u16 Z2455 16),Z6672,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u109 Z3150 109),Z7282,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R Z7511 u88 88),(R u65 Z70 65)⟩,⟨Z1111,(R Z4736 u76 76),Z1111,Z1111⟩,⟨Z1990,Z5263,Z1990,Z1990⟩,⟨(R u84 Z2670 84),(R Z6890 u70 70),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z324,Z3632,Z7627,Z324⟩,⟨Z1266,(R (R Z4910 u76 76) u78 78),Z1266,Z1266⟩,⟨Z2096,(R Z5707 u91 91),Z2096,Z2096⟩,⟨Z2820,(R Z7006 u70 70),Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z3830,Z7732,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u32 Z1531 32),(R Z5011 u76 76),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u45 Z2299 45),(R Z6304 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2937 113),Z7169,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4175 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1781,(R (R Z5119 u78 78) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R Z6726 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3189,Z7414,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z139,Z3412,Z7545,Z139⟩,⟨Z1149,(R (R Z4755 u78 78) u90 90),Z1149,Z1149⟩,⟨Z2038,(R Z5438 u90 90),Z2038,Z2038⟩,⟨(R u113 Z2725 113),(R Z6937 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z348,Z3683,(R Z7658 u88 88),Z348⟩,⟨Z1317,(R Z4930 u76 76),Z1317,Z1317⟩,⟨Z2177,Z5819,Z2177,Z2177⟩,⟨Z2840,(R Z7026 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u45 Z638 45),Z3880,Z7785,(R u45 Z638 45)⟩,⟨(R u32 Z1575 32),(R Z5043 u76 76),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2323 109),Z6422,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2997 u90 90),Z7221,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u84 Z969 84),Z4328,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1850,(R Z5141 u78 78),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6784,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3208,(R Z7432 u88 88),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,Z7472,(R u65 Z19 65)⟩,⟨Z1071,(R Z4512 u91 91),Z1071,Z1071⟩,⟨Z1886,(R Z5173 u78 78),Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R Z6826 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3540,(R Z7575 u88 88),(R u1 Z206 1)⟩,⟨Z1187,Z4821,Z1187,Z1187⟩,⟨Z2062,Z5504,Z2062,Z2062⟩,⟨Z2771,(R Z6962 u70 70),Z2771,Z2771⟩⟩,⟨⟨Z369,Z3758,(R Z7679 u88 88),Z369⟩,⟨Z1494,(R Z4968 u76 76),Z1494,Z1494⟩,⟨(R u43 Z2225 43),Z6006,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2861,(R Z7083 u88 88),Z2861,Z2861⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4070 u76 76) u90 90),Z7816,(R Z774 u80 80)⟩,⟨(R u32 Z1627 32),(R Z5071 u78 78),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u109 Z2360 109),(R Z6492 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3099 124),Z7261,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3298,Z7492,(R u1 Z38 1)⟩,⟨Z1099,Z4680,Z1099,Z1099⟩,⟨Z1964,Z5220,Z1964,Z1964⟩,⟨(R Z2651 u20 20),Z6869,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z269,Z3575,Z7612,Z269⟩,⟨(R u32 Z1209 32),Z4885,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z5579,Z2084,Z2084⟩,⟨Z2787,(R (R Z6980 u70 70) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z443 65),Z3800,Z7710,(R u65 Z443 65)⟩,⟨Z1516,(R (R Z4995 u76 76) u91 91),Z1516,Z1516⟩,⟨(R u43 Z2243 43),(R Z6074 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2890 u88 88),Z7139,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4144 u78 78) u91 91),Z7842,(R u16 Z795 16)⟩,⟨Z1754,(R Z5104 u78 78),Z1754,Z1754⟩,⟨Z2482,Z6697,Z2482,Z2482⟩,⟨Z3160,Z7290,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,Z7517,(R u1 Z89 1)⟩,⟨Z1115,(R Z4740 u76 76),Z1115,Z1115⟩,⟨(R Z1994 u70 70),Z5280,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6902 u70 70),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z330,Z3639,(R Z7636 u88 88),Z330⟩,⟨Z1279,(R (R Z4915 u76 76) u78 78),Z1279,Z1279⟩,⟨Z2100,Z5791,Z2100,Z2100⟩,⟨Z2827,(R Z7011 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3847,Z7772,(R (R Z510 u78 78) u90 90)⟩,⟨(R u32 Z1535 32),(R Z5028 u76 76),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u45 Z2309 45),Z6336,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2967 u60 60),Z7194,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z908,(R Z4188 u78 78),Z908,Z908⟩,⟨(R u43 Z1801 43),(R (R Z5125 u78 78) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2511 113),Z6733,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3196,Z7419,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3458,Z7554,(R Z165 u20 20)⟩,⟨Z1154,(R Z4760 u78 78),Z1154,Z1154⟩,⟨Z2046,(R Z5449 u91 91),Z2046,Z2046⟩,⟨Z2742,(R Z6942 u70 70),Z2742,Z2742⟩⟩,⟨⟨Z352,Z3707,(R Z7662 u88 88),Z352⟩,⟨Z1327,(R Z4935 u76 76),Z1327,Z1327⟩,⟨Z2200,Z5837,Z2200,Z2200⟩,⟨Z2844,(R Z7030 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u109 Z663 109),Z3884,Z7789,(R u109 Z663 109)⟩,⟨(R u32 Z1579 32),(R Z5049 u76 76),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2327 109),Z6438,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7229 u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u84 Z1018 84),Z4350,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1859,(R Z5146 u78 78),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z6792,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3232,Z7438,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u32 Z3268 32),Z7477,(R u65 Z23 65)⟩,⟨Z1078,Z4536,Z1078,Z1078⟩,⟨Z1890,(R Z5178 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2602 113),Z6833,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3547,Z7583,(R u65 Z237 65)⟩,⟨Z1191,(R Z4833 u90 90),Z1191,Z1191⟩,⟨Z2066,(R Z5515 u90 90),Z2066,Z2066⟩,⟨Z2775,(R Z6967 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z386,Z3762,(R Z7683 u88 88),Z386⟩,⟨Z1498,(R Z4975 u76 76),Z1498,Z1498⟩,⟨(R u107 Z2229 107),(R Z6046 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2866,(R Z7109 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z781 16),(R Z4080 u76 76),Z7823,(R u16 Z781 16)⟩,⟨(R u32 (R u16 Z1635 16) 32),(R (R Z5090 u78 78) u91 91),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6577,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3121 45),Z7268,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3307 124),(R Z7501 u88 88),(R u1 Z42 1)⟩,⟨Z1103,Z4704,Z1103,Z1103⟩,⟨Z1969,Z5234,Z1969,Z1969⟩,⟨(R u124 Z2659 124),Z6873,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z273,Z3602,Z7618,Z273⟩,⟨Z1217,Z4899,Z1217,Z1217⟩,⟨Z2088,Z5586,Z2088,Z2088⟩,⟨Z2807,(R Z6988 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z459,Z3816,Z7721,Z459⟩,⟨(R u32 Z1520 32),(R (R Z5001 u76 76) u91 91),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u43 Z2249 43),(R Z6086 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2895 49),Z7143,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4160 u78 78),Z7846,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,(R Z5109 u78 78),Z1769,Z1769⟩,⟨(R Z2486 u80 80),(R Z6716 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3177,(R Z7399 u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,Z7532,(R u65 Z116 65)⟩,⟨Z1139,(R Z4745 u76 76),Z1139,Z1139⟩,⟨Z2017,Z5293,Z2017,Z2017⟩,⟨(R u49 Z2694 49),(R Z6910 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z334,Z3654,(R Z7640 u88 88),Z334⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z4920 u76 76) u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5798,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2832,(R Z7018 u70 70),Z2832,Z2832⟩⟩,⟨⟨(R u107 Z551 107),Z3868,Z7776,(R u107 Z551 107)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z5034 u76 76),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2314 109),Z6386,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2972 u60 60),Z7200,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z934 u90 90),Z4232,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1819 107),(R (R Z5131 u78 78) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z6747,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3200,(R Z7423 u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z174,Z3493,Z7560,Z174⟩,⟨Z1159,(R Z4764 u78 78),Z1159,Z1159⟩,⟨Z2050,Z5462,Z2050,Z2050⟩,⟨Z2751,(R Z6946 u70 70),Z2751,Z2751⟩⟩,⟨⟨Z356,Z3713,(R Z7667 u88 88),Z356⟩,⟨Z1371,(R (R Z4954 u76 76) u91 91),Z1371,Z1371⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨Z2848,(R Z7035 u70 70),Z2848,Z2848⟩⟩,⟨⟨(R u16 Z682 16),(R Z3978 u78 78),Z7793,(R u16 Z682 16)⟩,⟨Z1585,(R Z5056 u76 76),Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R Z6460 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7234 u88 88),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4371 u90 90),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1867,(R Z5159 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2549 113),Z6809,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3237,Z7443,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3250,Z7457,(R u1 Z4 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4404,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1877,(R Z5165 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2554 113),(R Z6818 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3501,(R Z7567 u88 88),(R u84 Z186 84)⟩,⟨Z1164,Z4779,Z1164,Z1164⟩,⟨Z2055,Z5483,Z2055,Z2055⟩,⟨Z2760,(R Z6952 u70 70),Z2760,Z2760⟩⟩,⟨⟨(R u16 Z361 16),Z3722,(R Z7672 u88 88),(R u16 Z361 16)⟩,⟨Z1466,(R Z4960 u76 76),Z1466,Z1466⟩,⟨(R u43 Z2214 43),Z5871,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2853,Z7068,Z2853,Z2853⟩⟩,⟨⟨Z724,(R (R Z4050 u76 76) u78 78),Z7799,Z724⟩,⟨Z1614,(R Z5062 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2336 45),(R Z6468 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3092 124),Z7242,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z3280 32),Z7483,(R u65 Z28 65)⟩,⟨Z1091,Z4596,Z1091,Z1091⟩,⟨(R u109 Z1931 109),(R Z5185 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z6851,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,Z3557,Z7599,Z256⟩,⟨(R Z1196 u88 88),Z4871,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2077,Z5541,Z2077,Z2077⟩,⟨Z2780,(R (R Z6973 u70 70) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3769,Z7697,(R (R Z404 u80 80) u88 88)⟩,⟨Z1506,(R (R Z4984 u76 76) u90 90),Z1506,Z1506⟩,⟨(R u107 Z2235 107),(R (R Z6054 u70 70) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2874,(R Z7114 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z788 16),(R Z4102 u76 76),Z7833,(R u16 Z788 16)⟩,⟨(R u32 (R Z1647 u28 28) 32),(R Z5096 u78 78),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6610,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),Z7278,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,(R Z7508 u88 88),(R u65 Z64 65)⟩,⟨Z1108,Z4732,Z1108,Z1108⟩,⟨Z1981,(R Z5254 u91 91),Z1981,Z1981⟩,⟨(R u124 Z2665 124),Z6882,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z320,Z3618,Z7624,Z320⟩,⟨Z1257,(R (R Z4907 u76 76) u78 78),Z1257,Z1257⟩,⟨Z2093,(R Z5662 u91 91),Z2093,Z2093⟩,⟨Z2817,(R Z7003 u70 70),Z2817,Z2817⟩⟩,⟨⟨Z478,Z3826,Z7726,Z478⟩,⟨Z1526,(R Z5007 u76 76),Z1526,Z1526⟩,⟨(R u107 Z2273 107),Z6232,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2928 113),Z7161,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4171 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R (R (R Z5115 u78 78) u90 90) u91 91),Z1778,Z1778⟩,⟨(R u49 Z2499 49),(R Z6723 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3184,Z7410,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3380,Z7537,(R u65 Z127 65)⟩,⟨(R Z1146 u70 70),(R Z4751 u78 78),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2025,(R Z5432 u90 90),Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R Z6933 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z343,Z3677,(R Z7655 u88 88),Z343⟩,⟨Z1314,(R Z4926 u76 76),Z1314,Z1314⟩,⟨Z2155,Z5812,Z2155,Z2155⟩,⟨Z2837,(R Z7023 u70 70),Z2837,Z2837⟩⟩,⟨⟨(R Z589 u28 28),Z3877,Z7782,(R Z589 u28 28)⟩,⟨Z1572,(R Z5040 u76 76),Z1572,Z1572⟩,⟨(R u109 Z2320 109),Z6414,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z2984 124),Z7214,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4320 u90 90),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,(R (R Z5137 u78 78) u91 91),Z1837,Z1837⟩,⟨Z2522,Z6779,Z2522,Z2522⟩,⟨Z3205,(R Z7429 u88 88),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3260,Z7467,(R u1 Z12 1)⟩,⟨Z1064,(R Z4454 u90 90),Z1064,Z1064⟩,⟨Z1882,(R Z5170 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R Z6823 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3519,(R Z7572 u88 88),(R u1 Z199 1)⟩,⟨Z1172,Z4806,Z1172,Z1172⟩,⟨Z2059,Z5499,Z2059,Z2059⟩,⟨Z2768,(R Z6958 u70 70),Z2768,Z2768⟩⟩,⟨⟨Z366,Z3739,(R Z7676 u88 88),Z366⟩,⟨Z1488,(R Z4965 u76 76),Z1488,Z1488⟩,⟨(R u43 Z2222 43),(R Z5984 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2858,Z7075,Z2858,Z2858⟩⟩,⟨⟨Z767,(R Z4062 u76 76),Z7812,Z767⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5067 u78 78),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2356 109),(R Z6478 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7258,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3293,Z7488,(R u65 Z34 65)⟩,⟨Z1096,Z4644,Z1096,Z1096⟩,⟨Z1956,(R Z5192 u78 78),Z1956,Z1956⟩,⟨Z2626,Z6857,Z2626,Z2626⟩⟩,⟨⟨Z263,Z3570,Z7603,Z263⟩,⟨(R u32 Z1203 32),Z4879,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2081,Z5568,Z2081,Z2081⟩,⟨Z2784,(R (R Z6977 u70 70) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z434 65),Z3794,Z7703,(R u65 Z434 65)⟩,⟨Z1513,(R (R Z4990 u76 76) u90 90),Z1513,Z1513⟩,⟨(R u107 Z2240 107),(R Z6068 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2883,Z7122,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z792 16),(R Z4124 u78 78),Z7837,(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2456,Z6674,Z2456,Z2456⟩,⟨(R u109 Z3151 109),Z7283,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,Z7513,(R u65 Z71 65)⟩,⟨Z1112,(R Z4737 u76 76),Z1112,Z1112⟩,⟨(R Z1991 u70 70),Z5264,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u124 Z2671 124),(R Z6892 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z325,Z3633,Z7628,Z325⟩,⟨Z1267,(R (R Z4912 u76 76) u78 78),Z1267,Z1267⟩,⟨Z2097,Z5738,Z2097,Z2097⟩,⟨Z2821,(R Z7007 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3831,Z7769,(R (R Z507 u76 76) u78 78)⟩,⟨(R u32 Z1532 32),(R Z5024 u76 76),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u45 Z2300 45),Z6314,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2942,(R Z7190 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z905 u20 20),(R Z4176 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1782,(R (R Z5120 u78 78) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z6727 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3191,Z7416,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z141,Z3415,Z7547,Z141⟩,⟨Z1151,(R (R Z4756 u78 78) u91 91),Z1151,Z1151⟩,⟨Z2041,(R Z5439 u90 90),Z2041,Z2041⟩,⟨(R u113 Z2726 113),(R Z6939 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z349,Z3684,(R Z7659 u88 88),Z349⟩,⟨Z1324,(R Z4931 u76 76),Z1324,Z1324⟩,⟨Z2178,Z5828,Z2178,Z2178⟩,⟨Z2841,(R Z7027 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),Z3881,Z7786,(R u109 Z657 109)⟩,⟨(R u32 Z1576 32),(R Z5045 u76 76),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2324 109),Z6426,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3015 43),Z7223,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u84 Z972 84),Z4337,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1853,(R Z5142 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z6786,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,(R Z7433 u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,Z7474,(R u65 Z20 65)⟩,⟨Z1072,Z4520,Z1072,Z1072⟩,⟨Z1887,(R Z5174 u78 78),Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R Z6827 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3543,(R Z7576 u88 88),(R u65 Z231 65)⟩,⟨Z1188,Z4822,Z1188,Z1188⟩,⟨Z2063,Z5505,Z2063,Z2063⟩,⟨Z2772,(R Z6963 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z370 16),Z3759,(R Z7680 u88 88),(R u16 Z370 16)⟩,⟨Z1495,(R Z4971 u76 76),Z1495,Z1495⟩,⟨(R u107 Z2226 107),Z6008,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2862,Z7086,Z2862,Z2862⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4074 u76 76) u91 91),Z7817,(R Z775 u80 80)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5072 u78 78),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u109 Z2361 109),Z6532,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,Z7262,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3301 124),Z7496,(R u1 Z39 1)⟩,⟨Z1100,Z4694,Z1100,Z1100⟩,⟨Z1965,(R Z5222 u90 90),Z1965,Z1965⟩,⟨(R (R Z2652 u20 20) u60 60),Z6870,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z270,Z3591,Z7613,Z270⟩,⟨(R u32 Z1210 32),Z4894,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2085,Z5580,Z2085,Z2085⟩,⟨Z2795,(R (R Z6981 u70 70) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),Z3810,Z7713,(R u65 Z446 65)⟩,⟨Z1517,(R (R Z4997 u76 76) u91 91),Z1517,Z1517⟩,⟨(R u43 Z2244 43),(R Z6076 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2891 u88 88),Z7140,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z4146 u78 78),Z7843,(R u32 (R u16 Z796 16) 32)⟩,⟨Z1755,(R Z5106 u78 78),Z1755,Z1755⟩,⟨(R Z2483 u80 80),Z6706,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3165,Z7291,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,Z7518,(R u1 Z91 1)⟩,⟨Z1126,(R Z4742 u76 76),Z1126,Z1126⟩,⟨(R Z1995 u70 70),Z5281,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2681,(R Z6904 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z331,Z3641,(R Z7637 u88 88),Z331⟩,⟨Z1299,(R (R Z4916 u76 76) u78 78),Z1299,Z1299⟩,⟨Z2101,Z5792,Z2101,Z2101⟩,⟨Z2828,(R Z7012 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z3854,Z7773,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1538,(R Z5030 u76 76),Z1538,Z1538⟩,⟨(R u45 Z2311 45),Z6348,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2968 u60 60),Z7195,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u84 Z921 84),Z4200,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u43 Z1802 43),(R (R Z5126 u78 78) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2512 113),(R Z6736 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3197,Z7420,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3488,Z7555,(R Z166 u20 20)⟩,⟨Z1155,(R Z4761 u78 78),Z1155,Z1155⟩,⟨Z2047,(R Z5452 u91 91),Z2047,Z2047⟩,⟨Z2748,(R Z6943 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z353,Z3708,(R Z7663 u88 88),Z353⟩,⟨(R Z1328 u28 28),(R Z4936 u76 76),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2201,Z5843,Z2201,Z2201⟩,⟨Z2845,(R Z7031 u70 70),Z2845,Z2845⟩⟩,⟨⟨(R u109 Z664 109),Z3885,Z7790,(R u109 Z664 109)⟩,⟨(R u32 Z1580 32),(R Z5050 u76 76),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2328 109),Z6442,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7231 u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u84 Z1019 84),Z4352,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1862,(R Z5147 u78 78),Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z6797,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3234,Z7439,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3272,Z7478,(R u65 Z24 65)⟩,⟨Z1082,Z4540,Z1082,Z1082⟩,⟨(R u45 Z1892 45),(R Z5179 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),Z6835,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3550,Z7584,(R u65 Z239 65)⟩,⟨Z1192,(R Z4834 u90 90),Z1192,Z1192⟩,⟨Z2067,(R Z5517 u90 90),Z2067,Z2067⟩,⟨Z2776,(R Z6968 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3763,(R Z7684 u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1499,(R Z4977 u76 76),Z1499,Z1499⟩,⟨(R u107 Z2230 107),(R Z6048 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2867,(R Z7110 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4088 u76 76),Z7825,(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5091 u78 78),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6582,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3134 109),Z7270,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3314 u96 96),(R Z7503 u88 88),(R u1 Z43 1)⟩,⟨Z1104,Z4708,Z1104,Z1104⟩,⟨Z1970,(R (R Z5235 u90 90) u91 91),Z1970,Z1970⟩,⟨(R u84 Z2661 84),Z6876,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z300,Z3613,Z7620,Z300⟩,⟨(R u32 Z1221 32),Z4900,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2089,(R Z5603 u90 90),Z2089,Z2089⟩,⟨Z2809,(R Z6989 u70 70),Z2809,Z2809⟩⟩,⟨⟨Z471,Z3817,Z7722,Z471⟩,⟨(R u32 Z1521 32),(R Z5003 u76 76),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u43 Z2251 43),(R Z6098 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u49 Z2902 49),Z7144,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4164 u78 78),Z7847,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R Z5110 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R Z6718 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3179,Z7402,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,Z7533,(R u65 Z117 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4746 u76 76),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2018,Z5294,Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R Z6911 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z335,Z3671,(R Z7642 u88 88),Z335⟩,⟨(R Z1305 u90 90),(R Z4922 u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5803,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2833,(R Z7019 u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z556 107),Z3873,Z7777,(R u107 Z556 107)⟩,⟨(R (R Z1567 u90 90) u96 96),(R Z5035 u76 76),(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,⟨(R u109 Z2315 109),Z6388,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2973 124),Z7201,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z953,Z4240,Z953,Z953⟩,⟨(R u107 Z1827 107),(R (R Z5132 u78 78) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),(R Z6752 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3201,(R Z7425 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3495,Z7561,(R u84 Z177 84)⟩,⟨Z1160,(R Z4766 u78 78),Z1160,Z1160⟩,⟨Z2051,Z5463,Z2051,Z2051⟩,⟨Z2754,(R (R Z6947 u70 70) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z357,Z3715,(R Z7668 u88 88),Z357⟩,⟨(R Z1381 u28 28),(R Z4955 u76 76),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2205,Z5862,Z2205,Z2205⟩,⟨Z2849,(R Z7036 u70 70),Z2849,Z2849⟩⟩,⟨⟨(R u16 Z683 16),(R Z3980 u78 78),Z7794,(R u16 Z683 16)⟩,⟨Z1590,(R Z5058 u78 78),Z1590,Z1590⟩,⟨(R u45 Z2332 45),(R Z6464 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3083 124),(R Z7236 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z4376 u91 91),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1869,(R Z5160 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z6811,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3239,Z7453,Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3252,Z7459,(R u1 Z8 1)⟩,⟨Z1042,Z4408,Z1042,Z1042⟩,⟨Z1878,(R Z5166 u78 78),Z1878,Z1878⟩,⟨(R u113 Z2555 113),(R Z6820 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3505,(R Z7569 u88 88),(R Z189 u76 76)⟩,⟨Z1165,Z4780,Z1165,Z1165⟩,⟨Z2056,Z5484,Z2056,Z2056⟩,⟨Z2762,(R Z6954 u70 70),Z2762,Z2762⟩⟩,⟨⟨Z363,Z3733,(R Z7673 u88 88),Z363⟩,⟨Z1467,(R Z4961 u76 76),Z1467,Z1467⟩,⟨(R u43 Z2216 43),Z5903,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2855,(R Z7070 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4051 u76 76) u78 78),Z7807,(R u16 Z732 16)⟩,⟨Z1618,(R Z5064 u78 78),Z1618,Z1618⟩,⟨(R u45 Z2337 45),(R Z6469 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7246,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u32 Z3284 32),Z7484,(R u65 Z30 65)⟩,⟨Z1093,Z4608,Z1093,Z1093⟩,⟨Z1939,(R Z5186 u78 78),Z1939,Z1939⟩,⟨(R u113 Z2614 113),Z6852,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z257,Z3563,Z7600,Z257⟩,⟨(R Z1197 u88 88),Z4872,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2078,Z5552,Z2078,Z2078⟩,⟨Z2781,(R (R Z6974 u70 70) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3773,Z7699,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1507,(R (R Z4986 u76 76) u90 90),Z1507,Z1507⟩,⟨(R u107 Z2237 107),(R (R Z6056 u70 70) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2877,(R Z7116 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4104 u76 76),Z7834,(R u32 (R u16 Z789 16) 32)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5097 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6612,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3145 109),Z7280,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3322,(R Z7509 u88 88),(R u65 Z65 65)⟩,⟨Z1109,(R (R Z4733 u76 76) u78 78),Z1109,Z1109⟩,⟨Z1983,(R Z5257 u91 91),Z1983,Z1983⟩,⟨(R u84 Z2667 84),(R Z6886 u70 70),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z321,Z3619,Z7625,Z321⟩,⟨Z1258,(R (R (R Z4908 u76 76) u78 78) u90 90),Z1258,Z1258⟩,⟨Z2094,(R Z5700 u91 91),Z2094,Z2094⟩,⟨Z2818,(R Z7004 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z479,Z3827,Z7729,Z479⟩,⟨Z1529,(R Z5008 u76 76),Z1529,Z1529⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6298,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u113 Z2930 113),Z7162,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4172 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R (R Z5116 u78 78) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2500 49),(R Z6724 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3186,(R Z7411 u88 88),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3382,Z7538,(R u65 Z128 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4753 u78 78),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2028,(R Z5435 u90 90),Z2028,Z2028⟩,⟨(R u113 Z2719 113),(R (R Z6934 u70 70) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z346,Z3680,(R Z7656 u88 88),Z346⟩,⟨Z1315,(R Z4928 u76 76),Z1315,Z1315⟩,⟨Z2175,Z5816,Z2175,Z2175⟩,⟨Z2838,(R Z7024 u70 70),Z2838,Z2838⟩⟩,⟨⟨Z618,Z3878,Z7783,Z618⟩,⟨(R u32 Z1573 32),(R Z5041 u76 76),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u109 Z2321 109),Z6416,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z2986 124),(R Z7215 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z962,(R Z4322 u91 91),Z962,Z962⟩,⟨Z1847,(R Z5139 u78 78),Z1847,Z1847⟩,⟨(R u49 Z2523 49),Z6780,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3206,(R Z7430 u88 88),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3261,Z7468,(R u1 Z14 1)⟩,⟨Z1065,(R Z4455 u90 90),Z1065,Z1065⟩,⟨Z1884,(R Z5171 u78 78),Z1884,Z1884⟩,⟨Z2575,(R Z6824 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z3521,(R Z7573 u88 88),(R u1 Z200 1)⟩,⟨Z1185,Z4808,Z1185,Z1185⟩,⟨Z2060,Z5501,Z2060,Z2060⟩,⟨Z2769,(R (R Z6959 u70 70) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z367 16),Z3741,(R Z7677 u88 88),(R u16 Z367 16)⟩,⟨Z1489,(R (R Z4966 u76 76) u90 90),Z1489,Z1489⟩,⟨(R u43 Z2223 43),Z5994,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2859,Z7079,Z2859,Z2859⟩⟩,⟨⟨(R Z772 u80 80),(R Z4064 u76 76),Z7813,(R Z772 u80 80)⟩,⟨(R (R Z1623 u91 91) u96 96),(R Z5068 u78 78),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u109 Z2357 109),(R Z6482 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7259,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3295 124),(R Z7489 u88 88),Z35⟩,⟨Z1097,Z4648,Z1097,Z1097⟩,⟨Z1959,Z5217,Z1959,Z1959⟩,⟨Z2628,Z6859,Z2628,Z2628⟩⟩,⟨⟨Z267,Z3572,Z7604,Z267⟩,⟨Z1204,Z4881,Z1204,Z1204⟩,⟨Z2082,Z5570,Z2082,Z2082⟩,⟨Z2785,(R (R Z6978 u70 70) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z437 65),Z3795,Z7704,(R u65 Z437 65)⟩,⟨Z1514,(R (R Z4991 u76 76) u91 91),Z1514,Z1514⟩,⟨(R u107 Z2241 107),(R Z6070 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2888 u88 88),Z7137,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R Z4136 u78 78),Z7838,(R u32 (R u16 Z793 16) 32)⟩,⟨Z1731,(R (R Z5102 u78 78) u90 90),Z1731,Z1731⟩,⟨Z2475,Z6676,Z2475,Z2475⟩,⟨Z3153,Z7286,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3328,Z7515,(R Z87 u70 70)⟩,⟨Z1113,(R (R Z4738 u76 76) u90 90),Z1113,Z1113⟩,⟨(R Z1992 u70 70),Z5267,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z6895 u70 70),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z328,Z3635,Z7629,Z328⟩,⟨Z1275,(R (R Z4913 u76 76) u78 78),Z1275,Z1275⟩,⟨Z2098,Z5745,Z2098,Z2098⟩,⟨Z2822,(R Z7008 u70 70),Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z3835,Z7770,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u32 Z1533 32),(R Z5025 u76 76),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u45 Z2306 45),Z6316,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2946,Z7191,Z2946,Z2946⟩⟩,⟨⟨(R Z906 u20 20),(R Z4182 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1784,(R (R Z5122 u78 78) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2508 113),(R Z6729 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3193,Z7417,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3417,Z7550,(R Z162 u20 20)⟩,⟨Z1152,(R Z4757 u78 78),Z1152,Z1152⟩,⟨Z2043,(R Z5441 u90 90),Z2043,Z2043⟩,⟨Z2731,(R Z6940 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z350,Z3686,(R Z7660 u88 88),Z350⟩,⟨Z1325,(R Z4932 u76 76),Z1325,Z1325⟩,⟨Z2196,Z5830,Z2196,Z2196⟩,⟨Z2842,(R Z7028 u70 70),Z2842,Z2842⟩⟩,⟨⟨(R u109 Z659 109),Z3882,Z7787,(R u109 Z659 109)⟩,⟨(R u32 Z1577 32),(R Z5046 u76 76),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 Z2325 109),Z6430,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3018 43),Z7226,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z988 u91 91),Z4338,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1856,(R Z5143 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2527 49),Z6787,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3210,Z7435,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3266,Z7475,(R u65 Z21 65)⟩,⟨Z1076,Z4524,Z1076,Z1076⟩,⟨Z1888,(R Z5176 u78 78),Z1888,Z1888⟩,⟨(R u49 Z2590 49),(R Z6828 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3545,(R Z7577 u88 88),(R u65 Z232 65)⟩,⟨Z1189,Z4824,Z1189,Z1189⟩,⟨Z2064,Z5508,Z2064,Z2064⟩,⟨Z2773,(R Z6964 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z371 16),Z3760,(R Z7681 u88 88),(R u16 Z371 16)⟩,⟨Z1496,(R Z4972 u76 76),Z1496,Z1496⟩,⟨(R u107 Z2227 107),(R Z6042 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2864,Z7098,Z2864,Z2864⟩⟩,⟨⟨Z776,(R (R Z4076 u76 76) u91 91),Z7820,Z776⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5088 u78 78),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u109 Z2363 109),Z6569,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3108 45),Z7263,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3302 124),Z7497,(R u1 Z40 1)⟩,⟨Z1101,Z4696,Z1101,Z1101⟩,⟨Z1966,(R Z5223 u91 91),Z1966,Z1966⟩,⟨(R (R Z2653 u20 20) u60 60),Z6871,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z271,Z3593,Z7614,Z271⟩,⟨(R u32 Z1215 32),Z4896,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2086,Z5582,Z2086,Z2086⟩,⟨Z2796,(R Z6983 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z449 65),Z3811,Z7714,(R u65 Z449 65)⟩,⟨Z1518,(R (R Z4998 u76 76) u91 91),Z1518,Z1518⟩,⟨(R u43 Z2246 43),(R Z6082 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2892 u88 88),Z7141,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R Z4148 u78 78),Z7844,(R u32 (R u16 Z797 16) 32)⟩,⟨Z1756,(R Z5107 u78 78),Z1756,Z1756⟩,⟨(R Z2484 u80 80),Z6708,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3169,Z7292,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,Z7519,(R u1 Z100 1)⟩,⟨Z1128,(R Z4743 u76 76),Z1128,Z1128⟩,⟨Z1996,Z5287,Z1996,Z1996⟩,⟨(R u49 Z2682 49),(R (R Z6905 u70 70) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,Z3652,(R Z7638 u88 88),Z332⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z4917 u76 76) u78 78),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2102,Z5795,Z2102,Z2102⟩,⟨Z2830,(R Z7015 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z512,Z3861,Z7774,Z512⟩,⟨Z1544,(R Z5031 u76 76),Z1544,Z1544⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2970 u60 60),Z7196,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4212,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1815 107),(R (R Z5127 u78 78) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z6739,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3198,Z7421,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3489,Z7558,(R Z167 u20 20)⟩,⟨Z1156,(R Z4762 u78 78),Z1156,Z1156⟩,⟨Z2048,Z5459,Z2048,Z2048⟩,⟨Z2749,(R Z6944 u70 70),Z2749,Z2749⟩⟩,⟨⟨Z354,Z3710,(R Z7664 u88 88),Z354⟩,⟨(R Z1330 u28 28),(R Z4952 u76 76),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2202,Z5852,Z2202,Z2202⟩,⟨Z2846,(R Z7032 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R Z665 u78 78),Z3886,Z7791,(R Z665 u78 78)⟩,⟨(R u32 Z1581 32),(R Z5052 u76 76),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2329,Z6446,Z2329,Z2329⟩,⟨(R u107 Z3037 107),(R Z7232 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z4362,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1864,(R Z5157 u78 78),Z1864,Z1864⟩,⟨(R u49 Z2531 49),Z6800,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3235,Z7440,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z3273 32),Z7479,(R u65 Z25 65)⟩,⟨Z1083,Z4548,Z1083,Z1083⟩,⟨(R u109 Z1918 109),(R Z5181 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z6848,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3551,Z7587,(R Z244 u70 70)⟩,⟨Z1193,(R Z4836 u90 90),Z1193,Z1193⟩,⟨Z2068,(R Z5519 u90 90),Z2068,Z2068⟩,⟨Z2777,(R Z6969 u70 70),Z2777,Z2777⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3764,(R Z7685 u88 88),(R (R Z401 u70 70) u80 80)⟩,⟨Z1500,(R Z4978 u76 76),Z1500,Z1500⟩,⟨(R u107 Z2232 107),(R Z6050 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2868,(R Z7111 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z784 16),(R Z4092 u76 76),Z7828,(R u16 Z784 16)⟩,⟨(R u32 Z1640 32),(R Z5093 u78 78),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6586,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3137 109),Z7271,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,(R Z7505 u88 88),(R u1 Z44 1)⟩,⟨Z1105,Z4714,Z1105,Z1105⟩,⟨Z1972,(R Z5243 u90 90),Z1972,Z1972⟩,⟨(R u124 Z2662 124),Z6877,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z308,Z3614,Z7621,Z308⟩,⟨(R Z1224 u20 20),Z4903,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2090,(R Z5604 u90 90),Z2090,Z2090⟩,⟨Z2810,(R Z6991 u70 70),Z2810,Z2810⟩⟩,⟨⟨Z472,Z3820,Z7723,Z472⟩,⟨(R u32 Z1522 32),(R Z5004 u76 76),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u107 Z2269 107),Z6118,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2916,Z7151,Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4166 u78 78),Z7850,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,(R Z5111 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2491 49),(R (R Z6719 u70 70) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3180,Z7405,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3373,Z7534,(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),(R Z4747 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2020,Z5305,Z2020,Z2020⟩,⟨(R u113 Z2712 113),(R Z6913 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z336,Z3672,(R Z7652 u88 88),Z336⟩,⟨(R Z1306 u91 91),(R Z4923 u76 76),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5807,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,(R Z7020 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3874,Z7778,(R (R Z559 u76 76) u91 91)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R Z5036 u76 76),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2316 109),(R Z6402 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2975 124),Z7206,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4248,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u107 Z1828 107),(R (R Z5133 u78 78) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z6755,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3202,(R Z7426 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3496,Z7562,(R u84 Z179 84)⟩,⟨Z1161,(R Z4767 u78 78),Z1161,Z1161⟩,⟨Z2052,Z5473,Z2052,Z2052⟩,⟨Z2756,(R Z6948 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u16 Z358 16),Z3716,(R Z7669 u88 88),(R u16 Z358 16)⟩,⟨(R Z1382 u28 28),(R Z4957 u76 76),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2206,Z5864,Z2206,Z2206⟩,⟨Z2850,(R Z7041 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z685 16),Z3984,Z7795,(R u16 Z685 16)⟩,⟨Z1591,(R Z5059 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2333 45),(R Z6465 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7237 u88 88),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),Z4388,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1870,(R Z5161 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2551 113),Z6812,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3241,Z7454,Z3241,Z3241⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3255,Z7460,(R u1 Z9 1)⟩,⟨Z1046,Z4416,Z1046,Z1046⟩,⟨Z1879,(R Z5167 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R Z6821 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3506,(R Z7570 u88 88),Z194⟩,⟨Z1166,(R Z4800 u90 90),Z1166,Z1166⟩,⟨Z2057,Z5489,Z2057,Z2057⟩,⟨Z2763,(R Z6955 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z364 16),Z3735,(R Z7674 u88 88),(R u16 Z364 16)⟩,⟨Z1471,(R Z4962 u76 76),Z1471,Z1471⟩,⟨(R u43 Z2217 43),Z5978,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2856,Z7073,Z2856,Z2856⟩⟩,⟨⟨Z761,(R (R Z4052 u76 76) u78 78),Z7808,Z761⟩,⟨(R (R Z1619 u91 91) u96 96),(R Z5065 u78 78),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨(R u45 Z2338 45),(R Z6474 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7247,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3291 124),Z7485,(R u65 Z31 65)⟩,⟨Z1094,Z4624,Z1094,Z1094⟩,⟨Z1943,(R Z5188 u78 78),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6853,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z261,Z3566,Z7601,Z261⟩,⟨(R Z1198 u88 88),Z4876,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2079,Z5555,Z2079,Z2079⟩,⟨Z2782,(R (R Z6975 u70 70) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z406,Z3774,Z7700,Z406⟩,⟨Z1509,(R (R Z4987 u76 76) u90 90),Z1509,Z1509⟩,⟨(R u107 Z2238 107),(R Z6065 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2878,(R Z7117 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z790 16),(R Z4108 u76 76),Z7835,(R u16 Z790 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5098 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z6652,Z2435,Z2435⟩,⟨(R u109 Z3147 109),Z7281,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R Z7510 u88 88),(R u65 Z69 65)⟩,⟨Z1110,(R Z4734 u76 76),Z1110,Z1110⟩,⟨Z1986,Z5262,Z1986,Z1986⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6889 u70 70) u88 88),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z323,Z3620,Z7626,Z323⟩,⟨Z1261,(R (R (R Z4909 u76 76) u78 78) u91 91),Z1261,Z1261⟩,⟨Z2095,(R Z5701 u91 91),Z2095,Z2095⟩,⟨Z2819,(R Z7005 u70 70),Z2819,Z2819⟩⟩,⟨⟨Z484,Z3829,Z7731,Z484⟩,⟨(R u32 Z1530 32),(R Z5010 u76 76),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6302 u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u113 Z2934 113),Z7166,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,(R Z4173 u78 78),Z883,Z883⟩,⟨Z1780,(R (R Z5118 u78 78) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2505 49),(R Z6725 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3188,Z7412,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3388,Z7542,(R u65 Z130 65)⟩,⟨Z1148,(R Z4754 u78 78),Z1148,Z1148⟩,⟨Z2032,(R Z5437 u90 90),Z2032,Z2032⟩,⟨(R u113 Z2720 113),(R Z6935 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z347,Z3682,(R Z7657 u88 88),Z347⟩,⟨Z1316,(R Z4929 u76 76),Z1316,Z1316⟩,⟨Z2176,Z5818,Z2176,Z2176⟩,⟨Z2839,(R Z7025 u70 70),Z2839,Z2839⟩⟩,⟨⟨(R u45 Z628 45),Z3879,Z7784,(R u45 Z628 45)⟩,⟨(R u32 Z1574 32),(R Z5042 u76 76),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u109 Z2322 109),Z6420,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2989,Z7218,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z968 84),Z4326,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1849,(R Z5140 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2524 49),(R Z6781 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3207,(R Z7431 u88 88),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3262,Z7471,(R u1 Z18 1)⟩,⟨Z1070,(R Z4484 u91 91),Z1070,Z1070⟩,⟨Z1885,(R Z5172 u78 78),Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R Z6825 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3525,(R Z7574 u88 88),(R u1 Z201 1)⟩,⟨Z1186,(R Z4813 u90 90),Z1186,Z1186⟩,⟨Z2061,Z5502,Z2061,Z2061⟩,⟨Z2770,(R Z6960 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z368 16),Z3756,(R Z7678 u88 88),(R u16 Z368 16)⟩,⟨Z1493,(R (R Z4967 u76 76) u91 91),Z1493,Z1493⟩,⟨(R u43 Z2224 43),Z6000,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2860,Z7081,Z2860,Z2860⟩⟩,⟨⟨(R Z773 u80 80),(R Z4068 u76 76),Z7814,(R Z773 u80 80)⟩,⟨(R Z1624 u91 91),(R Z5069 u78 78),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u109 Z2358 109),(R Z6490 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7260,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3296 124),Z7490,(R u1 Z36 1)⟩,⟨Z1098,Z4676,Z1098,Z1098⟩,⟨Z1962,Z5218,Z1962,Z1962⟩,⟨(R (R Z2650 u20 20) u60 60),Z6863,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z268,Z3574,Z7608,Z268⟩,⟨Z1205,Z4884,Z1205,Z1205⟩,⟨Z2083,Z5577,Z2083,Z2083⟩,⟨Z2786,(R (R Z6979 u70 70) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),Z3799,Z7708,(R u65 Z440 65)⟩,⟨Z1515,(R (R Z4994 u76 76) u91 91),Z1515,Z1515⟩,⟨Z2242,(R Z6072 u70 70),Z2242,Z2242⟩,⟨(R Z2889 u88 88),Z7138,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (R Z4142 u78 78) u91 91),Z7841,(R u32 (R u16 Z794 16) 32)⟩,⟨Z1742,(R (R Z5103 u78 78) u91 91),Z1742,Z1742⟩,⟨Z2478,Z6688,Z2478,Z2478⟩,⟨Z3158,Z7289,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3337,Z7516,Z88⟩,⟨Z1114,(R (R Z4739 u76 76) u91 91),Z1114,Z1114⟩,⟨(R Z1993 u70 70),Z5278,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u84 Z2673 84),(R Z6900 u70 70),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z329,Z3637,(R Z7634 u88 88),Z329⟩,⟨Z1276,(R (R Z4914 u76 76) u78 78),Z1276,Z1276⟩,⟨Z2099,Z5789,Z2099,Z2099⟩,⟨Z2823,(R Z7009 u70 70),Z2823,Z2823⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3842,Z7771,(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1534 32),(R Z5027 u76 76),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u45 Z2307 45),Z6334,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2965,Z7193,Z2965,Z2965⟩⟩,⟨⟨(R Z907 u20 20),(R Z4184 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u43 Z1789 43),(R (R Z5123 u78 78) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),(R Z6730 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3195,Z7418,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3434,Z7552,(R Z164 u20 20)⟩,⟨Z1153,(R Z4759 u78 78),Z1153,Z1153⟩,⟨Z2044,(R Z5442 u90 90),Z2044,Z2044⟩,⟨Z2734,(R Z6941 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z351,Z3688,(R Z7661 u88 88),Z351⟩,⟨Z1326,(R Z4933 u76 76),Z1326,Z1326⟩,⟨Z2197,Z5831,Z2197,Z2197⟩,⟨Z2843,(R Z7029 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z660 109),Z3883,Z7788,(R u109 Z660 109)⟩,⟨(R u32 Z1578 32),(R Z5047 u76 76),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2326 109),Z6434,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7227 u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),Z4339,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1858,(R Z5144 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6790,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3211,Z7436,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3267,Z7476,(R u65 Z22 65)⟩,⟨Z1077,Z4532,Z1077,Z1077⟩,⟨Z1889,(R Z5177 u78 78),Z1889,Z1889⟩,⟨(R u49 Z2591 49),Z6830,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3546,Z7579,(R u65 Z233 65)⟩,⟨Z1190,(R Z4827 u90 90),Z1190,Z1190⟩,⟨Z2065,(R Z5510 u90 90),Z2065,Z2065⟩,⟨Z2774,(R Z6966 u70 70),Z2774,Z2774⟩⟩,⟨⟨Z372,Z3761,(R Z7682 u88 88),Z372⟩,⟨Z1497,(R Z4974 u76 76),Z1497,Z1497⟩,⟨(R u107 Z2228 107),(R Z6044 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2865,(R Z7107 u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z4078 u76 76),Z7822,(R u32 (R u16 Z780 16) 32)⟩,⟨(R u32 Z1634 32),(R (R Z5089 u78 78) u90 90),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2381 u78 78),Z6574,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 Z3115 45),Z7264,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3304,Z7499,(R u1 Z41 1)⟩,⟨Z1102,Z4702,Z1102,Z1102⟩,⟨Z1967,Z5224,Z1967,Z1967⟩,⟨(R (R Z2654 u20 20) u60 60),Z6872,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z272,Z3596,Z7617,Z272⟩,⟨(R u32 Z1216 32),Z4897,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2087,Z5583,Z2087,Z2087⟩,⟨Z2797,(R Z6987 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z455,Z3813,Z7718,Z455⟩,⟨Z1519,(R (R Z5000 u76 76) u91 91),Z1519,Z1519⟩,⟨(R u43 Z2247 43),(R Z6084 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2893,Z7142,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4156 u78 78),Z7845,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,(R Z5108 u78 78),Z1768,Z1768⟩,⟨(R Z2485 u80 80),(R Z6713 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3176,Z7398,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,Z7531,(R u65 Z115 65)⟩,⟨Z1130,(R Z4744 u76 76),Z1130,Z1130⟩,⟨Z2006,Z5288,Z2006,Z2006⟩,⟨(R u49 Z2688 49),(R Z6908 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z333,Z3653,(R Z7639 u88 88),Z333⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R Z4919 u76 76) u78 78),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5797,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2831,(R Z7017 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u43 Z522 43),Z3866,Z7775,(R u43 Z522 43)⟩,⟨Z1554,(R Z5032 u76 76),Z1554,Z1554⟩,⟨(R u109 Z2313 109),Z6372,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2971,Z7197,Z2971,Z2971⟩⟩,⟨⟨(R u84 Z925 84),Z4224,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u107 Z1818 107),(R (R Z5130 u78 78) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z6742,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3199,Z7422,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3491,Z7559,(R u84 Z173 84)⟩,⟨Z1158,(R Z4763 u78 78),Z1158,Z1158⟩,⟨Z2049,Z5460,Z2049,Z2049⟩,⟨Z2750,(R Z6945 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u16 Z355 16),Z3712,(R Z7666 u88 88),(R u16 Z355 16)⟩,⟨(R Z1333 u28 28),(R (R Z4953 u76 76) u90 90),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2203,Z5855,Z2203,Z2203⟩,⟨Z2847,(R Z7033 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z676,(R Z3976 u76 76),Z7792,Z676⟩,⟨(R u32 Z1582 32),(R Z5053 u76 76),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 Z2330 45),(R Z6458 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3042 107),(R Z7233 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),Z4364,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1866,(R Z5158 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2532 49),(R Z6806 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3236,Z7442,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z3274 32),Z7480,(R u65 Z26 65)⟩,⟨Z1089,Z4552,Z1089,Z1089⟩,⟨(R u109 Z1924 109),(R Z5182 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z6849,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z251,Z3553,Z7597,Z251⟩,⟨Z1194,Z4868,Z1194,Z1194⟩,⟨Z2069,(R Z5521 u91 91),Z2069,Z2069⟩,⟨Z2778,(R Z6970 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3765,(R Z7686 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1503,(R (R Z4980 u76 76) u90 90),Z1503,Z1503⟩,⟨(R u107 Z2233 107),(R Z6052 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2869,(R Z7112 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4096 u76 76),Z7829,(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5094 u78 78),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6598,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3139 109),Z7274,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,(R Z7506 u88 88),(R u1 Z45 1)⟩,⟨Z1106,Z4716,Z1106,Z1106⟩,⟨Z1975,(R Z5247 u91 91),Z1975,Z1975⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6879,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z309,Z3615,Z7622,Z309⟩,⟨Z1254,(R (R Z4904 u76 76) u78 78),Z1254,Z1254⟩,⟨Z2091,(R Z5606 u90 90),Z2091,Z2091⟩,⟨Z2815,(R Z7001 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z474,Z3823,Z7724,Z474⟩,⟨(R u32 Z1523 32),(R Z5005 u76 76),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u107 Z2270 107),Z6182,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2921 113),Z7152,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4168 u78 78),Z7851,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R Z5113 u78 78),Z1774,Z1774⟩,⟨(R u49 Z2492 49),(R Z6720 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3181,Z7406,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,Z7535,(R u65 Z125 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4749 u76 76),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2021,(R Z5418 u90 90),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R Z6916 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3674,(R Z7653 u88 88),Z340⟩,⟨Z1312,(R (R Z4924 u76 76) u90 90),Z1312,Z1312⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5809,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2835,(R Z7021 u70 70),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z570 16),Z3875,Z7779,(R u16 Z570 16)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5037 u76 76),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2317 109),(R Z6404 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2978,Z7209,Z2978,Z2978⟩⟩,⟨⟨(R Z958 u20 20),Z4252,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u107 Z1830 107),(R (R Z5134 u78 78) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),Z6758,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3203,(R Z7427 u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z180,Z3498,Z7563,Z180⟩,⟨Z1162,Z4775,Z1162,Z1162⟩,⟨Z2053,Z5475,Z2053,Z2053⟩,⟨Z2757,(R Z6950 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z359,Z3719,(R Z7670 u88 88),Z359⟩,⟨(R Z1383 u28 28),(R Z4958 u76 76),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2212 43),Z5865,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2851,Z7044,Z2851,Z2851⟩⟩,⟨⟨Z688,Z3996,Z7796,Z688⟩,⟨Z1612,(R (R Z5060 u78 78) u90 90),Z1612,Z1612⟩,⟨(R u45 Z2334 45),(R Z6466 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3089 124),Z7239,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u84 Z1031 84),Z4392,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1875,(R Z5163 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2552 113),Z6813,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3242,Z7455,Z3242,Z3242⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34907 ok34907)
